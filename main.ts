// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026".
// Plain JavaScript in a .ts file (erasable syntax only): runs as `node main.ts` on Node 22.
// Reads /input/<id>/puzzle.txt (or $MAKEFUN_INPUT_DIR), writes /output/<id>/solution.txt
// (or $MAKEFUN_OUTPUT_DIR). Fully deterministic: no clock, no environment-driven variation,
// no randomness. One 60s wall budget for the whole set is respected by budgeting work in
// search nodes (a deterministic counter), never by the clock.
//
// Method: exact line solving by forward/backward DP over each line's clue (forced cells are
// those identical across every placement consistent with the known cells), constraint
// propagation over rows and columns to a fixpoint, then backtracking search. Branching picks
// the line with the fewest valid placements (capped counting DP); when that count is small
// it branches on whole-line placements, otherwise on the most balanced unknown cell of that
// line. All ordering is fixed, so two runs produce byte-identical outputs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const COUNT_CAP = 1000000;
// Deterministic safety net: search-node budget per puzzle, scaled by size. If it is hit the
// puzzle is answered with its partial grid (unknowns written as empty) instead of risking
// the run's wall budget. Calibrated from the practice set: the puzzles this solves need
// only a handful of nodes, while the 60-70 puzzles need orders of magnitude more, so a
// low cap keeps the whole run inside the 60s wall (see README).
let NODE_LIMIT = 1200;
let nodeCount = 0;
let aborted = false;
let maxDepth = 0;

// ---------------------------------------------------------------- parsing
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rows = [];
  const cols = [];
  for (let i = 0; i < h; i++) {
    const t = (lines[1 + i] || '').trim();
    rows.push(t === '0' || t === '' ? [] : t.split(/\s+/).map(Number));
  }
  for (let j = 0; j < w; j++) {
    const t = (lines[1 + h + j] || '').trim();
    cols.push(t === '0' || t === '' ? [] : t.split(/\s+/).map(Number));
  }
  return { w, h, rows, cols };
}

// ------------------------------------------------- line DP (boolean, exact)
// pref[j][i]: blocks 0..j-1 can be placed in the first i cells [0,i).
// suff[j][i]: blocks j..k-1 can be placed in cells [i,n).
// Both are built with O(1) range queries from prefix sums of known cells.
// Returns null on contradiction; otherwise fills `forced` (length n) with 0 = not forced,
// FILLED or EMPTY for cells forced in every consistent placement.
function lineDP(values, clue) {
  const n = values.length;
  const k = clue.length;
  const W = n + 1;
  const preE = new Int16Array(n + 1);
  const preF = new Int16Array(n + 1);
  for (let i = 0; i < n; i++) {
    preE[i + 1] = preE[i] + (values[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (values[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const noFilled = (a, b) => preF[b] - preF[a] === 0;
  const emptyable = (i) => values[i] !== FILLED;

  const pref = new Uint8Array((k + 1) * W);
  const suff = new Uint8Array((k + 1) * W);
  for (let i = 0; i <= n; i++) pref[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (pref[base + i - 1] && emptyable(i - 1)) {
        v = 1;
      } else if (i >= c) {
        const s = i - c;
        if (noEmpty(s, i) && (s === 0 || emptyable(s - 1)) && (s === 0 ? j === 1 : pref[prev + s - 1] === 1)) {
          v = 1;
        }
      }
      pref[base + i] = v;
    }
  }
  for (let i = 0; i <= n; i++) suff[k * W + i] = noFilled(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && emptyable(i) && suff[base + i + 1]) {
        v = 1;
      } else if (i + c <= n && noEmpty(i, i + c)) {
        if (i + c === n) {
          if (j + 1 === k) v = 1;
        } else if (emptyable(i + c) && suff[next + i + c + 1]) {
          v = 1;
        }
      }
      suff[base + i] = v;
    }
  }
  return { pref, suff, preE, preF, n, k, W };
}

function solveLine(values, clue, forced) {
  const n = values.length;
  const k = clue.length;
  // Empty clue: the whole line must be empty; inconsistent if any cell is known filled.
  if (k === 0) {
    for (let i = 0; i < n; i++) {
      if (values[i] === FILLED) return false;
      forced[i] = values[i] === UNKNOWN ? EMPTY : 0;
    }
    return true;
  }
  const { pref, suff, preE, preF } = lineDP(values, clue);
  const W = n + 1;
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const emptyable = (i) => values[i] !== FILLED;
  if (!pref[k * W + n]) return false;
  // Cells fillable in some placement, via a difference array over block placements.
  const diff = new Int16Array(n + 1);
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    for (let s = 0; s + c <= n; s++) {
      const beforeOK = s === 0 ? j === 0 : (pref[j * W + s - 1] === 1 && emptyable(s - 1));
      if (!beforeOK) continue;
      if (!noEmpty(s, s + c)) continue;
      const e = s + c - 1;
      let afterOK;
      if (e === n - 1) afterOK = j + 1 === k;
      else afterOK = emptyable(e + 1) && suff[(j + 1) * W + e + 2] === 1;
      if (!afterOK) continue;
      diff[s]++;
      diff[s + c]--;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    const fillable = run > 0;
    let canEmpty = values[p] !== FILLED;
    if (canEmpty) {
      canEmpty = false;
      for (let j = 0; j <= k; j++) {
        if (pref[j * W + p] === 1 && suff[j * W + p + 1] === 1) { canEmpty = true; break; }
      }
    }
    forced[p] = 0;
    if (values[p] === UNKNOWN) {
      if (fillable && !canEmpty) forced[p] = FILLED;
      else if (!fillable && canEmpty) forced[p] = EMPTY;
      else if (!fillable && !canEmpty) return false;
    }
  }
  return true;
}

// ------------------------------------------------- line counting (branching)
// Counts valid placements of a line (capped) and, per cell, how many cover it.
function lineCount(values, clue) {
  const n = values.length;
  const k = clue.length;
  const W = n + 1;
  const preE = new Int16Array(n + 1);
  const preF = new Int16Array(n + 1);
  for (let i = 0; i < n; i++) {
    preE[i + 1] = preE[i] + (values[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (values[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const noFilled = (a, b) => preF[b] - preF[a] === 0;
  const emptyable = (i) => values[i] !== FILLED;
  if (k === 0) {
    // One placement (all empty) iff no cell is known filled.
    const ok = noFilled(0, n);
    return { total: ok ? 1 : 0, fill: new Float64Array(n) };
  }
  const cnt = new Float64Array((k + 1) * W);
  const suffCnt = new Float64Array((k + 1) * W);
  for (let i = 0; i <= n; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (emptyable(i - 1)) v += cnt[base + i - 1];
      if (i >= c) {
        const s = i - c;
        if (noEmpty(s, i) && (s === 0 || emptyable(s - 1))) {
          v += s === 0 ? (j === 1 ? 1 : 0) : cnt[prev + s - 1];
        }
      }
      cnt[base + i] = Math.min(v, COUNT_CAP);
    }
  }
  for (let i = 0; i <= n; i++) suffCnt[k * W + i] = noFilled(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = n; i >= 0; i--) {
      let v = 0;
      if (i < n && emptyable(i)) v += suffCnt[base + i + 1];
      if (i + c <= n && noEmpty(i, i + c)) {
        if (i + c === n) {
          if (j + 1 === k) v += 1;
        } else if (emptyable(i + c)) {
          v += suffCnt[next + i + c + 1];
        }
      }
      suffCnt[base + i] = Math.min(v, COUNT_CAP);
    }
  }
  const total = cnt[k * W + n];
  const diff = new Float64Array(n + 1);
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    for (let s = 0; s + c <= n; s++) {
      const before = s === 0 ? (j === 0 ? 1 : 0) : (emptyable(s - 1) ? cnt[j * W + s - 1] : 0);
      if (!before) continue;
      if (!noEmpty(s, s + c)) continue;
      const e = s + c - 1;
      let after;
      if (e === n - 1) after = j + 1 === k ? 1 : 0;
      else after = emptyable(e + 1) ? suffCnt[(j + 1) * W + e + 2] : 0;
      if (!after) continue;
      const prod = Math.min(before * after, COUNT_CAP);
      diff[s] += prod;
      diff[s + c] -= prod;
    }
  }
  const fill = new Float64Array(n);
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    fill[p] = Math.min(run, COUNT_CAP);
  }
  return { total, fill };
}

// ------------------------------------------------- placement enumeration
// All valid full assignments of a line (as Int8Array of FILLED/EMPTY), up to `limit`.
// Used only when a line has few placements, so enumeration stays small.
function enumLinePlacements(values, clue, limit) {
  const n = values.length;
  const k = clue.length;
  const out = [];
  if (k === 0) {
    for (let i = 0; i < n; i++) if (values[i] === FILLED) return out;
    const a = new Int8Array(n).fill(EMPTY);
    out.push(a);
    return out;
  }
  const { pref, suff, preE, preF } = lineDP(values, clue);
  const W = n + 1;
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const noFilled = (a, b) => preF[b] - preF[a] === 0;
  if (!pref[k * W + n]) return out;
  const cur = new Int8Array(n);
  function rec(j, pos) {
    if (out.length >= limit) return;
    if (j === k) {
      // pos can be n+1 when the last block ends exactly at the line end: nothing left.
      if (pos >= n || noFilled(pos, n)) {
        for (let i = pos; i < n; i++) cur[i] = EMPTY;
        out.push(cur.slice());
      }
      return;
    }
    const c = clue[j];
    for (let s = pos; s + c <= n; s++) {
      if (!noFilled(pos, s)) break;
      if (!noEmpty(s, s + c)) continue;
      if (s + c < n && values[s + c] === FILLED) continue;
      const restOK = s + c === n ? j + 1 === k : suff[(j + 1) * W + s + c + 1] === 1;
      if (!restOK) continue;
      for (let i = pos; i < s; i++) cur[i] = EMPTY;
      for (let i = s; i < s + c; i++) cur[i] = FILLED;
      if (s + c < n) cur[s + c] = EMPTY;
      rec(j + 1, s + c + 1);
      if (out.length >= limit) return;
    }
  }
  rec(0, 0);
  return out;
}

// ---------------------------------------------------------------- solver
function solvePuzzle(puzzle) {
  const { w, h, rows, cols } = puzzle;
  const grid = new Int8Array(w * h); // all UNKNOWN
  const rowVals = new Int8Array(w);
  const colVals = new Int8Array(h);
  const forced = new Int8Array(Math.max(w, h));
  nodeCount = 0;
  aborted = false;
  maxDepth = 0;

  // Constraint propagation to a fixpoint. `changed` lists grid indices that differ from
  // the parent's fixpoint (null = everything changed, e.g. the root): only the lines
  // through a changed cell can gain new deductions, so only those are seeded. This is
  // what keeps a search node cheap: a branch changes one cell or one line, not the board.
  // Returns 0 contradiction, 1 solved, 2 stuck.
  function propagate(g, changed) {
    const q = [];
    const inQ = new Uint8Array(w + h);
    const enqueueRow = (r) => { if (!inQ[r]) { inQ[r] = 1; q.push(r); } };
    const enqueueCol = (c) => { if (!inQ[h + c]) { inQ[h + c] = 1; q.push(-c - 1); } };
    if (!changed) {
      for (let r = 0; r < h; r++) enqueueRow(r);
      for (let c = 0; c < w; c++) enqueueCol(c);
    } else {
      for (const gi of changed) {
        enqueueRow((gi / w) | 0);
        enqueueCol(gi % w);
      }
    }
    let unknowns = 0;
    for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) unknowns++;
    while (q.length) {
      const e = q.pop();
      let isRow;
      let idx;
      if (e >= 0) { isRow = true; idx = e; inQ[idx] = 0; }
      else { isRow = false; idx = -e - 1; inQ[h + idx] = 0; }
      let vals;
      let clue;
      let len;
      if (isRow) {
        for (let c = 0; c < w; c++) rowVals[c] = g[idx * w + c];
        vals = rowVals.subarray(0, w);
        clue = rows[idx];
        len = w;
      } else {
        for (let r = 0; r < h; r++) colVals[r] = g[r * w + idx];
        vals = colVals.subarray(0, h);
        clue = cols[idx];
        len = h;
      }
      const ok = solveLine(vals, clue, forced);
      if (!ok) return 0;
      for (let p = 0; p < len; p++) {
        const f = forced[p];
        if (!f) continue;
        if (isRow) {
          const gi = idx * w + p;
          if (g[gi] === UNKNOWN) {
            g[gi] = f;
            unknowns--;
            if (!inQ[h + p]) { inQ[h + p] = 1; q.push(-p - 1); }
          }
        } else {
          const gi = p * w + idx;
          if (g[gi] === UNKNOWN) {
            g[gi] = f;
            unknowns--;
            if (!inQ[p]) { inQ[p] = 1; q.push(p); }
          }
        }
      }
    }
    return unknowns === 0 ? 1 : 2;
  }

  // Pick the branching line: the line with the fewest valid placements among lines
  // that still have unknown cells (at most 6 lines evaluated, early exit at 6).
  function pickBranch(g) {
    let best = null; // {isRow, idx, total, fill, vals}
    let evaluated = 0;
    const consider = (isRow, idx, vals, clue) => {
      if (evaluated >= 6) return false;
      let hasUnknown = false;
      for (let i = 0; i < vals.length; i++) if (vals[i] === UNKNOWN) { hasUnknown = true; break; }
      if (!hasUnknown) return false;
      evaluated++;
      const { total, fill } = lineCount(vals, clue);
      if (!best || total < best.total) {
        best = { isRow, idx, total, fill, vals: vals.slice() };
      }
      return best.total <= 6;
    };
    for (let r = 0; r < h; r++) {
      for (let c = 0; c < w; c++) rowVals[c] = g[r * w + c];
      if (consider(true, r, rowVals.subarray(0, w), rows[r])) break;
    }
    if (!best || best.total > 6) {
      for (let c = 0; c < w; c++) {
        for (let r = 0; r < h; r++) colVals[r] = g[r * w + c];
        if (consider(false, c, colVals.subarray(0, h), cols[c])) break;
        if (evaluated >= 6) break;
      }
    }
    return best;
  }

  // Probing (singleton consistency): for each unknown cell, try both values with
  // propagation; if one contradicts, the other is forced. Applied at the root only,
  // in rounds until no cell is forced. This is the inference that line solving alone
  // misses, and it collapses the search tree on the larger puzzles.
  function probe(g) {
    for (let round = 0; round < 12; round++) {
      let changed = false;
      let unknowns = 0;
      for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) unknowns++;
      if (unknowns === 0) return 1;
      for (let cell = 0; cell < g.length; cell++) {
        if (g[cell] !== UNKNOWN) continue;
        const g2 = g.slice();
        g2[cell] = FILLED;
        let st = propagate(g2, [cell]);
        if (st === 0) {
          g[cell] = EMPTY;
          changed = true;
          st = propagate(g, [cell]);
          if (st === 0) return 0;
          if (st === 1) return 1;
          continue;
        }
        const g3 = g.slice();
        g3[cell] = EMPTY;
        st = propagate(g3, [cell]);
        if (st === 0) {
          g[cell] = FILLED;
          changed = true;
          st = propagate(g, [cell]);
          if (st === 0) return 0;
          if (st === 1) return 1;
        }
      }
      if (!changed) return 2;
    }
    return 2;
  }

  function search(g, depth, changed) {
    nodeCount++;
    if (nodeCount > NODE_LIMIT) { aborted = true; return null; }
    if (depth > maxDepth) maxDepth = depth;
    if (depth > 4000) { aborted = true; return null; }
    const st = propagate(g, changed);
    if (st === 0) return null;
    if (st === 1) return g;
    const br = pickBranch(g);
    if (!br) return null; // should not happen in a stuck state
    const clue = br.isRow ? rows[br.idx] : cols[br.idx];
    const len = br.isRow ? w : h;
    if (br.total <= 64) {
      const placements = enumLinePlacements(br.vals, clue, 65);
      if (placements.length > 0 && placements.length <= 64) {
        for (const pl of placements) {
          const g2 = g.slice();
          const changed2 = [];
          if (br.isRow) {
            for (let p = 0; p < len; p++) {
              const gi = br.idx * w + p;
              if (g[gi] !== pl[p]) { g2[gi] = pl[p]; changed2.push(gi); }
            }
          } else {
            for (let p = 0; p < len; p++) {
              const gi = p * w + br.idx;
              if (g[gi] !== pl[p]) { g2[gi] = pl[p]; changed2.push(gi); }
            }
          }
          const r = search(g2, depth + 1, changed2);
          if (r) return r;
          if (aborted) return null;
        }
        return null;
      }
      // Enumeration overflowed or failed: fall through to cell branching.
    }
    // Single-cell branch: the unknown cell of this line whose placement cover is
    // closest to half (most balanced split); try the more frequent value first.
    let cell = -1;
    let cellPos = -1;
    let bestDiff = Infinity;
    let tryFirst = FILLED;
    for (let p = 0; p < len; p++) {
      if (br.vals[p] !== UNKNOWN) continue;
      const f = br.fill[p];
      const d = Math.abs(f * 2 - br.total);
      if (d < bestDiff) {
        bestDiff = d;
        cellPos = p;
        tryFirst = f * 2 >= br.total ? FILLED : EMPTY;
      }
    }
    if (cellPos < 0) return null;
    cell = br.isRow ? br.idx * w + cellPos : cellPos * w + br.idx;
    const order = tryFirst === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      const g2 = g.slice();
      g2[cell] = v;
      const r = search(g2, depth + 1, [cell]);
      if (r) return r;
      if (aborted) return null;
    }
    return null;
  }

  // Root: propagate to a fixpoint, probe, then search. The search's first propagate
  // re-checks the (already fixed) root cheaply; children propagate incrementally.
  // Probing is skipped on very open boards (it costs ~1ms per unknown cell and forces
  // almost nothing there); it earns its keep on the denser mid-size puzzles.
  let st0 = propagate(grid, null);
  if (st0 === 1) return { grid, solved: true, nodes: 0, aborted: false, maxDepth: 0 };
  if (st0 === 0) return { grid, solved: false, nodes: 0, aborted: false, maxDepth: 0 };
  let unknowns0 = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns0++;
  if (unknowns0 <= 2000) {
    st0 = probe(grid);
    if (st0 === 1) return { grid, solved: true, nodes: 0, aborted: false, maxDepth: 0 };
    if (st0 === 0) return { grid, solved: false, nodes: 0, aborted: false, maxDepth: 0 };
  }
  const solved = search(grid, 0, null);
  return { grid: solved || grid, solved: !!solved, nodes: nodeCount, aborted, maxDepth };
}

function gridText(puzzle, grid) {
  const { w, h } = puzzle;
  const lines = [];
  for (let r = 0; r < h; r++) {
    let s = '';
    for (let c = 0; c < w; c++) s += grid[r * w + c] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const res = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, res.grid));
  console.error(`[${id}] ${puzzle.w}x${puzzle.h} solved=${res.solved} nodes=${res.nodes} aborted=${res.aborted} maxDepth=${res.maxDepth}`);
}
