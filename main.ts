// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026".
// Written from scratch by an AI agent (Muse) in-session. No dependencies, Node
// built-ins only, no network, no clock, no randomness: every decision is a
// deterministic function of the puzzle and fixed work budgets, so two runs on
// the same input produce byte-identical output.
//
// Method:
//   1. Exact line solver: for each row/column, a forward/backward DP over the
//      clue blocks computes every cell's possible states under the cells
//      already known; cells forced in all placements are deduced.
//   2. Queue propagation of forced cells across rows and columns to a fixed
//      point.
//   3. Probing: when propagation stalls, tentatively set an unknown cell both
//      ways (with propagation); a contradiction on one side forces the other.
//   4. Backtracking search on the most constrained line, with propagation at
//      every node, under a fixed node/work budget counted deterministically.
// If a puzzle exhausts its budget it is answered with its best partial grid
// (unknown cells written as empty), which keeps the output format valid.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Budgets (deterministic work counts, never wall clock).
// ---------------------------------------------------------------------------
const MAX_WORK_PER_PUZZLE = 120000; // line-solve calls per puzzle
const MAX_WORK_TOTAL = 600000; // line-solve calls across the whole set
const MAX_PROBE_ROUNDS = 60; // probing passes per puzzle
const MAX_SEARCH_NODES = 20000; // backtracking nodes per puzzle

const budget = { work: 0 };

// Scratch buffers reused by solveLine (it is never re-entered, so sharing
// is safe). Grown on demand to (n+1)*(k+1) entries.
let scratchPref = new Uint8Array(0);
let scratchSuff = new Uint8Array(0);
let scratchEmptyPref = new Int16Array(0);
let scratchCanFill = new Uint8Array(0);
let scratchCanEmpty = new Uint8Array(0);
let scratchForced = new Int8Array(0);
function ensureScratch(n, k) {
  const need = (n + 1) * (k + 1);
  if (scratchPref.length < need) {
    scratchPref = new Uint8Array(need);
    scratchSuff = new Uint8Array(need);
  }
  if (scratchEmptyPref.length < n + 1) scratchEmptyPref = new Int16Array(n + 1);
  if (scratchCanFill.length < n) {
    scratchCanFill = new Uint8Array(n);
    scratchCanEmpty = new Uint8Array(n);
    scratchForced = new Int8Array(n);
  }
}

// ---------------------------------------------------------------------------
// Parsing.
// ---------------------------------------------------------------------------
function parseClue(s) {
  const t = s.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.trim().split(/\r?\n/);
  const parts = lines[0].trim().split(/\s+/);
  const w = Number(parts[0]);
  const h = Number(parts[1]);
  const rows = [];
  const cols = [];
  for (let i = 0; i < h; i++) rows.push(parseClue(lines[1 + i]));
  for (let j = 0; j < w; j++) cols.push(parseClue(lines[1 + h + j]));
  return { w, h, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line solver.
//
// known: Int8Array length n, -1 unknown, 0 empty, 1 filled.
// clues: block lengths.
// Returns an Int8Array of forced values (-1 = not forced), or null on
// contradiction. Uses a forward DP (pref) and a backward DP (suff) over
// placements, then marks every cell that can be filled / can be empty.
// ---------------------------------------------------------------------------
function solveLine(n, clues, known) {
  const k = clues.length;
  const W = k + 1;
  ensureScratch(n, k);
  const pref = scratchPref;
  const suff = scratchSuff;
  const emptyPref = scratchEmptyPref;
  const canFill = scratchCanFill;
  const canEmpty = scratchCanEmpty;
  const forced = scratchForced;
  pref.fill(0, 0, (n + 1) * W);
  suff.fill(0, 0, (n + 1) * W);
  canFill.fill(0, 0, n);
  canEmpty.fill(0, 0, n);
  forced.fill(-1, 0, n);
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (known[i] === 0 ? 1 : 0);
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  const P = (i, j) => pref[i * W + j];
  const S = (i, j) => suff[i * W + j];

  // pref[i][j]: first j blocks fit inside cells [0, i).
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    if (P(i - 1, 0) && known[i - 1] !== 1) pref[i * W] = 1;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (P(i - 1, j) && known[i - 1] !== 1) {
        v = 1; // cell i-1 empty
      } else {
        const c = clues[j - 1];
        const s = i - c;
        if (s >= 0 && noEmpty(s, i)) {
          if (s === 0) {
            if (j === 1) v = 1;
          } else if (P(s - 1, j - 1) && known[s - 1] !== 1) {
            v = 1; // block j-1 ends at i-1, cell s-1 is the gap
          }
        }
      }
      pref[i * W + j] = v;
    }
  }
  if (!P(n, k)) return null;

  // suff[i][j]: blocks j..k-1 fit inside cells [i, n).
  suff[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    if (S(i + 1, k) && known[i] !== 1) suff[i * W + k] = 1;
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      if (known[i] !== 1 && S(i + 1, j)) {
        v = 1; // cell i empty
      } else {
        const c = clues[j];
        const e = i + c;
        if (e <= n && noEmpty(i, e)) {
          if (e === n) {
            if (j + 1 === k) v = 1;
          } else if (known[e] !== 1 && S(e + 1, j + 1)) {
            v = 1; // block j starts at i, cell e is the gap
          }
        }
      }
      suff[i * W + j] = v;
    }
  }

  for (let p = 0; p < n; p++) {
    if (known[p] === 1) continue;
    for (let j = 0; j <= k; j++) {
      if (P(p, j) && S(p + 1, j)) {
        canEmpty[p] = 1;
        break;
      }
    }
  }
  for (let b = 0; b < k; b++) {
    const c = clues[b];
    for (let s = 0; s + c <= n; s++) {
      const e = s + c;
      if (!noEmpty(s, e)) continue;
      let before;
      if (s === 0) before = b === 0;
      else before = P(s - 1, b) === 1 && known[s - 1] !== 1;
      if (!before) continue;
      let after;
      if (e === n) after = b + 1 === k;
      else after = known[e] !== 1 && S(e + 1, b + 1) === 1;
      if (!after) continue;
      for (let p = s; p < e; p++) canFill[p] = 1;
    }
  }

  for (let p = 0; p < n; p++) {
    if (known[p] !== -1) continue;
    if (canFill[p] && !canEmpty[p]) forced[p] = 1;
    else if (!canFill[p] && canEmpty[p]) forced[p] = 0;
    else if (!canFill[p] && !canEmpty[p]) return null;
  }
  return forced;
}

// ---------------------------------------------------------------------------
// Propagation.
//
// Returns 1 solved, 0 stalled (unknowns remain), -1 contradiction,
// 2 work budget exhausted. initRows/initCols seed the queues; null seeds
// every line.
// ---------------------------------------------------------------------------
function propagate(grid, w, h, rows, cols, workLimit, initRows, initCols) {
  const rowQ = [];
  const colQ = [];
  const rowIn = new Uint8Array(h);
  const colIn = new Uint8Array(w);
  const seedRows = initRows === null ? allIndices(h) : initRows;
  const seedCols = initCols === null ? allIndices(w) : initCols;
  for (const y of seedRows) {
    if (!rowIn[y]) {
      rowIn[y] = 1;
      rowQ.push(y);
    }
  }
  for (const x of seedCols) {
    if (!colIn[x]) {
      colIn[x] = 1;
      colQ.push(x);
    }
  }
  let rh = 0;
  let ch = 0;
  const line = new Int8Array(Math.max(w, h));
  while (rh < rowQ.length || ch < colQ.length) {
    while (rh < rowQ.length) {
      const y = rowQ[rh++];
      rowIn[y] = 0;
      for (let x = 0; x < w; x++) line[x] = grid[y * w + x];
      if (++budget.work > workLimit) return 2;
      const forced = solveLine(w, rows[y], line);
      if (forced === null) return -1;
      for (let x = 0; x < w; x++) {
        if (forced[x] !== -1 && grid[y * w + x] === -1) {
          grid[y * w + x] = forced[x];
          if (!colIn[x]) {
            colIn[x] = 1;
            colQ.push(x);
          }
        }
      }
    }
    while (ch < colQ.length) {
      const x = colQ[ch++];
      colIn[x] = 0;
      for (let y = 0; y < h; y++) line[y] = grid[y * w + x];
      if (++budget.work > workLimit) return 2;
      const forced = solveLine(h, cols[x], line);
      if (forced === null) return -1;
      for (let y = 0; y < h; y++) {
        if (forced[y] !== -1 && grid[y * w + x] === -1) {
          grid[y * w + x] = forced[y];
          if (!rowIn[y]) {
            rowIn[y] = 1;
            rowQ.push(y);
          }
        }
      }
    }
  }
  for (let i = 0; i < w * h; i++) if (grid[i] === -1) return 0;
  return 1;
}

function allIndices(n) {
  const a = new Array(n);
  for (let i = 0; i < n; i++) a[i] = i;
  return a;
}

function isSolved(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Probing: try the given unknown cells (flat indices), at most maxProbes of
// them, each both ways with propagation; a contradiction on one side forces
// the other. Returns 1 solved, -1 contradiction, 2 budget out,
// 3 progress made, 0 no progress.
// ---------------------------------------------------------------------------
function probeCells(grid, w, h, rows, cols, workLimit, cells, maxProbes) {
  let progress = false;
  let probed = 0;
  for (const idx of cells) {
    if (probed >= maxProbes) break;
    if (grid[idx] === -1) {
      probed++;
      const y = (idx / w) | 0;
      const x = idx % w;
      const trial1 = grid.slice();
      trial1[idx] = 1;
      const r1 = propagate(trial1, w, h, rows, cols, workLimit, [y], [x]);
      if (r1 === 2) return 2;
      if (r1 === -1) {
        grid[idx] = 0;
        const r = propagate(grid, w, h, rows, cols, workLimit, [y], [x]);
        if (r === 2) return 2;
        if (r === -1) return -1;
        if (r === 1) return 1;
        progress = true;
        continue;
      }
      const trial0 = grid.slice();
      trial0[idx] = 0;
      const r0 = propagate(trial0, w, h, rows, cols, workLimit, [y], [x]);
      if (r0 === 2) return 2;
      if (r0 === -1) {
        grid[idx] = 1;
        const r = propagate(grid, w, h, rows, cols, workLimit, [y], [x]);
        if (r === 2) return 2;
        if (r === -1) return -1;
        if (r === 1) return 1;
        progress = true;
        continue;
      }
      if (r1 === 1) {
        grid.set(trial1);
        return 1;
      }
      if (r0 === 1) {
        grid.set(trial0);
        return 1;
      }
    }
  }
  return progress ? 3 : 0;
}

// One probing pass: probe every unknown cell, in row-major order. A pass
// costs a full scan but is the only way to start the deduction cascade;
// capping the pass was measured to break the cascade on i005.
function probePass(grid, w, h, rows, cols, workLimit) {
  const cells = [];
  for (let idx = 0; idx < w * h; idx++) {
    if (grid[idx] === -1) cells.push(idx);
  }
  return probeCells(grid, w, h, rows, cols, workLimit, cells, Infinity);
}

// Unknown cells of the single most constrained line (row or column).
function mostConstrainedLineCells(grid, w, h) {
  let best = null;
  let bestCount = Infinity;
  for (let y = 0; y < h; y++) {
    const cells = [];
    for (let x = 0; x < w; x++) if (grid[y * w + x] === -1) cells.push(y * w + x);
    if (cells.length > 0 && cells.length < bestCount) {
      bestCount = cells.length;
      best = cells;
    }
  }
  for (let x = 0; x < w; x++) {
    const cells = [];
    for (let y = 0; y < h; y++) if (grid[y * w + x] === -1) cells.push(y * w + x);
    if (cells.length > 0 && cells.length < bestCount) {
      bestCount = cells.length;
      best = cells;
    }
  }
  return best === null ? [] : best;
}

// ---------------------------------------------------------------------------
// Backtracking search. Picks the unknown cell on the row with the fewest
// unknown cells (first such row, first unknown in it), tries filled then
// empty. Returns 1 solved (grid holds the solution), 0 failed / budget out.
// ---------------------------------------------------------------------------
function search(grid, w, h, rows, cols, workLimit, nodes, depth) {
  // Shallow-depth probing: a few branch decisions in, a focused probe of
  // the most constrained line can start the cascade that plain propagation
  // cannot. Kept small and shallow so it cannot eat the work budget.
  if (depth <= 2) {
    const cells = mostConstrainedLineCells(grid, w, h);
    const pr = probeCells(grid, w, h, rows, cols, workLimit, cells, 60);
    if (pr === 1) return 1;
    if (pr === -1 || pr === 2) return 0;
    if (pr === 3) {
      if (isSolved(grid)) return 1;
      return search(grid, w, h, rows, cols, workLimit, nodes, depth);
    }
  }
  if (nodes.count >= MAX_SEARCH_NODES) return 0;
  nodes.count++;
  // Pick branching cell: most constrained row.
  let bestRow = -1;
  let bestCount = Infinity;
  let bestIdx = -1;
  for (let y = 0; y < h; y++) {
    let count = 0;
    let first = -1;
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === -1) {
        count++;
        if (first === -1) first = x;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestRow = y;
      bestIdx = first;
      if (count === 1) break;
    }
  }
  if (bestRow === -1) return 1; // solved
  const idx = bestRow * w + bestIdx;
  for (const value of [1, 0]) {
    const trial = grid.slice();
    trial[idx] = value;
    const r = propagate(trial, w, h, rows, cols, workLimit, [bestRow], [bestIdx]);
    if (r === 2) return 0;
    if (r === -1) continue;
    if (r === 1) {
      grid.set(trial);
      return 1;
    }
    if (search(trial, w, h, rows, cols, workLimit, nodes, depth + 1) === 1) {
      grid.set(trial);
      return 1;
    }
    if (nodes.count >= MAX_SEARCH_NODES) return 0;
  }
  return 0;
}

// ---------------------------------------------------------------------------
// Solve one puzzle. Returns the grid (Int8Array, -1 replaced by 0 for
// output) and whether it is a full solution.
// ---------------------------------------------------------------------------
function solvePuzzle(puzzle) {
  const { w, h, rows, cols } = puzzle;
  const grid = new Int8Array(w * h).fill(-1);
  const workLimit = Math.min(budget.work + MAX_WORK_PER_PUZZLE, MAX_WORK_TOTAL);
  const r = propagate(grid, w, h, rows, cols, workLimit, null, null);
  if (r === 1) return { grid, solved: true };
  if (r === -1 || r === 2) return { grid, solved: false };
  for (let round = 0; round < MAX_PROBE_ROUNDS; round++) {
    const pr = probePass(grid, w, h, rows, cols, workLimit);
    if (pr === 1) return { grid, solved: true };
    if (pr === -1 || pr === 2) return { grid, solved: false };
    if (pr === 0) break;
  }
  if (isSolved(grid)) return { grid, solved: true };
  const nodes = { count: 0 };
  const sr = search(grid, w, h, rows, cols, workLimit, nodes, 0);
  return { grid, solved: sr === 1 && isSolved(grid) };
}

function gridText(puzzle, grid) {
  const { w, h } = puzzle;
  const lines = [];
  for (let y = 0; y < h; y++) {
    let s = '';
    for (let x = 0; x < w; x++) s += grid[y * w + x] === 1 ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Main: read every instance under the input dir, solve, write solutions.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid } = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
