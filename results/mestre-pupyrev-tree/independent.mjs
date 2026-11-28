// Heap labels are one-based. List the vertices from left to right.
import assert from "node:assert/strict";

const order = [17,8,16,19,4,9,18,21,10,20,5,2,22,11,23,29,14,28,1,3,7,30,15,31,24,12,6,25,26,13,27];
assert.deepEqual([...order].sort((a, b) => a-b), Array.from({length: 31}, (_, i) => i + 1));
const lengths = [];
function visit(v) {
  for (const w of [2*v, 2*v + 1]) {
    if (w > order.length) continue;
    lengths.push(Math.abs(order.indexOf(v) - order.indexOf(w)));
    visit(w);
  }
}
visit(1);
// Count one bit for each power of two that the edge length reaches.
const thresholds = [1, 2, 4, 8, 16].map(d => lengths.filter(x => x >= d).length);
assert.deepEqual(thresholds, [30,11,4,0,0]);
const score = thresholds.reduce((a, b) => a+b, 0);
// Recompute the authors' construction cost from their two recurrences.
let center = 0;
let side = 0;
for (let k = 2; k <= 5; k++) {
  [center, side] = [2 + 2*side, 1 + k + side + center];
}
assert.equal(score, 45);
assert.equal(center, 46);
console.log("Independent threshold count gives " + score + "; center recurrence gives " + center);
