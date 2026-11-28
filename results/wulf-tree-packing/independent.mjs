// Construct the spanning trees by their edge lists and check connectivity with disjoint sets.
for (let n = 2; n <= 100; n++) {
  const edges = [...Array.from({length: n}, (_, j) => [0, j + 1]),
    ...Array.from({length: n - 1}, (_, j) => [j + 1, j + 2])];
  const load = Array(edges.length).fill(0);
  const shortenedLoad = Array(edges.length).fill(0);
  let treeCount = 0;
  for (let tree = 0; tree < 2 * n - 1; tree++) {
    const parent = Array.from({length: n + 1}, (_, i) => i);
    function root(i) { while (parent[i] !== i) i = parent[i]; return i; }
    for (let e = 0; e < edges.length; e++) {
      if (tree < n ? e !== tree && e < n : e >= n) continue;
      const [u, v] = edges[e].map(root);
      if (u === v) throw Error("Cycle");
      parent[u] = v;
      load[e]++;
      if (tree !== 0) shortenedLoad[e]++;
    }
    treeCount++;
    if (parent.some((_, i) => root(i) !== root(0))) throw Error("Disconnected");
  }
  if (load.some(x => x !== n)) throw Error("Capacity mismatch");
  if (shortenedLoad.some((x, e) => x > n - (e === 0 ? 1 : 0))) throw Error("Shortened capacity mismatch");
  const vertices = new Set(edges.flat()).size;
  const treeSize = vertices - 1;
  const capacity = load.reduce((a, b) => a + b, 0);
  if (treeCount !== Math.floor(capacity / treeSize)) throw Error("Packing bound");
  const star = edges.slice(0, n);
  if (star.some(([u]) => u !== 0) || new Set(star.map(e => e[1])).size !== treeSize)
    throw Error("Spokes do not span");
  const duration = Math.min(...load.slice(0, n));
  if (Math.max(...load) !== duration || edges.length >= 2 * treeSize)
    throw Error("Cannot certify duration from two disjoint trees");
  if (n === 100) console.log(`${n} rim vertices: ${treeCount} preemptive trees and ${duration} nonpreemptive slots`);
}
