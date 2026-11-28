// Independent bounded replay. Coordinates are visible to the specification.
// The batched implementation receives only a Boolean coordinate comparator.
import assert from 'node:assert/strict';

function range(n) { return Array.from({length: n}, (_, i) => i); }
function run(n, d, less) {
  const axes = range(d);
  const ids = range(n);
  if (!n) return [];
  const lex = (i, j) => {
    for (const a of axes) {
      if (less(i, j, a)) return -1;
      if (less(j, i, a)) return 1;
    }
    return 0;
  };
  for (let budget = Math.min(2, n); ; budget = Math.min(n, budget * budget)) {
    const blocks = [];
    for (let start = 0; start < n; start += budget) {
      const block = ids.slice(start, start + budget);
      const columns = axes.map(a => [...block].sort(
        (i,j) => less(i,j,a) ? -1 : (less(j,i,a) ? 1 : 0)));
      blocks.push({live: block.sort((i, j) => lex(j, i)), columns});
    }
    const out = [];
    for (let count = 0; ; count++) {
      const heads = blocks.flatMap(b => b.live.slice(0,1));
      if (!heads.length) return out.sort((i,j) => i-j);
      if (count === budget) break;
      const pivot = heads.reduce((p, i) => lex(p, i) < 0 ? i : p);
      for (const block of blocks) {
        const lookup = (column, predicate) => {
          let left = 0, right = column.length;
          while (left < right) {
            const middle = Math.floor((left+right)/2);
            if (predicate(column[middle])) left = middle + 1;
            else right = middle;
          }
          return new Set(column.slice(0,left));
        };
        const weak = axes.map(a => lookup(block.columns[a], i => !less(pivot, i, a)));
        const strict = axes.map(a => lookup(block.columns[a], i => less(i, pivot, a)));
        block.live = block.live.filter(i => {
          if (weak.some(s => !s.has(i))) return true;
          if (strict.every(s => !s.has(i))) out.push(i);
          return false;
        });
      }
    }
  }
}

let tests = 0;
function check(points, d) {
  const expected = range(points.length).filter(i => !points.some(q =>
    q.every((x,a) => points[i][a] <= x) && q.some((x,a) => points[i][a] < x)));
  let calls = 0;
  const got = run(points.length, d, (i,j,a) => {
    calls++;
    return points[i][a] < points[j][a];
  });
  assert.deepEqual(got, expected);
  const h = new Set(expected.map(i => JSON.stringify(points[i]))).size;
  if (h) assert(calls <= 64 * points.length * d * (1 + Math.floor(Math.log2(h))));
  tests++;
}
for (const [n,d,k] of [[4,2,3],[4,3,2],[5,2,2]]) {
  for (let encoding = 0; encoding < k ** (n*d); encoding++) {
    let t = encoding;
    const points = range(n).map(() => range(d).map(() => {
      const x = t % k;
      t = Math.floor(t/k);
      return x;
    }));
    check(points, d);
  }
}
assert.equal(tests, 11681);
check([], 1);
check([[0]], 1);
for (const h of [3,5,17,33]) {
  const maxima = range(h).map(i => [i,-i]);
  const points = maxima.slice().reverse().concat(range(h).map(() => [-1,-h]), maxima);
  check(points,2);
}
check(range(41).map(i => range(35).map(a => (i + a*a) % 11)),35);
console.log('Independent JavaScript replay: 11,681 exhaustive inputs plus 7 boundary and restart cases passed.');
