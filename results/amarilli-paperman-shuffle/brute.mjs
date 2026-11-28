// Enumerate individual legal head selections. State contains the full vector
// of consumed prefixes and the pending first letter of the current pair.
import fs from 'node:fs';
function brute(words) {
  const offsets = words.map(() => 0);
  const failed = new Set();
  function visit(pending) {
    const key = offsets.join(',') + ':' + pending;
    if (failed.has(key)) return false;
    if (offsets.every((p, i) => p === words[i].length)) return pending === '';
    for (const [i, w] of words.entries()) {
      const x = w[offsets[i]];
      if (x === undefined || (pending === 'b' && x === 'a')) continue;
      offsets[i]++;
      const ok = visit(pending === '' ? x : '');
      offsets[i]--;
      if (ok) return true;
    }
    failed.add(key);
    return false;
  }
  return visit('');
}
let total = 0, yes = 0;
for (const line of fs.readFileSync(process.argv[2],'utf8').trimEnd().split('\n')) {
  const [expect,k,...tokens] = line.trim().split(/\s+/);
  const words = tokens.map(t => t === '-' ? '' : t);
  if (words.length !== Number(k)) throw Error('invalid test fixture');
  const got = brute(words);
  if (Number(got) !== Number(expect)) throw Error('disagreement: '+line);
  total++;
  yes += Number(got);
}
console.log(`${total} chain families; ${yes} have a legal shuffle`);
