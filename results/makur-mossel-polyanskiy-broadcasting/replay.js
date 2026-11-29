// Independent exact replay. Ternary probabilities use min/max possible inputs;
// Floyd--Warshall checks cycles.
"use strict";
const assert = require("node:assert/strict");
const alphabet = ["0","1","?"];
const strings = n => n === 0 ? [""] : strings(n-1).flatMap(s=>alphabet.map(c=>s+c));
const triples=strings(3), quads=strings(4);
const mul = (a,b) => {
  const c=Array(a.length+b.length-1).fill(0n);
  a.forEach((x,i)=>b.forEach((y,j)=>{c[i+j]+=x*y;}));
  return c;
};
const sub = (a,b) => a.map((x,i)=>x-b[i]);
const constant = (a,n) => Array.from({length:n+1},(_,j)=>a*BigInt(binomial(n,j)));
function binomial(n,j){let r=1;for(let i=1;i<=j;++i)r=r*(n+1-i)/i;return r;}

// (integer part, numerator of slope) with common slope denominator, BGP (28),(29).
const sources = {
  NAND:[432, [[0,-432],[2,1296],[0,1728],[2,864],[2,864],[0,432],[1,432],[1,-432],
    [2,0],[2,648],[1,892],[1,1756],[1,864],[2,-1728],[1,73],[2,-432],[1,-1728],[2,-261],[2,-432]]],
  IMP:[38, [[40,6175],[80,1222],[40,0],[80,0],[80,400],[80,-3222],[40,-38],[80,0],
    [80,7521],[120,11807],[40,0],[80,0],[80,0],[-40,1481],[-40,-2941],[-20,-1494],
    [-19,0],[10,4746],[40,10276]]]
};
function probabilities(gate,s,lo,hi,base) {
  const d=BigInt(base), common=mul([d,d],[d,d]);
  const falseInputs = gate === 'NAND' ? '11' : '10';
  const bounds=(c,target)=>[0,1].map(upper=>[lo,hi].map(p=>
    BigInt(c==='?' ? (upper ? base-p : p) : (c===target ? base-p : p))));
  const [a,A]=bounds(s[0],falseInputs[0]), [b,B]=bounds(s[1],falseInputs[1]);
  const low=mul(a,b), high=mul(A,B);
  return {'0':low, '1':sub(common,high), '?':sub(high,low)};
}
function verifyCycles(weights) {
  const d=Array.from({length:27},(_,i)=>Array.from({length:27},(_,j)=>i===j ? 0n : null));
  quads.forEach((s,i)=>{
    const a=triples.indexOf(s.slice(0,3)),b=triples.indexOf(s.slice(1));
    if(d[a][b]===null || d[a][b]>weights[i])d[a][b]=weights[i];
  });
  for(let k=0;k<27;k++)for(let i=0;i<27;i++)for(let j=0;j<27;j++){
    if(d[i][k]===null || d[k][j]===null)continue;
    const v=d[i][k]+d[k][j];if(d[i][j]===null || v<d[i][j])d[i][j]=v;
  }
  assert(d.every((r,i)=>r[i]===0n));
}
for(const [gate,[den,coeffs]] of Object.entries(sources)){
  const bands=Array.from({length:10}, (_,i)=>[i,i+1,20,null]);
  bands.push([0,1,10,2], [1,5,10,0]);
  for(const [lo,hi,base,bonus] of bands){
    let j=0;
    const w=triples.map(s=>{
      const [a,b]=s.includes('?') ? coeffs[j++] : [0,0];
      return [lo,hi].map(h=>BigInt(base*den*a+h*b));
    });
    const lower=[], drift=[];
    for(const s of quads){
      const wp=w[triples.indexOf(s.slice(0,3))];
      lower.push(wp.map(x=>x-(s[0]==='?' ? BigInt(base*den) : 0n)));
      let residual=mul(wp,constant(BigInt(base)**6n,6));
      const kernels=[0,1,2].map(k=>probabilities(gate,s.slice(k,k+2),lo,hi,base));
      triples.forEach((t,j)=>{
        let term=w[j];
        for(let k=0;k<3;k++)term=mul(term,kernels[k][t[k]]);
        residual=sub(residual,term);
      });
      if(bonus!==null && s[0]==='?')residual[bonus]-=1n;
      drift.push(residual);
    }
    for(const table of [lower,drift])for(let k=0;k<table[0].length;k++)verifyCycles(table.map(r=>r[k]));
  }
  console.log(gate+": all ten non-strict intervals and both strict drift bands passed (Floyd–Warshall).");
}

// Independent small-grid reproduction. Track the two signed row laws directly,
// with a common integer denominator. Each interior NAND has four noisy inputs.
function gcd(a,b) {
  while(b!==0n) [a,b]=[b,a%b];
  return a;
}
function smallGrid(p,d) {
  let signed=[-1n,1n], denominator=1n;
  const samples=[];
  const bit=(row,j)=>(row >> j) & 1;
  for(let width=1;width<=4;width++){
    const next=Array(2**(width+1)).fill(0n);
    for(let row=0;row<signed.length;row++){
      const ones=Array.from({length:width},(_,j)=>bit(row,j) ? d-p : p);
      for(let child=0;child<next.length;child++){
        let weight=signed[row];
        for(let j=0;j<=width;j++){
          const boundary=j===0 || j===width;
          const total=boundary ? d : d*d;
          const yes=boundary ? ones[j===0 ? 0 : width-1] : total-ones[j-1]*ones[j];
          weight*=bit(child,j) ? yes : total-yes;
        }
        next[child]+=weight;
      }
    }
    denominator*=d**BigInt(2*width);
    const mass=next.reduce((sum,x)=>sum+(x<0n ? -x : x),0n);
    const divisor=gcd(mass,2n*denominator);
    samples.push(String(mass/divisor)+'/'+String((2n*denominator)/divisor));
    signed=next;
  }
  return samples;
}
const columns=[100n,10n,4n].map(d=>smallGrid(1n,d));
const fs=require('node:fs'), path=require('node:path');
const document=fs.readFileSync(path.join(__dirname,'REPRODUCTION.md'),'utf8');
for(let k=0;k<4;k++){
  const row='| '+[k+1,...columns.map(c=>c[k])].join(' | ')+' |';
  assert(document.split('\n').includes(row),'NAND sample table mismatch at depth '+(k+1));
}
console.log('NAND: all twelve exact small-grid TV values agree with the reproduction table.');

// Each site directly marginalizes the independently corrupted parent bits.
// Compare complete binary row laws, retaining zero-probability configurations.
function boundaryLaws(gate, left, right, denominator) {
  const d = BigInt(denominator);
  const read = (word, width, j) => (word >> (width - 1 - j)) & 1;
  const unary = (f, bit) => (f >> bit) & 1;
  let laws = [[1n, 0n], [0n, 1n]];
  const layers = [];
  for (let width = 1; width <= 3; width++) {
    const size = 2 ** (width + 1);
    const next = [Array(size).fill(0n), Array(size).fill(0n)];
    for (let row = 0; row < 2 ** width; row++) {
      const inputs = Array.from({length: width}, (_, j) => read(row, width, j));
      const masses = inputs.map(x => x ? [1n, d-1n] : [d-1n, 1n]);
      const sites = Array.from({length: width+1}, () => [0n, 0n]);
      for (const received of [0, 1]) {
        sites[0][unary(left, received)] += masses[0][received];
        sites[width][unary(right, received)] += masses[width-1][received];
      }
      for (let j = 1; j < width; j++) {
        for (const u of [0, 1]) for (const v of [0, 1]) {
          sites[j][(gate >> (2*u+v)) & 1] += masses[j-1][u] * masses[j][v];
        }
      }
      for (let child = 0; child < size; child++) {
        const weight = sites.reduce((mass, site, j) => mass * site[read(child, width+1, j)], 1n);
        for (const root of [0, 1]) next[root][child] += laws[root][row] * weight;
      }
    }
    for (const law of next) assert.equal(law.reduce((a,b) => a+b), d ** BigInt(width*(width+1)));
    if ([0,3].includes(left) && [0,3].includes(right)) assert.deepEqual(next[0], next[1]);
    laws = next;
    layers.push(next);
  }
  return layers;
}
const boundaryRows = [];
for (let g = 0; g < 16; g++) for (let l = 0; l < 4; l++) for (let r = 0; r < 4; r++) {
  const runs = [3,4,10].map(d => boundaryLaws(g,l,r,d));
  for (let k = 0; k < 3; k++) for (const run of runs) for (const row of run[k]) {
    boundaryRows.push(row.join(','));
  }
}
const numericalReplay = boundaryRows.join('\n') + '\n';
if (process.argv[2]) {
  const expected = fs.readFileSync(process.argv[2], 'ascii');
  assert(numericalReplay === expected, 'Python and JavaScript whole-row laws differ');
}
const digest = require('node:crypto').createHash('sha256').update(numericalReplay, 'ascii').digest('hex');
console.log('4,608 conditional row laws for all gate and boundary choices: '+digest);
