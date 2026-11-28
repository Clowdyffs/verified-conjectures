// Independent BigInt replay. Build the Choi matrix in the matrix-unit basis.
// Its four rows are real only for the planar examples. The fixed-filter identity
// is compared at an entire degree-16 interpolation simplex using Gaussian integers.
import { readFileSync } from "node:fs";
import assert from "node:assert/strict";

const add = ([a,b],[c,d]) => [a+c,b+d];
const neg = ([a,b]) => [-a,-b];
const mul = ([a,b],[c,d]) => [a*c-b*d,a*d+b*c];
const sc = (k,[a,b]) => [k*a,k*b];
const z = [0n,0n], one = [1n,0n], I = [0n,1n];
const sum = arr => arr.reduce(add,z);
const prod = (A,B) => A.map(row => B[0].map((_,j) => row.reduce((s,v,k) => s+v*B[k][j],0n)));
const F = [[33n,0n,0n,0n],[2n,26n,0n,0n],[0n,0n,19n,0n],[9n,0n,0n,17n]];
const pauli = [
  [[one,z],[z,one]],[[z,one],[one,z]],[[z,neg(I)],[I,z]],[[one,z],[z,neg(one)]]
];
function rotation([w,x,y,z]) {
  const n=w*w+x*x+y*y+z*z;
  return [[n,0n,0n,0n],[0n,w*w+x*x-y*y-z*z,2n*(x*y-w*z),2n*(x*z+w*y)],
    [0n,2n*(x*y+w*z),w*w-x*x+y*y-z*z,2n*(y*z-w*x)],
    [0n,2n*(x*z-w*y),2n*(y*z+w*x),w*w-x*x-y*y+z*z]];
}
const chain = (a,b) => [F, rotation(a), F, rotation(b), F].reduce(prod);
function choi(T,pt) {
  return Array.from({length:4},(_,u)=>Array.from({length:4},(_,v)=>{
    const i=u>>1,j=v>>1,k=u%2,l=v%2;
    return sum(T.flatMap((row,a)=>row.map((t,b)=>
      sc(t,mul(pt?pauli[b][i][j]:pauli[b][j][i],pauli[a][k][l])))));
  }));
}
function det(M) {
  if (!M.length) return one;
  return sum(M[0].map((v,i)=>sc(i%2?-1n:1n,mul(v,det(M.slice(1).map(
    row=>row.filter((_,j)=>i!==j)))))));
}
function realDet(M) {
  const [v,im]=det(M);
  assert.equal(im,0n);
  return v;
}
function gcd(a,b) {return b?gcd(b,a%b):(a<0n?-a:a);}
function rational(n,d) {const g=gcd(n,d);return (n/g).toString()+"/"+(d/g).toString();}
const J=choi(F,false);
assert.deepEqual([1,2,3,4].map(n=>realDet(J.slice(0,n).map(row=>row.slice(0,n)))),[59n,409n,7334n,41388n]);
const q15=[15n,0n,1n,0n],q19=[19n,0n,1n,0n];
const expected="-1960004025837403447747745901389/97291320336557114527438066558977147";
for(const [T,s] of [[chain(q15,q19),expected],
  [chain(q19,q15),"15031391899748558189184480568931/97291320336557114527438066558977147"],
  [prod(F,F),"-38990423705/52089208083"]]) {
  assert.equal(rational(realDet(choi(T,true)),T[0][0]**4n),s);
}
const mixed=chain(q15,q19), pt=choi(mixed,true), v=[-23n,113n,-59n,12n];
const [wv,wi]=sum(pt.flatMap((row,i)=>row.map((c,j)=>sc(v[i]*v[j],c))));
assert.equal(wi,0n);
assert.equal(rational(wv,4n*mixed[0][0]),"-159865/66819951");
console.log("v^T J^PT v = -159865/66819951");
const coeff=JSON.parse(readFileSync(process.argv[2],"utf8")).map(
  ([w,x,y,z,c])=>{assert.equal(w+x+y+z,16);return [w,x,y,z,BigInt(c)];});
const powers=Array.from({length:17},(_,i)=>Array.from({length:17},(_,e)=>BigInt(i)**BigInt(e)));
let count=0;
for(let x=0;x<=16;x++) for(let y=0;y<=16-x;y++) for(let z=0;z<=16-x-y;z++) {
  const q=[1n,BigInt(x),BigInt(y),BigInt(z)];
  const value=coeff.reduce((s,[,i,j,k,c])=>s+c*powers[x][i]*powers[y][j]*powers[z][k],0n);
  assert.equal(value,realDet(choi(chain(q,q),true)));
  count++;
}
// Integer shear and exact expansion of the 324 binary forms and 165 residual
// squares supplied to Lean, directly from their mathematical descriptions.
const sq=readFileSync(new URL("../../lean/Conjectures/LamiGiovannetti/Squares.lean",import.meta.url),"utf8");
function monomial(s){
 const e=[0,0,0,0];
 for(const t of s.split("*")){
   const m=/^([wxyz])(?:\^(\d+))?$/.exec(t);assert.ok(m);
   e["wxyz".indexOf(m[1])]=Number(m[2]??1);
 }
 return e;
}
const cert=new Map();
function record(c,m,n) {const key=m.map((a,i)=>a+n[i]).join(",");cert.set(key,(cert.get(key)??0n)+c);}
let blocks=0,squares=0;
for(const [,expr] of sq.matchAll(/have h : 0 ≤ ([^\n]+) :=/g)){
 for(const [,a,b,c,m,n] of expr.matchAll(/\(quad (\d+) \((-?\d+)\) (\d+) \(([^)]+)\) \(([^)]+)\)\)/g)){
   const A=BigInt(a),B=BigInt(b),C=BigInt(c),M=monomial(m),N=monomial(n);
   assert.ok(A>0n&&4n*A*C>=B*B);record(A,M,M);record(B,M,N);record(C,N,N);blocks++;
 }
 for(const [,a,m] of expr.matchAll(/\(\((\d+) : ℝ\) \* \(([^)]+)\)\^2\)/g)){
   const A=BigInt(a),M=monomial(m);assert.ok(A>0n);record(A,M,M);squares++;
 }
}
function choose(n,k){let r=1n;for(let i=0;i<k;i++)r=r*BigInt(n-i)/BigInt(i+1);return r;}
const shear=new Map();
for(const [w,x,y,z,c] of coeff)for(let j=0;j<=y;j++){
 const key=[w+y-j,x,j,z].join(",");
 shear.set(key,(shear.get(key)??0n)+c*choose(y,j)*20n**BigInt(w+j));
}
assert.deepEqual(cert,shear);
assert.deepEqual([count,blocks,squares],[969,324,165]);
console.log("variable-filter det(4 J^PT) = "+expected);
console.log("max_U n(U phi) = 3; N_U(phi) >= 4");
console.log("independent Choi interpolation: 969 nodes; 324 positive quadratic forms; 165 positive square weights");
