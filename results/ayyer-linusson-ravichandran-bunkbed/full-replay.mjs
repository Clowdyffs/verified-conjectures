// Independent replay. Count the connected events directly, retaining all three
// terminals. Five boundary types account for every cyclically legal branch.
import assert from 'node:assert/strict'

const word=[0,1,2,3,1,0,4,5,6,3,2,7,6,5,4,8,9,7,2,9,8]
const types=[[],[[0,1]],[[0,2]],[[1,2]],[[0,2],[1,2]]]
function components(n, edges) {
    const blocks=Array.from({length:n},(_,i)=>1<<i)
    for (const [a,b] of edges) {
        const u=blocks.findIndex(z=>z&(1<<a)), v=blocks.findIndex(z=>z&(1<<b))
        if(u===v) return null
        blocks[u]|=blocks[v]
        blocks.splice(v,1)
    }
    return blocks
}
function shape(blocks) {
    const key=blocks.map(x=>x&7).filter(Boolean).sort((a,b)=>a-b).join(',')
    return types.findIndex(es=>components(3,es).sort((a,b)=>a-b).join(',')===key)
}
function multiply(l,r) {
    const answer=Array(5).fill(0n)
    for (let i=0;i<5;i++) for(let j=0;j<5;j++){
        const blocks=components(3,types[i].concat(types[j]))
        if(blocks)answer[shape(blocks)]+=l[i]*r[j]
    }
    return answer
}
const branchEdges=[[0,3],[1,4],[3,2],[4,2],[3,4]]
const branch=Array(5).fill(0n)
for(let mask=0;mask<32;mask++) {
    const edges=branchEdges.filter((_,i)=>mask&(1<<i))
    const blocks=components(5,edges)
    if(blocks)branch[shape(blocks)]+=64n**BigInt(5-edges.length)
}
assert.deepEqual(branch,[1159725056n,4096n,278528n,278528n,192n])
const x=branch[0], m=1065924n, n=[0n,...branch.slice(1)]
const n2=multiply(n,n)
const bundle=n.map((z,i)=>(i===0?x*x:0n)+m*x*z+(m*(m-1n)/2n)*n2[i])
const spoke=multiply(bundle,[64n,1n,0n,0n,0n]).map(z=>{
    assert.equal(z%962072674304n,0n)
    return z/962072674304n
})
assert.deepEqual(spoke,[89470976n,338229968n,22904574912n,22904574912n,6036756379929n])
const stages=[]
for (const [i,letter] of word.entries()) {
    const a=2*i, b=a+1, c=42+letter
    stages.push(types.map((edges,j)=>[spoke[j],edges.map(e=>e.map(v=>[a,b,c][v]))]))
    if (i) {
        const lo=[a-2,a], hi=[b-2,b]
        stages.push([[4096n,[]],[64n,[lo]],[64n,[hi]],[1n,[lo,hi]]])
    }
}
const terminals=[0,40,41]
const last=new Map()
for(const [j,stage] of stages.entries())for(const [,es] of stage)for(const v of es.flat())last.set(v,j)
for(const v of terminals)last.set(v,stages.length)
let front=[], weights=new Map([['',1n]])
for(const [j,stage] of stages.entries()) {
    const all=[...new Set([...front,...stage.flatMap(t=>t[1].flat())])]
    assert(all.length<31)
    const choices=stage.map(([z,es])=>[z,es.map(e=>e.map(v=>1<<all.indexOf(v)))])
    const keep=all.filter(v=>last.get(v)>j), kb=keep.map(v=>1<<all.indexOf(v))
    const out=new Map()
    for(const [key,count] of weights) {
        const blocks=key?key.split(',').map(Number):[]
        for(let k=front.length;k<all.length;k++)blocks.push(1<<k)
        choice: for(const [z,es] of choices) {
            const parts=[...blocks]
            for(const [u,v] of es){
                const p=parts.findIndex(t=>t&u),q=parts.findIndex(t=>t&v)
                if(p===q)continue choice
                parts[p]|=parts[q]
                parts.splice(q,1)
            }
            const k=parts.map(part=>kb.reduce((mask,bit,i)=>(part&bit)?mask|(1<<i):mask,0))
                .filter(Boolean).sort((a,b)=>a-b).join(',')
            out.set(k,(out.get(k)||0n)+count*z)
        }
    }
    weights=out;front=keep
}
let same=0n,cross=0n
const [s,r,b]=terminals.map(v=>1<<front.indexOf(v))
for(const [key,count] of weights) {
    const blk=key.split(',').map(Number).find(z=>z&s)
    if(!(blk&r))same+=count
    if(!(blk&b))cross+=count
}
assert(cross<same)
console.log('same-wired',same.toString())
console.log('cross-wired',cross.toString())
console.log('scaled gap',(cross-same).toString())
