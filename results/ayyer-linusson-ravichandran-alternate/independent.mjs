// Retain the three terminals and read their connectivity directly. Each block
// is a bit mask on the current bag. Insert the spoke before the path edge.
import assert from 'node:assert/strict'

const word = [0,1,2,3,1,0,4,5,6,3,2,7,6,5,4,8,9,7,2,9,8]
const choices = []
for (const [i, letter] of word.entries()) {
    choices.push([[2*i, 42+letter], [2*i+1, 42+letter]])
    if (i > 0) choices.push([[2*i-2, 2*i], [2*i-1, 2*i+1]])
}
const terminals = [0,40,41]
const last = new Map()
for (const [t, pair] of choices.entries()) {
    for (const v of pair.flat()) last.set(v, t)
}
for (const v of terminals) last.set(v, choices.length)
let front = []
let weights = new Map([['', 1n]])
for (const [t, pair] of choices.entries()) {
    const bag = [...new Set([...front, ...pair.flat()])]
    assert(bag.length < 31)
    const ends = pair.map(edge => edge.map(v => 1 << bag.indexOf(v)))
    const keep = bag.filter(v => last.get(v) > t)
    const bits = keep.map(v => 1 << bag.indexOf(v))
    const after = new Map()
    for (const [state, count] of weights) {
        const blocks = state ? state.split(',').map(Number) : []
        for (let j=front.length; j<bag.length; j++) blocks.push(1 << j)
        for (const [a,b] of ends) {
            const p = blocks.findIndex(z => z & a)
            const q = blocks.findIndex(z => z & b)
            if (p === q) continue
            const joined = [...blocks]
            joined[p] |= joined[q]
            joined.splice(q,1)
            const key = joined.map(block => bits.reduce((mask,bit,j) =>
                (block & bit) ? mask | (1 << j) : mask, 0))
                .filter(Boolean).sort((x,y) => x-y).join(',')
            after.set(key,(after.get(key) || 0n) + count)
        }
    }
    weights = after
    front = keep
}
const [s,r,b] = terminals.map(v => 1 << front.indexOf(v))
let total = 0n, same = 0n, cross = 0n
for (const [key, count] of weights) {
    const block = key.split(',').map(Number).find(z => z & s)
    if (block & r) same += count
    if (block & b) cross += count
    total += count
}
assert.deepEqual([total,same,cross],[1040863067876n,92660781210n,92660782664n])
console.log(`admissible ${total}\nsame ${same}\ncross ${cross}\ngap ${same-cross}`)
