// Independent exact field arithmetic, dual-rank check and direct decoder test.
// Usage: node independent.mjs
// The five-point checks below reproduce the values in Dinh et al., Table II,
// arXiv:2205.11015v1. They were reconstructed locally.
import assert from "node:assert/strict";

const bytes = Array.from({ length: 256 }, (_, i) => i);

// Ordinary carryless polynomial product followed by division with remainder.
function product(a, b) {
    let polynomial = 0;
    for (let i = 0; i < 8; i++) {
        if (b & (1 << i)) polynomial ^= a << i;
    }
    while (polynomial >= 256) {
        polynomial ^= 0x11d << (31 - Math.clz32(polynomial) - 8);
    }
    return polynomial;
}

const products = bytes.map(a => Uint8Array.from(bytes, b => product(a, b)));
const mul = (a, b) => products[a][b];
const inverse = bytes.map(a => a === 0 ? null : products[a].indexOf(1));
assert(inverse.slice(1).every(b => b > 0));

function power(x, n) {
    let result = 1;
    for (let i = 0; i < n; i++) result = mul(result, x);
    return result;
}

function absoluteTrace(x) {
    let trace = 0;
    let term = x;
    for (let i = 0; i < 8; i++) {
        trace ^= term;
        term = mul(term, term);
    }
    assert(trace === 0 || trace === 1);
    return trace;
}

const traces = bytes.map(absoluteTrace);
const subfieldGenerator = power(2, 17);
assert.equal(power(subfieldGenerator, 4) ^ subfieldGenerator ^ 1, 0);
const evaluations = {
    ISAL: bytes.slice(0, 16),
    F16: [0, ...bytes.slice(0, 15).map(i => power(subfieldGenerator, i))],
};
assert.equal(new Set(evaluations.F16).size, 16);

function extend(span, v) {
    if (span.has(v)) return false;
    for (const x of [...span]) span.add(x ^ v);
    return true;
}

function xorSpan(vectors) {
    const result = new Set([0]);
    for (const v of vectors) extend(result, v);
    return result;
}

function dimension(span) {
    const dim = Math.log2(span.size);
    assert(Number.isInteger(dim));
    return dim;
}

function basis(vectors) {
    const span = new Set([0]);
    return vectors.filter(v => extend(span, v));
}

function multipliers(family, points, k) {
    if (family !== "ISAL") return points.map(() => 1);
    return points.map(x => inverse[points.slice(0, k)
        .reduce((p, y) => x === y ? p : mul(p, x ^ y), 1)]);
}

// Arrays of eight [target value, slope] pairs, one tuple of checks per erasure.
const fivePointChecks = {
    ISAL: [
        [[1,1],[214,214],[4,4],[127,127],[3,143],[103,189],[12,6],[129,206]],
        [[1,1],[214,214],[12,12],[129,129],[5,3],[169,103],[60,20],[191,158]],
        [[1,142],[214,107],[2,1],[177,214],[70,201],[109,208],[140,143],[218,189]],
        [[1,244],[214,185],[2,245],[177,111],[166,83],[74,37],[81,166],[148,74]],
        [[1,71],[214,187],[4,1],[127,214],[143,122],[189,210],[6,245],[206,111]],
    ],
    F16: [
        [[1,1],[78,78],[153,10],[68,214],[2,2],[156,156],[47,20],[136,177]],
        [[1,1],[152,152],[69,146],[11,215],[2,2],[45,45],[138,57],[22,179]],
        [[1,11],[214,153],[221,79],[78,69],[2,22],[177,47],[167,158],[156,138]],
        [[1,69],[78,1],[10,215],[214,221],[2,138],[156,2],[20,179],[177,167]],
        [[1,221],[152,69],[79,146],[146,215],[2,167],[45,138],[158,57],[57,179]],
    ],
};

// Independently check feasible witnesses attaining the optimized profiles
// derived in two_parity.md. Each byte gives T(1 << i) for a binary-linear T.
const fivePointMaps = {
    F16: [
        [1, 2, 38, 222, 131, 239, 98, 86],
        [1, 2, 242, 8, 230, 92, 97, 51],
        [11, 22, 86, 203, 241, 51, 206, 230],
        [69, 138, 211, 93, 96, 85, 74, 114],
        [221, 167, 13, 166, 15, 77, 67, 58],
    ],
    ISAL: [
        [1, 142, 2, 236, 117, 78, 175, 139],
        [1, 245, 2, 240, 135, 216, 183, 126],
        [142, 215, 1, 209, 70, 44, 31, 169],
        [244, 244, 247, 38, 109, 15, 202, 95],
        [71, 230, 37, 191, 148, 212, 92, 65],
    ],
};

// Test the parity equations on all binary message basis vectors. For n=5,k=3,
// each dual word is h[j] = lambda[j] g(point[j]), deg(g) < 2. A helper sends
// an independent basis of the local trace functionals at its coordinate.
function replayFivePoints(family, checks) {
    const points = evaluations[family].slice(0, 5);
    const primal = multipliers(family, points, 3);
    const dual = points.map((a, j) => inverse[points.filter(x => x !== a)
        .reduce((p, x) => mul(p, x ^ a), primal[j])]);
    assert.equal(checks.length, points.length);
    return checks.map((pairList, i) => {
        assert.equal(pairList.length, 8);
        const symbols = points.map(x => pairList.map(([at, slope]) =>
            at ^ mul(x ^ points[i], slope)));
        const weighted = symbols.map((row, j) => row.map(z => mul(dual[j], z)));
        const ranks = weighted.map(row => dimension(xorSpan(row)));
        assert.deepEqual(ranks, symbols.map(row => dimension(xorSpan(row))));
        assert.equal(ranks[i], 8);
        for (let l = 0; l < 8; l++) {
            for (let d = 0; d < 3; d++) {
                const rhs = points.reduce((sum, x, j) =>
                    sum ^ mul(weighted[j][l], mul(primal[j], power(x, d))), 0);
                assert.equal(rhs, 0);
            }
        }
        const bases = weighted.map(basis);
        for (let d = 0; d < 3; d++) {
            for (let bit = 0; bit < 8; bit++) {
                const codeword = points.map((x, j) =>
                    mul(primal[j], mul(1 << bit, power(x, d))));
                const received = bases.map((row, j) =>
                    row.map(u => traces[mul(u, codeword[j])]));
                for (let l = 0; l < 8; l++) {
                    let recovered = 0;
                    for (let j = 0; j < points.length; j++) {
                        if (j === i) continue;
                        const possible = new Map([[0, 0]]);
                        bases[j].forEach((u, p) => {
                            for (const [s, b] of [...possible])
                                possible.set(s ^ u, b ^ received[j][p]);
                        });
                        assert(possible.has(weighted[j][l]));
                        recovered ^= possible.get(weighted[j][l]);
                    }
                    assert.equal(recovered, traces[mul(weighted[i][l], codeword[i])]);
                }
            }
        }
        return ranks.reduce((sum, rank, j) => sum + (j === i ? 0 : rank), 0);
    });
}

// At coordinate a use message variables v=f(a), t=f'. A helper x transmits
// Tr(u f(x)) = Tr(u v + u(x+a)t). The high byte records the weight on t.
function helperSystem(points, a, nuisanceWeights) {
    const rows = [];
    const space = new Set([0]);
    for (const w of nuisanceWeights) {
        for (const x of points) {
            if (x === a) continue;
            const u = mul(w, inverse[x ^ a]);
            if (extend(space, u | (w << 8))) rows.push([x, u]);
        }
    }
    return { rows, targetCount: bytes.filter(c => space.has(c)).length };
}

// Test actual query responses for every affine codeword. For a fixed transcript
// all compatible polynomials must give the same erased byte.
function verifyDecoding(query, a, scales) {
    const responseV = Array(256).fill(0);
    const responseT = Array(256).fill(0);
    for (let i = 0; i < query.length; i++) {
        const [x, u] = query[i];
        assert.notEqual(x, a);
        const weight = mul(u, inverse[scales.get(x)]);
        for (const b of bytes) {
            responseV[b] |= traces[mul(weight, mul(scales.get(x), b))] << i;
            responseT[b] |= traces[mul(weight, mul(scales.get(x), mul(x ^ a, b)))] << i;
        }
    }
    const decoder = new Int16Array(1 << query.length);
    decoder.fill(-1);
    for (const t of bytes) {
        for (const v of bytes) {
            const transcript = responseV[v] ^ responseT[t];
            const lost = mul(scales.get(a), v);
            assert(decoder[transcript] === -1 || decoder[transcript] === lost);
            decoder[transcript] = lost;
        }
    }
}

// A successful nine-bit scheme containing eight independent target bits
// allows at most one independent weight on t. Check every possible such
// nuisance line. For the full subfield, all possible first projections
// under that restriction span at most four bits. With eight bits the only
// possible nuisance is zero, which forces u=0 for every distinct helper.
function nuisanceBound(points, a, w) {
    const coefficients = [];
    for (const x of points) {
        if (x === a) continue;
        for (const u of bytes) {
            const second = mul(x ^ a, u);
            if (second === 0 || second === w) coefficients.push(u);
        }
    }
    return dimension(xorSpan(coefficients));
}

// Normalize a nonzero nuisance weight to one by scaling every weight.
// Every two-dimensional nuisance space then has basis [1,b]. For each
// candidate, the helper system uses a spanning set of ALL allowed rows.
// Intersecting its XOR span with the zero-interference slice tests complete
// recoverability. If 1 and 2 dimensions both fail, a third independent
// nuisance weight suffices with the scheme checked below.
function replaySixPoints(family) {
    const points = evaluations[family].slice(0, 6);
    const scales = new Map(multipliers(family, points, 2).map((m, i) => [points[i], m]));
    return points.map(a => {
        const one = helperSystem(points, a, [1]);
        assert(one.targetCount < 256);
        let bestB = 0;
        let bestCount = 0;
        for (const b of bytes.slice(2)) {
            const plane = helperSystem(points, a, [1, b]);
            if (plane.targetCount === 256) {
                assert.equal(plane.rows.length, 10);
                verifyDecoding(plane.rows, a, scales);
                return 10;
            }
            if (plane.targetCount > bestCount) {
                bestB = b;
                bestCount = plane.targetCount;
            }
        }
        for (const c of bytes.slice(2)) {
            const triple = helperSystem(points, a, [1, bestB, c]);
            if (triple.targetCount === 256) {
                assert.equal(triple.rows.length, 11);
                verifyDecoding(triple.rows, a, scales);
                return 11;
            }
        }
        throw new Error("Could not build a six-point scheme with three nuisance weights");
    });
}

for (const [family, points] of Object.entries(evaluations)) {
    const profile = replayFivePoints(family, fivePointChecks[family]);
    assert.equal(Math.max(...profile), 18);
    console.log(family + " (5,3) reconstructed feasible profile: " + profile.join(",") + "; maximum 18");
    const isSubfield = family === "F16";
    const maps = fivePointMaps[family].map(t => t.map((slope, i) => [1 << i, slope]));
    const refined = replayFivePoints(family, maps);
    assert.deepEqual(refined, isSubfield ? [18, 18, 16, 18, 18] : [17, 17, 17, 18, 17]);
    console.log(family + " (5,3) optimized schemes, attained: " + refined.join(","));
    const six = replaySixPoints(family);
    assert.equal(Math.max(...six), isSubfield ? 11 : 10);
    console.log(family + " (6,2) exact optima: " + six.join(",") + "; worst " + Math.max(...six) + " bits");
    const expected = isSubfield ? 10 : 9;
    const scales = new Map(multipliers(family, points, 2).map((m, j) => [points[j], m]));
    for (const a of points) {
        const scheme = helperSystem(points, a, isSubfield ? [1, 2] : [1]);
        assert.equal(scheme.targetCount, 256);
        assert.equal(scheme.rows.length, expected);
        verifyDecoding(scheme.rows, a, scales);
        assert.equal(nuisanceBound(points, a, 0), 0);
        if (isSubfield) {
            assert.equal(Math.max(...bytes.map(w => nuisanceBound(points, a, w))), 4);
        }
    }
    console.log(family + " (16,2): all 16 erasures, 65536 messages per erasure, exact optimum " + expected + " bits");
}
