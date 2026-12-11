"use strict";

// Exact finite base for the width-two common-pair theorem. Run with
// node ./verify_width2_catalan.js
// A path step of type A is marked when it is the first step.
const limit = 16;
const row = () => new Int32Array(limit + 2);
const matrix = () => Array.from({length: limit + 1}, row);
const low = row(), high = row();
const ordinary = matrix(), marked = matrix(), suffix = matrix();
const count = row(), tested = row(), failures = row();

function balanced(a, b, total, markTotal) {
    return total <= 3*a && 3*a <= 2*total &&
        total + markTotal <= 3*(a+b) && 3*(a+b) <= 2*(total+markTotal);
}

// Accumulate the counts on A-edges. Taking partial sums over their heights
// counts the single comparison A_i before B_j at the two endpoints.
function checkAllPairs(n, p, total, markTotal) {
    const q = n - p;
    const edge = matrix(), markEdge = matrix();
    low[n] = high[n] = p;
    suffix[n][p] = 1;
    for (let k = n-1; k >= 0; --k) {
        for (let i = low[k]; i <= high[k]; ++i) {
            const same = i >= low[k+1] && i <= high[k+1] ? suffix[k+1][i] : 0;
            const next = i+1 >= low[k+1] && i+1 <= high[k+1] ? suffix[k+1][i+1] : 0;
            suffix[k][i] = same + next;
            if (next && k-i < q) {
                edge[i+1][k-i+1] += ordinary[k][i] * next;
                markEdge[i+1][k-i+1] += (k === 0 ? 1 : marked[k][i]) * next;
            }
        }
    }
    for (let i = 1; i <= p; ++i) {
        let a = 0, b = 0;
        for (let j = 1; j <= q; ++j) {
            a += edge[i][j];
            b += markEdge[i][j];
            if (balanced(a, b, total, markTotal)) return true;
        }
    }
    return false;
}

function closeBand(k) {
    const n = k+1, p = high[k];
    ++count[n];
    if (Math.min(p, n-p) === 1) return; // Chain and isolated point.
    const total = ordinary[k][p-1] + ordinary[k][p];
    const markTotal = marked[k][p-1] + marked[k][p];
    const mixed = ordinary[k-1][p-1], markMixed = marked[k-1][p-1];
    for (const i of [p-1, p]) {
        const a = ordinary[k][i], b = marked[k][i];
        // A necessary condition from the decreasing terminal rank masses.
        const skip = (3*a < total && 3*(a+b+mixed+markMixed) > 2*(total+markTotal)) ||
            (3*(a+b) < total+markTotal && 3*(a+mixed) > 2*total);
        if (skip) {
            ++tested[n];
            if (!checkAllPairs(n, p, total, markTotal)) ++failures[n];
            return;
        }
    }
}

function extendBand(k) {
    if (high[k]-low[k] === 1) closeBand(k);
    for (let l = low[k]; l <= low[k]+1; ++l) {
        for (let h = high[k]; h <= high[k]+1; ++h) {
            if (l >= h || k+1+h-l > limit) continue;
            low[k+1] = l;
            high[k+1] = h;
            for (let i = l; i <= h; ++i) {
                const stay = i <= high[k] && i >= low[k];
                const step = i-1 <= high[k] && i-1 >= low[k];
                ordinary[k+1][i] = (stay ? ordinary[k][i] : 0) +
                    (step ? ordinary[k][i-1] : 0);
                marked[k+1][i] = (stay ? marked[k][i] : 0) +
                    (step ? marked[k][i-1] : 0);
            }
            extendBand(k+1);
        }
    }
}

ordinary[0][0] = 1;
high[1] = 1;
ordinary[1][0] = ordinary[1][1] = marked[1][1] = 1;
extendBand(1);
console.log("n  ordered_bands  full_pair_checks  failures");
let catalan = 1;
for (let n = 2; n <= limit; ++n) {
    console.log(n, count[n], tested[n], failures[n]);
    if (count[n] !== catalan || failures[n] !== 0) process.exitCode = 1;
    catalan = catalan * (4*n-2)/(n+1);
}
