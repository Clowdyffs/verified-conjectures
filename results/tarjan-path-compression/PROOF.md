# Proof

Write A(1,j)=2^j, A(k,1)=A(k−1,2) for k>1, and A(k,j)=A(k−1,A(k,j−1)) for k,j>1. Let m be the number of charged paths, n the mass and h the height. Seidel and Sharir’s Lemmas 2 and 4 permit a cut at each integer s<h. The bottom has height ≤s, mass ≤n; the top has height ≤h−s−1, mass ≤n/2^(s+1). Their path counts add to at most m. The cost c is at most the sum of their costs plus 2n+m_top. For rank forests n is the number of nodes, so the actual bottom-node term is ≤n. Every parent replacement jumps over at least one original ancestor. Thus c≤2n·max(h−1,0). We have allowed the factor 2 so the same inequalities apply to weight balancing.

We prove c≤km+4nj whenever h≤A(k,j). Induct on k, and within a row induct on j.

* At k=1 and h≤j, use the elementary bound directly. Otherwise cut at s=j. The bottom costs at most 2n(j−1) and the top at most 2(n/2^(j+1))·2^j=n. The dissection charge leaves the total ≤m+(2j+1)n≤m+4nj.
* At k≥2 and j=1, height at most one costs zero. Otherwise cut at s=1. The bottom costs zero and the top satisfies the preceding row at argument 2, with mass at most n/4. Its cost plus the charge is at most (k−1)m_top+2n+2n+m_top≤km+4n.
* At k,j≥2 set s=A(k,j−1). If h≤s use the preceding column. Otherwise apply the preceding column to the bottom and row k−1 at argument s to the top. Since 4s≤2^(s+1) for every integer s≥1, the top mass contributes at most n. The extra m_top from the dissection changes its coefficient from k−1 to k. Total mass terms are at most 4n(j−1)+n+2n≤4nj.

The rows are strictly increasing and A(k,2) grows without bound with k. For j=max(1,⌊m/n⌋) choose the least k with A(k,j)>⌈log₂ n⌉. This level exists even when j=1 because A(k+1,1)=A(k,2). At the root h≤⌊log₂ n⌋, and nj≤n+m, proving the claim. The conversion to total running time adds O(n+m) by Seidel–Sharir Lemma 1.

For the paper’s weight forests of type (μ,h,W), take integer mass n=⌊W/2^μ⌋. At height i each disjoint subtree weighs at least 2^(μ+i), so that level has at most ⌊n/2^i⌋ nodes. Summing gives at most 2n nodes. Lemma 9 gives bottom mass n and top mass ⌊n/2^(s+1)⌋. Thus the same recurrence applies, and unit weights give mass n at the root.
