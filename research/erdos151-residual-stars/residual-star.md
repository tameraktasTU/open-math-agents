# Erdős 151, K₄-free variant

This is a partial result for `Erdos151.erdos_151.variants.cliqueFree_four`. It gives a monochromatic internal star for bad residuals down to order 30, and a prescribed external star down to order 31 under the stated hypotheses. The external-star result gives a criterion for adjoining a deleted vertex in the order-61 four-anchor argument. The unrestricted theorem and the full order-61 case remain open.

An edge is *bare* in a graph if it lies in no triangle of that graph. For a K₄-free graph \(G\), an ambient-free set contains no triangle and no edge bare in \(G\). Its complement is a clique transversal. Call an edge coloring *good* when no triangle is monochromatic.

## 1. A bound on each residual link

Let \(R\subseteq V(G)\) have size \(m\) and contain no ambient-free nine-set. Write \(Q=G[R]\). The open neighborhoods of \(Q\) are ambient-free, since their edges lie in triangles through their center and a triangle within a neighborhood would make a K₄. Hence \(\Delta(Q)\le8\).

Let \(v\) have degree eight in \(Q\). Put \(S=N_Q(v)\), \(X=R\setminus(S\cup\{v\})\), and \(t=e(Q[S])\). The maximal-clique-avoiding sets of \(Q\) are ambient-free in \(G\), because a maximal clique of \(G\) contained in \(R\) remains maximal in \(Q\). Thus \(S\) is a maximum free set in \(Q\), and the [pivot inequality of IUnknownClass](https://github.com/lefttosolve2/open-math-agents/blob/7df30f0949a3c27b44fd324cbc287b87370980a9/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.lean#L565-L605) applies:

\[
4(m-9)-16\le C:=\sum_{x\in X}\bigl(|N_Q(x)\cap S|+|N_{\mathrm{bare}(Q)}(x)\cap S|\bigr).
\]

If \(q\) counts the edges of the \((S,X)\) cut that belong to a triangle in \(Q\), then \(C+q=2e_Q(S,X)\). Summing the degree bound over \(S\) gives \(e_Q(S,X)+8+2t\le64\). Consequently

\[
4m+q+4t\le164. \tag{1}
\]

At \(m\ge32\), the link of every degree-eight vertex has at most nine edges. At \(m=31\), any link with ten edges has \(q=0\).

## 2. Prescribing the star

A vertex is extendible if, for every coloring of its link edges, the spokes to its neighbors can be colored without a monochromatic triangle through the vertex. This local property is hereditary under restricting the link. Bikov's classification gives extendibility for every triangle-free link with at most seven vertices. [Bikov, Section 8 and Figure 13](https://arxiv.org/html/1604.03716#S8)

There is also a direct proof for a triangle-free link of order eight with at most nine edges. A vertex of link degree zero or one can be restored after solving the smaller link. Otherwise every component has minimum degree two, so each has cycle rank at least one. Since the total edge excess over vertices is at most one, each component has rank at most two. At rank one there is at most one cycle. At rank two there are at most two odd cycles, because parity is linear on the binary cycle space. If two odd cycles occur, their lengths are at least five and they share an edge. Thus one can remove at most one edge per component and make the link bipartite. Assign opposite spoke colors to the two sides of each component, then flip both sides if necessary to avoid a monochromatic triangle on the one removed edge. The supplied Python verifier independently enumerates the sparse eight-vertex case.

**Prescribed-star lemma.** Let \(m\ge32\), and let \(w\) be in \(R\) or a new vertex of \(G\). Every assignment of colors to the spokes from \(w\) to \(R\) extends to a good coloring of \(G[R\cup\{w\}]\). The conclusion also holds at \(m=31\) if the prescribed red neighbors of \(w\) are independent in \(G\).

For \(m\ge32\), start by coloring the closed neighborhood of \(w\) in \(G[R\cup\{w\}]\). Its link is triangle-free. When two spokes have the same color, give the link edge the opposite color. The other link edges can take either color. Insert the remaining vertices one by one. They are nonadjacent to \(w\), so their links among already inserted vertices are restrictions of their links in \(Q\). All these links are extendible by (1) and the preceding paragraph.

For \(m=31\), call a vertex exceptional if its link fails the local extendibility test. It has degree eight and a ten-edge link, by (1) and the sparse-link argument. Its link has no isolate, because removing one would leave a link of order seven. Every spoke at the exceptional vertex therefore lies in a triangle of \(Q\). By \(q=0\), its closed neighborhood is a whole component of the graph of edges lying in triangles of \(Q\). There is at most one exceptional vertex in each such component. Two would be universal there and adjacent, forcing the other seven vertices to be independent by K₄-freeness. Their links would then have seven edges.

With independent prescribed red neighbors, we may color all edges within the link of \(w\) red in the initial coloring. In each exceptional component whose exceptional vertex lies outside the initial closed neighborhood, also color its apex spokes blue and its link edges red, and include the whole component in the initial set. These assignments agree on their intersection since the exceptional apex is outside the initial closed neighborhood. Every triangle of \(Q\) lies in one triangle-edge component. Every triangle using \(w\) has already been colored, so the assignments give a good coloring on the enlarged initial set. Insert the remaining vertices as before. Each is nonadjacent to \(w\) and has an extendible link in \(Q\).

**Internal monochromatic star at order 30.** For every \(w\in R\) with \(m\ge30\), there is a good coloring of \(Q\) with every spoke at \(w\) blue. To prove it, induct on induced subgraphs \(Q[U]\) with \(w\in U\). If all vertices outside the closed neighborhood of \(w\) have extendible links in \(Q[U]\), color the closed neighborhood first and insert the others one by one. Otherwise choose a nonextendible vertex \(v\) outside that neighborhood, and put \(D=N_{Q[U]}[v]\). Such a vertex has degree eight and at least ten link edges. Since \(\Delta(Q)\le8\), its neighborhood and link in \(Q\) are the same as in \(Q[U]\). By (1), at most four cut edges from \(D\) to \(U\setminus D\) belong to a triangle in \(Q[U]\).

Color \(Q[U\setminus D]\) by induction. Inside \(D\), color the spokes at \(v\) blue and all link edges red. Let \(F\) be the auxiliary graph whose vertices are the at most four triangle-supporting cut edges. Two vertices of \(F\) are adjacent if their cut edges lie in a common triangle of \(Q[U]\). Three pairwise-adjacent vertices of \(F\) would give three distinct cut edges pairwise sharing an endpoint. These edges share a single common endpoint because the cut is bipartite. The three other endpoints would be pairwise adjacent, making a K₄. Hence \(F\) is triangle-free and bipartite.

Let \(P\subseteq V(F)\) be the cut edges incident to \(w\). Drop auxiliary edges within \(P\). There is no odd path between two vertices of \(P\) in the remaining graph. The only possible shortest odd path would use four distinct vertices, with its first and last cut edges \(wa,wb\) in \(P\) and the middle two outside \(P\). The middle edges then have the form \(sa,sb\), respectively, since they must meet each other. The auxiliary adjacencies imply \(ws,ab\in E(Q[U])\), so \(w,s,a,b\) form a K₄. It follows that the remaining auxiliary graph can be bipartitioned with every member of \(P\) blue. Give the cut edges their resulting colors and color the bare cut edges blue. Any crossing triangle either has differently colored cut edges or uses two cut edges in \(P\). The latter has a red base in the link of \(v\), since \(w\notin D\) and \(v\) has no cut edge. The coloring is good and the root star stays blue.

## 3. Bare-degree and four-anchor consequences

Take \(w\in R\) and prescribe all its spokes blue. The graph of red edges together with the edges of \(Q\) bare in \(G\) is triangle-free. Every independent set in this comparison graph is ambient-free in \(G\), since a triangle with no red edge would be entirely blue, and the comparator includes every ambient bare edge. The comparison graph has independence number at most eight. By \(R(3,8)=28\), every vertex has degree at least \(m-28\) in it. At \(w\), all those edges are ambient bare. Therefore

\[
|N_{\mathrm{bare}(G)}(w)\cap R|\ge m-28 \qquad(m\ge30).
\]

In a hypothetical order-61 counterexample at \(H(61)=13\), the ambient maximum degree is at most 12. Every vertex in a minimal edge-Folkman core has at least eight core neighbors, and its core edges are nonbare. Thus a bad residual of order at least 33 avoids the core. At order 32, every surviving core vertex has ambient degree 12, core degree eight, and all four of its ambient bare neighbors inside the residual. Its ambient nonbare neighbors are exactly its eight core neighbors. At orders 31 and 30, the surviving core degrees are at most nine and ten, respectively. At equality the vertex has ambient degree 12, with all of its ambient bare neighbors inside the residual. [McKay–Zhang, R(3,8)](https://users.cecs.anu.edu.au/~bdm/papers/McKayRamsey_R38.pdf)

Suppose the four anchors \(A\) in the [anchored-star construction of Ed721](https://github.com/Ed721/open-math-agents/blob/c6bbd708baa76dc2c45f3c90889fe8e203a00f53/research/erdos151/Orders62and63.md#extending-a-core-star) are individually compatible with every ambient-free set in \(R\) in the following sense: their union with any ambient-free subset of \(R\) is ambient-free. Let \(z\) be outside \(A\cup R\), with \(A\cup\{z\}\) ambient-free. Put

\[
B_z=N_{\mathrm{bare}(G)}(z)\cap R,\qquad
C_z=\{y\in R:\exists a\in A,\ \{a,z,y\}\text{ is a triangle in }G\}.
\]

If \(m\ge32\) and \(|B_z|+|C_z|\le m-28\), a free nine-set containing \(z\) can be adjoined to the anchors. The same holds if \(m=31\), the cardinality condition holds, and \(C_z\) is independent. Color the spokes to \(C_z\) red and the rest blue. In the red-plus-ambient-bare comparison, \(z\) has precisely \(|B_z|+|C_z|\) neighbors, since these sets are disjoint. Its at least 28 nonneighbors in \(R\) contain an independent eight-set \(I\), by \(R(3,8)\). The comparator makes \(I\cup\{z\}\) ambient-free. Any forbidden clique in \(A\cup I\cup\{z\}\) would have to involve \(z\) and an anchor. The only remaining form is a triangle through \(z\), one anchor and one vertex of \(I\), excluded by the red spokes to \(C_z\).

For example, in a disjoint charge-29 star deletion at order 61, let \(z\) be an omitted core neighbor of a leaf \(x\) outside the center's closed neighborhood. Any other leaf that is adjacent to \(z\) retained it, since otherwise the deletion pieces would overlap at \(z\). That retained spoke is nonbare, and its other retained neighbors are nonadjacent to \(z\). Hence \(z\) is individually compatible with the anchors and conflicts only at the at most two retained neighbors of \(x\). These form an independent set. If \(z\) has core degree at least ten, it has at most two ambient bare neighbors, so the transfer closes this configuration. For a disjoint charge-30 deletion, the same reasoning works whenever the bare-plus-conflict count is at most three.

In the same star construction, every vertex of \(J\setminus L\), the part of the center's independent core-neighbor set kept outside the anchors, automatically survives the deletion. If a charge-at-most-29 star has a nonempty \(J\setminus L\), then every member of that set must be an ambient-degree-12, core-degree-eight vertex with all four bare neighbors also surviving. For charge at most 30, every member has core degree at most nine. These restrictions hold for every choice of retained leaf neighbors.

The hypotheses leave open the common case of degree-eight active vertices with four bare edges, and stars whose deletion budget or exterior conflicts exceed the transfer bounds. No assumption about the exact value of \(H(61)\) is needed for the residual lemmas.

## Verification

- `ResidualStar.lean` uses the pinned FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. Run `lake env lean /path/to/ResidualStar.lean` from the pinned FormalConjectures checkout with its Mathlib dependencies. For a Left to Solve checkout with the existing setup, run it from `.oma/formal-conjectures`.
- `python check_residual_coloring.py` independently checks the eight-vertex finite subcase. The three relabeled degree sequences have 2,835, 2,460, and 1,260 triangle-free realizations, all with a bipartition leaving at most one edge uncut. It also enumerates all endpoint assignments for the three-step auxiliary path, verifying the K₄ in 144 labeled assignments.
- The Lean file verifies the color extension from an already colored set, the star prescription assuming local link extension, the comparison facts, and the arithmetic of (1). The pivot input, the local classification, the exceptional-component argument, and the passage to the order-61 graph are written mathematics.
