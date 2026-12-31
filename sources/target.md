# The limiting site perimeter at fixed edge perimeter

Use the cells indexed by their centers in \(\mathbb Z^2\), with adjacency at unit horizontal or vertical distance. A finite nonempty set \(P\) is admissible if it and its complement are connected for this adjacency. Write \(p(P)\) for the number of adjacent pairs across the two sets and \(b(P)\) for the number of distinct complementary cells in these pairs. Every admissible \(P\) has an even \(p(P)\ge4\). For every even integer \(p\ge4\) let \(B(p)\) be the minimum of \(b(P)\) for admissible \(P\) with \(p(P)=p\), without area restriction.

This project conjectured that \((B(p)-3p/8)/\sqrt p\) tends to \(3/(2\sqrt2)\) as \(p\to\infty\) through the even integers. The conjecture is the project's own and is not taken from a published source. The theorem below refutes it.

Define the following real constant independently of grid animals.

* Take a closed simple polygonal disk in the plane. Let \(L\) be the sum over its sides of the larger absolute coordinate change.
* Pack finitely many positive-area closed axis-parallel rectangles inside it, with pairwise disjoint interiors. For each select either axis as longitudinal. The other dimension is called the width. Mark each rectangle either paid or free. A free rectangle must have a whole end (a side across the width) on the polygon boundary.
* Write \(A\) for total rectangle area, \(W\) for the sum of the widths of the paid rectangles, and \(C=2L+W/2\). Let \(S\) be the supremum of \(A\) subject to \(C\le1\), over all such choices. Let \(S_m\) use at most \(m\) polygon sides and at most \(m\) rectangles, for integers \(m\ge4\).

**Theorem.** The exact limit through even perimeters is
\[
 \boxed{\displaystyle
 \lim_{p\to\infty}\frac{B(p)-3p/8}{\sqrt p}
   =\frac{1}{8\sqrt S}.}
\]
The constant \(S\) is computable, with
\[
 \frac1{39}\le S\le\frac{15}{512}.
\]
So the limit lies between \(\sqrt{8/15}\) and \(\sqrt{39}/8\). In particular the conjectured value \(3/(2\sqrt2)\) of the limit is false. It is too large, and \(B(p)<3p/8+\tfrac{3}{2\sqrt2}\sqrt p\) for all large even \(p\).

Explicitly, for every integer \(n\ge1000\), put
\[
 M(n)=2^{2^{n^{40}}}.
\]
Then \(0\le S-S_{M(n)}\le 1000/n\), with each \(S_m\) obtainable by a finite real algebraic optimization. That is, \(S_m\) is a real algebraic number, and one algorithm compares it with any given rational number, for any given \(m\ge4\).

The lower estimate holds in the following finite form for every admissible \(P\), with \(D=8b(P)-3p(P)\):
\[
 p(P)\le S D^2+200D.
\]
Conversely, for every fixed packing as above with \(A>0\), of any cost \(C\),
\[
 \limsup_{p\to\infty,\ 2\mid p}
 \frac{8B(p)-3p}{\sqrt p}\le\frac{C}{\sqrt A}.
\]
