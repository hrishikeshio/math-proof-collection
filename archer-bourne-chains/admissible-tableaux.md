# A determinant sum for the number of admissible tableaux

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Problem 6.8 of Du Preez, Erickson, Feigert, Hunziker, Meddaugh, Minyard, Sepanski and Rosengartner asks for a formula for the number of admissible standard tableaux of a given shape. Their test is to slide every column of the filled shape down until its bottom aligns with all other column bottoms. The entries must still increase from left to right in every row. [Definition 3.1 and the bottom-alignment test](https://arxiv.org/html/2412.18058v1#S3) · [Problem 6.8](https://arxiv.org/html/2412.18058v1#S6)

Let the distinct column heights in order from left to right be \(h_1>\cdots>h_s>0\), with \(m_j\) consecutive columns of height \(h_j\). Write \(a^m\) for \(m\) copies of \(a\) in a partition. For partitions \(\beta\subseteq\alpha\), define
\[
 F(\alpha,\beta)=(|\alpha|-|\beta|)!\det_{1\le i,j\le p}
 \left[\frac{1}{(\alpha_i-\beta_j-i+j)!}\right].
\]
Here \(p\) is the number of positive parts in \(\alpha\), \(\beta\) is padded with zeros, and \(1/t!=0\) for \(t<0\). The empty determinant is one. By Aitken's formula, \(F\) counts standard skew tableaux or, equivalently, the ways to remove boxes from \(\alpha\) one at a time through partitions until only \(\beta\) remains. [Aitken's formula and its lattice-path derivation](https://www.mat.univie.ac.at/~kratt/vortrag/skewsyt.pdf#page=40)

Start with \(\eta_1=(h_1^{m_1})\). For each \(j<s\), choose a partition \(\nu_j\subseteq\eta_j\) with largest part at most \(h_{j+1}-1\), and then put
\[
 \eta_{j+1}=(h_{j+1}^{\,m_{j+1}-1},\,h_{j+1}-1,\,\nu_j).
\]
Omit zero parts, and set \(\nu_s=\varnothing\). The empty partition is an allowed choice at every stage. Then the requested number is
\[
             \boxed{\displaystyle
              A(\lambda)=\sum_{\nu_1,\ldots,\nu_{s-1}}\ \prod_{j=1}^s F(\eta_j,\nu_j).}
\]
The empty diagram has \(A=1\). A rectangle requires a single determinant. In general the sum has one intermediate partition per change of height. The determinants use only integers and factorials, without listing fillings.

## Proof

An increasing labeling of the bottom-aligned diagram immediately gives an ordinary standard tableau on sliding the columns back up. Indeed, for adjacent columns of heights \(a\ge b\), the entry at height \(i\) from the top of the shorter column is larger than entry \(a-b+i\) of the taller column. This implies it is larger than entry \(i\) as well. Thus counting increasing labelings in the bottom-aligned diagram is enough.

Read the positions of the labels \(1,2,\ldots\). At each step choose a column and fill its highest unfilled position. Write its residual height for its number of unfilled cells. For a column of original height \(b\) with a column on its left, a placement that decreases its residual to \(t\) is legal exactly when the residual on its left is at most \(t\): by bottom alignment the new cell lies in the row with \(t\) cells below it, and its left neighbor must already be filled. Each legal sequence of column choices gives exactly one admissible tableau.

Among columns of the first group the residuals start equal, and remain weakly increasing from left to right. For a group entered later, the first use is forced to be in its leftmost column. No still shorter group can have started before this step: reaching such a column's top row requires filling its neighbor in that same row and hence starting every intervening column. Immediately before the first use of height \(h\), all earlier residuals already increase weakly, and the rightmost of them must be at most \(h-1\). This single inequality is sufficient for the new step. After it, the new residuals in right-to-left order are \(h,\ldots,h,h-1\), followed by the previous residuals. They form the partition \(\eta_{j+1}\) above.

Between these marked first uses, the residuals in all groups considered so far, read right to left, form a partition. Each legal choice removes a corner, and every corner removal chooses a legal column. A stage with initial partition \(\eta_j\) and final partition \(\nu_j\) therefore has \(F(\eta_j,\nu_j)\) choices. The next group's first cell consumes exactly one label and introduces no factor. Conversely the chosen intermediate partitions, the corner-removal chains and these forced steps reconstruct the entire filling. This proves the formula.

## Examples

There is a useful symmetry \(A(\lambda)=A(\lambda')\). Index a bottom-aligned cell by its column from the left and its level from the bottom. Interchanging these coordinates transposes the underlying partition and reverses both order requirements. Replacing every label \(j\) by \(n+1-j\) restores them. The same involution undoes the transformation.

For two columns of heights \(a\ge b\), the first \(a-b\) labels are forced to occupy the excess cells above the second column. The remaining \(2b\) cells form a rectangle, giving the Catalan number \(\binom{2b}{b}/(b+1)\). For a hook there is exactly one admissible tableau.

By transposition the same Catalan formula holds for two rows of lengths \(a\ge b\). More generally, appending height-one columns on the right of any nonempty shape preserves the count. After alignment, those new cells form a chain beyond the last cell of the previous bottom row, which was larger than every previous entry.

For column heights \(3,2,1\), the only choices before starting the height-two column are \(\nu_1=\varnothing\) and \(\nu_1=(1)\). Each contributes one; the height-one group can start only when every earlier residual is zero. Thus the answer is two. In bottom-aligned positions the two labelings are

| First labeling | Second labeling |
|---|---|
| \(1\) | \(1\) |
| \(2\quad 3\) | \(2\quad 4\) |
| \(4\quad 5\quad 6\) | \(3\quad 5\quad 6\) |

More generally a staircase of column heights \(k,k-1,\ldots,1\) has the poset of an ordinary shifted staircase tableau. Transposing its bottom-aligned diagram gives rows of lengths \(k,k-1,\ldots,1\) whose starts advance by one column per row. Thus the classical shifted hook-length formula also evaluates this family. [Shifted hook-length formulas](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1r13)

## Reference count and earlier terminology

Summing the formula over the 77 shapes with twelve boxes gives **2,832** admissible tableaux. The ordinary hook-length formula gives **140,152** standard tableaux in all, making the proportion **2.0207%**. This recovers the authors' observation of roughly two percent. A second calculation, successively deleting a maximal cell from the bottom-aligned row diagram and combining equal states, agreed shape by shape for all 272 shapes of sizes zero through twelve. Both calculations use counts of shapes, with no enumeration of individual tableaux. [Arithmetic evaluator](count-admissible-tableaux.py) · [Authors' observation](https://arxiv.org/html/2412.18058v1#S3)

In older terminology the bottom-aligned fillings are standard extended tableaux, also called standard shin-tableaux, for the composition consisting of the original row lengths in reverse order. Their count already has an interpretation as a coefficient of an extended Schur function. The formula here evaluates it with ordinary skew-tableau determinants. A separate first-exit argument gives a single integer determinant. The paper also suggests that the proportion of admissible tableaux tends to zero over all shapes. A separate cutting argument proves exponential decay. [Daugherty, Definition 1.1 and Eq. (1.1)](https://fpsac2024.rub.de/public/extended_abstracts/daugherty.pdf#page=2) · [Single determinant](admissible-tableaux-first-exit.md) · [Density proof](admissible-tableaux-density.md) · [Published problem paper](https://doi.org/10.1016/j.jcta.2026.106180)
