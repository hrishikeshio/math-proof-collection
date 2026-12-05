# Counting cycle colorings of a given admissible tableau

**Hrishikesh Huilgolkar** · 5 December 2026

Let \(Q\) be an admissible standard tableau on \(n\) entries. Fix moving cycle lengths \(d_1,\ldots,d_r\ge2\) and \(f=n-\sum_c d_c\ge0\) fixed points. There is an exact column recurrence for the number of \((d_1,\ldots,d_r,1^f)\)-colorings of \(Q^\uparrow\). For one moving cycle its states use a candidate fixed slot and two labels. For any fixed \(r\) it takes \(n^{O(r)}\) arithmetic operations, uniformly in the cycle lengths, the number of fixed points and the shape of \(Q\).

Du Preez and coauthors ask for this count in Problem 6.9. Their arrows traverse the inverse permutation. An arrow from a box with input label \(u\) to a box with input label \(v\) puts \(u\) in the output box of \(v\). Definition 4.1 requires that the output tableau \(P\) be standard. These conventions also apply when the boxes of one color occupy separated rows or columns. [Construction 3.4 and Definition 4.1](https://arxiv.org/html/2412.18058v1#S3) · [Problem 6.9](https://arxiv.org/html/2412.18058v1#S6) · [Published article](https://doi.org/10.1016/j.jcta.2026.106180)

## One moving cycle

Write \(W\) for the number of columns. Sum over \(J=1,\ldots,W\), the last column occupied by the moving color. For column \(j\) take its labels in \(Q^\uparrow\) in top-to-bottom order. They decrease strictly. Two fixed entries in a column would retain their decreasing order in \(P\), so choose either one fixed slot or none. The other slots form the moving set of this column. Require this set to be nonempty at \(J\) and empty to the right of \(J\).

For any active column, slash its lowest moving slot if at least two slots move and \(j<J\). Read the nonslashed moving slots by taking the highest, the lowest remaining, the highest remaining, and so forth. Call this the *forward list*, and call its last input label the terminal. The full cycle first reads the forward lists from left to right and then reads the slashed slots from right to left.

Each local state specifies the candidate fixed slot and labels \(a,b\in[n]\). The forward arrow carries \(a\) into this column from the left. The return arrow carries \(b\) into it from the right. Use the following rules.

* At the first forward slot put \(a\); at each subsequent forward slot put the input of its predecessor. The forward label exiting to the right is the terminal. In an inactive column it is \(a\).
* At the slashed slot put \(b\); the return label exiting to the left is the input of that slot. When there is no slash the return label exiting to the left is \(b\).
* Put the original input in any fixed slot. Keep the state only when the resulting column strictly increases downwards.

Write \(a^+(s)\) for the forward label exiting a state \(s\) and \(b^-(s)\) for the return label exiting it. Adjacent states \(s,t\) are compatible precisely when \(a^+(s)=a(t)\), \(b(s)=b^-(t)\), and every common row increases strictly from the output column of \(s\) to that of \(t\). At the left boundary impose \(a(s)=b^-(s)\); at the right boundary impose \(a^+(s)=b(s)\).

Weight a state by \(w(s)=z\) if it has a fixed slot and \(1\) otherwise. Initialize \(D_1(s)=w(s)\) on the allowed left-boundary states and zero elsewhere. Use
\[
 D_{j+1}(t)=w(t)\sum_{s\ {\rm compatible\ with}\ t}D_j(s).
\]
For each \(J\) sum \(D_W\) over the allowed right boundary and extract \([z^f]\). Summing these numbers over \(J\) counts the colorings with indistinguishable fixed colors. Distinguishing all singleton colors multiplies the answer by \(f!\).

Indeed, the boundary equalities close the last forward list onto the return path and the return path onto the first forward list, including when the return path has no vertices. The moving cycle is nonempty, so all arrow labels, even outside its active interval, are uniquely determined by the moving set. Conversely a compatible path supplies exactly the prescribed moving cycle, each fixed point and the standard output. The same construction handles a cycle contained in one column. This proves the recurrence directly.

## Any fixed number of moving cycles

Treat the \(r\) moving colors as named. Sum over their rightmost columns \(J_c\), and keep one pair of arrow labels for each color at each boundary. A tall column can contain many boxes of several colors. The following recovery of its color classes uses only a bounded number of named slots per color.

For each color \(c\) in a column \(j\), choose whether it is active and choose its entering forward label \(a_c\) and entering return label \(b_c\). For every active color specify the following slots by their input labels:

1. its first forward slot \(u_c\);
2. its terminal forward slot \(v_c\), possibly equal to \(u_c\);
3. its slashed slot \(s_c\), if present.

Impose the rightmost-column conditions as above for each color. Labels which the choices assign to distinct slots must be distinct. In particular no slashed slot can also be a forward endpoint. Write \(I\) for the set of original input labels in this column. Form its prospective output as a multiset,
\[
  I-\{v_c:c\text{ active}\}-\{s_c:c\text{ slashed}\}
       +\{a_c:c\text{ active}\}+\{b_c:c\text{ slashed}\}.
\]
Remove exactly the displayed occurrences and require all output entries distinct. The multiset formula follows because each forward path loses its terminal and receives an entering label, while each slashed slot receives the return label. Its strictly increasing ordering is the only possible output column \(P_j\).

Recover the complete local paths as follows. Write \(p(x)\) for the output in the slot carrying original input \(x\). For each active \(c\) start at \(u_c\). If the current input is \(x\ne v_c\), advance to the unique slot whose output is \(x\), that is, to \(p^{-1}(x)\). Reject if this is impossible, revisits a slot or intersects another assigned path. Stop upon reaching \(v_c\).

Add each designated slashed slot to its color. Check that the recovered sets are disjoint, that the slash rule holds for each set, and that its list in the prescribed highest/lowest order is exactly the path recovered. Verify \(p(u_c)=a_c\), and \(p(s_c)=b_c\) at any slash. Every remaining slot must satisfy \(p(x)=x\) and receives one singleton color. The exit labels are \(v_c\) or \(a_c\) forwards and \(s_c\) or \(b_c\) backwards, using the second choice when there is no forward list or no slash, respectively.

Use the same recurrence and boundary identifications in each of the \(r\) coordinates. Weight each local state by \(\prod_c z_c^{k_c}\), where \(k_c\) counts its recovered slots of color \(c\). Extract \([z_1^{d_1}\cdots z_r^{d_r}]\). This forces exactly \(f\) unassigned slots over the full tableau. Multiply by \(f!\) for named singleton colors. If moving colors of equal size are also taken as indistinguishable, divide the initial count by the factorial of the multiplicity of each moving size.

To prove exactness, every coloring specifies the \(J_c\), all entering labels and all local endpoints uniquely. The multiset identity and the strict order in \(P_j\) force its true output, and every local inverse trace recovers its true arrow list. In the other direction, the local checks give the prescribed arrows on every slot; closing the two boundary labels joins all the lists of a given color into one cycle. Adjacent and vertical comparisons make the resulting tableau standard. This is a bijection between the contributing paths and colorings with named moving colors and indistinguishable singletons.

There are at most \(n^r\) choices of the last columns and \((n+1)^{5r}\) local states per column, since a zero first-slot label may encode an inactive color and a zero slash label encodes a missing slash. Inverse traces and column comparisons cost polynomial time. The product of the truncated length-counter ranges is at most \((n+1)^r\), and even comparing every pair of states in adjacent columns gives the announced \(n^{O(r)}\) arithmetic bound for \(r\ge1\). The case \(r=0\) directly tests \(P=Q^\uparrow\). These counts are for an individual admissible recording tableau, as in the question.
