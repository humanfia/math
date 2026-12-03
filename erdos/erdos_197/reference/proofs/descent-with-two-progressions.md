# Descent between bands with two reference progressions

**PROVED**

Let \(S\subseteq\mathbb N\) contain a fixed finite set of anchors \(F\). For each \(t\ge 0\) suppose \(S\) contains the two reference progressions of `two-progression-comparison.md`, with steps \(d_t,e_t\) and residues \(r_t\pmod{d_t},s_t\pmod{e_t}\). Suppose each pair has six successive common points and its finite comparison band \(K_t\) satisfies the four-common-point bridge condition. Let the lower ends of the bands tend to infinity.

Suppose for each sufficiently large \(t\) one can choose opposite-parity anchors \(f_0,f_1\in F\) and four values in \(S\cap K_t\), successive at step \(\operatorname{lcm}(d_t,e_{t+1})\), all of residue \(r_t\pmod{d_t}\). Require that for each such value \(y\), both \(2y-f_0\) and \(2y-f_1\) lie in \(S\cap K_{t+1}\) and have residue \(s_{t+1}\pmod{e_{t+1}}\). Then \(S\) is nonpermutable.

## Proof

Suppose there is an AP-free enumeration. For each sufficiently large \(t\), every source witness \(y\) is larger than all anchors and comes after them in the enumeration. The finite prefix through the last anchor has bounded values. Let \(E_t,Q_t\) be the aligned parity and mod-4 class in band \(t\). Let \(M_t\) be the maximum position of the points of \(S\cap K_t\) in \(Q_t\) and in residue \(r_t\pmod{d_t}\). The four witnesses include a value \(y\) of class \(Q_t\), since their step is odd. In particular the maximum exists.

Choose the anchor \(f_i\) whose parity is outside \(E_{t+1}\). Its reflection \(z=2y-f_i\) has the same parity and is in the target residue. Because \(f_i\prec y\), the progression \((f_i,y,z)\) forces \(z\prec y\). The two-progression comparison puts every point contributing to \(M_{t+1}\) before \(z\), giving
\[
M_{t+1}<\operatorname{pos}(z)<\operatorname{pos}(y)\le M_t.
\]
The infinite strict decrease of positive positions is impossible.

For the congruence check, the two reflections at a given \(y\) have the target residue exactly when
\[
f_0\equiv f_1\equiv 2y-s_{t+1}\pmod{e_{t+1}}.
\]
Since \(e_{t+1}\) is odd, the equation for \(y\) fixes one residue modulo \(e_{t+1}\). Its compatibility with the source residue is equivalent to \(2r_t-f_0\equiv s_{t+1}\pmod{\gcd(d_t,e_{t+1})}\). The compatible values of \(y\) have spacing \(\operatorname{lcm}(d_t,e_{t+1})\). With fixed \(F\), every target step in such a link divides some odd difference of anchors. Thus for a step greater than 1 the two chosen anchors must be separated by an odd multiple of that step. \(\square\)
