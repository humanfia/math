# A comparison forced by five multipliers

**PROVED**

Suppose \(S\subseteq\mathbb N\) contains consecutive anchors \(a,a+1\), and suppose it has a valid enumeration. Let \(J_2,J_3,J_4,J_5,J_6\) be integer intervals in \(S\) with all entries after both anchors in that enumeration. Suppose that for four consecutive positive integers \(d\), each of \(a+md,a+1+md\) belongs to \(J_m^{\circ}\) for \(2\le m\le 6\). Assume each trimmed interval meets its early mod-4 class, and let \(r(J)\) be the maximum position of its members in that class. Then \(r(J_6)<r(J_5)\).

## Proof

For either anchor \(f\) and any of the four differences \(d\), write \(v_m=f+md\) and \(v_0=f\). On the progression \((v_0,v_2,v_4)\), \(v_0\prec v_2\) forces \(v_4\prec v_2\). Then \((v_2,v_4,v_6)\) forces \(v_4\prec v_6\), and \((v_0,v_3,v_6)\) forces \(v_6\prec v_3\). So \(v_4\prec v_3\). The progression \((v_3,v_4,v_5)\) forces \(v_4\prec v_5\), and \((v_4,v_5,v_6)\) forces \(v_6\prec v_5\).

Since \(6d\) is even, choose \(f\) from the two anchors so that \(v_6\) has late parity in \(J_6\). Now choose one of the four differences \(d\) to put \(v_5\) into the early mod-4 class of \(J_5\), using that 5 is invertible modulo 4. Every early mod-4 point of \(J_6^{\circ}\) precedes \(v_6\). Thus \(r(J_6)<\operatorname{pos}(v_6)<\operatorname{pos}(v_5)\le r(J_5)\).
