# Relative order inside an interval with separated missing values

**PROVED**

Let \(V\) consist of the integers in \([L,U]\) other than a set of omitted values, any two of which differ by at least 256. Assume \(U-L\ge 400\), and let \(V\) have an AP-free order. There are a parity class \(E\) and a residue class \(Q\pmod 4\) contained in \(E\) such that all points in \(V\cap Q\cap[L+160,U-160]\) precede all points in \((V\setminus E)\cap[L+160,U-160]\).

## Alignment across an omission

First suppose the omitted values have separation at least 64. On each consecutive run of present integers, adjacent comparisons alternate, specifying an early parity where the run contains at least two integers. The comparisons of all adjacent pairs with both values in \([L+8,U-8]\) agree with one early parity. Indeed, any omitted value \(h\) between two such pairs has seven present integers immediately to its left and eight immediately to its right. On the step-3 ladder
\[
h-7,\ h-4,\ h-1,\ h+2,\ h+5,\ h+8
\]
the numerical comparisons of \((h-4,h-1)\) and \((h+2,h+5)\) have the same direction by alternation. The first comparison agrees with the early parity of the complete run on the left by applying the interval parity comparison to \((h-7,h-4,h-1)\). The second agrees with the early parity on the right by applying it to \((h+2,h+5,h+8)\). Their first entries have the same parity. Thus the runs on each side have the same early parity. Applying this across each intervening omitted value proves the alignment claim. For intervals of width at least 20, there is an adjacent pair in this trimmed interval, since its first five places contain at most one omission.

With the same separation at least 64, two present integers \(x<y\) in \([L+26,U-26]\) of odd difference \(d=y-x\le9\) compare according to that early parity. The two blocks \([x-2d,x]\) and \([y,y+2d]\) lie in \([L+8,U-8]\), and their combined span is \(5d\le45\). At least one of the blocks is complete. If the left block is complete, the comparison of \(x-d\) with \(x\) agrees with parity by the complete-interval lemma, using the ladder \((x-2d,x-d,x)\). The ladder \((x-d,x,y)\) then makes the comparison of \(x,y\) agree as well. If the right block is complete, use \((y,y+d,y+2d)\) followed by \((x,y,y+d)\).

## Comparisons at an arbitrary odd distance

Now suppose separation is at least 128 and \(U-L\ge 150\). If three present integers \(m-d,m,m+d\) are all in \([L+60,U-60]\) and \(d\) is odd, their midpoint compares with both endpoints according to the early parity. The case \(d\le9\) follows from the local comparisons. Induct for \(d\ge11\). Among \(t=1,3,5\), choose a value for which both \(m-d+2t\) and \(m+d-2t\) are present. Each side excludes at most one choice by the omission spacing. This reduces the radius from \(d\) to the smaller positive odd radius \(d-2t\), so both of these interior points compare correctly with \(m\).

If the original endpoints compare incorrectly with \(m\), both must lie on the wrong side of it, because the original three points form an AP. The numerical comparisons of the pairs \((m-d,m-d+2t)\) and \((m+d-2t,m+d)\) would then have opposite directions. But the four points lie in the same parity. Subtract that parity representative and divide by 2. In the resulting interval the missing values are separated by at least 64, and the four points are at least 26 places from the ends. Both pairs now have odd difference \(t\le5\). Their first entries have the same parity in the divided interval, since their difference there is \(d-t\). The local comparison therefore makes the directions agree, a contradiction.

## The early residue class

Return to separation at least 256. Choose the early parity \(E\) of \(V\), and let \(Q\) be the class of \(E\) corresponding to the early parity in its divided interval. Take \(q\in V\cap Q\) and \(z\in V\setminus E\), both at least 160 from the ends. Choose four consecutive members of the other mod-4 class of \(E\) at distance at most 8 from \((L+U)/2\). Among these candidates \(b\), at most one is omitted, at most one has \(2b-q\) omitted, and at most one has \(2b-z\) omitted. Indeed, each of the three lists of four distinct values spans at most 24 integers of numerical distance, less than 256. Take a candidate avoiding the three exceptions. The reflections are at least \(160-16=144\) from the ends. The candidate itself is at least 192 from the ends.

In the parity-\(E\) divided interval, whose omitted values have separation at least 128, \((q,b,2b-q)\) in scaled coordinates has odd common difference in absolute value. All its entries are at least 60 places from the ends of that interval, and its width is at least 150. The arbitrary-distance comparison there gives \(q\prec b\). The corresponding comparison for \((z,b,2b-z)\) in the original interval gives \(b\prec z\). This proves the claim.
