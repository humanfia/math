# An obstruction in rectangular arrays of stripes

**PROVED**

Suppose $S$ contains the two intervals of integers $[a,a+7]$ and $[b,b+7]$, where $a\ge1$ and $b\ge a+160$. Suppose also that for arbitrarily large even integers $B$, it contains every value
\[
N(k,r)=(2k+1)B+r,\qquad B/2\le k\le 2B-1,\quad 0\le r\le B-1.
\]
Then $S$ is not permutable.

## Proof

In a proposed enumeration, take $B$ large enough that all the values in the array follow the sixteen anchors. Identify points of the array with their coordinates $(k,r)$. Any progression in a vertical, horizontal, or slope-one line of the array maps to an arithmetic progression of distinct integers. In the vertical stripe at $k$, let $E_k$ be the early parity, and let $Q_k\pmod4$ be its early residue as in `interval-order.md`. Every point with residue in $Q_k$ and $4\le r\le B-5$ precedes every point with opposite parity to $E_k$ and the same margins.

Put $K=[\lceil 11B/20\rceil,\lfloor 3B/5\rfloor]$ and $J=[B-b+32,B-a-32]$, taking the integers in both intervals. For every $k\in K$, every $s\in J$, and each $k'\in\{2k,2k+1\}$, an anchor reflection puts $(k',s)$ before some trimmed point $(k,r)$ with $r\in Q_k$. In fact, for $k'=2k+1$ take $f\in[a,a+7]$ and set
\[
r=(f+B+s)/2.
\]
For $k'=2k$ take $f\in[b,b+7]$ and set
\[
r=(f+s-B)/2.
\]
In each case the eight anchor choices let us take an integral $r$ in $Q_k$, by choosing $f$ modulo 8. To check the margins, write $v=B-s$, so $a+32\le v\le b-32$. In the first case $r=B+(f-v)/2\le B-25/2$, and $r\ge4$ for sufficiently large $B$. In the second case $r=(f-v)/2\ge16$ and $r\le B-5$ for sufficiently large $B$. The identities in the two cases give $N(k',s)=2N(k,r)-f$. The anchor is earlier than the midpoint, so the reflection precedes the midpoint. It follows that
\[
(k',s)\prec(k,u)
\quad\text{if } k\in K,\quad k'\in\{2k,2k+1\},\quad s\in J,\quad
4\le u\le B-5,\quad u\notin E_k.
\tag{1}
\]

For $s\in J$, consider the horizontal row $(k,s)$ and let $D_s$ be its early parity of $k$. If $k\in K$ has parity $D_s$, choose $k'$ from $2k,2k+1$ of the opposite parity. Then $2k'-k$ is $3k$ or $3k+2$, both in the available $k$ interval for sufficiently large $B$. The odd-radius comparison in `interval-order.md` gives $(k,s)\prec(k',s)$. With $u=s$, (1) would give the reverse comparison if $s$ had parity different from $E_k$. Thus $E_k$ is the parity of $s$ for every $k\in K$ of parity $D_s$. Take two consecutive values of $s$ in $J$. Their $D_s$ are different, since both parities occur in $K$. Together they show that $E_k\equiv k+\delta\pmod2$ throughout $K$, for a fixed $\delta\in\{0,1\}$.

Take $k_0=\lfloor7B/12\rfloor$. Choose $v_0$ from $a+64,a+65$ so that $t=B-v_0-2k_0$ has parity $\delta+1$. In the slanted line $(i,i+t)$, the four points at $k_0\le k\le k_0+3$ have vertical coordinates $u=k+t$ of parity opposite to $E_k$. For each of these $k$ the points at $k'=2k,2k+1$ have coordinates $s=k'+t$ in $J$, since $B-s$ ranges from $v_0-7$ to $v_0$. The four source indices belong to $K$ for large $B$. All the source and target indices are at least 4 from the ends of $[B/2,2B-1]$. Their vertical coordinates are at least 4 from 0 and $B-1$. For the sources this follows from $k+t=B-v_0-k_0+(k-k_0)$, and for the targets it follows from the margins of $J$. Thus they are trimmed in the interval of indices of the slanted line, which is $[B/2,2B-1]\cap[-t,B-1-t]$.

Apply the early mod-4 comparison to this slanted line. One of the four source indices $k$ belongs to its early mod-4 class, and one of its two targets $k'$ has late parity. The source precedes that target. Equation (1) with $u=k+t$ and $s=k'+t$ puts the target before the source. This contradiction proves the claim. $\square$

## Application

For $4^j\le n<4^{j+1}$, colour $n$ by the parity of $j+\lfloor n/2^j\rfloor$. Each colour contains arbitrarily long intervals of consecutive integers, so it has both anchor intervals in the claim. In every slab where the odd quotients have that colour, it also contains the entire displayed array with $B=2^j$. There are arbitrarily large such $j$ of each parity. Thus neither colour is permutable.
