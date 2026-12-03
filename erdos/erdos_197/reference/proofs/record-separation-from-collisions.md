# Separation of opposite-colour records

**PROVED**

In any putative pair of AP-free enumerations of a two-colouring, for each fixed integer \(K\ge1\) all sufficiently large records of opposite colours have distance greater than \(K\). A record is a term larger than every earlier term of its own colour's enumeration.

## Proof

No such colouring is eventually periodic with a period \(q\). Otherwise one colour contains a whole tail of a residue class modulo \(q\), an affine image of \(\mathbb N\). Restricting an enumeration to that tail would give an AP-free enumeration of \(\mathbb N\) after rescaling. This is impossible since the first term \(a\), the first later term \(y>a\), and \(2y-a\) occur in that order.

For every \(h\in[1,K]\) and each orientation \((C,D)\) of opposite colours, there is a pair \(a,a+2h\) with those colours. If one orientation were absent from a tail, along each residue class modulo \(2h\) the two-colour sequence would be monotone in a fixed ordering of the colours. It would be eventually constant along each residue class, hence the colouring would be eventually \(2h\)-periodic.

Select one anchor pair for each \(h\) and orientation. Take a bound exceeding every value in the two enumeration prefixes through the selected anchors. If \(u,u+h\) are records of colours \(C,D\) above the bound, their respective anchors \(a,a+2h\) precede them both numerically and in their enumerations. The common value \(2u-a=2(u+h)-(a+2h)\) exceeds both records. If it has colour \(C\), the midpoint rule puts it before \(u\), contradicting that record. If it has colour \(D\), it precedes \(u+h\) and contradicts the other record. \(\square\)

## Lists satisfying all record reflection conditions

The sparse colouring in `colouring-without-linked-comparison-bands.md` admits enumerations of both colours in finite AP-free stages such that every record reflects its entire earlier prefix into the opposite colour. The records of the two enumerations satisfy the separation condition above. The proof in `rescaled-sparse-colouring.md` rules out AP-free enumerations of both colours.

Build the stages of the two lists alternately. At stage \(j\ge1\) let \(L\ge0\) bound the values used so far in either list. Choose a painted interval \([N_k,N_k+w_k]\) of the other colour, with \(N_k=16^k\), \(w_k=4^k\), \(w_k>L+16\) and \(N_k/2>L+j\). The range
\[
N_k+L\le 2w\le N_k+w_k+1
\]
allows a choice of integer \(w\) of either required base residue modulo 4. Every such choice lies strictly between the preceding painted interval and \(N_k\), since \(N_{k-1}+w_{k-1}<N_k/2\) and \(w_k+1<N_k\) for large \(k\). Thus \(w\) has the colour of its base residue. Its reflections \(2w-a\) fall inside the opposite-colour painted interval for every \(1\le a\le L\).

Append the remaining values of the current colour up to \(w\), including \(w\), in the binary-digit order of the differences \(w-v\). This stage is AP-free and starts with \(w\), its unique new record. The record exceeds every value used before stage \(j\) by more than \(j\), and it reflects the full earlier prefix as required. Each colour is visited infinitely often with unbounded record values, so the lists enumerate both colours with order type \(\omega\). Thus even the full reflection test at every record, together with record separation and AP-free finite stages, omits progression constraints across stages. \(\square\)
