# Vendored proof support

This directory contains the transitive Lean source closure needed by
`ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldUnramifiedMaximality`
from the public repository `n-yamaguchi-0729/ClassFieldTheory`, commit
`2930b56f4b5c33ddab9ef91a45a4811d6f7a683f`.

The upstream project and this workspace both use Lean `v4.33.0` and the same Mathlib revision.
Exactly 850 upstream modules were copied: the 849-module build closure of that endpoint plus
`AlgebraicNumberTheory/NumberField/FiniteUnramifiedEtaleBridge.lean`, which supplies the
finite-prime transport interface used by the selected theorem. The only mechanical source
changes are:

- internal imports beginning `ClassFieldTheory.`, `ValuedFieldTheory.`, or
  `GaloisCohomology.` now begin `Submission.Vendor.`; and
- each copied file has a leading notice documenting that relocation.

Namespaces and declarations are unchanged. The upstream Apache-2.0 license is included as
`UPSTREAM-LICENSE-APACHE-2.0.txt`.

Seven maximal-unramified-pro-`p` support modules are also copied from the public repository
`n-yamaguchi-0729/SawinTotallyRealTowers`, commit
`3a455e1aa9140dbbe7b7d68f508392a69c86d0f4`. They are covered by the same Apache-2.0 license;
their internal `SawinTotallyRealTowers.` and `ClassFieldTheory.` imports received the analogous
mechanical relocation and leading modification notice.
