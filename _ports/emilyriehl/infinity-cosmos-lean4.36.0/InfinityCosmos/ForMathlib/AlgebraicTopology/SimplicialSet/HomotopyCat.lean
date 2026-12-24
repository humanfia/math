module

import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

@[expose] public section

open CategoryTheory SSet

/- Previously this file carried `Architect` blueprint annotations for the declarations
   `ReflQuiv.adj` (prop:free-refl-quiver), `oneTruncation₂` (defn:one-truncation), and
   `Truncated.HomotopyCategory` (defn:homotopy-cat). Those declarations themselves are unchanged;
   only the unavailable `Architect` dependency and its `blueprint` attribute applications have
   been removed, since neither is present in this toolchain. -/
