module

import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section


open CategoryTheory

/- The declarations `nerve` and `nerveFunctor` (from
`Mathlib.AlgebraicTopology.SimplicialSet.Nerve`) were annotated in the upstream project with
blueprint metadata using the `blueprint` attribute of the `Architect` library. That library is not
available in this toolchain, so the annotations are recorded here as comments instead:

* `defn:nerve` (title: "nerve"): The category `Cat` of 1-categories embeds fully faithfully into
the category of simplicial sets via the **nerve** functor. An `n`-simplex in the nerve of a
1-category `C` is a sequence of `n` composable arrows in `C`, or equally a functor `[n] ⥤ C` from
the ordinal category `[n]` with objects `0, …, n` and a unique arrow `i ⟶ j` just when `i ≤ j`.

* `defn:nerve-functor` (title: "nerve functor"): The map `[n] ↦ [n]` defines a fully faithful
embedding `Δ ⥤ Cat`. From this point of view, the nerve functor can be described as a
"restricted Yoneda embedding" which carries a category `C` to the restriction of the
representable functor `hom(-, C)` to the image of this inclusion.
-/
