module

import Mathlib.AlgebraicTopology.Quasicategory.Basic

@[expose] public section


open SSet

/-
The original file tagged `Quasicategory` with a blueprint annotation:

  attribute [blueprint
    "defn:quasi-category"
    (title := "quasi-category")
    (statement := /--
      A quasi-category is a simplicial set $A$ in which any inner horn can be extended to a
      simplex, solving the lifting problem $\Lambda^k[n] \to A$, with
      $\Lambda^k[n] \hookrightarrow \Delta[n]$ and $\Delta[n] \dashrightarrow A$, for
      $n \geq 2$, $0 < k < n$. -/)]
    Quasicategory

The `Architect` library, which provides the `blueprint` attribute, is not available in this
environment, so this documentation-only (non-mathematical) annotation is recorded here as a
comment instead. The imported definition `Quasicategory` itself is unchanged.
-/
