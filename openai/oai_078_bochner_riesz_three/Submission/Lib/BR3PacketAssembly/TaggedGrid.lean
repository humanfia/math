/-
Adapted from: here:o033
Finite packet assembly developed by session x0111.
-/

import Submission.Lib.BR3PacketCut.IntersectionEntropy

/-!
Coarse packet labels include time, geometric grid coordinates and auxiliary
tags. The tags need not be determined by the geometric coordinates; their
actual conditional entropy is charged before applying the grid estimate.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly.Information

variable {Ω S T Tag ι A : Type*}
  [Fintype Ω] [Fintype S] [Fintype T] [Fintype Tag] [Fintype ι] [Nonempty S]
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Tag]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass Tag]

/-- A geometric grid comparison with arbitrary auxiliary tags. Known data
such as the time label are recovered from the query; all remaining tags
are charged under the actual law, without selecting a tag value. -/
theorem conditional_tagged_grid_entropy
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (tag : S → Tag)
    (index : S → ι → ℤ) (known : S → A) (recover : T → A)
    (hinj : Function.Injective (fun s => ((known s, tag s), index s)))
    (hknown : ∀ᵐ ω ∂μ, known (X ω) = recover (Y ω))
    (coordinate : Ω → ι → ℝ) (reference : T → ι → ℝ)
    {e a d C eta : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (htag : conditional μ (tag ∘ X) Y ≤ eta)
    (hindex : ∀ ω j, index (X ω) j = ⌊coordinate ω j / e ^ a⌋)
    (hgeometry : ∀ᵐ ω ∂μ, ∀ j,
      |coordinate ω j - reference (Y ω) j| ≤ C * e ^ (a - d)) :
    conditional μ X Y ≤ eta + (Fintype.card ι : ℝ) *
      (d * Real.log (1 / e) + Real.log (2 * C + 5)) := by
  have hgrid := Submission.Lib.BR3PacketCut.Information.conditional_grid_entropy_of_known_label
    μ X (fun ω => (tag (X ω), Y ω)) index
    (fun s => (known s, tag s)) (fun q => (recover q.2, q.1)) hinj
    (hknown.mono fun ω hω => Prod.ext hω rfl)
    coordinate (fun q => reference q.2) he he1 hd hC hindex hgeometry
  have htri := conditional_triangle μ (X := X) (P := tag ∘ X) (Z := Y)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  exact htri.trans (add_le_add htag hgrid)

end Submission.Lib.BR3PacketAssembly.Information
