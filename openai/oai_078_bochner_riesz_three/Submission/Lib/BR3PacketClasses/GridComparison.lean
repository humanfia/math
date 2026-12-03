/-
Adapted from: here:o016

Native finite grid comparisons developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/GridComparison.lean.
Accepted grid entropy and numerical-tag precision are imported.
-/

import Submission.Lib.BR3PacketClasses.GridReconstruction
import Submission.Lib.BR3PacketAssembly.TaggedGrid

namespace Submission.Lib.BR3PacketClasses

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- Two actual shifted grids compare in the source grid's units, even
when their origins and fixed width factors differ. -/
theorem scaled_grid_pair_error {wa wb sa sb x y D L T : ℝ} {cell : ℤ}
    (hwa : 0 < wa) (hwb : 0 < wb) (hL : 0 ≤ L) (hT : 1 ≤ T)
    (hwidth : wb ≤ L*wa) (hcell : cell=⌊y/wb-sb⌋) (hnear : |x-y| ≤ D*T*wa) :
    |(x/wa-sa)-(gridReference wb sb cell/wa-sa)| ≤ (D+L)*T := by
  have hgrid : |y-gridReference wb sb cell| ≤ wb := by
    rw [hcell]
    exact gridReference_error hwb
  rw [show (x/wa-sa)-(gridReference wb sb cell/wa-sa)=(x-gridReference wb sb cell)/wa by ring,
    abs_div,abs_of_pos hwa,div_le_iff₀ hwa]
  calc
    _ ≤ |x-y|+|y-gridReference wb sb cell| := abs_sub_le _ _ _
    _ ≤ D*T*wa+wb := add_le_add hnear hgrid
    _ ≤ D*T*wa+L*wa := by linarith
    _ ≤ D*T*wa+(L*wa)*T := by
      linarith [le_mul_of_one_le_right (mul_nonneg hL hwa.le) hT]
    _ = (D+L)*T*wa := by ring

/-- Integer source cells inherit the same comparison with one additional
fixed unit for rounding. -/
theorem shifted_grid_index_error {wa wb sa sb x y D L T : ℝ} {index cell : ℤ}
    (hwa : 0 < wa) (hwb : 0 < wb) (hL : 0 ≤ L) (hT : 1 ≤ T)
    (hwidth : wb ≤ L*wa) (hcell : cell=⌊y/wb-sb⌋)
    (hindex : index=⌊x/wa-sa⌋) (hnear : |x-y| ≤ D*T*wa) :
    |(index : ℝ)-(gridReference wb sb cell/wa-sa)| ≤ (D+L+1)*T := by
  have hpair := scaled_grid_pair_error (sa:=sa) hwa hwb hL hT hwidth hcell hnear
  have hfloor : |(index : ℝ)-(x/wa-sa)| ≤ 1 := by
    rw [hindex]
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x/wa-sa)],by linarith [Int.floor_le (x/wa-sa)]⟩
  calc
    _ ≤ |(index : ℝ)-(x/wa-sa)|+|(x/wa-sa)-(gridReference wb sb cell/wa-sa)| := abs_sub_le _ _ _
    _ ≤ 1+(D+L)*T := add_le_add hfloor hpair
    _ ≤ (D+L+1)*T := by nlinarith

/-- A current-law comparison of two literal coarse grids. Time and other
known labels are recovered before the source grid's own shifts are used.
The numerical-tag cost is DERIVED from its actual finite alphabet. -/
theorem conditional_shifted_grids {Ω S P Tag Known ι : Type*}
    [Fintype Ω] [Fintype S] [Fintype P] [Fintype Tag] [Fintype ι] [Nonempty S]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace P] [MeasurableSpace Tag]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]
    [MeasurableSingletonClass P] [MeasurableSingletonClass Tag]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (source : Ω → S) (query : Ω → P) (tag : S → Tag) (index : S → ι → ℤ)
    (known : S → Known) (recover : P → Known)
    (hinj : Function.Injective (fun s => ((known s,tag s),index s)))
    (wa sa : Known → ι → ℝ) (wb sb : P → ι → ℝ) (cell : P → ι → ℤ)
    (x y : Ω → ι → ℝ) {e theta D L : ℝ}
    (he : 0 < e) (he1 : e < 1) (htheta : 0 ≤ theta) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hwidth : ∀ p i, 0 < wa (recover p) i ∧ 0 < wb p i ∧ wb p i ≤ L*wa (recover p) i)
    (hgeometry : ∀ᵐ o ∂μ, known (source o)=recover (query o) ∧ ∀ i,
      index (source o) i=⌊x o i/wa (known (source o)) i-sa (known (source o)) i⌋ ∧
      cell (query o) i=⌊y o i/wb (query o) i-sb (query o) i⌋ ∧
      |x o i-y o i| ≤ D*e^(-theta)*wa (known (source o)) i) :
    conditional μ source query ≤ Real.log (Fintype.card Tag : ℝ)+
      (Fintype.card ι : ℝ)*(theta*Real.log (1/e)+Real.log (2*(D+L+1)+5)) := by
  let reference := fun p i => gridReference (wb p i) (sb p i) (cell p i)/wa (recover p) i-sa (recover p) i
  have hT : 1 ≤ e^(-theta) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he1.le (by linarith)
  have hknown := hgeometry.mono fun o ho => ho.1
  have hgrid : ∀ᵐ o ∂μ, ∀ i, |(index (source o) i : ℝ)-reference (query o) i| ≤
      (D+L+1)*e^(0-theta) := by
    filter_upwards [hgeometry] with o ho
    intro i
    obtain ⟨hi,hc,hn⟩ := ho.2 i
    rw [ho.1] at hi hn
    have hw := hwidth (query o) i
    simpa only [reference,zero_sub] using shifted_grid_index_error hw.1 hw.2.1 hL hT hw.2.2 hc hi hn
  have htag : conditional μ (tag ∘ source) query ≤ Real.log (Fintype.card Tag : ℝ) :=
    (conditional_le_entropy μ Measurable.of_discrete Measurable.of_discrete).trans
      (entropy_le_log_card μ (tag ∘ source))
  have hh := Submission.Lib.BR3PacketAssembly.Information.conditional_tagged_grid_entropy
    (a:=0) (d:=theta) (C:=D+L+1)
    μ source query tag index known recover hinj hknown (fun o i => (index (source o) i : ℝ)) reference
    he he1.le htheta (by linarith : 0 ≤ D+L+1) htag
    (fun o i => by simp) hgrid
  exact hh

end Submission.Lib.BR3PacketClasses
