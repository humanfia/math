/-
Adapted from: here:o016

Native finite grid comparisons developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/GridPrecision.lean.
Accepted grid entropy and numerical-tag precision are imported.
-/

import Submission.Lib.BR3PacketClasses.GridComparison
import Submission.Lib.BR3PacketClasses.Padding

namespace Submission.Lib.BR3PacketClasses

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- Uniform native shifted-grid conversion with the COMPLETE prepared
tag alphabet. The threshold precedes both grids, every localizer/source
population, all current laws and every allowed tail-buffer exponent. -/
theorem exists_uniform_shifted_grid_comparison {Q Mark : Type*}
    [Fintype Q] [Fintype Mark] [Nonempty Q] [Nonempty Mark]
    (C B D L delta : ℝ) (hC : 1 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hdelta : 0 < delta) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      let Tag := Prepared.CommonIndex (Prepared.commonPopulation C B e) Q Mark
      ∀ (Ω S P Known : Type*) [Fintype Ω] [Fintype S] [Fintype P] [Nonempty S]
        [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace P]
        [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [MeasurableSingletonClass P]
        (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (source : Ω → S) (query : Ω → P) (tag : S → Tag) (index : S → Fin 4 → ℤ)
        (known : S → Known) (recover : P → Known),
      Function.Injective (fun s => ((known s,tag s),index s)) →
      ∀ (wa sa : Known → Fin 4 → ℝ) (wb sb : P → Fin 4 → ℝ) (cell : P → Fin 4 → ℤ)
        (x y : Ω → Fin 4 → ℝ) (theta : ℝ), 0 ≤ theta → theta ≤ delta/8 →
      (∀ p i, 0 < wa (recover p) i ∧ 0 < wb p i ∧ wb p i ≤ L*wa (recover p) i) →
      (∀ᵐ o ∂μ, known (source o)=recover (query o) ∧ ∀ i,
        index (source o) i=⌊x o i/wa (known (source o)) i-sa (known (source o)) i⌋ ∧
        cell (query o) i=⌊y o i/wb (query o) i-sb (query o) i⌋ ∧
        |x o i-y o i| ≤ D*e^(-theta)*wa (known (source o)) i) →
      conditional μ source query ≤ delta*Real.log (1/e) := by
  have hquarter : 0 < delta/4 := by positivity
  obtain ⟨eTag,heTag,htag⟩ := Prepared.exists_common_menu_precision (Q:=Q) (Mark:=Mark) hC hB hquarter
  obtain ⟨eGeo,heGeo,hgeo⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C:=4*Real.log (2*(D+L+1)+5)) hquarter
  refine ⟨min eTag eGeo,lt_min heTag heGeo,?_⟩
  intro e he hes
  have he1 : e < 1 := hes.trans_le (min_le_right _ _)
  have heTag : e < min eTag 1 := lt_min
    (hes.trans_le ((min_le_left _ _).trans (min_le_left _ _))) he1
  have heGeo : e < min eGeo 1 := lt_min
    (hes.trans_le ((min_le_left _ _).trans (min_le_right _ _))) he1
  have htagCost := htag e he heTag
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hgeoCost := (div_lt_iff₀ hell).mp (hgeo e he heGeo)
  dsimp only
  intro Ω S P Known _ _ _ _ _ _ _ _ _ _ μ _ source query tag index known recover hinj
    wa sa wb sb cell x y theta htheta hthetaHi hwidth hgeometry
  letI : MeasurableSpace (Prepared.CommonIndex (Prepared.commonPopulation C B e) Q Mark) := ⊤
  have hbound := conditional_shifted_grids μ source query tag index known recover hinj
    wa sa wb sb cell x y he he1 htheta hD hL hwidth hgeometry
  simp only [Fintype.card_fin,Nat.cast_ofNat] at hbound
  have htailCost := mul_le_mul_of_nonneg_right hthetaHi hell.le
  nlinarith

end Submission.Lib.BR3PacketClasses
