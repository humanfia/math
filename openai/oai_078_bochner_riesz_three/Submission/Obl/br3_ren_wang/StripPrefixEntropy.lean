import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Lib.BR3AffineGain.SamplingCore.PointGrid
import Submission.Obl.br3_isotropic_grid_projections.Counting

/-!
The coarse point observation in a narrow strip has only one dimensional
conditional entropy. This estimate needs neither an angular lower bound
nor a uniform law. Geometry is required only on the positive support.

The grid counting uses the accepted integer-diameter and scalar-cell
lemmas. The related, more general rectangle count in this tree's
o157/x0782 StripCells.lean counts actual points rather than observations.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.StripPrefixEntropy

open Finset MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PacketFinite.Information

/-- A refinement of a finite observation has at least as many values. -/
theorem card_image_le_of_refinement {Ω A B : Type*} [DecidableEq A] [DecidableEq B]
    (H : Finset Ω) (f : Ω → A) (g : Ω → B)
    (href : ∀ x ∈ H, ∀ y ∈ H, g x = g y → f x = f y) :
    (H.image f).card ≤ (H.image g).card := by
  classical
  let J := H.image (fun x => (g x, f x))
  have hi : Set.InjOn (Prod.fst : B × A → B) (↑J : Set (B × A)) := by
    intro p hp q hq he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    exact Prod.ext he (href x hx y hy he)
  have hf : J.image Prod.fst = H.image g := by
    simp only [J, image_image, Function.comp_def]
  have hs : J.image Prod.snd = H.image f := by
    simp only [J, image_image, Function.comp_def]
  rw [← hs, ← hf, card_image_of_injOn hi]
  exact card_image_le

/-- A bounded strip meets at most a constant times the number of
horizontal grid cells, independently of any point separation. -/
theorem strip_grid_card_le {M ρ : ℝ} (hM : 1 ≤ M) (hwidth : M * ρ ≤ 1)
    (P : Finset Plane) (l : Plane) (hl : |l 0| ≤ 1)
    (hbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hinc : ∀ x ∈ P, |residual x l| ≤ ρ) :
    ((P.image (fun x i => (⌊M * x i⌋ : ℤ))).card : ℝ) ≤ 484 * M := by
  classical
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hfiber (j : ℤ) :
      (((P.filter (fun x => ⌊M * x 0⌋ = j)).image
        (fun x i => (⌊M * x i⌋ : ℤ))).card : ℝ) ≤ 121 := by
    apply le_trans (Submission.Obl.br3_isotropic_grid_projections.integer_diameter_card
      _ (R := 4) (by norm_num) ?_)
    · norm_num
    intro c hc c' hc' i
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc'
    obtain ⟨hxP, hxj⟩ := mem_filter.mp hx
    obtain ⟨hyP, hyj⟩ := mem_filter.mp hy
    fin_cases i
    · change |((⌊M * x 0⌋ : ℤ) : ℝ) - ((⌊M * y 0⌋ : ℤ) : ℝ)| ≤ 4
      rw [hxj, hyj, sub_self, abs_zero]
      norm_num
    · have hhor := Int.abs_sub_lt_one_of_floor_eq_floor (hxj.trans hyj.symm)
      have hhor' : M * |x 0 - y 0| < 1 := by
        simpa only [← mul_sub, abs_mul, abs_of_pos hMpos] using hhor
      have hv := Submission.Lib.BR3Incidence.incident_vertical_bound hl
        (hinc x hxP) (hinc y hyP)
      have hmul := mul_le_mul_of_nonneg_left hv hMpos.le
      have hscaled : |M * x 1 - M * y 1| ≤ 3 := by
        rw [← mul_sub, abs_mul, abs_of_pos hMpos]
        nlinarith only [hmul, hhor', hwidth]
      have hh := Submission.Obl.br3_isotropic_grid_projections.floor_sub_abs_le hscaled
      convert hh using 1 <;> first | rfl | norm_num
  have hhor : ((P.image (fun x => (⌊M * x 0⌋ : ℤ))).card : ℝ) ≤ 4 * M := by
    have h := Submission.Lib.BR3AffineGain.SamplingCore.scalarCell_card
      (one_div_pos.mpr hMpos) (by
        simpa only [div_one] using (one_div_le_one_div_of_le zero_lt_one hM))
      P (fun x => x 0) hbox
    simpa only [Submission.Lib.BR3AffineGain.SamplingCore.scalarCell,
      div_div_eq_mul_div, div_one, one_mul, mul_comm] using h
  have h := Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
    P (fun x i => (⌊M * x i⌋ : ℤ)) (fun x => (⌊M * x 0⌋ : ℤ)) hfiber
  exact h.trans (by nlinarith only [hhor])

section FiniteObservations

variable {Ω S T U : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype U]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace U] [MeasurableSingletonClass U]

/-- Any finite point label determined by its grid cell has at most
one dimensional entropy conditional on an incident bounded-slope line.
Null atoms may violate all the geometric assumptions. -/
theorem conditional_le_log_grid (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (pt : Ω → Plane) (ln : T → Plane)
    {M ρ : ℝ} (hM : 1 ≤ M) (hwidth : M * ρ ≤ 1)
    (hl : ∀ y, |ln y 0| ≤ 1)
    (href : ∀ x y : Ω,
      (fun i => (⌊M * pt x i⌋ : ℤ)) = (fun i => (⌊M * pt y i⌋ : ℤ)) → X x = X y)
    (hgood : ∀ᵐ ω ∂μ, |pt ω 0| ≤ 1 ∧ |residual (pt ω) (ln (Y ω))| ≤ ρ) :
    conditional μ X Y ≤ Real.log (485 * M) := by
  classical
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  haveI : Nonempty S := Nonempty.map X inferInstance
  let H (t : T) := univ.filter (fun ω => Y ω = t ∧
    |pt ω 0| ≤ 1 ∧ |residual (pt ω) (ln t)| ≤ ρ)
  let list (t : T) := (H t).image X
  let N : ℕ := ⌈484 * M⌉₊
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hNpos : 0 < N := Nat.ceil_pos.mpr (by positivity : 0 < 484 * M)
  have hcard (t : T) : (list t).card ≤ N := by
    have hcmp := card_image_le_of_refinement (H t) X
      (fun ω i => (⌊M * pt ω i⌋ : ℤ)) (fun x _ y _ he => href x y he)
    have heq : (H t).image (fun ω i => (⌊M * pt ω i⌋ : ℤ)) =
        ((H t).image pt).image (fun x i => (⌊M * x i⌋ : ℤ)) := by
      simp only [image_image, Function.comp_def]
    have hg := strip_grid_card_le hM hwidth ((H t).image pt) (ln t) (hl t)
      (by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hω).2.2.1)
      (by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hω).2.2.2)
    rw [← heq] at hg
    have hb : ((list t).card : ℝ) ≤ 484 * M := (Nat.cast_le.mpr hcmp).trans hg
    exact Nat.cast_le.mp (hb.trans (Nat.le_ceil _))
  have hmem : ∀ᵐ ω ∂μ, X ω ∈ list (Y ω) := by
    filter_upwards [hgood] with ω hω
    exact mem_image_of_mem X (mem_filter.mpr ⟨mem_univ _, rfl, hω⟩)
  have hc := conditional_le_log_of_ae_lists μ X Y list hNpos hmem hcard
  have hNbound : (N : ℝ) ≤ 485 * M := by
    have hn := Nat.ceil_lt_add_one (show 0 ≤ 484 * M by positivity)
    dsimp only [N]
    linarith
  exact hc.trans (Real.log_le_log (Nat.cast_pos.mpr hNpos) hNbound)

/-- The same strip cost gives a point-information lower bound, even
for a pencil whose conditional angular dimension is zero. -/
theorem information_ge_point_prefix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (Z : Ω → U)
    (pt : Ω → Plane) (ln : T × U → Plane)
    {M ρ : ℝ} (hM : 1 ≤ M) (hwidth : M * ρ ≤ 1)
    (hl : ∀ y, |ln y 0| ≤ 1)
    (href : ∀ x y : Ω,
      (fun i => (⌊M * pt x i⌋ : ℤ)) = (fun i => (⌊M * pt y i⌋ : ℤ)) → X x = X y)
    (hgood : ∀ᵐ ω ∂μ, |pt ω 0| ≤ 1 ∧
      |residual (pt ω) (ln (Y ω, Z ω))| ≤ ρ) :
    conditional μ X Z - Real.log (485 * M) ≤ information μ X Y Z := by
  have hc := conditional_le_log_grid μ X (fun ω => (Y ω, Z ω)) pt ln
    hM hwidth hl href hgood
  rw [information_eq_conditional]
  linarith only [hc]

end FiniteObservations

end Submission.Obl.br3_ren_wang.StripPrefixEntropy
