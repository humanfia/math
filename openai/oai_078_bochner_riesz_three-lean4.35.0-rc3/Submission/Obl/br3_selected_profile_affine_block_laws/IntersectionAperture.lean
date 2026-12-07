/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/IntersectionAperture.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/IntersectionAperture.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_near_extremizer_coarse_angle_selection.PairGeometry
import Submission.Lib.BR3ApertureCoherence.FiniteLawScores
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical
open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3ApertureCoherence
open Submission.Lib.BR3PacketFinite.Information

abbrev IntersectionRefinement := (Fin 4 × Fin 2) × (Fin 4 × Fin 2)

/-- An intersection observation retains both original labels and two
bounded rectangle-cover tags, on the original sample space. -/
structure IntersectionApertureCode {N M K : ℕ} (B A P : ℝ)
    (p : Fin N → ℝ) (left : Fin N → Fin M) (right : Fin N → Fin K)
    (V W : Fin N → ℂ) (r : Fin M → ℂ) where
  m : ℕ
  obs : Fin N → Fin m
  leftLabel : Fin m → Fin M
  rightLabel : Fin m → Fin K
  refinement : Fin m → IntersectionRefinement
  decode_injective : Function.Injective (fun j => (leftLabel j, rightLabel j, refinement j))
  left_eq : ∀ ω, leftLabel (obs ω) = left ω
  right_eq : ∀ ω, rightLabel (obs ω) = right ω
  z : Fin m → ℂ
  w : Fin m → ℂ
  compat : ∀ ω, 0 < p ω →
    InRectangle (V ω) (z (obs ω)) (r (leftLabel (obs ω))) B A ∧
    InRectangle (W ω) (w (obs ω)) (r (leftLabel (obs ω))) (B * P) (A * P)

/-- The accepted intersection rectangle admits an exact-width finite
cover, with eight choices for each physical vector. -/
theorem intersection_rectangle_cover {u u₀ z₁ z₂ r₁ r₂ : ℂ} {B A σ : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : σ ≤ |(r₂ / r₁).im|)
    (hu₁ : InRectangle u z₁ r₁ B A) (hu₀₁ : InRectangle u₀ z₁ r₁ B A)
    (hu₂ : InRectangle u z₂ r₂ B A) (hu₀₂ : InRectangle u₀ z₂ r₂ B A) :
    ∃ k : Fin 4 × Fin 2,
      InRectangle u
        (u₀ + Complex.mk ((2 * (k.1 : ℝ) + 1 - 4) * (A / σ))
          ((2 * (k.2 : ℝ) + 1 - 2) * A) / r₁) r₁ (A / σ) A := by
  have hh := rectangle_intersection_cover hr₁ hr₂ (hσ.trans_le hangle) hu₁ hu₀₁ hu₂ hu₀₂
  have hwidth : 4 * A / |(r₂ / r₁).im| ≤ 4 * (A / σ) := by
    calc
      _ ≤ (4 * A) / σ := div_le_div_of_nonneg_left (by positivity) hσ hangle
      _ = _ := by ring
  exact Submission.Obl.br3_near_extremizer_coarse_angle_selection.rect_grid_cover
    hr₁ (div_pos hA hσ) hA (by norm_num) (by norm_num) ⟨hh.1.trans hwidth, hh.2⟩

/-- Construct the actual intersection observation from positive-support
representatives of each original label pair. All zero samples remain in
the sample space, with harmless arbitrary cover tags. -/
noncomputable def makeIntersectionApertureCode {N M K : ℕ} {B A P σ : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hσ : 0 < σ)
    (p : Fin N → ℝ) (left : Fin N → Fin M) (right : Fin N → Fin K)
    (V W : Fin N → ℂ) (r₁ z₁ w₁ : Fin M → ℂ) (r₂ z₂ w₂ : Fin K → ℂ)
    (hr₁ : ∀ j, ‖r₁ j‖ = 1) (hr₂ : ∀ j, ‖r₂ j‖ = 1)
    (hangle : ∀ ω, 0 < p ω → σ ≤ |(r₂ (right ω) / r₁ (left ω)).im|)
    (hgeom : ∀ ω, 0 < p ω →
      (InRectangle (V ω) (z₁ (left ω)) (r₁ (left ω)) B A ∧
        InRectangle (W ω) (w₁ (left ω)) (r₁ (left ω)) (B * P) (A * P)) ∧
      (InRectangle (V ω) (z₂ (right ω)) (r₂ (right ω)) B A ∧
        InRectangle (W ω) (w₂ (right ω)) (r₂ (right ω)) (B * P) (A * P))) :
    IntersectionApertureCode (A / σ) A P p left right V W r₁ := by
  classical
  let good (j : Fin M × Fin K) := ∃ ω, 0 < p ω ∧ left ω = j.1 ∧ right ω = j.2
  let origin (j : Fin M × Fin K) : ℂ × ℂ :=
    if h : good j then (V h.choose, W h.choose) else (0, 0)
  let center (j : Fin M × Fin K) (S T : ℝ) (o : ℂ) (k : Fin 4 × Fin 2) :=
    o + Complex.mk ((2 * (k.1 : ℝ) + 1 - 4) * S) ((2 * (k.2 : ℝ) + 1 - 2) * T) / r₁ j.1
  have hcover (ω : Fin N) : ∃ k : IntersectionRefinement, 0 < p ω →
      InRectangle (V ω) (center (left ω, right ω) (A / σ) A (origin (left ω, right ω)).1 k.1)
        (r₁ (left ω)) (A / σ) A ∧
      InRectangle (W ω)
        (center (left ω, right ω) ((A / σ) * P) (A * P) (origin (left ω, right ω)).2 k.2)
        (r₁ (left ω)) ((A / σ) * P) (A * P) := by
    by_cases hω : 0 < p ω
    · have hg : good (left ω, right ω) := ⟨ω, hω, rfl, rfl⟩
      let ω₀ := hg.choose
      have hω₀ := hg.choose_spec
      have hh := hgeom ω₀ hω₀.1
      rw [hω₀.2.1, hω₀.2.2] at hh
      have hV := intersection_rectangle_cover hA hσ (hr₁ _) (hr₂ _) (hangle ω hω)
        (hgeom ω hω).1.1 hh.1.1 (hgeom ω hω).2.1 hh.2.1
      have hW := intersection_rectangle_cover (mul_pos hA hP) hσ (hr₁ _) (hr₂ _) (hangle ω hω)
        (hgeom ω hω).1.2 hh.1.2 (hgeom ω hω).2.2 hh.2.2
      obtain ⟨kV, hkV⟩ := hV
      obtain ⟨kW, hkW⟩ := hW
      refine ⟨(kV, kW), fun _ => ?_⟩
      have hscale : A * P / σ = (A / σ) * P := by ring
      simpa only [center, origin, dite_eq_left hg, hscale] using And.intro hkV hkW
    · exact ⟨((0, 0), (0, 0)), fun h => False.elim (hω h)⟩
  choose refinement href using hcover
  let values := univ.image (fun ω => (left ω, right ω, refinement ω))
  let D := {v // v ∈ values}
  let E := (Fintype.equivFin D).symm
  let d (ω : Fin N) : D := ⟨(left ω, right ω, refinement ω), mem_image.mpr ⟨ω, mem_univ _, rfl⟩⟩
  let obs := fun ω => E.symm (d ω)
  have hdecode (ω : Fin N) : E (obs ω) = d ω := E.apply_symm_apply (d ω)
  refine {
    m := Fintype.card D
    obs := obs
    leftLabel := fun j => (E j).val.1
    rightLabel := fun j => (E j).val.2.1
    refinement := fun j => (E j).val.2.2
    decode_injective := ?_
    left_eq := fun ω => by simp only [hdecode]; rfl
    right_eq := fun ω => by simp only [hdecode]; rfl
    z := fun j => center ((E j).val.1, (E j).val.2.1) (A / σ) A
      (origin ((E j).val.1, (E j).val.2.1)).1 (E j).val.2.2.1
    w := fun j => center ((E j).val.1, (E j).val.2.1) ((A / σ) * P) (A * P)
      (origin ((E j).val.1, (E j).val.2.1)).2 (E j).val.2.2.2
    compat := ?_
  }
  · intro j k hjk
    apply E.injective
    exact Subtype.ext hjk
  · intro ω hω
    simpa only [hdecode] using href ω hω

namespace IntersectionApertureCode

/-- Given the two original labels, only the two fixed rectangle-cover
indices are missing from the full intersection observation. -/
theorem conditional_entropy {N M K : ℕ} {B A P : ℝ}
    {p : Fin N → ℝ} {left : Fin N → Fin M} {right : Fin N → Fin K}
    {V W : Fin N → ℂ} {r : Fin M → ℂ}
    (C : IntersectionApertureCode B A P p left right V W r)
    (μ : Measure (Fin N)) [IsProbabilityMeasure μ] :
    conditional μ C.obs (fun ω => (left ω, right ω)) ≤ Real.log 64 := by
  classical
  have : Nonempty (Fin C.m) := (nonempty_of_isProbabilityMeasure μ).map C.obs
  let menu (pair : Fin M × Fin K) := univ.filter (fun j : Fin C.m =>
    C.leftLabel j = pair.1 ∧ C.rightLabel j = pair.2)
  have hcard (pair : Fin M × Fin K) : (menu pair).card ≤ 64 := by
    calc
      (menu pair).card = ((menu pair).image
          (fun j => (C.leftLabel j, C.rightLabel j, C.refinement j))).card :=
        (card_image_of_injective _ C.decode_injective).symm
      _ ≤ ({pair.1} ×ˢ ({pair.2} ×ˢ (univ.image C.refinement))).card := by
        apply card_le_card
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        have hh := (mem_filter.mp hj).2
        exact mem_product.mpr ⟨mem_singleton.mpr hh.1,
          mem_product.mpr ⟨mem_singleton.mpr hh.2, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩⟩
      _ = (univ.image C.refinement).card := by simp
      _ ≤ 64 := by
        have hh := card_le_univ (univ.image C.refinement)
        norm_num [IntersectionRefinement] at hh ⊢
        exact hh
  apply conditional_le_log_of_ae_lists μ C.obs (fun ω => (left ω, right ω))
    menu (by norm_num) _ hcard
  exact Filter.Eventually.of_forall (fun ω => mem_filter.mpr
    ⟨mem_univ _, C.left_eq ω, C.right_eq ω⟩)

/-- Turn the exact intersection code into an aperture on the ORIGINAL
particle coordinates and current finite sample law. -/
noncomputable def toAperture {n N M K k : ℕ} {ρ bi ai t L : ℝ}
    (hρ : 0 < ρ) (hbi : 0 ≤ bi) (hbiai : bi ≤ ai) (hL : ai + t ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (left : Fin N → Fin M) (right : Fin N → Fin K)
    (actualTime : Fin N → Fin k) (time : Fin M → Fin k) (τ : Fin k → ℝ)
    (V A₀ : Fin n → ℂ) (r : Fin M → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) (hr : ∀ j, ‖r j‖ = 1)
    (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j l, τ j ≠ τ l → ρ ^ t ≤ |τ j - τ l|)
    (htime : ∀ ω, 0 < p ω → actualTime ω = time (left ω))
    (C : IntersectionApertureCode (ρ ^ bi) (ρ ^ ai) (ρ ^ t) p left right
      (fun ω => V (T ω)) (fun ω => A₀ (T ω) + τ (actualTime ω) • V (T ω)) r) :
    ApertureData ρ t L := by
  apply apertureOfFiniteLaw p T C.obs V A₀ (fun _ => bi) (fun _ => ai)
    (fun j => τ (time (C.leftLabel j))) (fun j => r (C.leftLabel j)) C.z C.w hp hprob hnorm
  · intro j
    exact ⟨hbi, hbiai, hL, hτ _, hr _⟩
  · intro j l hjl
    exact hsep _ _ hjl
  · intro ω hω
    have hh := C.compat ω hω
    rw [C.left_eq ω, ← htime ω hω]
    simpa only [C.left_eq, Real.rpow_add hρ] using hh

/-- The actual intersection aperture has exactly the information score
on the current original sample law and finite physical-time code. -/
theorem toAperture_score {n N M K k : ℕ} {ρ bi ai t L γ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hbi : 0 ≤ bi) (hbiai : bi ≤ ai) (hL : ai + t ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (left : Fin N → Fin M) (right : Fin N → Fin K)
    (actualTime : Fin N → Fin k) (time : Fin M → Fin k) (τ : Fin k → ℝ)
    (hinj : Function.Injective τ) (V A₀ : Fin n → ℂ) (r : Fin M → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) (hr : ∀ j, ‖r j‖ = 1)
    (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j l, τ j ≠ τ l → ρ ^ t ≤ |τ j - τ l|)
    (htime : ∀ ω, 0 < p ω → actualTime ω = time (left ω))
    (C : IntersectionApertureCode (ρ ^ bi) (ρ ^ ai) (ρ ^ t) p left right
      (fun ω => V (T ω)) (fun ω => A₀ (T ω) + τ (actualTime ω) • V (T ω)) r) :
    (C.toAperture hρ hbi hbiai hL p T left right actualTime time τ V A₀ r
      hp hprob hnorm hr hτ hsep htime).score γ =
      apertureWeight γ bi ai - mutualInformation (tableMeasure p) T C.obs / Real.log (1 / ρ) +
        2 * conditional (tableMeasure p) actualTime T / Real.log (1 / ρ) := by
  let obsTime := fun j => time (C.leftLabel j)
  have hshape (j : Fin C.m) : 0 ≤ bi ∧ bi ≤ ai ∧ ai + t ≤ L ∧
      τ (obsTime j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r (C.leftLabel j)‖ = 1 :=
    ⟨hbi, hbiai, hL, hτ _, hr _⟩
  have hsep' (j l : Fin C.m) (hjl : τ (obsTime j) ≠ τ (obsTime l)) :
      ρ ^ t ≤ |τ (obsTime j) - τ (obsTime l)| := hsep _ _ hjl
  have hcompat (ω : Fin N) (hω : 0 < p ω) :
      InRectangle (V (T ω)) (C.z (C.obs ω)) (r (C.leftLabel (C.obs ω))) (ρ ^ bi) (ρ ^ ai) ∧
      InRectangle (A₀ (T ω) + τ (obsTime (C.obs ω)) • V (T ω))
        (C.w (C.obs ω)) (r (C.leftLabel (C.obs ω))) (ρ ^ (bi + t)) (ρ ^ (ai + t)) := by
    have hh := C.compat ω hω
    simp only [obsTime, C.left_eq, ← htime ω hω]
    simpa only [C.left_eq, Real.rpow_add hρ] using hh
  have hh := apertureOfFiniteLaw_information_score (γ := γ) hρ hρ1 p T C.obs obsTime τ hinj
    V A₀ (fun _ => bi) (fun _ => ai) (fun j => r (C.leftLabel j)) C.z C.w
    hp hprob hnorm hshape hsep' hcompat
  have hmean : (∑ ω, p ω * apertureWeight γ bi ai) = apertureWeight γ bi ai := by
    rw [← sum_mul, hprob, one_mul]
  rw [hmean] at hh
  have htimeAE : (obsTime ∘ C.obs) =ᵐ[tableMeasure p] actualTime := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    simpa only [Function.comp_apply, obsTime, C.left_eq] using (htime ω hω).symm
  rw [conditional_congr_ae (tableMeasure p) htimeAE Filter.EventuallyEq.rfl] at hh
  exact hh

end IntersectionApertureCode

end Submission.Obl.br3_selected_profile_affine_block_laws
