/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/CapPullback.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.Depths
import Submission.Lib.BR3RateModel

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Finset Submission.Lib.BR3Transport Submission.Lib.BR3RateModel

set_option maxHeartbeats 800000

/-- The particles in a common pair of rectangles. -/
noncomputable def capIndices {n : ℕ} (V A₀ : Fin n → ℂ) (R Z W : ℂ) (X Y : ℝ) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => InRectangle (V i) Z R X Y ∧ InRectangle (A₀ i) W R X Y

/-- Enlarging both widths by two costs a fixed factor sixteen in cap mass. -/
theorem cap_enlargement_bound {n : ℕ} {ρ γ L h B A : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hcap : CapMassBound ρ γ L μ V A₀ h)
    (hB : 0 ≤ B) (hBA : B ≤ A) (hA : A ≤ L)
    (R Z W : ℂ) (hR : ‖R‖ = 1) :
    ∑ i ∈ capIndices V A₀ R Z W (2 * ρ ^ B) (2 * ρ ^ A), μ i ≤
      16 * ρ ^ (apertureWeight γ B A - h) := by
  classical
  have hR0 : R ≠ 0 := by intro hh; simp [hh] at hR
  let shift (s : Bool × Bool) : ℂ :=
    Complex.mk (if s.1 then ρ ^ B else -(ρ ^ B))
      (if s.2 then ρ ^ A else -(ρ ^ A)) / R
  let caps (s : (Bool × Bool) × (Bool × Bool)) : Finset (Fin n) :=
    capIndices V A₀ R (Z + shift s.1) (W + shift s.2) (ρ ^ B) (ρ ^ A)
  have hcover (i : Fin n)
      (hi : i ∈ capIndices V A₀ R Z W (2 * ρ ^ B) (2 * ρ ^ A)) :
      ∃ s, i ∈ caps s := by
    obtain ⟨_, hv, ha⟩ := mem_filter.mp hi
    obtain ⟨s, hs⟩ := rectangle_four_cover hR0 hv
    obtain ⟨t, ht⟩ := rectangle_four_cover hR0 ha
    exact ⟨(s, t), mem_filter.mpr ⟨mem_univ i, hs, ht⟩⟩
  have hmass :
      ∑ i ∈ capIndices V A₀ R Z W (2 * ρ ^ B) (2 * ρ ^ A), μ i ≤
        ∑ s, ∑ i ∈ caps s, μ i := by
    have hpoint (i : Fin n) :
        (if i ∈ capIndices V A₀ R Z W (2 * ρ ^ B) (2 * ρ ^ A) then μ i else 0) ≤
          ∑ s, if i ∈ caps s then μ i else 0 := by
      by_cases hi : i ∈ capIndices V A₀ R Z W (2 * ρ ^ B) (2 * ρ ^ A)
      · obtain ⟨s, hs⟩ := hcover i hi
        rw [if_pos hi]
        calc
          μ i = (if i ∈ caps s then μ i else 0) := by rw [if_pos hs]
          _ ≤ ∑ t, if i ∈ caps t then μ i else 0 := by
            apply single_le_sum (s := univ)
              (f := fun t : (Bool × Bool) × (Bool × Bool) => if i ∈ caps t then μ i else 0)
              (a := s)
            · intro t _
              split_ifs
              · exact hμ i
              · exact le_rfl
            · exact mem_univ s
      · rw [if_neg hi]
        exact sum_nonneg fun s _ => ite_nonneg (hμ i) le_rfl
    calc
      _ = ∑ i, if i ∈ capIndices V A₀ R Z W (2 * ρ ^ B) (2 * ρ ^ A)
            then μ i else 0 := by simp
      _ ≤ ∑ i, ∑ s, if i ∈ caps s then μ i else 0 := sum_le_sum fun i _ => hpoint i
      _ = _ := by rw [sum_comm]; simp
  calc
    ∑ i ∈ capIndices V A₀ R Z W (2 * ρ ^ B) (2 * ρ ^ A), μ i ≤
        ∑ s, ∑ i ∈ caps s, μ i := hmass
    _ ≤ ∑ _s : (Bool × Bool) × (Bool × Bool), ρ ^ (apertureWeight γ B A - h) := by
      apply sum_le_sum
      intro s _
      simpa only [caps, capIndices, InRectangle, and_assoc, apertureWeight] using
        hcap B A R (Z + shift s.1) (W + shift s.2) hB hBA hA hR
    _ = 16 * ρ ^ (apertureWeight γ B A - h) := by simp

/-- Stretching in a fixed frame, with an arbitrary origin. -/
noncomputable def stretch (s : ℝ) (Q o v : ℂ) : ℂ := compress s⁻¹ ((v - o) * Q)

theorem compress_stretch {s : ℝ} (hs : s ≠ 0) (Q o v : ℂ) :
    compress s (stretch s Q o v) = (v - o) * Q := by
  rw [stretch, compress_comp, mul_inv_cancel₀ hs, compress_one]

theorem compress_stretch_sub {s : ℝ} {Q : ℂ} (hs : s ≠ 0) (hQ : Q ≠ 0)
    (o v Z : ℂ) :
    compress s (stretch s Q o v - Z) =
      (v - (o + compress s Z / Q)) * Q := by
  rw [compress_sub, compress_stretch hs]
  field_simp
  <;> ring

theorem rpow_sub_log_precision {ρ C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 0 < C) (X : ℝ) :
    ρ ^ (X - Real.log C / Real.log (1 / ρ)) = C * ρ ^ X := by
  have heq : -(Real.log C / Real.log (1 / ρ)) = Real.log C / Real.log ρ := by
    simp only [one_div, Real.log_inv, div_neg, neg_neg]
  rw [sub_eq_add_neg, Real.rpow_add hρ, heq, width_of_log_depth hρ hρ1 hC, mul_comm]

/-- Anisotropic localization preserves every cap bound. The cap level has
the normal-depth correction and the exact conditioning/covering loss. -/
theorem capMassBound_stretch {n : ℕ} {ρ γ L h d lam : ℝ}
    {μ μ' : Fin n → ℝ} {V A₀ : Fin n → ℂ} {Q : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hd : 0 ≤ d)
    (hlam : 0 < lam) (hQ : ‖Q‖ = 1) (v₀ a₀ : ℂ)
    (hμ : ∀ i, 0 ≤ μ i) (hdom : ∀ i, μ' i ≤ μ i / lam)
    (hcap : CapMassBound ρ γ L μ V A₀ h) :
    CapMassBound ρ γ (L - d) μ'
      (fun i => stretch (ρ ^ d) Q v₀ (V i))
      (fun i => stretch (ρ ^ d) Q a₀ (A₀ i))
      (h - (1 - γ) * d + Real.log (16 / lam) / Real.log (1 / ρ)) := by
  classical
  intro B A R Z W hB hBA hA hR
  have hs : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hQ0 : Q ≠ 0 := by intro hh; simp [hh] at hQ
  obtain ⟨B', A', R', hBB', hB'A', hA'Ad, hdepths, hR', hrect⟩ :=
    compress_rectangle_depths hρ hρ1 hd hBA hR
  let R₀ := Q * R'
  let Z₀ := v₀ + compress (ρ ^ d) Z / Q
  let W₀ := a₀ + compress (ρ ^ d) W / Q
  have hR₀ : ‖R₀‖ = 1 := by simp [R₀, norm_mul, hQ, hR']
  let V' := fun i => stretch (ρ ^ d) Q v₀ (V i)
  let A₀' := fun i => stretch (ρ ^ d) Q a₀ (A₀ i)
  have hpull : capIndices V' A₀' R Z W (ρ ^ B) (ρ ^ A) ⊆
      capIndices V A₀ R₀ Z₀ W₀ (2 * ρ ^ B') (2 * ρ ^ A') := by
    intro i hi
    obtain ⟨_, hv, ha⟩ := mem_filter.mp hi
    have hv' := hrect (V' i - Z) (by simpa only [InRectangle, sub_zero] using hv)
    have ha' := hrect (A₀' i - W) (by simpa only [InRectangle, sub_zero] using ha)
    dsimp only [V'] at hv'
    dsimp only [A₀'] at ha'
    rw [compress_stretch_sub hs.ne' hQ0] at hv' ha'
    apply mem_filter.mpr
    refine ⟨mem_univ i, ?_, ?_⟩
    · dsimp only [R₀, Z₀]
      simpa only [InRectangle, sub_zero, mul_assoc] using hv'
    · dsimp only [R₀, W₀]
      simpa only [InRectangle, sub_zero, mul_assoc] using ha'
  have hmass : (∑ i ∈ capIndices V' A₀' R Z W (ρ ^ B) (ρ ^ A), μ' i) ≤
      (∑ i ∈ capIndices V A₀ R₀ Z₀ W₀ (2 * ρ ^ B') (2 * ρ ^ A'), μ i) / lam := by
    calc
      _ ≤ ∑ i ∈ capIndices V' A₀' R Z W (ρ ^ B) (ρ ^ A), μ i / lam :=
        sum_le_sum fun i _ => hdom i
      _ ≤ ∑ i ∈ capIndices V A₀ R₀ Z₀ W₀ (2 * ρ ^ B') (2 * ρ ^ A'), μ i / lam :=
        sum_le_sum_of_subset_of_nonneg hpull fun i _ _ => div_nonneg (hμ i) hlam.le
      _ = _ := by rw [sum_div]
  have hlarge := cap_enlargement_bound hμ hcap (hB.trans hBB') hB'A'
    (by linarith only [hA'Ad, hA]) R₀ Z₀ W₀ hR₀
  have hweight := compressed_weight_le hγ hBB' hdepths
  have hpow : ρ ^ (apertureWeight γ B' A' - h) ≤
      ρ ^ (apertureWeight γ B A + (1 - γ) * d - h) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (sub_le_sub_right hweight h)
  have hresult : (∑ i ∈ capIndices V' A₀' R Z W (ρ ^ B) (ρ ^ A), μ' i) ≤
      ρ ^ (apertureWeight γ B A -
        (h - (1 - γ) * d + Real.log (16 / lam) / Real.log (1 / ρ))) := by
    calc
      _ ≤ (16 * ρ ^ (apertureWeight γ B' A' - h)) / lam :=
        hmass.trans (div_le_div_of_nonneg_right hlarge hlam.le)
      _ = (16 / lam) * ρ ^ (apertureWeight γ B' A' - h) := by ring
      _ ≤ (16 / lam) * ρ ^ (apertureWeight γ B A + (1 - γ) * d - h) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by
        rw [show apertureWeight γ B A -
            (h - (1 - γ) * d + Real.log (16 / lam) / Real.log (1 / ρ)) =
            (apertureWeight γ B A + (1 - γ) * d - h) -
              Real.log (16 / lam) / Real.log (1 / ρ) by ring,
          rpow_sub_log_precision hρ hρ1 (by positivity)]
  simpa only [V', A₀', capIndices, InRectangle, and_assoc, apertureWeight] using hresult

end Submission.Obl.br3_particle_predictable_angle_localization
