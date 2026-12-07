import Submission.Lib.BR3CapRoot.RootBounds

namespace Submission.Lib.BR3CapRoot

open Finset
open Submission.Lib.BR3Transport

/-- The downward-closed family of all geometric root caps and their weights. -/
def CapRelation {n : ℕ} (ρ γ L : ℝ) (V A₀ : Fin n → ℂ)
    (S : Finset (Fin n)) (v : ℝ) : Prop :=
  ∃ B A : ℝ, ∃ r Z W : ℂ, 0 ≤ B ∧ B ≤ A ∧ A ≤ L ∧ ‖r‖ = 1 ∧
    v = apertureWeight γ B A ∧ ∀ i ∈ S,
      InRectangle (V i) Z r (ρ ^ B) (ρ ^ A) ∧
      InRectangle (A₀ i) W r (ρ ^ B) (ρ ^ A)

/-- Root weights lie in one compact interval when the horizon is bounded. -/
theorem capRelation_weight {n : ℕ} {ρ γ L : ℝ} {V A₀ : Fin n → ℂ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) {S : Finset (Fin n)} {v : ℝ}
    (hR : CapRelation ρ γ L V A₀ S v) : 0 ≤ v ∧ v ≤ 2 * L := by
  obtain ⟨B, A, r, Z, W, hB, hBA, hAL, hr, rfl, hs⟩ := hR
  unfold apertureWeight
  have hA : 0 ≤ A := hB.trans hBA
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) hB) (mul_nonneg (by linarith) hA)
  · have hh := mul_le_mul_of_nonneg_left hBA (show 0 ≤ 1 + γ by linarith)
    nlinarith only [hh, hAL]

/-- Restricting a cap's contents preserves its geometric relation. -/
theorem capRelation_down {n : ℕ} {ρ γ L : ℝ} {V A₀ : Fin n → ℂ}
    {S T : Finset (Fin n)} {v : ℝ} (hTS : T ⊆ S)
    (hR : CapRelation ρ γ L V A₀ S v) : CapRelation ρ γ L V A₀ T v := by
  obtain ⟨B, A, r, Z, W, hB, hBA, hAL, hr, hv, hs⟩ := hR
  exact ⟨B, A, r, Z, W, hB, hBA, hAL, hr, hv, fun i hi => hs i (hTS hi)⟩

/-- A root bound controls every stochastic cap-relation test. -/
theorem capRelation_root_test {n : ℕ} {ρ γ L h : ℝ}
    (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ) (H : RootBound ρ γ L μ V A₀ h)
    (k : ℕ) (q : Fin n → Fin k → ℝ) (v : Fin k → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hrow : ∀ i, ∑ j, q i j = μ i)
    (hR : ∀ j, CapRelation ρ γ L V A₀ (univ.filter (fun i => 0 < q i j)) (v j)) :
    (∑ i, ∑ j, q i j * (v j -
      Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / ρ))) ≤ h := by
  classical
  choose B A r Z W hB hBA hAL hr hv hs using hR
  have hc (i : Fin n) (j : Fin k) (hij : 0 < q i j) :=
    hs j i (mem_filter.mpr ⟨mem_univ _, hij⟩)
  have hh := H k q B A r Z W hq hrow (fun j => ⟨hB j, hBA j, hAL j, hr j⟩) hc
  simpa only [hv] using hh

private def zeroCenter (s : Bool × Bool) : ℂ :=
  Complex.mk (if s.1 then 1 else -1) (if s.2 then 1 else -1)

/-- Sixteen zero-depth caps cover the norm-2 particle domain. -/
theorem capRelation_zero_cover {n : ℕ} {ρ γ L : ℝ}
    (hL : 0 ≤ L) (V A₀ : Fin n → ℂ)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) :
    ∃ d : Fin 16 → Finset (Fin n),
      (∀ j, CapRelation ρ γ L V A₀ (d j) 0) ∧ ∀ i, ∃ j, i ∈ d j := by
  classical
  let T := (Bool × Bool) × (Bool × Bool)
  let e : Fin 16 ≃ T := Fintype.equivOfCardEq (by simp [T])
  let d : Fin 16 → Finset (Fin n) := fun j => univ.filter (fun i =>
    InRectangle (V i) (zeroCenter (e j).1) 1 1 1 ∧
      InRectangle (A₀ i) (zeroCenter (e j).2) 1 1 1)
  refine ⟨d, fun j => ?_, fun i => ?_⟩
  · refine ⟨0, 0, 1, zeroCenter (e j).1, zeroCenter (e j).2,
      le_rfl, le_rfl, hL, by simp, by simp [apertureWeight], ?_⟩
    intro i hi
    simpa only [Real.rpow_zero] using (mem_filter.mp hi).2
  · have hrect (x : ℂ) (hx : ‖x‖ ≤ 2) : InRectangle x 0 1 2 2 := by
      have hre := (Complex.abs_re_le_norm x).trans hx
      have him := (Complex.abs_im_le_norm x).trans hx
      simpa only [InRectangle, sub_zero, mul_one] using And.intro hre him
    obtain ⟨s, hs⟩ := rectangle_four_cover (r := (1 : ℂ)) (B := (1 : ℝ))
      (A := (1 : ℝ)) one_ne_zero (by simpa only [mul_one] using hrect (V i) (hnorm i).1)
    obtain ⟨t, ht⟩ := rectangle_four_cover (r := (1 : ℂ)) (B := (1 : ℝ))
      (A := (1 : ℝ)) one_ne_zero (by simpa only [mul_one] using hrect (A₀ i) (hnorm i).2)
    refine ⟨e.symm (s, t), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp only [Equiv.apply_symm_apply]
    simpa only [zeroCenter, zero_add, div_one] using And.intro hs ht

end Submission.Lib.BR3CapRoot
