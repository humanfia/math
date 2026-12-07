import Mathlib
import ChallengeDeps

namespace Submission.Obl.Piccirillo__matchSplitRims

open Set Function LeanEval.KnotTheory

/-- Translate through a change of coordinates and return by the inverse translation. -/
private noncomputable def translationCommutator (h : R3 ≃ₜ R3) (v : R3) : TopAmbientIsotopy where
  H t x := h.symm (h x + t • v) - t • v
  Hinv t x := h.symm (h (x + t • v) - t • v)
  continuous := by
    change Continuous (fun p : ℝ × R3 => h.symm (h p.2 + p.1 • v) - p.1 • v)
    fun_prop
  continuous_inv := by
    change Continuous (fun p : ℝ × R3 => h.symm (h (p.2 + p.1 • v) - p.1 • v))
    fun_prop
  inv_left := by intros; simp
  inv_right := by intros; simp
  start := by ext1 x; simp

/-- Realize the homeomorphism on K and fix a right half-space at the endpoint. -/
theorem endpoint_with_fixed_halfspace (h : R3 ≃ₜ R3) {L K : Set R3}
    (hL : IsCompact L) (hf : EqOn h id Lᶜ) (hK : IsCompact K) :
    ∃ (A : TopAmbientIsotopy) (N : ℕ), EqOn (A.H 1) h K ∧
      ∀ x : R3, (N : ℝ) ≤ x 0 → A.H 1 x = x := by
  have hc : Continuous (fun x : R3 => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  obtain ⟨u, hu⟩ := hL.bddAbove_image hc.continuousOn
  obtain ⟨l, hl⟩ := hK.bddBelow_image (hc.comp h.continuous).continuousOn
  let a := max 0 (u - l + 1)
  let v := BraidClosure.mkR3 a 0 0
  have hv : v 0 = a := rfl
  have fixed {x : R3} (hx : u < x 0) : h x = x := by
    apply hf
    exact fun hmem => hx.not_ge (hu (mem_image_of_mem _ hmem))
  have inv_fixed {x : R3} (hx : u < x 0) : h.symm x = x :=
    h.injective ((h.apply_symm_apply x).trans (fixed hx).symm)
  obtain ⟨N, hN⟩ := exists_nat_gt u
  refine ⟨translationCommutator h v, N, ?_, ?_⟩
  · intro x hx
    have hx' : l ≤ (h x) 0 := hl (mem_image_of_mem _ hx)
    have hright : u < (h x + v) 0 := by
      rw [PiLp.add_apply, hv]
      have := le_max_right (0 : ℝ) (u-l+1)
      dsimp [a]
      linarith
    change h.symm (h x + (1:ℝ) • v) - (1:ℝ) • v = h x
    simp only [one_smul, inv_fixed hright, add_sub_cancel_right]
  · intro x hx
    have hx' := hN.trans_le hx
    have hright : u < (x + v) 0 := by
      rw [PiLp.add_apply, hv]
      exact hx'.trans_le (le_add_of_nonneg_right (le_max_left _ _))
    change h.symm (h x + (1:ℝ) • v) - (1:ℝ) • v = x
    simp only [one_smul, fixed hx', inv_fixed hright, add_sub_cancel_right]

end Submission.Obl.Piccirillo__matchSplitRims
