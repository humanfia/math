import Submission.Obl.br3_affine_block_law_closure_rules.ScalarTrim
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleSelect
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleProj

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

theorem scalar_frostman_of_trim {Ω : Type*} [Fintype Ω]
    {ρ s γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (J : ℕ) (hJ : 0 < J) (p q : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hdom : ∀ a, q a ≤ 2 * p a) (v : Ω → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hQ : 0 < ∑ a, q a) (hfloor : w ≤ 8 * ∑ a, q a)
    (hcap : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ a, 0 < q a →
      fiberIn p univ (fun a => ⌊v a / dscale ρ J j⌋) ⌊v a / dscale ρ J j⌋ ≤
        ρ ^ (s * ((j : ℝ) / J) - γ) * w)
    (t R : ℝ) (hR : ρ ≤ R) (hR1 : R ≤ 1) :
    ∑ a ∈ univ.filter (fun a => |v a - t| ≤ R), q a / (∑ a, q a) ≤
      (64 * ρ ^ (-(γ + s / J))) * R ^ s := by
  classical
  let Q := ∑ a, q a
  let F := fun R => (∑ a ∈ univ.filter (fun a => |v a - t| ≤ R), q a) / Q
  have hF1 (R : ℝ) : F R ≤ 1 := by
    apply (div_le_one hQ).mpr
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hq a)
  have hF2 (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) (R : ℝ) (hR : ρ ≤ R)
      (hRj : R ≤ dscale ρ J j) :
      F R ≤ (64 * ρ ^ (-γ)) * R ^ (0 : ℝ) * dscale ρ J j ^ s := by
    have hmesh : 0 < dscale ρ J j := Real.rpow_pos_of_pos hρ _
    let S := univ.filter (fun a => |v a - t| ≤ R)
    have hcount : (((S.filter (fun a => 0 < q a)).image
        (fun a => ⌊v a / dscale ρ J j⌋)).card : ℝ) ≤ 4 := by
      have h := card_floor_image_le (S.filter (fun a => 0 < q a)) v hmesh (lo := t - R) (hi := t + R)
        (fun a ha => by
          have hh := abs_le.mp (mem_filter.mp (mem_filter.mp ha).1).2
          constructor <;> linarith) (by linarith [hρ.trans_le hR])
      apply h.trans
      have heq : ((t + R) - (t - R)) / dscale ρ J j + 2 ≤ 4 ↔
          (t + R) - (t - R) ≤ 2 * dscale ρ J j := by
        constructor
        · intro hh
          exact (div_le_iff₀ hmesh).mp (by linarith)
        · intro hh
          have hh' := (div_le_iff₀ hmesh).mpr hh
          linarith
      apply heq.mpr
      nlinarith
    have hevent := event_mass_of_bin_cap p q hp hq (fun a => ⌊v a / dscale ρ J j⌋) S
      (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (Real.rpow_nonneg hρ.le _) hw) hdom
      (fun a _ ha => hcap j hj hjJ a ha) hcount
    have hevent' : (∑ a ∈ S, q a) ≤
        64 * ρ ^ (s * ((j : ℝ) / J) - γ) * Q := by
      have hh := mul_le_mul_of_nonneg_left hfloor
        (show 0 ≤ 8 * ρ ^ (s * ((j : ℝ) / J) - γ) by positivity)
      nlinarith only [hevent, hh]
    apply (div_le_iff₀ hQ).mpr
    rw [Real.rpow_zero, mul_one]
    convert hevent' using 1
    rw [dscale, ← Real.rpow_mul hρ.le,
      show s * ((j : ℝ) / J) - γ = -γ + ((j : ℝ) / J) * s by ring,
      Real.rpow_add hρ]
    dsimp [Q]
    ring
  have hf := frostman_of_profile hρ hρ1 hJ (by omega : 1 ≤ 1) (by omega : 1 ≤ J)
    (le_refl J) (le_refl (0 : ℝ)) hs (by positivity : 0 ≤ 64 * ρ ^ (-γ)) F hF1 hF2 R
    (by rwa [dscale_self hJ]) hR1
  have hlarge : 1 ≤ 64 * ρ ^ (-γ) := by
    have hh : 1 ≤ ρ ^ (-γ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
    linarith
  have hmax : max (ρ ^ (-((0 + s) * ((1 : ℕ) / (J : ℝ)))))
      ((64 * ρ ^ (-γ)) * ρ ^ (-(s / J))) ≤ 64 * ρ ^ (-(γ + s / J)) := by
    have he : (64 * ρ ^ (-γ)) * ρ ^ (-(s / J)) = 64 * ρ ^ (-(γ + s / J)) := by
      rw [mul_assoc, ← Real.rpow_add hρ]
      congr 1
      ring
    rw [← he]
    apply max_le
    · simp only [zero_add, Nat.cast_one, mul_one_div]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hρ.le _) hlarge
    · exact le_rfl
  rw [← sum_div]
  exact hf.trans (by
    simpa only [zero_add] using mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg (hρ.le.trans hR) s))

end Submission.Obl.br3_affine_block_law_closure_rules
