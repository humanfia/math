import Submission.Obl.br3_affine_block_law_closure_rules.PhysicalPairs
import Submission.Obl.br3_affine_block_law_closure_rules.TiedInterface
import Submission.Obl.br3_affine_block_law_closure_rules.BinProduct

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

theorem frame_group_product (hρ : 0 < ρ) (k : Fin D.M) (hk : 0 < D.ν k)
    (t : Fin 3 → Fin 4 → ℤ) :
    fiberIn (D.frameLaw k) univ (D.groupBins k) t ≤ ρ ^ (-κ) *
      ∏ i, fiberIn (D.frameLaw k) univ (fun a => D.groupBins k a i) (t i) := by
  have h := D.groupBins_product k hk hρ t
  simp only [Fin.prod_univ_three, fiberIn] at h ⊢
  simp only [GroupedBlockLaw.frameLaw, ← sum_div]
  convert div_le_div_of_nonneg_right h (pow_pos hk 3).le using 1 <;>
    field_simp [hk.ne'] <;> ring

theorem frame_x_cap (k : Fin D.M) (hk : 0 < D.ν k) (t R : ℝ) (hR : ρ ≤ R) :
    ∑ a ∈ univ.filter (fun a => |D.o a k 0 - t| ≤ R), D.frameLaw k a ≤ ρ ^ (-κ) * R ^ x := by
  simp only [GroupedBlockLaw.frameLaw, ← sum_div]
  exact (div_le_iff₀ hk).mpr (D.x_cap k hk t R hR)

theorem frame_u_cap (k : Fin D.M) (hk : 0 < D.ν k) (t₁ t₂ R : ℝ) (hR : ρ ≤ R) :
    ∑ a ∈ univ.filter (fun a => |D.o a k 1 - t₁| ≤ R ∧ |D.o a k 2 - t₂| ≤ R), D.frameLaw k a ≤
      ρ ^ (-κ) * R ^ q := by
  simp only [GroupedBlockLaw.frameLaw, ← sum_div]
  exact (div_le_iff₀ hk).mpr (D.u_cap k hk t₁ t₂ R hR)

theorem frame_z_cap (k : Fin D.M) (hk : 0 < D.ν k) (t R : ℝ) (hR : ρ ≤ R) :
    ∑ a ∈ univ.filter (fun a => |D.o a k 3 - t| ≤ R), D.frameLaw k a ≤ ρ ^ (-κ) * R ^ z := by
  simp only [GroupedBlockLaw.frameLaw, ← sum_div]
  exact (div_le_iff₀ hk).mpr (D.z_cap k hk t R hR)

noncomputable def gridCoord (k : Fin D.M) (j : Fin 4) (a : Fin D.N) : ℝ :=
  ρ * (⌊D.o a k j / ρ⌋ : ℝ)

theorem gridCoord_close (hρ : 0 < ρ) (k : Fin D.M) (j : Fin 4) (a : Fin D.N) :
    |D.gridCoord k j a - D.o a k j| ≤ ρ := by
  have h := abs_sub_bin_le hρ (D.o a k j)
  simpa only [gridCoord, bin, mul_comm ρ, abs_sub_comm] using h

theorem gridCoord_bound (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (k : Fin D.M) (j : Fin 4) (a : Fin D.N) : |D.gridCoord k j a| ≤ 1 := by
  have h := abs_add_le (D.gridCoord k j a - D.o a k j) (D.o a k j)
  rw [sub_add_cancel] at h
  linarith [D.gridCoord_close hρ k j a, D.abs_o_le_half a k j]

theorem grid_u_cap (hρ : 0 < ρ) (hq2 : q ≤ 2) (k : Fin D.M) (hk : 0 < D.ν k)
    (t₁ t₂ R : ℝ) (hR : ρ ≤ R) :
    ∑ a ∈ univ.filter (fun a => |D.gridCoord k 1 a - t₁| ≤ R ∧ |D.gridCoord k 2 a - t₂| ≤ R),
      D.frameLaw k a ≤ (4 * ρ ^ (-κ)) * R ^ q := by
  have hR0 : 0 < R := hρ.trans_le hR
  have hsub : univ.filter (fun a => |D.gridCoord k 1 a - t₁| ≤ R ∧ |D.gridCoord k 2 a - t₂| ≤ R) ⊆
      univ.filter (fun a => |D.o a k 1 - t₁| ≤ 2 * R ∧ |D.o a k 2 - t₂| ≤ 2 * R) := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp ha).2
    apply mem_filter.mpr ⟨mem_univ a, ?_⟩
    have h₁' := abs_sub_le (D.o a k 1) (D.gridCoord k 1 a) t₁
    have h₂' := abs_sub_le (D.o a k 2) (D.gridCoord k 2 a) t₂
    have hc₁ : |D.o a k 1 - D.gridCoord k 1 a| ≤ ρ := by
      simpa only [abs_sub_comm] using D.gridCoord_close hρ k 1 a
    have hc₂ : |D.o a k 2 - D.gridCoord k 2 a| ≤ ρ := by
      simpa only [abs_sub_comm] using D.gridCoord_close hρ k 2 a
    exact ⟨h₁'.trans (by linarith), h₂'.trans (by linarith)⟩
  have h := (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => D.frameLaw_nonneg k a)).trans
    (D.frame_u_cap k hk t₁ t₂ (2 * R) (by linarith))
  apply h.trans
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR0.le]
  have htwo : (2 : ℝ) ^ q ≤ 4 := by
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq2
    norm_num at ht ⊢
    exact ht
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwo
    (Real.rpow_nonneg hρ.le (-κ))) (Real.rpow_nonneg hR0.le q)
  nlinarith only [hc]

theorem group_one_grid_eq {k : Fin D.M} {a b : Fin D.N}
    (h : D.groupBins k a 1 = D.groupBins k b 1) :
    D.gridCoord k 1 a = D.gridCoord k 1 b ∧ D.gridCoord k 2 a = D.gridCoord k 2 b := by
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp only [GroupedBlockLaw.groupBins, tiedGroups, Fin.isValue, ite_true] at h₁ h₂
  exact ⟨congrArg (fun t : ℤ => ρ * (t : ℝ)) h₁, congrArg (fun t : ℤ => ρ * (t : ℝ)) h₂⟩

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
