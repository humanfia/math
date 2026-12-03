import Mathlib
import Submission.Obl.br3_abc_uniform_bad_relations.Grid
import Submission.Obl.br3_isotropic_grid_projections.Counting

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open scoped BigOperators
open Submission.Obl.br3_abc_uniform_bad_relations

/-- Number of occupied source cells at a block depth. -/
noncomputable def sourceCount (r : ℕ) (B : Finset ℝ) (k : ℕ) : ℕ := by
  classical
  exact (B.image (scalarGrid r k)).card

/-- The binary logarithmic source profile. -/
noncomputable def sourceProfile (r : ℕ) (B : Finset ℝ) (k : ℕ) : ℝ :=
  Real.logb 2 (sourceCount r B k)

theorem sourceCount_pos (r : ℕ) {B : Finset ℝ} (hB : B.Nonempty) (k : ℕ) :
    0 < sourceCount r B k := by
  classical
  exact Finset.card_pos.mpr (hB.image _)

theorem sourceCount_mono (r : ℕ) (B : Finset ℝ) : Monotone (sourceCount r B) := by
  classical
  intro a b hab
  have hex : ∀ z : ↥(B.image (scalarGrid r a)), ∃ x ∈ B, scalarGrid r a x = z := by
    intro z
    exact Finset.mem_image.mp z.property
  choose rep hrepB hrep using hex
  let F : ↥(B.image (scalarGrid r a)) → ↥(B.image (scalarGrid r b)) := fun z =>
    ⟨scalarGrid r b (rep z), Finset.mem_image.mpr ⟨rep z, hrepB z, rfl⟩⟩
  apply Finset.card_le_card_of_injective (f := F)
  intro z w hzw
  apply Subtype.ext
  have hlabel : scalarGrid r b (rep z) = scalarGrid r b (rep w) := congrArg Subtype.val hzw
  have hcoarse := scalarGrid_nesting r a b hab (rep z) (rep w) hlabel
  simpa only [hrep] using hcoarse

theorem sourceProfile_mono (r : ℕ) {B : Finset ℝ} (hB : B.Nonempty) :
    Monotone (sourceProfile r B) := by
  intro a b hab
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast sourceCount_pos r hB a)
    (by exact_mod_cast sourceCount_mono r B hab)

theorem sourceProfile_heavy {r k : ℕ} {B : Finset ℝ} (hB : B.Nonempty) {β : ℝ}
    (hheavy : (2 : ℝ) ^ (β * r) * sourceCount r B k ≤ sourceCount r B (k + 1)) :
    β * r ≤ sourceProfile r B (k + 1) - sourceProfile r B k := by
  have hN : 0 < (sourceCount r B k : ℝ) := by exact_mod_cast sourceCount_pos r hB k
  have hpow : 0 < (2 : ℝ) ^ (β * r) := by positivity
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos hpow hN) hheavy
  rw [Real.logb_mul hpow.ne' hN.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  change β * r ≤ Real.logb 2 (sourceCount r B (k + 1)) - Real.logb 2 (sourceCount r B k)
  linarith

/-- One source block has at most `2^r` occupied children per occupied cell. -/
theorem sourceCount_succ_le (r : ℕ) (B : Finset ℝ) (k : ℕ) :
    (sourceCount r B (k + 1) : ℝ) ≤ (2 : ℝ) ^ r * sourceCount r B k := by
  classical
  apply Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
    B (scalarGrid r (k + 1)) (scalarGrid r k)
  intro c
  by_cases hE : (B.filter (fun x => scalarGrid r k x = c)).Nonempty
  · obtain ⟨x, hx⟩ := hE
    have hxc := (Finset.mem_filter.mp hx).2
    rw [← hxc]
    exact_mod_cast scalarGrid_branching r k B x
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
    simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    positivity

theorem sourceProfile_succ_le (r : ℕ) {B : Finset ℝ} (hB : B.Nonempty) (k : ℕ) :
    sourceProfile r B (k + 1) - sourceProfile r B k ≤ r := by
  have hN : 0 < (sourceCount r B k : ℝ) := by exact_mod_cast sourceCount_pos r hB k
  have hN' : 0 < (sourceCount r B (k + 1) : ℝ) := by exact_mod_cast sourceCount_pos r hB (k + 1)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hN' (sourceCount_succ_le r B k)
  rw [Real.logb_mul (by positivity) hN.ne', Real.logb_pow] at hlog
  norm_num at hlog
  change Real.logb 2 (sourceCount r B (k + 1)) - Real.logb 2 (sourceCount r B k) ≤ r
  linarith

theorem sourceProfile_increment_le (r : ℕ) {B : Finset ℝ} (hB : B.Nonempty)
    {a b : ℕ} (hab : a ≤ b) :
    sourceProfile r B b - sourceProfile r B a ≤ (r : ℝ) * (b - a) := by
  rw [← Finset.sum_Ico_sub (sourceProfile r B) hab]
  calc
    _ ≤ ∑ _q ∈ Finset.Ico a b, (r : ℝ) :=
      Finset.sum_le_sum (fun q hq => sourceProfile_succ_le r hB q)
    _ = _ := by simp [Nat.cast_sub hab, mul_comm]

end Submission.Obl.br3_regular_rounded_affine_bit_capture
