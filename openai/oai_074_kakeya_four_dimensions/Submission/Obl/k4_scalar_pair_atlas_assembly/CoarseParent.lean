import Submission.Obl.k4_scalar_pair_atlas_assembly.Dyadic
set_option autoImplicit false
namespace Submission.Obl.k4_scalar_pair_atlas_assembly
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split

/-- The unique coarse dyadic block containing a given fine block. -/
def coarseParent {t T : ℕ} (ht : t ≤ T) (j : Fin (2 ^ T)) : Fin (2 ^ t) :=
  ⟨j.val / 2 ^ (T-t), by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (T-t))).mpr
    simpa only [← pow_split ht] using j.isLt⟩

lemma coarseParent_decomposition {t T : ℕ} (ht : t ≤ T) (j : Fin (2 ^ T)) :
    j = child ht (coarseParent ht j)
      ⟨j.val % 2 ^ (T-t), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  apply Fin.ext
  dsimp [child, coarseParent]
  simpa only [Nat.mul_comm] using (Nat.div_add_mod j.val (2 ^ (T-t))).symm

lemma coarseParent_contains {t T : ℕ} (ht : t ≤ T) (j : Fin (2 ^ T)) :
    I T j ⊆ I t (coarseParent ht j) := by
  have h := child_interval_subset ht (coarseParent ht j)
    ⟨j.val % 2 ^ (T-t), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  rw [← coarseParent_decomposition ht j] at h
  exact h

lemma coarseParent_eq_of_subset {t T : ℕ} (ht : t ≤ T) (j : Fin (2 ^ T))
    (b : Fin (2 ^ t)) (h : I T j ⊆ I t b) : coarseParent ht j = b :=
  coarse_unique j _ _ (coarseParent_contains ht j) h

end Submission.Obl.k4_scalar_pair_atlas_assembly
