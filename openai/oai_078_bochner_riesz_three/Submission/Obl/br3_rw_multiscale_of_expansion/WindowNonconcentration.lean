import Submission.Obl.br3_rw_multiscale_of_expansion.WindowGeometry

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Population-ratio bounds on a window give the usual normalized ball bounds
for its canonically separated set of occupied fine cells. -/
theorem windowPoints_nonconcentrated (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane)
    (p : ℕ → ℕ)
    (hpop : ∀ k, k ≤ b → ∀ x ∈ P, (cell P (blockGrid N k) x).card = p k)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hprofile : ∀ k, a ≤ k → k ≤ b →
      (p k : ℝ) ≤ K * (mesh N k / mesh N a) ^ t * p a)
    {x : Plane} (hx : x ∈ P) :
    Submission.Lib.BR3Incidence.Nonconcentrated (mesh N (b - a)) t
      (9 * K * (4 * (2 : ℝ) ^ N) ^ t) (windowPoints N a b P x) := by
  classical
  intro z r hr _
  have hr0 : 0 < r := (mesh_pos N (b - a)).trans_le hr
  have hp : 0 < p b := by
    rw [← hpop b le_rfl x hx]
    exact card_pos.mpr (cell_nonempty hx)
  have hpR : (0 : ℝ) < p b := Nat.cast_pos.mpr hp
  have hscale : mesh N b ≤ 4 * mesh N a * r := by
    rw [mesh_window_factor N a b hab]
    have h1 := mul_le_mul_of_nonneg_left hr (mesh_pos N a).le
    nlinarith [mul_pos (mesh_pos N a) hr0]
  have hcount := window_ball_card_le_all N a b hab P p hpop ht hK hprofile hx
    (unzoom N a x z) hscale
  have hsub : (cell P (blockGrid N a) x).filter
      (fun y => dist (windowPoint N a b x y) z ≤ r) ⊆
        (cell P (blockGrid N a) x).filter
          (fun y => dist y (unzoom N a x z) ≤ 4 * mesh N a * r) := by
    intro y hy
    obtain ⟨hy, hyz⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, windowPoint_ball_preimage N a b hab x y z hr hyz⟩
  have heq := windowPoints_filter_card_mul_population N a b hab P hx (p b)
    (hpop b le_rfl) (fun y => dist y z ≤ r)
  have htotal := windowPoints_card_mul_population N a b hab P hx (p b) (hpop b le_rfl)
  have hall : (((windowPoints N a b P x).filter (fun y => dist y z ≤ r)).card : ℝ) *
      (p b : ℝ) ≤
        (9 * K * ((2 : ℝ) ^ N) ^ t) * ((4 * mesh N a * r) / mesh N a) ^ t *
          ((windowPoints N a b P x).card * (p b : ℝ)) := by
    calc
      _ = (((cell P (blockGrid N a) x).filter
          (fun y => dist (windowPoint N a b x y) z ≤ r)).card : ℝ) := by
        exact_mod_cast heq
      _ ≤ (((cell P (blockGrid N a) x).filter
          (fun y => dist y (unzoom N a x z) ≤ 4 * mesh N a * r)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ _ := by
        have htotalR : ((cell P (blockGrid N a) x).card : ℝ) =
            ((windowPoints N a b P x).card : ℝ) * p b := by exact_mod_cast htotal.symm
        rwa [htotalR] at hcount
  have hratio : (4 * mesh N a * r) / mesh N a = 4 * r := by
    field_simp [ne_of_gt (mesh_pos N a)]
  rw [hratio, Real.mul_rpow (by norm_num) hr0.le] at hall
  have hfactor : (9 * K * ((2 : ℝ) ^ N) ^ t) * ((4 : ℝ) ^ t * r ^ t) =
      (9 * K * (4 * (2 : ℝ) ^ N) ^ t) * r ^ t := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    ring
  rw [hfactor] at hall
  exact (mul_le_mul_iff_left₀ hpR).mp (by simpa only [mul_assoc] using hall)

end Submission.Obl.br3_rw_multiscale_of_expansion
