import Submission.Obl.iharm_propagation_finite_laws.GlobalBudget
import Submission.Obl.iharm_propagation_finite_laws.Cutoffs
import Submission.Obl.iharm_propagation_finite_laws.Meshes

namespace Submission.Obl.iharm_propagation_finite_laws

open WalkTools Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable section

def meshState (m N : ℕ) (R : ℝ) (qp qm : ℝ → E × ℝ → E) : List Bool → E × ℤ :=
  StoppedWalk.run (mesh m N) R (lowerLevel m) (16 * startLevel m N)
    (qp (mesh m N)) (qm (mesh m N)) (0, startLevel m N)

def meshEnergy (m N : ℕ) (R : ℝ) (qp qm q0 : ℝ → E × ℝ → E) : List Bool → ℝ :=
  StoppedWalk.energy (mesh m N) R (lowerLevel m) (16 * startLevel m N)
    (qp (mesh m N)) (qm (mesh m N)) (q0 (mesh m N)) (0, startLevel m N)

structure GlobalSetup (H : ℝ) (J : ℝ → E × ℝ → ℝ) (qp qm q0 : ℝ → E × ℝ → E) where
  R : ℝ
  D : ℝ
  offset : ℕ
  radius : 2 ≤ R
  budget_nonneg : 0 ≤ D
  start : ∀ N, H - 1 ≤ J (mesh offset N) (0, 1)
  short : ∀ N s, StoppedWalk.live (lowerLevel offset) (16 * startLevel offset N) R s →
    mesh offset N * ‖qp (mesh offset N) (StoppedWalk.point (mesh offset N) s)‖ ≤ 1 ∧
    mesh offset N * ‖qm (mesh offset N) (StoppedWalk.point (mesh offset N) s)‖ ≤ 1
  energy : ∀ N n, FairWalk.reward (List.cons true) (List.cons false) n
    (meshEnergy offset N R qp qm q0) [] ≤ D
  success : ∀ (N n : ℕ), 2048 ≤ (mesh offset N) ^ 2 * (n : ℝ) → (5 / 8 : ℝ) ≤
    FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => if (meshState offset N R qp qm h).2 = lowerLevel offset then 1 else 0) []

theorem exists_global_setup {c H Cq CU : ℝ} {J : ℝ → E × ℝ → ℝ}
    {qp qm q0 : ℝ → E × ℝ → E} (hc : 0 < c)
    (hJ : ∀ ε, 0 < ε → ∀ z, ε < z.2 →
      J ε z + c * (‖qp ε z - q0 ε z‖ ^ 2 + ‖qm ε z - q0 ε z‖ ^ 2) ≤
      (J ε (z.1 + ε • qp ε z, z.2 + ε) + J ε (z.1 - ε • qm ε z, z.2 - ε)) / 2)
    (hlim : Tendsto (fun ε => J ε (0, 1)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 H))
    (hupper : ∀ B, 2 ≤ B → ∀ ε, 0 < ε → ε ≤ 1 → ∀ z,
      ‖z.1‖ ≤ B → 0 < z.2 → z.2 ≤ B → J ε z ≤ CU * (1 + Real.log B) ^ 4)
    (hvel : ∀ B, 2 ≤ B → ∀ ε, 0 < ε → ε ≤ 1 → ∀ z,
      ε < z.2 → z.2 ≤ B → ‖z.1‖ ≤ B →
      ‖q0 ε z‖ ≤ Cq * ((1 + Real.log B) ^ 2 + |Real.log z.2|))
    (hsmall : ∀ B, ∃ δ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ z,
      ‖z.1‖ ≤ B → 0 < z.2 → z.2 ≤ B →
      ε * ‖qp ε z‖ ≤ 1 ∧ ε * ‖qm ε z‖ ≤ 1) :
    Nonempty (GlobalSetup H J qp qm q0) := by
  classical
  let a := |CU| / c
  let b := (|H| + 1) / c
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨R, hR, hcut⟩ := exists_cutoff Cq a b ha hb
  let B := R + 18
  let D := a * (1 + Real.log B) ^ 4 + b
  have hR0 : 0 < R := by linarith
  have hB : 2 ≤ B := by dsimp [B]; linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨δ, hδ, hδshort⟩ := hsmall B
  obtain ⟨m, hm⟩ := choose_mesh_offset hδ hlim
  have hgrid : ∀ N, lowerLevel m ≤ startLevel m N ∧
      startLevel m N ≤ 16 * startLevel m N ∧
      ((16 * startLevel m N : ℤ) : ℝ) * mesh m N = 16 := by
    intro N
    have hq0 : (0 : ℤ) < startLevel m N := by dsimp [startLevel]; positivity
    refine ⟨?_, by omega, ?_⟩
    · dsimp [lowerLevel, startLevel]
      apply pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
      omega
    · push_cast
      rw [mul_assoc, startLevel_mesh]
      ring
  have htime : ∀ (N : ℕ) (s : E × ℤ), StoppedWalk.live (lowerLevel m) (16 * startLevel m N) R s →
      mesh m N < (StoppedWalk.point (mesh m N) s).2 ∧
      (StoppedWalk.point (mesh m N) s).2 ≤ 16 := by
    intro N s hs
    have hk : (1 : ℤ) < s.2 := by have hh := lowerLevel_ge_four m; have hh' := hs.1; omega
    constructor
    · simpa only [StoppedWalk.point, one_mul] using
        mul_lt_mul_of_pos_right (by exact_mod_cast hk : (1 : ℝ) < s.2) (mesh_pos m N)
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.2.1.le) (mesh_pos m N).le).trans_eq
        (hgrid N).2.2
  have hshort : ∀ N s, StoppedWalk.live (lowerLevel m) (16 * startLevel m N) R s →
      mesh m N * ‖qp (mesh m N) (StoppedWalk.point (mesh m N) s)‖ ≤ 1 ∧
      mesh m N * ‖qm (mesh m N) (StoppedWalk.point (mesh m N) s)‖ ≤ 1 := by
    intro N s hs
    exact hδshort _ (mesh_pos m N) (hm N).1 _
      (hs.2.2.le.trans (by dsimp [B]; linarith))
      ((mesh_pos m N).trans (htime N s hs).1)
      ((htime N s hs).2.trans (by dsimp [B]; linarith))
  have hdrift : ∀ N s, StoppedWalk.live (lowerLevel m) (16 * startLevel m N) R s →
      J (mesh m N) (StoppedWalk.point (mesh m N) s) + c *
        (‖qp (mesh m N) (StoppedWalk.point (mesh m N) s) -
            q0 (mesh m N) (StoppedWalk.point (mesh m N) s)‖ ^ 2 +
          ‖qm (mesh m N) (StoppedWalk.point (mesh m N) s) -
            q0 (mesh m N) (StoppedWalk.point (mesh m N) s)‖ ^ 2) ≤
      (J (mesh m N) ((StoppedWalk.point (mesh m N) s).1 +
          mesh m N • qp (mesh m N) (StoppedWalk.point (mesh m N) s),
          (StoppedWalk.point (mesh m N) s).2 + mesh m N) +
        J (mesh m N) ((StoppedWalk.point (mesh m N) s).1 -
          mesh m N • qm (mesh m N) (StoppedWalk.point (mesh m N) s),
          (StoppedWalk.point (mesh m N) s).2 - mesh m N)) / 2 := by
    intro N s hs
    exact hJ _ (mesh_pos m N) _ (htime N s hs).1
  have hUD : |CU| * (1 + Real.log B) ^ 4 - H + 1 ≤ c * D := by
    have he : c * D = |CU| * (1 + Real.log B) ^ 4 + |H| + 1 := by
      dsimp [D, a, b]
      field_simp
      ring
    rw [he]
    linarith [neg_abs_le H]
  have hbudgets : ∀ (N n : ℕ),
      FairWalk.reward (List.cons true) (List.cons false) n (meshEnergy m N R qp qm q0) [] ≤ D ∧
      (2048 ≤ (mesh m N) ^ 2 * (n : ℝ) → (5 / 8 : ℝ) ≤
        FairWalk.mean (List.cons true) (List.cons false) n
          (fun h => if (meshState m N R qp qm h).2 = lowerLevel m then 1 else 0) []) := by
    intro N n
    apply stopped_all_budgets (mesh_pos m N) (mesh_le_one m N) hR0 hc
      (by have hh := lowerLevel_ge_four m; omega) (hgrid N).1 (hgrid N).2.1
      (startLevel_mesh m N) (hgrid N).2.2 (hshort N) (hdrift N) _ (hm N).2 hUD _ hcut n
    · intro h
      have hs₀ : lowerLevel m ≤ ((0, startLevel m N) : E × ℤ).2 ∧
          ((0, startLevel m N) : E × ℤ).2 ≤ 16 * startLevel m N ∧
          ‖((0, startLevel m N) : E × ℤ).1‖ ≤ R + 1 :=
        ⟨(hgrid N).1, (hgrid N).2.1, by simpa using (by linarith : (0 : ℝ) ≤ R + 1)⟩
      have hs := StoppedWalk.run_bounds (mesh_pos m N).le hs₀ (hshort N) h
      apply le_trans (hupper B hB _ (mesh_pos m N) (mesh_le_one m N) _
        (hs.2.2.trans (by dsimp [B]; linarith)) _ _) _
      · have hk : (0 : ℤ) < (meshState m N R qp qm h).2 := by
          have hh := lowerLevel_ge_four m
          have hh' := hs.1
          dsimp [meshState]
          omega
        exact mul_pos (by exact_mod_cast hk) (mesh_pos m N)
      · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.2.1) (mesh_pos m N).le).trans
          ((hgrid N).2.2.le.trans (by dsimp [B]; linarith))
      · exact mul_le_mul_of_nonneg_right (le_abs_self CU) (by positivity)
    · intro h hs
      exact hvel B hB _ (mesh_pos m N) (mesh_le_one m N) _
        (htime N _ hs).1 ((htime N _ hs).2.trans (by dsimp [B]; linarith))
        (hs.2.2.le.trans (by dsimp [B]; linarith))
  exact ⟨⟨R, D, m, hR, hD, fun N => (hm N).2, hshort,
    fun N n => (hbudgets N n).1, fun N n => (hbudgets N n).2⟩⟩

end
end Submission.Obl.iharm_propagation_finite_laws
