import Submission.Obl.br3_rw_multiscale_of_expansion.Localization

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- Side length of a block-grid cell. -/
noncomputable def mesh (N k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (N * k)

theorem mesh_pos (N k : ℕ) : 0 < mesh N k := by unfold mesh; positivity

theorem mesh_succ (N k : ℕ) : mesh N k = (2 : ℝ) ^ N * mesh N (k + 1) := by
  unfold mesh
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  field_simp

theorem mesh_mono (N : ℕ) {k l : ℕ} (hkl : k ≤ l) : mesh N l ≤ mesh N k := by
  unfold mesh
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left N hkl))

theorem pow_window_factor (N a b : ℕ) (hab : a ≤ b) :
    (2 : ℝ) ^ (N * b) = (2 : ℝ) ^ (N * a) * (2 : ℝ) ^ (N * (b - a)) := by
  rw [← pow_add, ← Nat.mul_add, show a + (b - a) = b by omega]

theorem mesh_window_factor (N a b : ℕ) (hab : a ≤ b) :
    mesh N b = mesh N a * mesh N (b - a) := by
  simp only [mesh, pow_window_factor N a b hab]
  field_simp

/-- Round a radius in a scale window to the next larger grid mesh. -/
theorem exists_mesh_near (N a b : ℕ) (hab : a ≤ b) (r : ℝ)
    (hlo : mesh N b ≤ r) (hhi : r ≤ mesh N a) :
    ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ r ≤ mesh N k ∧ mesh N k ≤ (2 : ℝ) ^ N * r := by
  classical
  let I := (Icc a b).filter (fun k => r ≤ mesh N k)
  have ha : a ∈ I := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hab⟩, hhi⟩
  have hI : I.Nonempty := ⟨a, ha⟩
  let k := I.max' hI
  have hk : k ∈ I := max'_mem I hI
  obtain ⟨⟨hak, hkb⟩, hrk⟩ := (by simpa only [I, mem_filter, mem_Icc] using hk :
    (a ≤ k ∧ k ≤ b) ∧ r ≤ mesh N k)
  refine ⟨k, hak, hkb, hrk, ?_⟩
  by_cases hlast : k = b
  · rw [hlast]
    have hp : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    exact hlo.trans (le_mul_of_one_le_left ((mesh_pos N b).le.trans hlo) hp)
  · have hnot : k + 1 ∉ I := by
      intro hmem
      have := le_max' I (k + 1) hmem
      change k + 1 ≤ k at this
      omega
    have hnext : mesh N (k + 1) < r := by
      by_contra h
      apply hnot
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, le_of_not_gt h⟩
    rw [mesh_succ N k]
    exact mul_le_mul_of_nonneg_left hnext.le (by positivity)

/-- A lower slope bound for the cumulative profile on an entire window gives
normalized ball bounds inside every parent cell. -/
theorem window_ball_card_le (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane)
    (p : ℕ → ℕ)
    (hpop : ∀ k, k ≤ b → ∀ x ∈ P, (cell P (blockGrid N k) x).card = p k)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hprofile : ∀ k, a ≤ k → k ≤ b →
      (p k : ℝ) ≤ K * (mesh N k / mesh N a) ^ t * p a)
    {x : Plane} (hx : x ∈ P) (z : Plane) {r : ℝ}
    (hrlo : mesh N b ≤ r) (hrhi : r ≤ mesh N a) :
    (((cell P (blockGrid N a) x).filter (fun y => dist y z ≤ r)).card : ℝ) ≤
      (9 * K * ((2 : ℝ) ^ N) ^ t) * (r / mesh N a) ^ t *
        (cell P (blockGrid N a) x).card := by
  classical
  obtain ⟨k, hak, hkb, hrk, hkr⟩ := exists_mesh_near N a b hab r hrlo hrhi
  have hcount : (((cell P (blockGrid N a) x).filter
      (fun y => dist y z ≤ r)).card : ℝ) ≤ 9 * (p k : ℝ) := by
    exact_mod_cast grid_ball_card_le_population N k P (cell P (blockGrid N a) x)
      (cell_subset _ _ _) (p k) (hpop k hkb) z hrk
  have hr : 0 < r := (mesh_pos N b).trans_le hrlo
  have hpow : (mesh N k / mesh N a) ^ t ≤
      ((2 : ℝ) ^ N) ^ t * (r / mesh N a) ^ t := by
    calc
      _ ≤ (((2 : ℝ) ^ N * r) / mesh N a) ^ t :=
        Real.rpow_le_rpow (div_nonneg (mesh_pos N k).le (mesh_pos N a).le)
          (div_le_div_of_nonneg_right hkr (mesh_pos N a).le) ht
      _ = _ := by
        rw [mul_div_assoc, Real.mul_rpow (by positivity)
          (div_nonneg hr.le (mesh_pos N a).le)]
  calc
    _ ≤ 9 * (p k : ℝ) := hcount
    _ ≤ 9 * (K * (mesh N k / mesh N a) ^ t * (p a : ℝ)) :=
      mul_le_mul_of_nonneg_left (hprofile k hak hkb) (by norm_num)
    _ ≤ 9 * (K * (((2 : ℝ) ^ N) ^ t * (r / mesh N a) ^ t) * (p a : ℝ)) := by
      gcongr
    _ = _ := by rw [hpop a hab x hx]; ring

/-- The same bound at all radii above the bottom mesh. -/
theorem window_ball_card_le_all (N a b : ℕ) (hab : a ≤ b) (P : Finset Plane)
    (p : ℕ → ℕ)
    (hpop : ∀ k, k ≤ b → ∀ x ∈ P, (cell P (blockGrid N k) x).card = p k)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hprofile : ∀ k, a ≤ k → k ≤ b →
      (p k : ℝ) ≤ K * (mesh N k / mesh N a) ^ t * p a)
    {x : Plane} (hx : x ∈ P) (z : Plane) {r : ℝ} (hrlo : mesh N b ≤ r) :
    (((cell P (blockGrid N a) x).filter (fun y => dist y z ≤ r)).card : ℝ) ≤
      (9 * K * ((2 : ℝ) ^ N) ^ t) * (r / mesh N a) ^ t *
        (cell P (blockGrid N a) x).card := by
  classical
  by_cases hrhi : r ≤ mesh N a
  · exact window_ball_card_le N a b hab P p hpop ht (zero_le_one.trans hK)
      hprofile hx z hrlo hrhi
  · have hr : mesh N a ≤ r := le_of_not_ge hrhi
    have hratio : 1 ≤ (r / mesh N a) ^ t :=
      Real.one_le_rpow ((one_le_div (mesh_pos N a)).mpr hr) ht
    have hbase : 1 ≤ ((2 : ℝ) ^ N) ^ t :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) ht
    have hconst : 1 ≤ (9 * K * ((2 : ℝ) ^ N) ^ t) * (r / mesh N a) ^ t := by
      calc
        (1 : ℝ) ≤ 9 * K := by linarith
        _ ≤ (9 * K) * ((2 : ℝ) ^ N) ^ t :=
          le_mul_of_one_le_right (by positivity) hbase
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hratio
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hconst)

end Submission.Obl.br3_rw_multiscale_of_expansion
