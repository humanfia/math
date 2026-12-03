import Submission.Obl.br3_rw_multiscale_of_expansion.WindowNonconcentration
import Submission.Obl.br3_rw_multiscale_of_expansion.LogProfiles
import Submission.Obl.br3_rw_multiscale_of_expansion.Pliss

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped BigOperators

section Partitions

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

theorem ExactProfile.interval_mul_population {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) {a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) :
    (∏ j ∈ Ico a b, h.branching j) * h.population b = h.population a := by
  rw [h.population_eq_prod hbn, h.population_eq_prod (hab.trans hbn)]
  exact prod_Ico_consecutive h.branching hab hbn

theorem ExactProfile.log_population_ratio {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) {a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) :
    Real.log (h.population a : ℝ) - Real.log (h.population b : ℝ) =
      ∑ j ∈ Ico a b, Real.log (h.branching j : ℝ) := by
  have hb j (hj : j ∈ Ico a b) : (h.branching j : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (h.branching_pos j ((mem_Ico.mp hj).2.trans_le hbn)))
  have heq : (∏ j ∈ Ico a b, (h.branching j : ℝ)) * h.population b = h.population a := by
    exact_mod_cast h.interval_mul_population hab hbn
  have hlog := congrArg Real.log heq
  rw [Real.log_mul (prod_ne_zero_iff.mpr hb)
      (ne_of_gt (Nat.cast_pos.mpr (h.population_pos b hbn))), Real.log_prod hb] at hlog
  linarith

theorem ExactProfile.log_total {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) (hne : P.Nonempty) :
    Real.log (P.card : ℝ) = Real.log (h.roots : ℝ) +
      ∑ j ∈ range n, Real.log (h.branching j : ℝ) := by
  obtain ⟨x, hx⟩ := hne
  have hcard := card_eq_cells_mul_population P (q n) x hx (by
    intro y hy
    rw [h.cell_card n le_rfl y hy, h.cell_card n le_rfl x hx])
  rw [h.cell_card n le_rfl x hx, h.terminal, mul_one] at hcard
  rw [hcard]
  exact h.log_cells ⟨x, hx⟩ le_rfl

/-- The global normalized ball bound supplies the total branching lower bound. -/
theorem ExactProfile.log_total_lower {n B R : ℕ} {P : Finset X}
    [PseudoMetricSpace X] {q : ℕ → X → Y} (h : ExactProfile n B R P q)
    {ρ d η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hne : P.Nonempty)
    (hnc : Submission.Lib.BR3Incidence.Nonconcentrated ρ d (ρ ^ (-η)) P) :
    (d - η) * Real.log (1 / ρ) - Real.log (R : ℝ) ≤
      ∑ j ∈ range n, Real.log (h.branching j : ℝ) := by
  have hcard := hnc.card_lower hρ hρ1 hne
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hρ (η - d)) hcard
  rw [Real.log_rpow hρ, h.log_total hne] at hlog
  have hroot := Real.log_le_log (Nat.cast_pos.mpr h.roots_pos) (Nat.cast_le.mpr h.roots_le)
  rw [one_div, Real.log_inv]
  nlinarith

end Partitions

theorem log_mesh (N k : ℕ) : Real.log (mesh N k) = -((N : ℝ) * k) * Real.log 2 := by
  rw [mesh, one_div, Real.log_inv, Real.log_pow]
  push_cast
  ring

theorem log_separation_lower (N n : ℕ) (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ)
    (hprev : ρ / 4 < mesh N (n - 1)) :
    (N : ℝ) * Real.log 2 * n - ((N : ℝ) * Real.log 2 + Real.log 4) ≤
      Real.log (1 / ρ) := by
  have hlog := Real.log_le_log (by positivity : 0 < ρ / 4) hprev.le
  rw [Real.log_div hρ.ne' (by norm_num), log_mesh,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hlog
  rw [one_div, Real.log_inv]
  nlinarith

theorem log_mesh_ratio (N a b : ℕ) (hab : a ≤ b) :
    Real.log (mesh N b / mesh N a) = -((N : ℝ) * (b - a : ℕ)) * Real.log 2 := by
  have hratio : mesh N b / mesh N a = mesh N (b - a) := by
    rw [mesh_window_factor N a b hab]
    field_simp [ne_of_gt (mesh_pos N a)]
  rw [hratio, mesh, one_div, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- Superlinearity of the logarithmic branching sums is exactly a Frostman
population-ratio bound on the corresponding grid window. -/
theorem ExactProfile.population_ratio_of_superlinear {N n R : ℕ} {P : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N)) {a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) (t : ℝ)
    (hsuper : (t * N * Real.log 2) * (b - a : ℕ) ≤
      ∑ j ∈ Ico a b, Real.log (h.branching j : ℝ)) :
    (h.population b : ℝ) ≤ (mesh N b / mesh N a) ^ t * h.population a := by
  have hpa : (0 : ℝ) < h.population a := Nat.cast_pos.mpr (h.population_pos a (hab.trans hbn))
  have hpb : (0 : ℝ) < h.population b := Nat.cast_pos.mpr (h.population_pos b hbn)
  have hbase : 0 < mesh N b / mesh N a := div_pos (mesh_pos N b) (mesh_pos N a)
  apply (Real.log_le_log_iff hpb (mul_pos (Real.rpow_pos_of_pos hbase _) hpa)).mp
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hbase _)) hpa.ne',
    Real.log_rpow hbase, log_mesh_ratio N a b hab]
  rw [← h.log_population_ratio hab hbn] at hsuper
  nlinarith

/-- A finite regular profile has a suffix with a uniform local slope. The total
excess above that slope controls the length of the suffix. -/
theorem ExactProfile.exists_superlinear_window {N n R : ℕ} {P : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N)) (t : ℝ) :
    ∃ a : ℕ, a ≤ n ∧
      (∀ j, a ≤ j → j ≤ n →
        (h.population j : ℝ) ≤ (mesh N j / mesh N a) ^ t * h.population a) ∧
      (∑ j ∈ range n, Real.log (h.branching j : ℝ)) - (t * N * Real.log 2) * n ≤
        ((2 - t) * N * Real.log 2) * (n - a : ℕ) := by
  obtain ⟨a, han, hsuper, hlength⟩ := exists_superlinear_suffix
    (fun j => Real.log (h.branching j : ℝ)) n (2 * N * Real.log 2)
      (t * N * Real.log 2) (fun j hj => h.grid_log_branching_le hj)
  refine ⟨a, han, ?_, ?_⟩
  · intro j haj hjn
    exact h.population_ratio_of_superlinear haj hjn t (hsuper j haj hjn)
  · convert hlength using 1; ring

/-- The extracted suffix supplies separated normalized sets with a common
Frostman constant in every occupied parent cell. -/
theorem ExactProfile.exists_nonconcentrated_window {N n R : ℕ} {P : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ a : ℕ, a ≤ n ∧
      (∀ x ∈ P, Submission.Lib.BR3Incidence.Nonconcentrated (mesh N (n - a)) t
        (9 * (4 * (2 : ℝ) ^ N) ^ t) (windowPoints N a n P x)) ∧
      (∑ j ∈ range n, Real.log (h.branching j : ℝ)) - (t * N * Real.log 2) * n ≤
        ((2 - t) * N * Real.log 2) * (n - a : ℕ) := by
  obtain ⟨a, han, hprofile, hlength⟩ := h.exists_superlinear_window t
  refine ⟨a, han, ?_, hlength⟩
  intro x hx
  simpa only [mul_one] using windowPoints_nonconcentrated N a n han P h.population
    h.cell_card ht (le_refl 1) (by simpa only [one_mul] using hprofile) hx

/-- With the global input bounds, the extracted window has a quantitative
length bound. The input loss is independent of the block length `N`; only the
additive constant on the left depends on `N`. -/
theorem ExactProfile.exists_long_nonconcentrated_window {N n R : ℕ} {P : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    (hn : 0 < n) {ρ d η t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hne : P.Nonempty) (hηd : η ≤ d) (ht : 0 ≤ t)
    (hprev : ρ / 4 < mesh N (n - 1))
    (hnc : Submission.Lib.BR3Incidence.Nonconcentrated ρ d (ρ ^ (-η)) P) :
    ∃ a : ℕ, a ≤ n ∧
      (∀ x ∈ P, Submission.Lib.BR3Incidence.Nonconcentrated (mesh N (n - a)) t
        (9 * (4 * (2 : ℝ) ^ N) ^ t) (windowPoints N a n P x)) ∧
      (d - η - t) * N * Real.log 2 * n -
          ((d - η) * ((N : ℝ) * Real.log 2 + Real.log 4) + Real.log (R : ℝ)) ≤
        ((2 - t) * N * Real.log 2) * (n - a : ℕ) := by
  obtain ⟨a, han, hncwin, hlength⟩ := h.exists_nonconcentrated_window ht
  have htotal := h.log_total_lower hρ hρ1 hne hnc
  have hscale := mul_le_mul_of_nonneg_left (log_separation_lower N n hn hρ hprev)
    (sub_nonneg.mpr hηd)
  refine ⟨a, han, hncwin, ?_⟩
  nlinarith

/-- Uniform input loss and a uniform positive proportion of scales can be
chosen before the block length. Only the minimum required depth depends on
the block length. This is a profile statement, with no incidence hypothesis. -/
theorem exists_uniform_profile_window (d t : ℝ) (ht : 0 ≤ t) (htd : t < d) (hd2 : d ≤ 2) :
    ∃ η θ : ℝ, 0 < η ∧ 0 < θ ∧ ∀ N : ℕ, 0 < N → ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → 0 < n → ∀ (P : Finset Plane)
        (h : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N)),
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → P.Nonempty →
        ρ / 4 < mesh N (n - 1) →
        Submission.Lib.BR3Incidence.Nonconcentrated ρ d (ρ ^ (-η)) P →
        ∃ a : ℕ, a ≤ n ∧ θ * n ≤ (n - a : ℕ) ∧
          ∀ x ∈ P, Submission.Lib.BR3Incidence.Nonconcentrated (mesh N (n - a)) t
            (9 * (4 * (2 : ℝ) ^ N) ^ t) (windowPoints N a n P x) := by
  let η := (d - t) / 4
  let θ := (d - t) / (2 * (2 - t))
  have hgap : 0 < d - t := sub_pos.mpr htd
  have ht2 : 0 < 2 - t := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hηd : η ≤ d := by dsimp [η]; linarith
  refine ⟨η, θ, hη, hθ, ?_⟩
  intro N hN
  let A : ℝ := N * Real.log 2
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  let C : ℝ := (d - η) * (A + Real.log 4) + Real.log 9
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (4 * C / ((d - t) * A))
  refine ⟨n₀, ?_⟩
  intro n hn hnpos P h ρ hρ hρ1 hne hprev hnc
  have hdepth : 4 * C / ((d - t) * A) ≤ (n : ℝ) :=
    hn₀.le.trans (Nat.cast_le.mpr hn)
  have hconstant : C ≤ (d - t) * A * n / 4 := by
    have hh := (div_le_iff₀ (mul_pos hgap hA)).mp hdepth
    nlinarith
  obtain ⟨a, han, hncwin, hlength⟩ :=
    h.exists_long_nonconcentrated_window hnpos hρ hρ1 hne hηd ht hprev hnc
  have hlen : (d - t) / 2 * A * n ≤ (2 - t) * A * (n - a : ℕ) := by
    change (d - η - t) * N * Real.log 2 * n - C ≤ _ at hlength
    dsimp only [A, η] at hconstant ⊢
    dsimp only [η] at hlength
    nlinarith
  have hcancel : (d - t) / 2 * n ≤ (2 - t) * (n - a : ℕ) := by
    apply (mul_le_mul_iff_right₀ hA).mp
    convert hlen using 1 <;> ring
  refine ⟨a, han, ?_, hncwin⟩
  have hquot : ((d - t) / 2 * n) / (2 - t) ≤ (n - a : ℕ) :=
    (div_le_iff₀ ht2).mpr (by simpa only [mul_comm] using hcancel)
  convert hquot using 1
  dsimp [θ]
  field_simp

end Submission.Obl.br3_rw_multiscale_of_expansion
