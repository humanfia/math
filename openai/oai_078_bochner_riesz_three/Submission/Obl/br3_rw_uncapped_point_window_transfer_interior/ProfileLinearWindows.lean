/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/ProfileLinearWindows.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.LinearWindows
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.SuperlinearPartition
import Submission.Obl.br3_rw_multiscale_of_expansion.ProfileWindows
import Submission.Lib.BR3ABCEnergy

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (ExactProfile cells mesh mesh_pos log_mesh log_mesh_ratio)
open scoped BigOperators

/-- Actual occupied point counts, in units of one grid block. Root counts are
included, so differences are exact relative window counts. -/
noncomputable def gridLogProfile (N : ℕ) (P : Finset Plane) (k : ℕ) : ℝ :=
  Real.log ((P.image (blockGrid N k)).card : ℝ) / ((N : ℝ) * Real.log 2)

theorem gridLogProfile_interval {N n R : ℕ} {P : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N)) (hne : P.Nonempty)
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    gridLogProfile N P b - gridLogProfile N P a =
      (∑ j ∈ Ico a b, Real.log (h.branching j : ℝ)) / ((N : ℝ) * Real.log 2) := by
  have hb := h.log_cells hne hbn
  have ha := h.log_cells hne (hab.trans hbn)
  simp only [cells] at hb ha
  dsimp [gridLogProfile]
  rw [← sub_div, hb, ha]
  congr 1
  have hs := sum_range_add_sum_Ico (fun j => Real.log (h.branching j : ℝ)) hab
  linarith only [hs]

/-- Exact regularity gives an honest Lipschitz constant two, with no root
error and no dependence on the block length. -/
theorem gridLogProfile_lipschitz {N n R : ℕ} {P : Finset Plane} (hN : 0 < N)
    (h : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N)) (hne : P.Nonempty) :
    ∀ a b : ℕ, a ≤ b → b ≤ n →
      |gridLogProfile N P b - gridLogProfile N P a| ≤ 2 * ((b : ℝ) - a) := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  intro a b hab hbn
  rw [gridLogProfile_interval h hne hab hbn, abs_div, abs_of_pos hA,
    abs_of_nonneg (sum_nonneg (fun j hj => h.log_branching_nonneg ((mem_Ico.mp hj).2.trans_le hbn)))]
  apply (div_le_iff₀ hA).mpr
  have hs := sum_le_sum (s := Ico a b) (fun j hj =>
    h.grid_log_branching_le ((mem_Ico.mp hj).2.trans_le hbn))
  simp only [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab] at hs
  nlinarith only [hs]

/-- Upper prefixes of a controlled logarithmic window, with the actual
occupied root population retained. -/
theorem ChordControlled.occupied_power_bound {N : ℕ} {P : Finset Plane}
    (hN : 0 < N) (hne : P.Nonempty) {ε : ℝ} {a b j : ℕ} (hab : a < b)
    (h : ChordControlled (gridLogProfile N P) ε a b) (haj : a ≤ j) (hjb : j ≤ b) :
    ((P.image (blockGrid N j)).card : ℝ) ≤
      (mesh N (b - a)) ^ (-ε) * ((2 : ℝ) ^ (N * (j - a))) ^
        (chordSlope (gridLogProfile N P) a b) * (P.image (blockGrid N a)).card := by
  let A : ℝ := (N : ℝ) * Real.log 2
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hHa : (0 : ℝ) < (P.image (blockGrid N a)).card := Nat.cast_pos.mpr (hne.image _).card_pos
  have hHj : (0 : ℝ) < (P.image (blockGrid N j)).card := Nat.cast_pos.mpr (hne.image _).card_pos
  have hK : 0 < (mesh N (b - a)) ^ (-ε) := Real.rpow_pos_of_pos (mesh_pos _ _) _
  have hB : 0 < ((2 : ℝ) ^ (N * (j - a))) ^ chordSlope (gridLogProfile N P) a b := by positivity
  have hlogdiff : Real.log ((P.image (blockGrid N j)).card : ℝ) -
      Real.log ((P.image (blockGrid N a)).card : ℝ) =
        A * (gridLogProfile N P j - gridLogProfile N P a) := by
    dsimp [gridLogProfile, A]
    field_simp
  have hKlog : Real.log ((mesh N (b - a)) ^ (-ε)) = A * ε * ((b : ℝ) - a) := by
    rw [Real.log_rpow (mesh_pos _ _), log_mesh, Nat.cast_sub hab.le]
    dsimp [A]
    ring
  have hBlog : Real.log (((2 : ℝ) ^ (N * (j - a))) ^ chordSlope (gridLogProfile N P) a b) =
      A * chordSlope (gridLogProfile N P) a b * ((j : ℝ) - a) := by
    rw [Real.log_rpow (by positivity), Real.log_pow, Nat.cast_mul, Nat.cast_sub haj]
    dsimp [A]
    ring
  apply (Real.log_le_log_iff hHj (mul_pos (mul_pos hK hB) hHa)).mp
  rw [Real.log_mul (mul_ne_zero hK.ne' hB.ne') hHa.ne', Real.log_mul hK.ne' hB.ne', hKlog, hBlog]
  have hmul := mul_le_mul_of_nonneg_left (abs_le.mp (h j haj hjb)).2 hA.le
  linear_combination hmul + hlogdiff

/-- The reverse prefix bound is exactly the normalized population upper bound
needed by the actual point-cell chart. -/
theorem ChordControlled.population_power_bound {N n R : ℕ} {P : Finset Plane}
    (hN : 0 < N) (hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    (hne : P.Nonempty) {ε : ℝ} {a b j : ℕ} (hab : a < b) (hbn : b ≤ n)
    (h : ChordControlled (gridLogProfile N P) ε a b) (haj : a ≤ j) (hjb : j ≤ b) :
    (hp.population j : ℝ) ≤ (mesh N (b - a)) ^ (-ε) *
      (mesh N j / mesh N a) ^ (chordSlope (gridLogProfile N P) a b) * hp.population a := by
  let A : ℝ := (N : ℝ) * Real.log 2
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hpa : (0 : ℝ) < hp.population a := Nat.cast_pos.mpr (hp.population_pos _ (hab.le.trans hbn))
  have hpj : (0 : ℝ) < hp.population j := Nat.cast_pos.mpr (hp.population_pos _ (hjb.trans hbn))
  have hK : 0 < (mesh N (b - a)) ^ (-ε) := Real.rpow_pos_of_pos (mesh_pos _ _) _
  have hr : 0 < mesh N j / mesh N a := div_pos (mesh_pos _ _) (mesh_pos _ _)
  have hB : 0 < (mesh N j / mesh N a) ^ chordSlope (gridLogProfile N P) a b :=
    Real.rpow_pos_of_pos hr _
  have hlogdiff : Real.log (hp.population a : ℝ) - Real.log (hp.population j : ℝ) =
      A * (gridLogProfile N P j - gridLogProfile N P a) := by
    rw [gridLogProfile_interval hp hne haj (hjb.trans hbn), ← hp.log_population_ratio haj (hjb.trans hbn)]
    dsimp [A]
    field_simp
  have hKlog : Real.log ((mesh N (b - a)) ^ (-ε)) = A * ε * ((b : ℝ) - a) := by
    rw [Real.log_rpow (mesh_pos _ _), log_mesh, Nat.cast_sub hab.le]
    dsimp [A]
    ring
  have hBlog : Real.log ((mesh N j / mesh N a) ^ chordSlope (gridLogProfile N P) a b) =
      -(A * chordSlope (gridLogProfile N P) a b * ((j : ℝ) - a)) := by
    rw [Real.log_rpow hr, log_mesh_ratio N a j haj, Nat.cast_sub haj]
    dsimp [A]
    ring
  apply (Real.log_le_log_iff hpj (mul_pos (mul_pos hK hB) hpa)).mp
  rw [Real.log_mul (mul_ne_zero hK.ne' hB.ne') hpa.ne', Real.log_mul hK.ne' hB.ne', hKlog, hBlog]
  have hmul := mul_le_mul_of_nonneg_left (abs_le.mp (h j haj hjb)).1 hA.le
  linear_combination hmul - hlogdiff

theorem population_ratio_of_profile_lower {N n R : ℕ} {P : Finset Plane}
    (hN : 0 < N) (hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    (hne : P.Nonempty) {a j : ℕ} (haj : a ≤ j) (hjn : j ≤ n) {c : ℝ}
    (h : c * ((j : ℝ) - a) ≤ gridLogProfile N P j - gridLogProfile N P a) :
    (hp.population j : ℝ) ≤ (mesh N j / mesh N a) ^ c * hp.population a := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  apply hp.population_ratio_of_superlinear haj hjn c
  rw [gridLogProfile_interval hp hne haj hjn] at h
  have hh := (le_div_iff₀ hA).mp h
  rw [Nat.cast_sub haj]
  nlinarith only [hh]

/-- A strict point-dimension margin produces an actual long regular point
window. Tolerance and relative length precede `N`; only the minimum depth
depends on `N`. Both occupied-count and population bounds use the same
selected exponent and the same arbitrarily small relative-window error. -/
theorem exists_uniform_linear_profile_window (c d ε : ℝ)
    (hc : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2) (hε : 0 < ε) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ N : ℕ, 0 < N → ∃ n₀ : ℕ,
        ∀ n : ℕ, n₀ ≤ n → 0 < n → ∀ (P : Finset Plane)
          (hp : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N)),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → P.Nonempty →
            ρ / 4 < mesh N (n - 1) → Nonconcentrated ρ d (ρ ^ (-η)) P →
          ∃ a b : ℕ, a < b ∧ b ≤ n ∧ δ * n ≤ (b : ℝ) - a ∧
            c ≤ chordSlope (gridLogProfile N P) a b ∧
            chordSlope (gridLogProfile N P) a b ≤ 2 ∧
            (∀ j : ℕ, a ≤ j → j ≤ b →
              ((P.image (blockGrid N j)).card : ℝ) ≤
                (mesh N (b - a)) ^ (-ε) * ((2 : ℝ) ^ (N * (j - a))) ^
                  (chordSlope (gridLogProfile N P) a b) * (P.image (blockGrid N a)).card) ∧
            (∀ j : ℕ, a ≤ j → j ≤ b →
              (hp.population j : ℝ) ≤ (mesh N (b - a)) ^ (-ε) *
                (mesh N j / mesh N a) ^ (chordSlope (gridLogProfile N P) a b) * hp.population a) ∧
            (∀ j : ℕ, a ≤ j → j ≤ n →
              (hp.population j : ℝ) ≤ (mesh N j / mesh N a) ^ c * hp.population a) ∧
            (∀ j : ℕ, b ≤ j → j ≤ n →
              (hp.population j : ℝ) ≤ (mesh N j / mesh N b) ^ c * hp.population b) := by
  let η : ℝ := (d - c) / 4
  let Δ : ℝ := (d - c) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  have hdim : c + Δ ≤ d - η := by dsimp [Δ, η]; linarith
  have hηd : 0 ≤ d - η := by dsimp [η]; linarith
  obtain ⟨δ, hδ, hδ1, nSel, hselect⟩ :=
    exists_forward_minimum_linear_window (c := c) (by norm_num : (0 : ℝ) < 2)
      (by linarith : c < 2) hΔ hε
  refine ⟨η, δ, hη, hδ, hδ1, ?_⟩
  intro N hN
  let A : ℝ := (N : ℝ) * Real.log 2
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  let E : ℝ := ((d - η) * (A + Real.log 4) + Real.log 9) / A
  have hEA : E * A = (d - η) * (A + Real.log 4) + Real.log 9 := by dsimp [E]; field_simp
  obtain ⟨nBig, hnBig⟩ := exists_nat_gt (2 * E / Δ)
  refine ⟨max nSel nBig, ?_⟩
  intro n hnn hn P hp ρ hρ hρ1 hne hprev hnc
  have hE : E ≤ Δ * n / 2 := by
    have hh := (div_lt_iff₀ hΔ).mp
      (hnBig.trans_le (Nat.cast_le.mpr ((le_max_right nSel nBig).trans hnn)))
    nlinarith only [hh]
  have hlower := hp.log_total_lower hρ hρ1 hne hnc
  have hscale := Submission.Obl.br3_rw_multiscale_of_expansion.log_separation_lower N n hn hρ hprev
  have hscaled := mul_le_mul_of_nonneg_left hscale hηd
  have hdimscaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdim (Nat.cast_nonneg (α := ℝ) n)) hA.le
  have htotal : (c + Δ) * n - E ≤ gridLogProfile N P n - gridLogProfile N P 0 := by
    rw [gridLogProfile_interval hp hne (Nat.zero_le _) le_rfl, Nat.Ico_zero_eq_range]
    apply (le_div_iff₀ hA).mpr
    change (d - η) * (A * n - (A + Real.log 4)) ≤ (d - η) * Real.log (1 / ρ) at hscaled
    linarith only [hlower, hscaled, hdimscaled, hEA]
  obtain ⟨a, b, hab, hbn, hlength, hslope, hbound, hlinear, hafuture, hbfuture⟩ :=
    hselect n ((le_max_left _ _).trans hnn) hn (gridLogProfile N P) E
      (gridLogProfile_lipschitz hN hp hne) htotal hE
  refine ⟨a, b, hab, hbn, hlength, hslope, hbound, ?_, ?_, ?_, ?_⟩
  · exact fun j haj hjb => hlinear.occupied_power_bound hN hne hab haj hjb
  · exact fun j haj hjb => hlinear.population_power_bound hN hp hne hab hbn haj hjb
  · exact fun j haj hjn => population_ratio_of_profile_lower hN hp hne haj hjn (hafuture j haj hjn)
  · exact fun j hbj hjn => population_ratio_of_profile_lower hN hp hne hbj hjn (hbfuture j hbj hjn)

/-- Every positive-length piece of the quantized complement partition has
the exact original population upper bound required for a local R estimate. -/
theorem SuperlinearPartition.population_bound {N n R : ℕ} {P : Finset Plane}
    (hN : 0 < N) (hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N))
    (hne : P.Nonempty) {a b K : ℕ} {c ε : ℝ} (hbn : b ≤ n)
    (h : SuperlinearPartition (gridLogProfile N P) a b K c ε)
    {i j : ℕ} (hi : i < K) (hij : h.cut i ≤ j) (hjnext : j ≤ h.cut (i + 1)) :
    (hp.population j : ℝ) ≤ (mesh N j / mesh N (h.cut i)) ^ (c + ε * i) * hp.population (h.cut i) :=
  population_ratio_of_profile_lower hN hp hne hij
    ((hjnext.trans (h.bounds (i + 1) (by omega)).2).trans hbn) (h.lower i hi j hij hjnext)

/-- Adapter for the accepted prefix-origin lemma, retaining the actual root
value and using absolute endpoints. -/
theorem exists_early_forward_minimum (f : ℕ → ℝ) (n : ℕ) (d c E : ℝ)
    (hf : ∀ j : ℕ, j ≤ n → d * j - E ≤ f j - f 0) :
    ∃ o : ℕ, o ≤ n ∧ (d - c) * o ≤ E ∧
      ∀ j : ℕ, o ≤ j → j ≤ n → c * ((j : ℝ) - o) ≤ f j - f o := by
  obtain ⟨o, hon, hcost, hfuture⟩ := Submission.Lib.BR3ABCEnergy.exists_prefix_origin
    (fun j => f j - f 0) n (by simp) d c E hf
  refine ⟨o, hon, hcost, ?_⟩
  intro j hoj hjn
  have hh := hfuture (j - o) (by omega)
  rw [Nat.add_sub_of_le hoj, Nat.cast_sub hoj] at hh
  linarith only [hh]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
