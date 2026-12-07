-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GridRounding.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.TorusGrid
import Submission.Obl.br3_discrete_high_low.Packing
import Submission.Lib.BR3ScalarExpansion

namespace Submission.Obl.br3_rw_epsilon_gain.GridRounding

open Submission.Lib.BR3Incidence

/-- Rounding at the upper endpoint stays inside the canonical finite torus. -/
noncomputable def index (N : ℕ) (x : ℝ) : ℕ := min ⌊(N : ℝ) * x⌋₊ (N - 1)

theorem index_lt {N : ℕ} (hN : 0 < N) (x : ℝ) : index N x < N :=
  (min_le_right _ _).trans_lt (by omega)

theorem index_le {N : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (index N x : ℝ) ≤ (N : ℝ) * x :=
  (Nat.cast_le.mpr (min_le_left _ _)).trans
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx))

theorem mul_le_index_add_one {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ≤ 1) :
    (N : ℝ) * x ≤ (index N x : ℝ) + 1 := by
  by_cases hi : ⌊(N : ℝ) * x⌋₊ ≤ N - 1
  · simpa only [index, min_eq_left hi] using (Nat.lt_floor_add_one ((N : ℝ) * x)).le
  · have hle : N - 1 ≤ ⌊(N : ℝ) * x⌋₊ := (lt_of_not_ge hi).le
    rw [index, min_eq_right hle, Nat.cast_sub (Nat.succ_le_of_lt hN)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) N)]

noncomputable def code (N : ℕ) (x : Plane) : TorusGrid.Grid N :=
  ((index N (x 0) : ZMod N), (index N (x 1) : ZMod N))

noncomputable def point (N : ℕ) (x : Plane) : Plane := TorusGrid.point N (code N x)

theorem point_coord {N : ℕ} (hN : 0 < N) (x : Plane) (i : Fin 2) :
    point N x i = (index N (x i) : ℝ) / N := by
  letI : NeZero N := ⟨hN.ne'⟩
  have hindex (t : ℝ) : (index N t : ZMod N).val = index N t := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (index_lt hN t)]
  fin_cases i <;> simp [point, code, TorusGrid.point, hindex]

theorem coordinate_error {N : ℕ} (hN : 0 < N) {x : Plane}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    0 ≤ x i - point N x i ∧ x i - point N x i ≤ 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [point_coord hN]
  constructor
  · have h : (index N (x i) : ℝ) / N ≤ x i :=
      (div_le_iff₀ hNr).mpr (by
        simpa only [mul_comm] using index_le (N := N) (hx i).1)
    linarith
  · have h := mul_le_index_add_one hN (hx i).2
    apply (le_div_iff₀ hNr).mpr
    calc
      (x i - (index N (x i) : ℝ) / N) * N =
          (N : ℝ) * x i - index N (x i) := by field_simp [hNr.ne']
      _ ≤ 1 := by linarith

theorem dist_point_le {N : ℕ} (hN : 0 < N) {x : Plane}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    dist x (point N x) ≤ 2 / (N : ℝ) := by
  have h0 := coordinate_error hN hx 0
  have h1 := coordinate_error hN hx 1
  have h := plane_dist_le x (point N x)
  rw [abs_of_nonneg h0.1, abs_of_nonneg h1.1] at h
  calc
    _ ≤ (x 0 - point N x 0) + (x 1 - point N x 1) := h
    _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) := add_le_add h0.2 h1.2
    _ = 2 / (N : ℝ) := by ring

/-- A much finer grid preserves every point of a separated population. -/
theorem code_injOn {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (hmesh : 1 / (N : ℝ) ≤ ρ / 8) {P : Finset Plane}
    (hP : ∀ x ∈ P, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) :
    Set.InjOn (code N) (P : Set Plane) := by
  intro x hx y hy hxy
  by_contra hne
  have heq : point N x = point N y := congrArg (TorusGrid.point N) hxy
  have hdist := dist_triangle x (point N x) y
  rw [heq, dist_comm (point N y) y] at hdist
  have hx' := dist_point_le hN (hP x hx)
  have hy' := dist_point_le hN (hP y hy)
  rw [heq] at hx'
  have hsmall : dist x y ≤ ρ / 2 := by
    calc
      _ ≤ dist x (point N y) + dist y (point N y) := hdist
      _ ≤ 2 / (N : ℝ) + 2 / (N : ℝ) := add_le_add hx' hy'
      _ = 4 * (1 / (N : ℝ)) := by ring
      _ ≤ 4 * (ρ / 8) := mul_le_mul_of_nonneg_left hmesh (by norm_num)
      _ = ρ / 2 := by ring
  linarith [hsep x hx y hy hne]

noncomputable def rounded (N : ℕ) (P : Finset Plane) : Finset (TorusGrid.Grid N) :=
  P.image (code N)

theorem rounded_card {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (hmesh : 1 / (N : ℝ) ≤ ρ / 8) {P : Finset Plane}
    (hP : ∀ x ∈ P, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) :
    (rounded N P).card = P.card := by
  classical
  exact Finset.card_image_of_injOn (code_injOn hN hρ hmesh hP hsep)

theorem cloud_rounded (N : ℕ) (P : Finset Plane) :
    TorusGrid.cloud (rounded N P) = P.image (point N) := by
  classical
  change (P.image (code N)).image (TorusGrid.point N) = P.image (point N)
  rw [Finset.image_image]
  rfl

theorem projection_error {N : ℕ} (hN : 0 < N) {x : Plane}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |(point N x 1 - a * point N x 0) - (x 1 - a * x 0)| ≤ 2 / (N : ℝ) := by
  have h0 := coordinate_error hN hx 0
  have h1 := coordinate_error hN hx 1
  have hprod : 0 ≤ a * (x 0 - point N x 0) := mul_nonneg ha.1 h0.1
  have hupp := mul_le_mul_of_nonneg_right ha.2 h0.1
  have hsmall : |(point N x 1 - a * point N x 0) - (x 1 - a * x 0)| ≤
      1 / (N : ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith
  exact hsmall.trans (calc
    1 / (N : ℝ) ≤ 1 / (N : ℝ) + 1 / (N : ℝ) :=
      le_add_of_nonneg_right (by positivity)
    _ = 2 / (N : ℝ) := by ring)

/-- If a fine mesh is comparable to the old one, a bounded perturbation moves
an occupied bin into a fixed finite list over its original coarse bin. -/
theorem bin_offset_mem {ρ μ u v : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (hscale : ρ ≤ 64 * μ) (hclose : |v - u| ≤ 2 * μ) :
    ⌊v / μ⌋ - ⌊ρ * (⌊u / ρ⌋ : ℤ) / μ⌋ ∈ (Finset.Icc (-3) 67 : Finset ℤ) := by
  let j : ℤ := ⌊u / ρ⌋
  let b : ℤ := ⌊ρ * (j : ℝ) / μ⌋
  let k : ℤ := ⌊v / μ⌋
  have hu0 : (j : ℝ) * ρ ≤ u := (le_div_iff₀ hρ).mp (Int.floor_le (u / ρ))
  have hu1 : u < ((j : ℝ) + 1) * ρ :=
    (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (u / ρ))
  have hb0 : (b : ℝ) * μ ≤ ρ * (j : ℝ) :=
    (le_div_iff₀ hμ).mp (Int.floor_le (ρ * (j : ℝ) / μ))
  have hb1 : ρ * (j : ℝ) < ((b : ℝ) + 1) * μ :=
    (div_lt_iff₀ hμ).mp (Int.lt_floor_add_one (ρ * (j : ℝ) / μ))
  have hk0 : (k : ℝ) * μ ≤ v := (le_div_iff₀ hμ).mp (Int.floor_le (v / μ))
  have hk1 : v < ((k : ℝ) + 1) * μ :=
    (div_lt_iff₀ hμ).mp (Int.lt_floor_add_one (v / μ))
  have hv := abs_le.mp hclose
  have hlo : (b : ℝ) - 3 ≤ k := by
    apply (mul_le_mul_iff_right₀ hμ).mp
    nlinarith
  have hhi : (k : ℝ) ≤ b + 67 := by
    apply (mul_le_mul_iff_right₀ hμ).mp
    nlinarith
  change k - b ∈ (Finset.Icc (-3) 67 : Finset ℤ)
  rw [Finset.mem_Icc]
  constructor
  · exact_mod_cast (show (-3 : ℝ) ≤ (k : ℝ) - b by linarith)
  · exact_mod_cast (show (k : ℝ) - b ≤ 67 by linarith)

/-- This bound is simultaneous for every subpopulation, so it preserves the
robust quantifier over dense subsets in the Bourgain input. -/
theorem bins_card_le_of_close {X : Type*} [DecidableEq X]
    (P : Finset X) (u v : X → ℝ) {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (hscale : ρ ≤ 64 * μ) (hclose : ∀ x ∈ P, |v x - u x| ≤ 2 * μ) :
    ((P.image (fun x => ⌊v x / μ⌋)).card : ℝ) ≤
      71 * (P.image (fun x => ⌊u x / ρ⌋)).card := by
  classical
  let A : Finset ℤ := P.image (fun x => ⌊u x / ρ⌋)
  let B : Finset ℤ := Finset.Icc (-3) 67
  let f (q : ℤ × ℤ) : ℤ := ⌊ρ * (q.1 : ℝ) / μ⌋ + q.2
  have hsub : P.image (fun x => ⌊v x / μ⌋) ⊆ (A ×ˢ B).image f := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    let j : ℤ := ⌊u x / ρ⌋
    let b : ℤ := ⌊ρ * (j : ℝ) / μ⌋
    refine Finset.mem_image.mpr ⟨(j, ⌊v x / μ⌋ - b), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        bin_offset_mem hρ hμ hscale (hclose x hx)⟩
    · dsimp [f, b]
      ring
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hB : B.card = 71 := by norm_num [B, Int.card_Icc]
  rw [Finset.card_product, hB] at hcard
  exact_mod_cast (show (P.image (fun x => ⌊v x / μ⌋)).card ≤ 71 * A.card by omega)

theorem rounded_bins_card_le {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (hscale : ρ ≤ 64 / (N : ℝ)) (P : Finset Plane)
    (hP : ∀ x ∈ P, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (((TorusGrid.cloud (rounded N P)).image
      (fun x => ⌊(x 1 - a * x 0) / (1 / (N : ℝ))⌋)).card : ℝ) ≤
      71 * (P.image (fun x => ⌊(x 1 - a * x 0) / ρ⌋)).card := by
  have hμ : 0 < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hscale' : ρ ≤ 64 * (1 / (N : ℝ)) := by simpa [div_eq_mul_inv] using hscale
  have h := bins_card_le_of_close P (fun x => x 1 - a * x 0)
    (fun x => point N x 1 - a * point N x 0) hρ hμ hscale' (by
      intro x hx
      simpa [div_eq_mul_inv] using projection_error hN (hP x hx) ha)
  simpa only [cloud_rounded, Finset.image_image, Function.comp_def] using h

/-- Rounding preserves normalized Frostman counts all the way down to the
finer grid scale. Original separation controls the newly introduced radii. -/
theorem rounded_nonconcentrated {N : ℕ} (hN : 0 < N) {ρ κ C : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hC : 1 ≤ C)
    (hmesh : 1 / (N : ℝ) ≤ ρ / 8) (hscale : ρ ≤ 64 / (N : ℝ))
    {P : Finset Plane} (hne : P.Nonempty)
    (hP : ∀ x ∈ P, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hNC : Nonconcentrated ρ κ C P) :
    Nonconcentrated (1 / (N : ℝ)) κ (65536 * C) (TorusGrid.cloud (rounded N P)) := by
  classical
  letI : NeZero N := ⟨hN.ne'⟩
  let μ : ℝ := 1 / (N : ℝ)
  have hμ : 0 < μ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hμρ : μ ≤ ρ := by dsimp [μ]; linarith
  have hscale' : ρ ≤ 64 * μ := by simpa [μ, div_eq_mul_inv] using hscale
  have hcard : (TorusGrid.cloud (rounded N P)).card = P.card :=
    (TorusGrid.cloud_card _).trans (rounded_card hN hρ hmesh hP hsep)
  intro z r hr hr1
  rw [hcard]
  have hrpos : 0 < r := hμ.trans_le hr
  have hR : 0 ≤ C * r ^ κ * P.card := by positivity
  have htrace :
      (((TorusGrid.cloud (rounded N P)).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        (P.filter (fun x => dist x z ≤ r + 2 * μ)).card := by
    rw [cloud_rounded, Finset.filter_image]
    have hsub : P.filter (fun x => dist (point N x) z ≤ r) ⊆
        P.filter (fun x => dist x z ≤ r + 2 * μ) := by
      intro x hx
      obtain ⟨hx, hdist⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hmove : dist x (point N x) ≤ 2 * μ := by
        simpa [μ, div_eq_mul_inv] using dist_point_le hN (hP x hx)
      linarith [dist_triangle x (point N x) z]
    have hcount :
        ((P.filter (fun x => dist (point N x) z ≤ r)).image (point N)).card ≤
          (P.filter (fun x => dist x z ≤ r + 2 * μ)).card :=
      Finset.card_image_le.trans (Finset.card_le_card hsub)
    exact_mod_cast hcount
  by_cases hrρ : ρ ≤ r
  · have h3 : (3 : ℝ) ^ κ ≤ 3 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hκ1
    calc
      _ ≤ ((P.filter (fun x => dist x z ≤ r + 2 * μ)).card : ℝ) := htrace
      _ ≤ C * (r + 2 * μ) ^ κ * P.card :=
        hNC.count_le hC hκ z _ (by linarith)
      _ ≤ C * (3 * r) ^ κ * P.card := by gcongr; linarith
      _ = (3 : ℝ) ^ κ * (C * r ^ κ * P.card) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hrpos.le]
        ring
      _ ≤ 3 * (C * r ^ κ * P.card) := mul_le_mul_of_nonneg_right h3 hR
      _ ≤ (65536 * C) * r ^ κ * P.card := by nlinarith
  · have hrlt : r < ρ := lt_of_not_ge hrρ
    have hsub : P.filter (fun x => dist x z ≤ r + 2 * μ) ⊆
        P.filter (fun x => dist x z ≤ 3 * ρ) := by
      intro x hx
      obtain ⟨hx, hdist⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, by linarith⟩
    have hpacking := Submission.Obl.br3_discrete_high_low.separated_ball_card
      hρ (by linarith : ρ ≤ 3 * ρ) P hsep z
    have hratio : 3 * ρ / ρ = (3 : ℝ) := by field_simp [hρ.ne']
    rw [hratio] at hpacking
    norm_num at hpacking
    have hpackingR : ((P.filter (fun x => dist x z ≤ 3 * ρ)).card : ℝ) ≤ 900 := by
      exact_mod_cast hpacking
    have hsubcard : ((P.filter (fun x => dist x z ≤ r + 2 * μ)).card : ℝ) ≤
        ((P.filter (fun x => dist x z ≤ 3 * ρ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hsmall : ((P.filter (fun x => dist x z ≤ r + 2 * μ)).card : ℝ) ≤ 900 :=
      hsubcard.trans hpackingR
    have hmass : 1 ≤ C * ρ ^ κ * P.card := hNC.one_le hρ.le hρ1 hne
    have h64 : (64 : ℝ) ^ κ ≤ 64 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hκ1
    have hmass' : 1 ≤ 64 * (C * r ^ κ * P.card) := by
      calc
        1 ≤ C * ρ ^ κ * P.card := hmass
        _ ≤ C * (64 * r) ^ κ * P.card := by gcongr; linarith
        _ = (64 : ℝ) ^ κ * (C * r ^ κ * P.card) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) hrpos.le]
          ring
        _ ≤ 64 * (C * r ^ κ * P.card) := mul_le_mul_of_nonneg_right h64 hR
    exact (htrace.trans hsmall).trans (by nlinarith)

/-- A canonical mesh between one sixty-fourth and one eighth of the old scale. -/
theorem exists_grid_size {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) ≤ ρ / 8 ∧ ρ ≤ 64 / (N : ℝ) := by
  let N : ℕ := ⌈32 / ρ⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlow : 32 ≤ (N : ℝ) * ρ :=
    (div_le_iff₀ hρ).mp (Nat.le_ceil (32 / ρ))
  have hupp : (N : ℝ) ≤ 32 / ρ + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 / ρ)).le
  have hprod : (N : ℝ) * ρ ≤ 64 := by
    have h := mul_le_mul_of_nonneg_right hupp hρ.le
    have heq : (32 / ρ + 1) * ρ = 32 + ρ := by field_simp [hρ.ne']
    rw [heq] at h
    linarith
  refine ⟨N, hN, ?_, ?_⟩
  · apply (div_le_iff₀ hNr).mpr
    nlinarith
  · exact (le_div_iff₀ hNr).mpr (by nlinarith)

/-- The original direction population need not be rounded: separation extends
its normalized counts to a comparable finer mesh with a fixed constant. -/
theorem real_nonconcentrated_finer_scale {ρ μ κ C : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hC : 1 ≤ C)
    (hscale : ρ ≤ 64 * μ) {S : Finset ℝ} (hne : S.Nonempty)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)
    (hNC : Nonconcentrated ρ κ C S) :
    Nonconcentrated μ κ (256 * C) S := by
  classical
  intro z r hr hr1
  have hrpos : 0 < r := hμ.trans_le hr
  have hR : 0 ≤ C * r ^ κ * S.card := by positivity
  by_cases hrρ : ρ ≤ r
  · exact (hNC.count_le hC hκ z r hrρ).trans (by nlinarith)
  · have hrlt : r < ρ := lt_of_not_ge hrρ
    have hpacking :=
      Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.real_separated_ball_card
        hρ hrpos.le (S.filter (fun x => dist x z ≤ r))
        (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y
          (Finset.mem_filter.mp hy).1 hxy)
        (fun x hx => (Finset.mem_filter.mp hx).2)
    have hsmall : ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ 4 := by
      apply (mul_le_mul_iff_right₀ hρ).mp
      nlinarith
    have hmass : 1 ≤ C * ρ ^ κ * S.card := hNC.one_le hρ.le hρ1 hne
    have h64 : (64 : ℝ) ^ κ ≤ 64 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hκ1
    have hmass' : 1 ≤ 64 * (C * r ^ κ * S.card) := by
      calc
        1 ≤ C * ρ ^ κ * S.card := hmass
        _ ≤ C * (64 * r) ^ κ * S.card := by gcongr; linarith
        _ = (64 : ℝ) ^ κ * (C * r ^ κ * S.card) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) hrpos.le]
          ring
        _ ≤ 64 * (C * r ^ κ * S.card) := mul_le_mul_of_nonneg_right h64 hR
    exact hsmall.trans (by nlinarith)

end Submission.Obl.br3_rw_epsilon_gain.GridRounding
