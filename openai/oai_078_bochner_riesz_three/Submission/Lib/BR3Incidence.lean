import Mathlib

/-!
# Classical finite planar incidence bounds

Adapted from: here:o005

The normalized nonconcentration, configuration, geometry and incidence arguments
were written in this tree on branch x0004. The energy lemmas generalize accepted
code from LOT tree wang_zahl_kakeya_dimH, with the original attribution comments
retained below. This module proves the Ren–Wang bound in the elementary regimes
d <= s and s = 1, and the classical energy bound in all dimensions.
-/

namespace Submission.Lib.BR3Incidence

open scoped BigOperators


abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The normalized ball-count hypothesis at scales between `ρ` and one. -/
def Nonconcentrated {E : Type*} [PseudoMetricSpace E]
    (ρ d C : ℝ) (P : Finset E) : Prop := by
  classical
  exact ∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * r ^ d * P.card

theorem Nonconcentrated.mono_exponent {E : Type*} [PseudoMetricSpace E]
    {ρ d d' C : ℝ} {P : Finset E} (h : Nonconcentrated ρ d C P)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hd : d' ≤ d) :
    Nonconcentrated ρ d' C P := by
  classical
  intro z r hρr hr
  refine (h z r hρr hr).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le hρ hρr) hr hd) hC)
    (Nat.cast_nonneg _)

theorem Nonconcentrated.mono_constant {E : Type*} [PseudoMetricSpace E]
    {ρ d C C' : ℝ} {P : Finset E} (h : Nonconcentrated ρ d C P)
    (hρ : 0 < ρ) (hC : C ≤ C') : Nonconcentrated ρ d C' P := by
  classical
  intro z r hρr hr
  refine (h z r hρr hr).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
    (Real.rpow_nonneg (le_trans hρ.le hρr) _)) (Nat.cast_nonneg _)

/-- A nonempty normalized nonconcentrated set must have many elements. -/
theorem Nonconcentrated.one_le {E : Type*} [PseudoMetricSpace E]
    {ρ d C : ℝ} {P : Finset E} (h : Nonconcentrated ρ d C P)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hne : P.Nonempty) :
    1 ≤ C * ρ ^ d * P.card := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ P.filter (fun y => dist y x ≤ ρ) := by
    simp only [Finset.mem_filter, dist_self]
    exact ⟨hx, hρ⟩
  have hcard : (1 : ℝ) ≤ (P.filter (fun y => dist y x ≤ ρ)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx'⟩
  exact hcard.trans (h x ρ le_rfl hρ1)

theorem Nonconcentrated.card_lower {E : Type*} [PseudoMetricSpace E]
    {ρ d η : ℝ} {P : Finset E} (h : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hne : P.Nonempty) :
    ρ ^ (η - d) ≤ (P.card : ℝ) := by
  have h1 := h.one_le hρ.le hρ1 hne
  have heq : ρ ^ (-η) * ρ ^ d * ρ ^ (η - d) = 1 := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ,
      show -η + d + (η - d) = 0 by ring, Real.rpow_zero]
  apply (mul_le_mul_iff_right₀ (mul_pos (Real.rpow_pos_of_pos hρ (-η))
    (Real.rpow_pos_of_pos hρ d))).mp
  calc
    (ρ ^ (-η) * ρ ^ d) * ρ ^ (η - d) = 1 := heq
    _ ≤ (ρ ^ (-η) * ρ ^ d) * (P.card : ℝ) := h1

theorem card_le_biUnion {X Y : Type*} [DecidableEq Y]
    {P : Finset X} {T : X → Finset Y} {M : ℝ}
    (hne : P.Nonempty) (hM : ∀ x ∈ P, M ≤ ((T x).card : ℝ)) :
    M ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨x, hx⟩ := hne
  exact (hM x hx).trans (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.subset_biUnion_of_mem T hx)))

theorem mul_rpow_le_biUnion {X Y : Type*} [DecidableEq Y]
    {P : Finset X} {T : X → Finset Y} {M ρ e : ℝ}
    (hne : P.Nonempty) (hM0 : 0 ≤ M) (hM : ∀ x ∈ P, M ≤ ((T x).card : ℝ))
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : 0 ≤ e) :
    ρ ^ e * M ≤ ((P.biUnion T).card : ℝ) := by
  have hp : ρ ^ e ≤ 1 := Real.rpow_le_one hρ hρ1 he
  exact (mul_le_of_le_one_left hM0 hp).trans (card_le_biUnion hne hM)

/-- The exponent in the sharp incidence lower bound. -/
noncomputable def sharpExponent (s d : ℝ) : ℝ := min 1 (min d ((d + s) / 2))

/-- The geometric hypotheses of the frozen theorem, grouped for parameter changes. -/
structure Configuration (ρ η s d M : ℝ) (P : Finset Plane)
    (T : Plane → Finset Plane) : Prop where
  nonempty : P.Nonempty
  point_bound : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  point_sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y
  point_nc : Nonconcentrated ρ d (ρ ^ (-η)) P
  card_lower : ∀ x ∈ P, M ≤ ((T x).card : ℝ)
  card_upper : ∀ x ∈ P, ((T x).card : ℝ) ≤ 2 * M
  line_bound : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1
  line_sep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l'
  line_nc : ∀ x ∈ P, Nonconcentrated ρ s (ρ ^ (-η)) (T x)
  incident : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ

theorem Configuration.mass_nonneg {ρ η s d M : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T) : 0 ≤ M := by
  obtain ⟨x, hx⟩ := h.nonempty
  have := h.card_upper x hx
  have : (0 : ℝ) ≤ (T x).card := Nat.cast_nonneg _
  linarith

theorem Configuration.fiber_nonempty {ρ η s d M : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T) (hM : 0 < M)
    {x : Plane} (hx : x ∈ P) : (T x).Nonempty := by
  apply Finset.card_pos.mp
  exact_mod_cast lt_of_lt_of_le hM (h.card_lower x hx)

theorem Configuration.card_lower_point {ρ η s d M : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ρ ^ (η - d) ≤ (P.card : ℝ) :=
  h.point_nc.card_lower hρ hρ1 h.nonempty

theorem Configuration.card_lower_line {ρ η s d M : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hM : 0 < M)
    {x : Plane} (hx : x ∈ P) : ρ ^ (η - s) ≤ ((T x).card : ℝ) :=
  (h.line_nc x hx).card_lower hρ hρ1 (h.fiber_nonempty hM hx)

theorem Configuration.weaken {ρ η η' s s' d d' M : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η') (hs : s' ≤ s) (hd : d' ≤ d) :
    Configuration ρ η' s' d' M P T := by
  have hC : ρ ^ (-η) ≤ ρ ^ (-η') :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  exact ⟨h.nonempty, h.point_bound, h.point_sep,
    (h.point_nc.mono_exponent hρ (Real.rpow_nonneg hρ.le _) hd).mono_constant hρ hC,
    h.card_lower, h.card_upper, h.line_bound, h.line_sep,
    fun x hx => ((h.line_nc x hx).mono_exponent hρ
      (Real.rpow_nonneg hρ.le _) hs).mono_constant hρ hC, h.incident⟩

/-- The quantified incidence estimate at fixed dimension parameters and output loss. -/
def Estimate (s d α : ℝ) : Prop := by
  classical
  exact ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    ∀ (P : Finset Plane) (M : ℝ) (T : Plane → Finset Plane),
      Configuration ρ η₀ s d M P T →
      c * ρ ^ (-sharpExponent s d + α) * M ≤ ((P.biUnion T).card : ℝ)

/-- Losses at least as large as the claimed gain need only one nonempty fiber. -/
theorem estimate_of_large_loss (s d α : ℝ) (hα : sharpExponent s d ≤ α) :
    Estimate s d α := by
  classical
  refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
  intro ρ hρ hρ1 P M T h
  simpa only [one_mul] using mul_rpow_le_biUnion h.nonempty h.mass_nonneg h.card_lower
    hρ.le hρ1.le (show 0 ≤ -sharpExponent s d + α by linarith)

theorem Estimate.mono_loss {s d α α' : ℝ} (h : Estimate s d α) (hα : α ≤ α') :
    Estimate s d α' := by
  classical
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ := h
  refine ⟨η, min ρ₀ 1, c, hη, lt_min hρ₀ zero_lt_one, hc, ?_⟩
  intro ρ hρ hρsmall P M T hcfg
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  have hp : ρ ^ (-sharpExponent s d + α') ≤ ρ ^ (-sharpExponent s d + α) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
    hcfg.mass_nonneg).trans (h ρ hρ (hρsmall.trans_le (min_le_left _ _)) P M T hcfg)


-- Inlined and generalized from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_kaufman_projection_count.dyadic_weight_identity and
--   Submission.Obl.wz_kaufman_projection_count.sum_rpow_neg_le_of_count,
--   obligation o140, Submission/Obl/wz_kaufman_projection_count/DiscreteEnergy.lean:11-96,
--   lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o103 branch x0272, commit f2e1c96.
-- The generalization below allows an arbitrary counting exponent d, with upper radius one.

theorem dyadic_weight_identity {A d t : ℝ} (n : ℕ) :
    (A * ((1 / 2 : ℝ) ^ n) ^ d) * ((1 / 2 : ℝ) ^ (n + 1)) ^ (-t) =
      (A * (1 / 2 : ℝ) ^ (-t)) * ((1 / 2 : ℝ) ^ (d - t)) ^ n := by
  have hn : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have hpow : ((1 / 2 : ℝ) ^ n) ^ d * ((1 / 2 : ℝ) ^ n) ^ (-t) =
      ((1 / 2 : ℝ) ^ (d - t)) ^ n := by
    rw [← Real.rpow_add hn, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [sub_eq_add_neg]
  rw [pow_succ, Real.mul_rpow hn.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ = (A * (1 / 2 : ℝ) ^ (-t)) *
        (((1 / 2 : ℝ) ^ n) ^ d * ((1 / 2 : ℝ) ^ n) ^ (-t)) := by ring
    _ = _ := by rw [hpow]

/-- Finite Frostman counting bounds control all energies below the counting dimension. -/
theorem sum_rpow_neg_le_of_count {X : Type*} [Fintype X] (f : X → ℝ)
    {A d t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (htd : t < d)
    (hf : ∀ x, 0 < f x ∧ f x ≤ 1)
    (hcount : ∀ r : ℝ, 0 < r →
      ((Finset.univ.filter (fun x => f x ≤ r)).card : ℝ) ≤ A * r ^ d) :
    ∑ x, (f x) ^ (-t) ≤
      (A * (1 / 2 : ℝ) ^ (-t)) / (1 - (1 / 2 : ℝ) ^ (d - t)) := by
  classical
  have hchoose : ∀ x : X, ∃ n : ℕ,
      (1 / 2 : ℝ) ^ (n + 1) < f x ∧ f x ≤ (1 / 2 : ℝ) ^ n := by
    intro x
    exact exists_nat_pow_near_of_lt_one (hf x).1 (hf x).2
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  choose k hk using hchoose
  let N : Finset ℕ := Finset.univ.image k
  let W : ℝ := A * (1 / 2 : ℝ) ^ (-t)
  let q : ℝ := (1 / 2 : ℝ) ^ (d - t)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hsum : ∑ x, (f x) ^ (-t) =
      ∑ n ∈ N, ∑ x ∈ Finset.univ.filter (fun x => k x = n), (f x) ^ (-t) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) _
  have hshell (n : ℕ) :
      ∑ x ∈ Finset.univ.filter (fun x => k x = n), (f x) ^ (-t) ≤ W * q ^ n := by
    let B : Finset X := Finset.univ.filter (fun x => k x = n)
    have hBn : (B.card : ℝ) ≤ A * ((1 / 2 : ℝ) ^ n) ^ d := by
      have hsub : B ⊆ Finset.univ.filter (fun x => f x ≤ (1 / 2 : ℝ) ^ n) := by
        intro x hx
        have hkn := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hkn] using (hk x).2⟩
      have hcard : (B.card : ℝ) ≤
          ((Finset.univ.filter (fun x => f x ≤ (1 / 2 : ℝ) ^ n)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hcard.trans (hcount _ (by positivity))
    calc ∑ x ∈ B, (f x) ^ (-t) ≤
          ∑ _x ∈ B, ((1 / 2 : ℝ) ^ (n + 1)) ^ (-t) := by
            apply Finset.sum_le_sum
            intro x hx
            have hkn := (Finset.mem_filter.mp hx).2
            have hlow : (1 / 2 : ℝ) ^ (n + 1) < f x := by
              simpa only [hkn] using (hk x).1
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow.le (neg_nonpos.mpr ht)
      _ = (B.card : ℝ) * ((1 / 2 : ℝ) ^ (n + 1)) ^ (-t) := by simp
      _ ≤ (A * ((1 / 2 : ℝ) ^ n) ^ d) * ((1 / 2 : ℝ) ^ (n + 1)) ^ (-t) :=
            mul_le_mul_of_nonneg_right hBn (by positivity)
      _ = W * q ^ n := dyadic_weight_identity n
  have hgeom : ∑ n ∈ N, q ^ n ≤ (1 - q)⁻¹ := by
    have hh := (summable_geometric_of_lt_one hq hq1).sum_le_tsum N
      (fun n _ => pow_nonneg hq n)
    simpa only [tsum_geometric_of_lt_one hq hq1] using hh
  calc ∑ x, (f x) ^ (-t) =
        ∑ n ∈ N, ∑ x ∈ Finset.univ.filter (fun x => k x = n), (f x) ^ (-t) := hsum
    _ ≤ ∑ n ∈ N, W * q ^ n := Finset.sum_le_sum (fun n _ => hshell n)
    _ = W * ∑ n ∈ N, q ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ W * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom hW
    _ = _ := by rw [div_eq_mul_inv]

/-- Distances clipped to the range relevant to the ball-count assumptions. -/
noncomputable def clippedDistance {E : Type*} [PseudoMetricSpace E]
    (ρ : ℝ) (x y : E) : ℝ := max ρ (min 1 (dist x y))

theorem clippedDistance_bounds {E : Type*} [PseudoMetricSpace E]
    {ρ : ℝ} (hρ1 : ρ ≤ 1) (x y : E) :
    ρ ≤ clippedDistance ρ x y ∧ clippedDistance ρ x y ≤ 1 :=
  ⟨le_max_left _ _, max_le hρ1 (min_le_left _ _)⟩

-- Inlined and generalized from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_kaufman_projection_count.ClosedFiniteFrostman.truncated_count,
--   obligation o140, Submission/Obl/wz_kaufman_projection_count/TruncatedEnergy.lean:29-64,
--   lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o103 branch x0272, commit f2e1c96.
theorem Nonconcentrated.clipped_count {E : Type*} [PseudoMetricSpace E]
    {ρ d C : ℝ} {P : Finset E} (h : Nonconcentrated ρ d C P)
    (hρ : 0 < ρ) (hC : 1 ≤ C) (hd : 0 ≤ d) (x : E)
    (r : ℝ) (hr : 0 < r) :
    ((Finset.univ.filter (fun y : P => clippedDistance ρ x y ≤ r)).card : ℝ) ≤
      C * (P.card : ℝ) * r ^ d := by
  classical
  let B : Finset P := Finset.univ.filter (fun y => clippedDistance ρ x y ≤ r)
  by_cases hρr : ρ ≤ r
  · by_cases hr1 : r < 1
    · have hsub : B.image Subtype.val ⊆ P.filter (fun y => dist y x ≤ r) := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hz' : max ρ (min 1 (dist x z)) ≤ r := (Finset.mem_filter.mp hz).2
        have hmin := (max_le_iff.mp hz').2
        have hdist : dist x z ≤ r := (min_le_iff.mp hmin).resolve_left (not_le.mpr hr1)
        exact Finset.mem_filter.mpr ⟨z.property, by rwa [dist_comm]⟩
      have hcard : (B.card : ℝ) ≤ ((P.filter (fun y => dist y x ≤ r)).card : ℝ) := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
        exact_mod_cast hc
      exact hcard.trans ((h x r hρr hr1.le).trans_eq (by ring))
    · have hcard : (B.card : ℝ) ≤ (P.card : ℝ) := by
        have hc := Finset.card_le_card (Finset.filter_subset
          (fun y : P => clippedDistance ρ x y ≤ r) Finset.univ)
        simpa only [Finset.card_univ, Fintype.card_coe] using
          (show (B.card : ℝ) ≤ (Fintype.card P : ℝ) by exact_mod_cast hc)
      have hrpow : 1 ≤ r ^ d := Real.one_le_rpow (le_of_not_gt hr1) hd
      have hCr : 1 ≤ C * r ^ d := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hrpow)]
      calc (B.card : ℝ) ≤ (P.card : ℝ) := hcard
        _ ≤ C * (P.card : ℝ) * r ^ d := by nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
  · have hB : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hρr ((le_max_left ρ (min 1 (dist x y))).trans (Finset.mem_filter.mp hy).2)
    change (B.card : ℝ) ≤ _
    rw [hB, Finset.card_empty, Nat.cast_zero]
    positivity

-- Inlined and generalized from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_kaufman_projection_count.energyConstant and
--   Submission.Obl.wz_kaufman_projection_count.ClosedFiniteFrostman.truncated_energy,
--   obligation o140, Submission/Obl/wz_kaufman_projection_count/TruncatedEnergy.lean:66-86,
--   lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o103 branch x0272, commit f2e1c96.
noncomputable def energyConstant (d t : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (-t) / (1 - (1 / 2 : ℝ) ^ (d - t))

theorem energyConstant_pos {d t : ℝ} (htd : t < d) : 0 < energyConstant d t := by
  unfold energyConstant
  apply div_pos (Real.rpow_pos_of_pos (by norm_num) _)
  exact sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))

theorem Nonconcentrated.clipped_energy {E : Type*} [PseudoMetricSpace E]
    {ρ d C t : ℝ} {P : Finset E} (h : Nonconcentrated ρ d C P)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 1 ≤ C) (ht : 0 ≤ t) (htd : t < d)
    (x : E) : ∑ y : P, (clippedDistance ρ x y) ^ (-t) ≤
      C * (P.card : ℝ) * energyConstant d t := by
  have hh := sum_rpow_neg_le_of_count (fun y : P => clippedDistance ρ x y)
    (A := C * (P.card : ℝ)) (by positivity) ht htd
    (fun y => ⟨hρ.trans_le (clippedDistance_bounds hρ1 x y).1,
      (clippedDistance_bounds hρ1 x y).2⟩)
    (h.clipped_count hρ hC (by linarith) x)
  simpa only [energyConstant, mul_div_assoc] using hh

theorem plane_dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem plane_dist_le (x y : Plane) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  have hh := plane_dist_sq x y
  nlinarith [dist_nonneg (x := x) (y := y), abs_nonneg (x 0 - y 0),
    abs_nonneg (x 1 - y 1), sq_abs (x 0 - y 0), sq_abs (x 1 - y 1),
    mul_nonneg (abs_nonneg (x 0 - y 0)) (abs_nonneg (x 1 - y 1))]

theorem plane_dist_le_four {x y : Plane}
    (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hy : |y 0| ≤ 1 ∧ |y 1| ≤ 1) :
    dist x y ≤ 4 := by
  have h₀ := abs_sub (x 0) (y 0)
  have h₁ := abs_sub (x 1) (y 1)
  linarith [plane_dist_le x y]

/-- The vertical distance used in the frozen incidence relation. -/
noncomputable def residual (x l : Plane) : ℝ := x 1 - l 0 * x 0 - l 1

theorem residual_diff_bound {ρ : ℝ} {x y l : Plane}
    (hx : |residual x l| ≤ ρ) (hy : |residual y l| ≤ ρ) :
    |(x 1 - y 1) - l 0 * (x 0 - y 0)| ≤ 2 * ρ := by
  calc
    _ = |residual x l - residual y l| := by congr 1; unfold residual; ring
    _ ≤ |residual x l| + |residual y l| := abs_sub _ _
    _ ≤ 2 * ρ := by linarith

theorem incident_vertical_bound {ρ : ℝ} {x y l : Plane}
    (hl : |l 0| ≤ 1) (hx : |residual x l| ≤ ρ) (hy : |residual y l| ≤ ρ) :
    |x 1 - y 1| ≤ |x 0 - y 0| + 2 * ρ := by
  have h := residual_diff_bound hx hy
  calc
    _ = |((x 1 - y 1) - l 0 * (x 0 - y 0)) + l 0 * (x 0 - y 0)| := by
      congr 1; ring
    _ ≤ |(x 1 - y 1) - l 0 * (x 0 - y 0)| + |l 0 * (x 0 - y 0)| := abs_add_le _ _
    _ ≤ 2 * ρ + |x 0 - y 0| := by
      rw [abs_mul]
      exact add_le_add h (mul_le_of_le_one_left (abs_nonneg _) hl)
    _ = _ := by ring

theorem incident_slope_product {ρ : ℝ} {x y l l' : Plane}
    (hx : |residual x l| ≤ ρ) (hy : |residual y l| ≤ ρ)
    (hx' : |residual x l'| ≤ ρ) (hy' : |residual y l'| ≤ ρ) :
    |l 0 - l' 0| * |x 0 - y 0| ≤ 4 * ρ := by
  have h := residual_diff_bound hx hy
  have h' := residual_diff_bound hx' hy'
  calc
    _ = |((x 1 - y 1) - l' 0 * (x 0 - y 0)) -
        ((x 1 - y 1) - l 0 * (x 0 - y 0))| := by
      rw [← abs_mul]; congr 1; ring
    _ ≤ |(x 1 - y 1) - l' 0 * (x 0 - y 0)| +
        |(x 1 - y 1) - l 0 * (x 0 - y 0)| := abs_sub _ _
    _ ≤ 4 * ρ := by linarith

theorem incident_intercept_bound {ρ : ℝ} {x l l' : Plane}
    (hx₀ : |x 0| ≤ 1) (hl : |residual x l| ≤ ρ) (hl' : |residual x l'| ≤ ρ) :
    |l 1 - l' 1| ≤ |l 0 - l' 0| + 2 * ρ := by
  calc
    _ = |-(l 0 - l' 0) * x 0 - (residual x l - residual x l')| := by
      congr 1; unfold residual; ring
    _ ≤ |-(l 0 - l' 0) * x 0| + |residual x l - residual x l'| := abs_sub _ _
    _ ≤ |l 0 - l' 0| + (|residual x l| + |residual x l'|) := by
      apply add_le_add _ (abs_sub _ _)
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) hx₀
    _ ≤ _ := by linarith

/-- Two lines incident to two points lie in a small ball in parameter space. -/
theorem common_lines_distance_product {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x y l l' : Plane}
    (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hy : |y 0| ≤ 1 ∧ |y 1| ≤ 1)
    (hl : |l 0| ≤ 1 ∧ |l 1| ≤ 1) (hl' : |l' 0| ≤ 1 ∧ |l' 1| ≤ 1)
    (hxl : |residual x l| ≤ ρ) (hyl : |residual y l| ≤ ρ)
    (hxl' : |residual x l'| ≤ ρ) (hyl' : |residual y l'| ≤ ρ) :
    dist l l' * dist x y ≤ 32 * ρ := by
  have ha : |l 0 - l' 0| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hv := incident_vertical_bound hl.1 hxl hyl
  have hp := incident_slope_product hxl hyl hxl' hyl'
  have hi := incident_intercept_bound hx.1 hxl hxl'
  have hxy : dist x y ≤ 2 * |x 0 - y 0| + 2 * ρ := by
    linarith [plane_dist_le x y]
  have hslope : |l 0 - l' 0| * dist x y ≤ 12 * ρ := by
    have hh := mul_le_mul_of_nonneg_left hxy (abs_nonneg (l 0 - l' 0))
    have hh' := mul_le_mul_of_nonneg_right ha hρ
    nlinarith
  have hline : dist l l' ≤ 2 * |l 0 - l' 0| + 2 * ρ := by
    linarith [plane_dist_le l l']
  have hh := mul_le_mul_of_nonneg_right hline (dist_nonneg (x := x) (y := y))
  have hxy' := mul_le_mul_of_nonneg_left (plane_dist_le_four hx hy) hρ
  nlinarith

theorem common_lines_clipped {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {x y l l' : Plane}
    (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hy : |y 0| ≤ 1 ∧ |y 1| ≤ 1)
    (hl : |l 0| ≤ 1 ∧ |l 1| ≤ 1) (hl' : |l' 0| ≤ 1 ∧ |l' 1| ≤ 1)
    (hxl : |residual x l| ≤ ρ) (hyl : |residual y l| ≤ ρ)
    (hxl' : |residual x l'| ≤ ρ) (hyl' : |residual y l'| ≤ ρ) :
    dist l l' ≤ 32 * ρ / clippedDistance ρ x y := by
  apply (le_div_iff₀ (hρ.trans_le (clippedDistance_bounds hρ1 x y).1)).mpr
  unfold clippedDistance
  rw [mul_max_of_nonneg _ _ (dist_nonneg (x := l) (y := l'))]
  apply max_le
  · have hh := mul_le_mul_of_nonneg_right (plane_dist_le_four hl hl') hρ.le
    linarith
  · exact (mul_le_mul_of_nonneg_left (min_le_right 1 (dist x y))
      (dist_nonneg (x := l) (y := l'))).trans
      (common_lines_distance_product hρ.le hx hy hl hl' hxl hyl hxl' hyl')


theorem Nonconcentrated.count_le {E : Type*} [PseudoMetricSpace E]
    {ρ d C : ℝ} {P : Finset E} (h : Nonconcentrated ρ d C P)
    (hC : 1 ≤ C) (hd : 0 ≤ d) (z : E) (r : ℝ) (hr : ρ ≤ r) :
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * r ^ d * P.card := by
  classical
  by_cases hr1 : r ≤ 1
  · exact h z r hr hr1
  · have hp : 1 ≤ r ^ d := Real.one_le_rpow (le_of_not_ge hr1) hd
    have hCp : 1 ≤ C * r ^ d := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hp)]
    have hcard : ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le P (fun x => dist x z ≤ r)
    exact hcard.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hCp)

/-- The common-line count resulting from the nonconcentration at one point. -/
theorem Configuration.inter_card_le {ρ η s d M t : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (ht : 0 ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) :
    (((T x) ∩ (T y)).card : ℝ) ≤
      64 * ρ ^ (-η) * ρ ^ t * (clippedDistance ρ x y) ^ (-t) * M := by
  classical
  have hM := h.mass_nonneg
  have hD := clippedDistance_bounds hρ1 x y
  have hDp : 0 < clippedDistance ρ x y := hρ.trans_le hD.1
  have hC : 1 ≤ ρ ^ (-η) := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
    simpa only [Real.rpow_zero] using hh
  by_cases hne : ((T x) ∩ (T y)).Nonempty
  · obtain ⟨l₀, hl₀⟩ := hne
    have hl₀x := (Finset.mem_inter.mp hl₀).1
    have hl₀y := (Finset.mem_inter.mp hl₀).2
    let r : ℝ := 32 * ρ / clippedDistance ρ x y
    have hρr : ρ ≤ r := by
      apply (le_div_iff₀ hDp).mpr
      have hh := mul_le_mul_of_nonneg_left hD.2 hρ.le
      nlinarith
    have hsub : (T x) ∩ (T y) ⊆ (T x).filter (fun l => dist l l₀ ≤ r) := by
      intro l hl
      obtain ⟨hlx, hly⟩ := Finset.mem_inter.mp hl
      refine Finset.mem_filter.mpr ⟨hlx, ?_⟩
      exact common_lines_clipped hρ hρ1 (h.point_bound x hx) (h.point_bound y hy)
        (h.line_bound x hx l hlx) (h.line_bound x hx l₀ hl₀x)
        (h.incident x hx l hlx) (h.incident y hy l hly)
        (h.incident x hx l₀ hl₀x) (h.incident y hy l₀ hl₀y)
    have hq1 : ρ / clippedDistance ρ x y ≤ 1 := (div_le_one hDp).mpr hD.1
    have hqp : 0 < ρ / clippedDistance ρ x y := div_pos hρ hDp
    have h32 : (32 : ℝ) ^ s ≤ 32 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32) hs1
    have hqpow : (ρ / clippedDistance ρ x y) ^ s ≤
        (ρ / clippedDistance ρ x y) ^ t :=
      Real.rpow_le_rpow_of_exponent_ge hqp hq1 hts
    have hrpow : r ^ s ≤ 32 * ρ ^ t * (clippedDistance ρ x y) ^ (-t) := by
      calc
        r ^ s = (32 : ℝ) ^ s * (ρ / clippedDistance ρ x y) ^ s := by
          dsimp [r]
          rw [mul_div_assoc, Real.mul_rpow (by norm_num) hqp.le]
        _ ≤ 32 * (ρ / clippedDistance ρ x y) ^ t :=
          mul_le_mul h32 hqpow (Real.rpow_nonneg hqp.le _) (by norm_num)
        _ = _ := by
          rw [Real.div_rpow hρ.le hDp.le, Real.rpow_neg hDp.le]
          ring
    calc
      (((T x) ∩ (T y)).card : ℝ) ≤
          (((T x).filter (fun l => dist l l₀ ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ ρ ^ (-η) * r ^ s * (T x).card :=
        (h.line_nc x hx).count_le hC (ht.trans hts) l₀ r hρr
      _ ≤ ρ ^ (-η) * (32 * ρ ^ t * (clippedDistance ρ x y) ^ (-t)) * (2 * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hρ.le _))
          (h.card_upper x hx) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

theorem sum_member_card {Y : Type*} [DecidableEq Y] {U V : Finset Y} (h : V ⊆ U) :
    ∑ y ∈ U, (if y ∈ V then (1 : ℝ) else 0) = (V.card : ℝ) := by
  have hfilter : U.filter (fun y => y ∈ V) = V := by
    ext y
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hy => h hy
  simp only [Finset.sum_boole, hfilter]

/-- Cauchy–Schwarz expressed using the sizes of pairwise fiber intersections. -/
theorem incidence_cauchy {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (T : X → Finset Y) :
    (∑ x ∈ P, ((T x).card : ℝ)) ^ 2 ≤
      ((P.biUnion T).card : ℝ) * ∑ x ∈ P, ∑ y ∈ P, (((T x) ∩ (T y)).card : ℝ) := by
  classical
  let U := P.biUnion T
  let w (x : X) (l : Y) : ℝ := if l ∈ T x then 1 else 0
  have hmass : ∑ l ∈ U, ∑ x ∈ P, w x l = ∑ x ∈ P, ((T x).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    exact sum_member_card (Finset.subset_biUnion_of_mem T hx)
  have henergy : ∑ l ∈ U, (∑ x ∈ P, w x l) ^ 2 =
      ∑ x ∈ P, ∑ y ∈ P, (((T x) ∩ (T y)).card : ℝ) := by
    calc
      _ = ∑ l ∈ U, ∑ x ∈ P, ∑ y ∈ P, w x l * w y l := by
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ x ∈ P, ∑ y ∈ P, ∑ l ∈ U, w x l * w y l := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        have hh : ∀ l, w x l * w y l = if l ∈ (T x) ∩ (T y) then (1 : ℝ) else 0 := by
          intro l
          simp only [w, Finset.mem_inter]
          split_ifs <;> simp_all
        simp_rw [hh]
        exact sum_member_card ((Finset.inter_subset_left).trans (Finset.subset_biUnion_of_mem T hx))
  have hh := sq_sum_le_card_mul_sum_sq (s := U) (f := fun l => ∑ x ∈ P, w x l)
  simpa only [hmass, henergy] using hh


theorem Configuration.total_collision_le {ρ η s d M t : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (ht : 0 ≤ t) (htd : t < d) (hts : t ≤ s) (hs1 : s ≤ 1) :
    ∑ x ∈ P, ∑ y ∈ P, (((T x) ∩ (T y)).card : ℝ) ≤
      64 * (ρ ^ (-η)) ^ 2 * energyConstant d t * ρ ^ t * M * (P.card : ℝ) ^ 2 := by
  classical
  have hC : 1 ≤ ρ ^ (-η) := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
    simpa only [Real.rpow_zero] using hh
  have hM := h.mass_nonneg
  have hrow (x : Plane) (hx : x ∈ P) :
      ∑ y ∈ P, (((T x) ∩ (T y)).card : ℝ) ≤
        (64 * ρ ^ (-η) * ρ ^ t * M) *
          (ρ ^ (-η) * (P.card : ℝ) * energyConstant d t) := by
    have he : ∑ y ∈ P, (clippedDistance ρ x y) ^ (-t) ≤
        ρ ^ (-η) * (P.card : ℝ) * energyConstant d t := by
      rw [← Finset.sum_coe_sort P (fun y : Plane => (clippedDistance ρ x y) ^ (-t))]
      exact h.point_nc.clipped_energy hρ hρ1 hC ht htd x
    calc
      _ ≤ ∑ y ∈ P, 64 * ρ ^ (-η) * ρ ^ t * (clippedDistance ρ x y) ^ (-t) * M := by
        exact Finset.sum_le_sum (fun y hy => h.inter_card_le hρ hρ1 hη ht hts hs1 hx hy)
      _ = (64 * ρ ^ (-η) * ρ ^ t * M) *
          ∑ y ∈ P, (clippedDistance ρ x y) ^ (-t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  calc
    _ ≤ ∑ _x ∈ P, (64 * ρ ^ (-η) * ρ ^ t * M) *
        (ρ ^ (-η) * (P.card : ℝ) * energyConstant d t) :=
      Finset.sum_le_sum (fun x hx => hrow x hx)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The classical energy bound, with explicit dependence on the input loss. -/
theorem Configuration.energy_lower_bound {ρ η s d M t : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (ht : 0 ≤ t) (htd : t < d) (hts : t ≤ s) (hs1 : s ≤ 1) :
    (1 / (64 * energyConstant d t)) * ρ ^ (-t + 2 * η) * M ≤
      ((P.biUnion T).card : ℝ) := by
  classical
  have hK := energyConstant_pos htd
  have hM := h.mass_nonneg
  by_cases hMpos : 0 < M
  · have hn : 0 < (P.card : ℝ) := Nat.cast_pos.mpr h.nonempty.card_pos
    have hmass : (P.card : ℝ) * M ≤ ∑ x ∈ P, ((T x).card : ℝ) := by
      calc
        _ = ∑ _x ∈ P, M := by simp
        _ ≤ _ := Finset.sum_le_sum h.card_lower
    have hsquare : ((P.card : ℝ) * M) ^ 2 ≤ (∑ x ∈ P, ((T x).card : ℝ)) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr hmass
    have hcollision := h.total_collision_le hρ hρ1 hη ht htd hts hs1
    have hall : ((P.card : ℝ) * M) ^ 2 ≤
        ((P.biUnion T).card : ℝ) *
          (64 * (ρ ^ (-η)) ^ 2 * energyConstant d t * ρ ^ t * M * (P.card : ℝ) ^ 2) :=
      hsquare.trans ((incidence_cauchy P T).trans
        (mul_le_mul_of_nonneg_left hcollision (Nat.cast_nonneg _)))
    have hcancel : 0 < (P.card : ℝ) ^ 2 * M := by positivity
    have hmass' : M ≤ (64 * (ρ ^ (-η)) ^ 2 * energyConstant d t * ρ ^ t) *
        ((P.biUnion T).card : ℝ) := by
      apply le_of_mul_le_mul_left (a := (P.card : ℝ) ^ 2 * M) _ hcancel
      calc
        ((P.card : ℝ) ^ 2 * M) * M = ((P.card : ℝ) * M) ^ 2 := by ring
        _ ≤ _ := hall
        _ = _ := by ring
    have hfactor : 0 < 64 * (ρ ^ (-η)) ^ 2 * energyConstant d t * ρ ^ t := by positivity
    apply (mul_le_mul_iff_right₀ hfactor).mp
    have hinverse : (64 * (ρ ^ (-η)) ^ 2 * energyConstant d t * ρ ^ t) *
        ((1 / (64 * energyConstant d t)) * ρ ^ (-t + 2 * η)) = 1 := by
      calc
        _ = (64 * energyConstant d t * (1 / (64 * energyConstant d t))) *
            (ρ ^ (-η) * ρ ^ (-η) * ρ ^ t * ρ ^ (-t + 2 * η)) := by ring
        _ = 1 := by
          rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ,
            show -η + -η + t + (-t + 2 * η) = 0 by ring, Real.rpow_zero]
          field_simp
    calc
      _ = M := by rw [← mul_assoc, hinverse, one_mul]
      _ ≤ _ := hmass'
  · have hMzero : M = 0 := le_antisymm (le_of_not_gt hMpos) hM
    rw [hMzero, mul_zero]
    exact Nat.cast_nonneg _

/-- The sharp estimate follows from the classical energy method whenever its
requested gain is at most the dimension of the direction fibers. -/
theorem estimate_of_sharp_le_s {s d α : ℝ} (hs1 : s ≤ 1) (hα : 0 < α)
    (hχs : sharpExponent s d ≤ s) : Estimate s d α := by
  classical
  by_cases hlarge : sharpExponent s d ≤ α
  · exact estimate_of_large_loss s d α hlarge
  have hαχ : α < sharpExponent s d := lt_of_not_ge hlarge
  let t := sharpExponent s d - α / 2
  let η := α / 8
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hχd : sharpExponent s d ≤ d :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htd : t < d := by dsimp [t]; linarith
  have hts : t ≤ s := by dsimp [t]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : 0 < 1 / (64 * energyConstant d t) := by
    exact one_div_pos.mpr (mul_pos (by norm_num) (energyConstant_pos htd))
  refine ⟨η, 1, 1 / (64 * energyConstant d t), hη, zero_lt_one, hc, ?_⟩
  intro ρ hρ hρ1 P M T h
  have hp : ρ ^ (-sharpExponent s d + α) ≤ ρ ^ (-t + 2 * η) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [t, η]; linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
    h.mass_nonneg).trans (h.energy_lower_bound hρ hρ1.le hη.le ht htd hts hs1)

theorem estimate_of_d_le_s {s d α : ℝ} (hs1 : s ≤ 1) (hds : d ≤ s)
    (hα : 0 < α) : Estimate s d α := by
  apply estimate_of_sharp_le_s hs1 hα
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans hds

theorem estimate_of_s_eq_one {d α : ℝ} (hα : 0 < α) : Estimate 1 d α :=
  estimate_of_sharp_le_s le_rfl hα (min_le_left _ _)

end Submission.Lib.BR3Incidence
