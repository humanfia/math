-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/WeightedRobust.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Robust

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0782 at commit cfcf86ce9924, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/WeightedRobust.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
/-!
# Bad mass of configurations with weighted points

Adapted by session x0782 from `Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Robust`
(accepted o207; x0608's `level_bad_le` and `bad_mass_le`, which assume uniform point
weights). Here the points carry arbitrary weights `w` forming a probability on `Y`, and
nonconcentration is asked of the point MEASURE: the weight of every ball of radius `r` is at
most `A * r ^ d`. This is the form in which a tube chart supplies its points: the conditional
point marginal of a coarse tube is not uniform.

The proof follows o207's: on one dyadic level of the line law the heavy pairs form an
admissible configuration, which a cardinality bound makes too large for its total mean mass.
The new step selects one dyadic class of point weights carrying a `1/(4K)` share of the level
mass, so that the selected points have uniform weights up to a factor two; their normalized
nonconcentration constant is `8 K A / δ`.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WeightedRobust

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (Adm exists_level)
open scoped Classical

/-- Weighted configurations: a probability `w` on the points whose ball masses are
`d`-nonconcentrated, and `s`-nonconcentrated line laws, with constant `A`. -/
structure WWCfg (ρ A K s d : ℝ) (Y : Finset Plane) (w : Plane → ℝ)
    (Sp : Plane → Finset Plane) (ν : Plane → Plane → ℝ) : Prop where
  A_nonneg : 0 ≤ A
  ne : Y.Nonempty
  box : ∀ y ∈ Y, |y 0| ≤ 1 ∧ |y 1| ≤ 1
  sep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ρ ≤ dist y y'
  wnonneg : ∀ y ∈ Y, 0 ≤ w y
  wtotal : ∑ y ∈ Y, w y = 1
  wnc : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ∑ y ∈ Y.filter (fun y => dist y z ≤ r), w y ≤ A * r ^ d
  nonneg : ∀ y ∈ Y, ∀ l, 0 ≤ ν y l
  total : ∀ y ∈ Y, ∑ l ∈ Sp y, ν y l = 1
  lbox : ∀ y ∈ Y, ∀ l ∈ Sp y, |l 0| ≤ 1 ∧ |l 1| ≤ 1
  lsep : ∀ y ∈ Y, ∀ l ∈ Sp y, ∀ l' ∈ Sp y, l ≠ l' → ρ ≤ dist l l'
  inc : ∀ y ∈ Y, ∀ l ∈ Sp y, |y 1 - l 0 * y 0 - l 1| ≤ K * ρ
  lnc : ∀ y ∈ Y, ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ∑ l ∈ (Sp y).filter (fun l => dist l z ≤ r), ν y l ≤ A * r ^ s

/-- The weighted mean line law. -/
noncomputable def νbarW (Y : Finset Plane) (w : Plane → ℝ) (Sp : Plane → Finset Plane)
    (ν : Plane → Plane → ℝ) (l : Plane) : ℝ :=
  ∑ y ∈ Y, w y * (if l ∈ Sp y then ν y l else 0)

variable {ρ A K s d : ℝ} {Y : Finset Plane} {w : Plane → ℝ} {Sp : Plane → Finset Plane}
  {ν : Plane → Plane → ℝ}

theorem w_le_one (hW : WWCfg ρ A K s d Y w Sp ν) {y : Plane} (hy : y ∈ Y) : w y ≤ 1 := by
  rw [← hW.wtotal]
  exact Finset.single_le_sum (fun y' hy' => hW.wnonneg y' hy') hy

theorem sum_νbarW (hW : WWCfg ρ A K s d Y w Sp ν) :
    ∑ l ∈ Y.biUnion Sp, νbarW Y w Sp ν l = 1 := by
  unfold νbarW
  rw [Finset.sum_comm]
  have : ∀ y ∈ Y, ∑ l ∈ Y.biUnion Sp, w y * (if l ∈ Sp y then ν y l else 0) = w y := by
    intro y hy
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    have hfil : (Y.biUnion Sp).filter (fun l => l ∈ Sp y) = Sp y := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨y, hy, h⟩, h⟩⟩
    rw [hfil, hW.total y hy, mul_one]
  rw [Finset.sum_congr rfl this, hW.wtotal]

theorem νbarW_nonneg (hW : WWCfg ρ A K s d Y w Sp ν) (l : Plane) :
    0 ≤ νbarW Y w Sp ν l := by
  unfold νbarW
  apply Finset.sum_nonneg
  intro y hy
  apply mul_nonneg (hW.wnonneg y hy)
  split_ifs
  · exact hW.nonneg y hy l
  · exact le_rfl

/-- Few lines are heavy for the weighted mean law. -/
theorem card_heavyW_le (hW : WWCfg ρ A K s d Y w Sp ν) {t : ℝ} (ht : 0 < t) :
    (((Y.biUnion Sp).filter (fun l => t < νbarW Y w Sp ν l)).card : ℝ) ≤ 1 / t := by
  rw [le_div_iff₀ ht]
  have h1 : ∑ l ∈ (Y.biUnion Sp).filter (fun l => t < νbarW Y w Sp ν l), t ≤
      ∑ l ∈ (Y.biUnion Sp).filter (fun l => t < νbarW Y w Sp ν l), νbarW Y w Sp ν l :=
    Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2.le
  have h2 : ∑ l ∈ (Y.biUnion Sp).filter (fun l => t < νbarW Y w Sp ν l), νbarW Y w Sp ν l ≤
      ∑ l ∈ Y.biUnion Sp, νbarW Y w Sp ν l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun l _ _ => νbarW_nonneg hW l)
  rw [sum_νbarW hW, Finset.sum_const, nsmul_eq_mul] at *
  linarith

/-- The mass of one line law on a subset of its support is at most one. -/
theorem mass_le_oneW (hW : WWCfg ρ A K s d Y w Sp ν) {y : Plane} (hy : y ∈ Y)
    (W : Finset Plane) (hWs : W ⊆ Sp y) : ∑ l ∈ W, ν y l ≤ 1 := by
  rw [← hW.total y hy]
  exact Finset.sum_le_sum_of_subset_of_nonneg hWs (fun l _ _ => hW.nonneg y hy l)

/-- One dyadic class of point weights carries a `1/(4K)` share of a set of weight `δ/2`. -/
theorem exists_weight_class (hW : WWCfg ρ A K s d Y w Sp ν) {δ : ℝ} (hδ : 0 < δ)
    {Kc : ℕ} (hKc : 1 ≤ Kc) (hcard : (Y.card : ℝ) * (1 / 2 : ℝ) ^ Kc ≤ δ / 4)
    {Y' : Finset Plane} (hY'Y : Y' ⊆ Y) (hY'w : δ / 2 ≤ ∑ y ∈ Y', w y) :
    ∃ k < Kc, δ / (4 * Kc) ≤ ∑ y ∈ Y'.filter (fun y => (1 / 2 : ℝ) ^ (k + 1) < w y ∧
      w y ≤ (1 / 2 : ℝ) ^ k), w y := by
  -- the light points carry little weight
  have hlight : ∑ y ∈ Y'.filter (fun y => w y ≤ (1 / 2 : ℝ) ^ Kc), w y ≤ δ / 4 := by
    calc ∑ y ∈ Y'.filter (fun y => w y ≤ (1 / 2 : ℝ) ^ Kc), w y
        ≤ ∑ _y ∈ Y'.filter (fun y => w y ≤ (1 / 2 : ℝ) ^ Kc), (1 / 2 : ℝ) ^ Kc :=
          Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
      _ = ((Y'.filter (fun y => w y ≤ (1 / 2 : ℝ) ^ Kc)).card : ℝ) * (1 / 2 : ℝ) ^ Kc := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y.card : ℝ) * (1 / 2 : ℝ) ^ Kc := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans hY'Y)
      _ ≤ δ / 4 := hcard
  have hheavy : δ / 4 ≤ ∑ y ∈ Y'.filter (fun y => ¬ w y ≤ (1 / 2 : ℝ) ^ Kc), w y := by
    have := Finset.sum_filter_add_sum_filter_not Y' (fun y => w y ≤ (1 / 2 : ℝ) ^ Kc) w
    linarith
  -- every heavy point lies in one of the first `Kc` classes
  have hcover : ∑ y ∈ Y'.filter (fun y => ¬ w y ≤ (1 / 2 : ℝ) ^ Kc), w y ≤
      ∑ k ∈ Finset.range Kc, ∑ y ∈ Y'.filter (fun y => (1 / 2 : ℝ) ^ (k + 1) < w y ∧
        w y ≤ (1 / 2 : ℝ) ^ k), w y := by
    have hpt : ∀ y ∈ Y', (if ¬ w y ≤ (1 / 2 : ℝ) ^ Kc then w y else 0) ≤
        ∑ k ∈ Finset.range Kc, (if (1 / 2 : ℝ) ^ (k + 1) < w y ∧ w y ≤ (1 / 2 : ℝ) ^ k
          then w y else 0) := by
      intro y hy
      have hw0 : 0 ≤ w y := hW.wnonneg y (hY'Y hy)
      have hnn : 0 ≤ ∑ k ∈ Finset.range Kc, (if (1 / 2 : ℝ) ^ (k + 1) < w y ∧
          w y ≤ (1 / 2 : ℝ) ^ k then w y else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw0]
      by_cases hlt : w y ≤ (1 / 2 : ℝ) ^ Kc
      · simp only [hlt, not_true_eq_false, if_false]
        exact hnn
      · simp only [hlt, not_false_eq_true, if_true]
        obtain ⟨k, hkK, hlo, hhi⟩ := exists_level (w_le_one hW (hY'Y hy)) (not_le.mp hlt)
        have := Finset.single_le_sum (f := fun k => if (1 / 2 : ℝ) ^ (k + 1) < w y ∧
            w y ≤ (1 / 2 : ℝ) ^ k then w y else 0)
          (fun i _ => by split_ifs <;> simp [hw0]) (Finset.mem_range.mpr hkK)
        simp only [hlo, hhi, and_self, if_true] at this
        exact this
    calc ∑ y ∈ Y'.filter (fun y => ¬ w y ≤ (1 / 2 : ℝ) ^ Kc), w y
        = ∑ y ∈ Y', (if ¬ w y ≤ (1 / 2 : ℝ) ^ Kc then w y else 0) := Finset.sum_filter _ _
      _ ≤ ∑ y ∈ Y', ∑ k ∈ Finset.range Kc, (if (1 / 2 : ℝ) ^ (k + 1) < w y ∧
            w y ≤ (1 / 2 : ℝ) ^ k then w y else 0) := Finset.sum_le_sum hpt
      _ = ∑ k ∈ Finset.range Kc, ∑ y ∈ Y', (if (1 / 2 : ℝ) ^ (k + 1) < w y ∧
            w y ≤ (1 / 2 : ℝ) ^ k then w y else 0) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range Kc, ∑ y ∈ Y'.filter (fun y => (1 / 2 : ℝ) ^ (k + 1) < w y ∧
            w y ≤ (1 / 2 : ℝ) ^ k), w y := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_filter]
  -- pigeonhole over the classes
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ k ∈ Finset.range Kc, ∑ y ∈ Y'.filter (fun y => (1 / 2 : ℝ) ^ (k + 1) < w y ∧
      w y ≤ (1 / 2 : ℝ) ^ k), w y < ∑ _k ∈ Finset.range Kc, δ / (4 * Kc) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    · intro k hk
      exact hcon k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hKpos : (0 : ℝ) < Kc := by exact_mod_cast (by omega : 0 < Kc)
  have : (Kc : ℝ) * (δ / (4 * Kc)) = δ / 4 := by field_simp
  linarith

/-- One dyadic level of the line laws carries little weighted heavy mass. -/
theorem level_bad_leW {η' X θ δ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hδ : 0 < δ)
    (Extra : Finset Plane → Prop) (hmono : ∀ A B, A ⊆ B → Extra B → Extra A)
    (hX : ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Adm ρ η' K s d P m T → Extra P → X * m ≤ ((P.biUnion T).card : ℝ))
    (hW : WWCfg ρ A K s d Y w Sp ν) (hYex : Extra Y)
    {Kc : ℕ} (hKc : 1 ≤ Kc) (hcard : (Y.card : ℝ) * (1 / 2 : ℝ) ^ Kc ≤ δ / 4)
    (hδη : 8 * Kc / δ * A ≤ ρ ^ (-η')) (hδX : 4 < δ * X * θ) (j : ℕ) :
    ∑ y ∈ Y, w y * ∑ l ∈ (Sp y).filter (fun l => (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
        ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l), ν y l ≤ δ := by
  by_contra hcon
  push_neg at hcon
  set Wt : Plane → Finset Plane := fun y => (Sp y).filter (fun l =>
    (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧ ν y l ≤ (1 / 2 : ℝ) ^ j ∧
      θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l) with hWt
  set L : Plane → ℝ := fun y => ∑ l ∈ Wt y, ν y l with hL
  have hL1 : ∀ y ∈ Y, L y ≤ 1 := fun y hy => mass_le_oneW hW hy _ (Finset.filter_subset _ _)
  have hL0 : ∀ y ∈ Y, 0 ≤ L y := fun y hy =>
    Finset.sum_nonneg fun l _ => hW.nonneg y hy l
  set Y' := Y.filter (fun y => δ / 2 ≤ L y) with hY'
  -- the points carrying level mass have weight at least `δ/2`
  have hY'w : δ / 2 ≤ ∑ y ∈ Y', w y := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Y (fun y => δ / 2 ≤ L y)
      (fun y => w y * L y)
    have hA : ∑ y ∈ Y', w y * L y ≤ ∑ y ∈ Y', w y :=
      Finset.sum_le_sum fun y hy => by
        have hyY := (Finset.mem_filter.mp hy).1
        nlinarith [hW.wnonneg y hyY, hL1 y hyY]
    have hB : ∑ y ∈ Y.filter (fun y => ¬ δ / 2 ≤ L y), w y * L y ≤ δ / 2 := by
      calc ∑ y ∈ Y.filter (fun y => ¬ δ / 2 ≤ L y), w y * L y
          ≤ ∑ y ∈ Y.filter (fun y => ¬ δ / 2 ≤ L y), w y * (δ / 2) :=
            Finset.sum_le_sum fun y hy => by
              have hyY := (Finset.mem_filter.mp hy).1
              exact mul_le_mul_of_nonneg_left (not_le.mp (Finset.mem_filter.mp hy).2).le
                (hW.wnonneg y hyY)
        _ ≤ ∑ y ∈ Y, w y * (δ / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun y hy _ => mul_nonneg (hW.wnonneg y hy) (by positivity))
        _ = δ / 2 := by rw [← Finset.sum_mul, hW.wtotal, one_mul]
    have hsum : ∑ y ∈ Y, w y * L y = ∑ y ∈ Y, w y * ∑ l ∈ Wt y, ν y l := rfl
    linarith
  -- one weight class carries a fixed share
  obtain ⟨k, hkK, hkw⟩ := exists_weight_class hW hδ hKc hcard (Finset.filter_subset _ _) hY'w
  set Y'' := Y'.filter (fun y => (1 / 2 : ℝ) ^ (k + 1) < w y ∧ w y ≤ (1 / 2 : ℝ) ^ k)
    with hY''
  have hKpos : (0 : ℝ) < Kc := by exact_mod_cast (by omega : 0 < Kc)
  have hY''sub : Y'' ⊆ Y := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  -- the class is large
  have hY''card : 2 ^ k * (δ / (4 * Kc)) ≤ Y''.card := by
    have hle : ∑ y ∈ Y'', w y ≤ Y''.card * (1 / 2 : ℝ) ^ k := by
      calc ∑ y ∈ Y'', w y ≤ ∑ _y ∈ Y'', (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2.2
        _ = Y''.card * (1 / 2 : ℝ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc 2 ^ k * (δ / (4 * Kc)) ≤ 2 ^ k * (Y''.card * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hkw.trans hle) (by positivity)
      _ = Y''.card := by rw [mul_comm ((Y''.card : ℝ)), ← mul_assoc, hpow, one_mul]
  have hY''pos : (0 : ℝ) < Y''.card :=
    lt_of_lt_of_le (by positivity) hY''card
  -- the common number of lines kept per point
  set m' : ℕ := ⌈(2 : ℝ) ^ j * δ / 2⌉₊ with hm'
  have hm'pos : 0 < m' := Nat.ceil_pos.mpr (by positivity)
  have hm'ge : (2 : ℝ) ^ j * δ / 2 ≤ m' := Nat.le_ceil _
  have hpow : ∀ i : ℕ, (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by
    intro i; rw [← mul_pow]; norm_num
  have hWcard : ∀ y ∈ Y'', m' ≤ (Wt y).card := by
    intro y hy
    have hyY' := (Finset.mem_filter.mp hy).1
    have hLy := (Finset.mem_filter.mp hyY').2
    have hle : L y ≤ (Wt y).card * (1 / 2 : ℝ) ^ j := by
      calc L y ≤ ∑ _l ∈ Wt y, (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2.2.1
        _ = (Wt y).card * (1 / 2 : ℝ) ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
    have hreal : (2 : ℝ) ^ j * δ / 2 ≤ (Wt y).card := by
      have h2 : (2 : ℝ) ^ j * (δ / 2) ≤ (2 : ℝ) ^ j * ((Wt y).card * (1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (hLy.trans hle) (by positivity)
      have h3 : (2 : ℝ) ^ j * ((Wt y).card * (1 / 2 : ℝ) ^ j) = (Wt y).card := by
        rw [mul_comm ((Wt y).card : ℝ), ← mul_assoc, mul_comm ((2 : ℝ) ^ j), hpow, one_mul]
      linarith
    exact Nat.ceil_le.mpr hreal
  have hchoose : ∀ y, ∃ T : Finset Plane, y ∈ Y'' → T ⊆ Wt y ∧ T.card = m' := by
    intro y
    by_cases hy : y ∈ Y''
    · obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (hWcard y hy)
      exact ⟨T, fun _ => ⟨hT, hTc⟩⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose T' hT' using hchoose
  have hA0 : 0 ≤ A := hW.A_nonneg
  have h4A : 4 / δ * A ≤ ρ ^ (-η') := by
    refine le_trans ?_ hδη
    apply mul_le_mul_of_nonneg_right _ hA0
    apply div_le_div_of_nonneg_right _ hδ.le
    have : (1 : ℝ) ≤ Kc := by exact_mod_cast hKc
    linarith
  -- the subconfiguration is admissible
  have hadm : Adm ρ η' K s d Y'' m' T' := by
    refine ⟨Finset.card_pos.mp (by exact_mod_cast hY''pos),
      fun x hx => hW.box x (hY''sub hx),
      fun x hx y hy hxy => hW.sep x (hY''sub hx) y (hY''sub hy) hxy, ?_, hm'pos, ?_⟩
    · intro z r hr hr1
      have hrs : 0 ≤ r ^ d := Real.rpow_nonneg (hρ.le.trans hr) _
      -- each class point has weight above `(1/2)^(k+1)`
      have hcnt : ((Y''.filter (fun x => dist x z ≤ r)).card : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤
          A * r ^ d := by
        calc ((Y''.filter (fun x => dist x z ≤ r)).card : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
            = ∑ _y ∈ Y''.filter (fun x => dist x z ≤ r), (1 / 2 : ℝ) ^ (k + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ Y''.filter (fun x => dist x z ≤ r), w y :=
              Finset.sum_le_sum fun y hy =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1.le
          _ ≤ ∑ y ∈ Y.filter (fun x => dist x z ≤ r), w y := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · exact Finset.filter_subset_filter _ hY''sub
              · intro y hy _
                exact hW.wnonneg y (Finset.mem_filter.mp hy).1
          _ ≤ A * r ^ d := hW.wnc z r hr hr1
      have hcnt' : ((Y''.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          2 ^ (k + 1) * (A * r ^ d) := by
        have h2 : ((Y''.filter (fun x => dist x z ≤ r)).card : ℝ) =
            ((Y''.filter (fun x => dist x z ≤ r)).card : ℝ) * (1 / 2 : ℝ) ^ (k + 1) *
              2 ^ (k + 1) := by
          rw [mul_assoc, hpow, mul_one]
        rw [h2]
        have h3 := mul_le_mul_of_nonneg_right hcnt (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
        linarith
      calc ((Y''.filter (fun x => dist x z ≤ r)).card : ℝ)
          ≤ 2 ^ (k + 1) * (A * r ^ d) := hcnt'
        _ = (8 * Kc / δ * A) * r ^ d * (2 ^ k * (δ / (4 * Kc))) := by
            rw [pow_succ]; field_simp; ring
        _ ≤ ρ ^ (-η') * r ^ d * Y''.card := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hδη hrs) hY''card (by positivity)
            exact mul_nonneg (Real.rpow_pos_of_pos hρ _).le hrs
    · intro x hx
      obtain ⟨hTsub, hTc⟩ := hT' x hx
      have hxY := hY''sub hx
      refine ⟨hTc, fun l hl => hW.lbox x hxY l ((Finset.filter_subset _ _) (hTsub hl)),
        fun l hl l' hl' hll => hW.lsep x hxY l ((Finset.filter_subset _ _) (hTsub hl)) l'
          ((Finset.filter_subset _ _) (hTsub hl')) hll, ?_,
        fun l hl => hW.inc x hxY l ((Finset.filter_subset _ _) (hTsub hl))⟩
      intro z r hr hr1
      have hlnc := hW.lnc x hxY z r hr hr1
      have hcount : (((T' x).filter (fun l => dist l z ≤ r)).card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤
          ∑ l ∈ (Sp x).filter (fun l => dist l z ≤ r), ν x l := by
        calc (((T' x).filter (fun l => dist l z ≤ r)).card : ℝ) * (1 / 2 : ℝ) ^ (j + 1)
            = ∑ _l ∈ (T' x).filter (fun l => dist l z ≤ r), (1 / 2 : ℝ) ^ (j + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ l ∈ (T' x).filter (fun l => dist l z ≤ r), ν x l := by
              apply Finset.sum_le_sum
              intro l hl
              exact (Finset.mem_filter.mp (hTsub (Finset.mem_filter.mp hl).1)).2.1.le
          _ ≤ ∑ l ∈ (Sp x).filter (fun l => dist l z ≤ r), ν x l := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro l hl
                obtain ⟨hlT, hld⟩ := Finset.mem_filter.mp hl
                exact Finset.mem_filter.mpr
                  ⟨(Finset.filter_subset _ _) (hTsub hlT), hld⟩
              · intro l _ _
                exact hW.nonneg x hxY l
      have hrs : 0 ≤ r ^ s := Real.rpow_nonneg (hρ.le.trans hr) _
      rw [hTc]
      have hcount' : (((T' x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          2 ^ (j + 1) * (A * r ^ s) := by
        have h1 := hcount.trans hlnc
        have h2 : (((T' x).filter (fun l => dist l z ≤ r)).card : ℝ) =
            (((T' x).filter (fun l => dist l z ≤ r)).card : ℝ) * (1 / 2 : ℝ) ^ (j + 1) *
              2 ^ (j + 1) := by
          rw [mul_assoc, hpow, mul_one]
        rw [h2]
        have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ (j + 1))
        linarith
      have hm'' : 2 ^ (j + 1) * (A * r ^ s) ≤ ρ ^ (-η') * r ^ s * m' := by
        have hstep : 2 ^ (j + 1) * (A * r ^ s) =
            (4 / δ * A) * r ^ s * ((2 : ℝ) ^ j * δ / 2) := by
          rw [pow_succ]; field_simp; ring
        rw [hstep]
        apply mul_le_mul (mul_le_mul_of_nonneg_right h4A hrs) hm'ge (by positivity)
        exact mul_nonneg (Real.rpow_pos_of_pos hρ _).le hrs
      exact hcount'.trans hm''
  -- the cardinality bound against the heavy-line count
  have hXbound := hX Y'' m' T' hadm (hmono Y'' Y hY''sub hYex)
  have hsubH : Y''.biUnion T' ⊆
      (Y.biUnion Sp).filter (fun l => θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l) := by
    intro l hl
    obtain ⟨y, hy, hly⟩ := Finset.mem_biUnion.mp hl
    have hyY := hY''sub hy
    have hlW := (hT' y hy).1 hly
    obtain ⟨hlSp, _, _, hheavy⟩ := Finset.mem_filter.mp hlW
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hyY, hlSp⟩, hheavy⟩
  have hHcard := card_heavyW_le hW (t := θ * (1 / 2 : ℝ) ^ (j + 1)) (by positivity)
  have hU : ((Y''.biUnion T').card : ℝ) ≤ 1 / (θ * (1 / 2 : ℝ) ^ (j + 1)) :=
    (by exact_mod_cast Finset.card_le_card hsubH : ((Y''.biUnion T').card : ℝ) ≤ _).trans
      hHcard
  have hXpos : 0 < X := by
    by_contra hneg
    push Not at hneg
    have : δ * X * θ ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hδ.le hneg
      exact mul_nonpos_of_nonpos_of_nonneg this hθ.le
    linarith
  have hfin : X * ((2 : ℝ) ^ j * δ / 2) ≤ 1 / (θ * (1 / 2 : ℝ) ^ (j + 1)) :=
    (mul_le_mul_of_nonneg_left hm'ge hXpos.le).trans (hXbound.trans hU)
  have hrhs : 1 / (θ * (1 / 2 : ℝ) ^ (j + 1)) = 2 ^ (j + 1) / θ := by
    rw [div_eq_div_iff (by positivity) hθ.ne']
    rw [show (2 : ℝ) ^ (j + 1) * (θ * (1 / 2) ^ (j + 1)) =
      θ * ((1 / 2) ^ (j + 1) * 2 ^ (j + 1)) by ring, hpow]
    ring
  rw [hrhs, le_div_iff₀ hθ] at hfin
  have h2 : X * ((2 : ℝ) ^ j * δ / 2) * θ = (2 : ℝ) ^ (j + 1) * (δ * X * θ / 4) := by
    rw [pow_succ]; ring
  rw [h2] at hfin
  have h2pos : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have : δ * X * θ / 4 ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_left h h2pos
    linarith
  linarith

/-- All levels together: the weighted bad mass is at most `J * δ` plus the light tail,
which the packing bound controls. -/
theorem bad_mass_leW {η' X θ δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hθ : 0 < θ) (hδ : 0 < δ)
    (Extra : Finset Plane → Prop) (hmono : ∀ A B, A ⊆ B → Extra B → Extra A)
    (hX : ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Adm ρ η' K s d P m T → Extra P → X * m ≤ ((P.biUnion T).card : ℝ))
    (hW : WWCfg ρ A K s d Y w Sp ν) (hYex : Extra Y)
    {Kc : ℕ} (hKc : 1 ≤ Kc) (hcard : (Y.card : ℝ) * (1 / 2 : ℝ) ^ Kc ≤ δ / 4)
    (hδη : 8 * Kc / δ * A ≤ ρ ^ (-η')) (hδX : 4 < δ * X * θ) (J : ℕ) :
    ∑ y ∈ Y, w y * ∑ l ∈ (Sp y).filter (fun l => θ * ν y l < νbarW Y w Sp ν l), ν y l ≤
      J * δ + 36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J := by
  -- pointwise decomposition of a bad pair
  have hpt : ∀ y ∈ Y, ∀ l ∈ Sp y,
      (if θ * ν y l < νbarW Y w Sp ν l then ν y l else 0) ≤
        ∑ j ∈ Finset.range J, (if (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧ ν y l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l then ν y l else 0) +
        (if ν y l ≤ (1 / 2 : ℝ) ^ J then ν y l else 0) := by
    intro y hy l hl
    have hν0 := hW.nonneg y hy l
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, (if (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
        ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l
        then ν y l else 0) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hν0]
    split_ifs with hbad htail
    · linarith
    · have hv1 : ν y l ≤ 1 := by
        have := mass_le_oneW hW hy {l} (Finset.singleton_subset_iff.mpr hl)
        simpa using this
      obtain ⟨j, hjJ, hlo, hhi⟩ := exists_level hv1 (not_le.mp htail)
      have hheavy : θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l :=
        lt_trans (mul_lt_mul_of_pos_left hlo hθ) hbad
      have hterm := Finset.single_le_sum (f := fun j => if (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
          ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l
          then ν y l else 0)
        (fun i _ => by split_ifs <;> simp [hν0]) (Finset.mem_range.mpr hjJ)
      simp only [hlo, hhi, hheavy, and_self, if_true] at hterm
      linarith
    · positivity
    · positivity
  -- sum over the lines of one point
  have hrow : ∀ y ∈ Y,
      ∑ l ∈ (Sp y).filter (fun l => θ * ν y l < νbarW Y w Sp ν l), ν y l ≤
        ∑ j ∈ Finset.range J, ∑ l ∈ (Sp y).filter (fun l => (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
          ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l), ν y l +
        36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J := by
    intro y hy
    have hsplit : ∑ l ∈ Sp y, (if θ * ν y l < νbarW Y w Sp ν l then ν y l else 0) ≤
        ∑ l ∈ Sp y, (∑ j ∈ Finset.range J, (if (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
          ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l
          then ν y l else 0) + (if ν y l ≤ (1 / 2 : ℝ) ^ J then ν y l else 0)) :=
      Finset.sum_le_sum fun l hl => hpt y hy l hl
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsplit
    simp_rw [← Finset.sum_filter] at hsplit
    have htail : ∑ l ∈ (Sp y).filter (fun l => ν y l ≤ (1 / 2 : ℝ) ^ J), ν y l ≤
        36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J := by
      calc ∑ l ∈ (Sp y).filter (fun l => ν y l ≤ (1 / 2 : ℝ) ^ J), ν y l
          ≤ ∑ _l ∈ (Sp y).filter (fun l => ν y l ≤ (1 / 2 : ℝ) ^ J), (1 / 2 : ℝ) ^ J :=
            Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2
        _ ≤ ∑ _l ∈ Sp y, (1 / 2 : ℝ) ^ J :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = (Sp y).card * (1 / 2 : ℝ) ^ J := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Submission.Obl.br3_rw_critical_endpoint.Boot.card_le_of_separated hρ hρ1
              (Sp y) (hW.lbox y hy) (hW.lsep y hy)
    linarith
  calc ∑ y ∈ Y, w y * ∑ l ∈ (Sp y).filter (fun l => θ * ν y l < νbarW Y w Sp ν l), ν y l
      ≤ ∑ y ∈ Y, w y * (∑ j ∈ Finset.range J, ∑ l ∈ (Sp y).filter (fun l =>
          (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧ ν y l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l), ν y l +
          36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J) :=
        Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hrow y hy) (hW.wnonneg y hy)
    _ = ∑ j ∈ Finset.range J, ∑ y ∈ Y, w y * ∑ l ∈ (Sp y).filter (fun l =>
          (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧ ν y l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < νbarW Y w Sp ν l), ν y l +
          36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J := by
        simp_rw [mul_add, Finset.mul_sum]
        rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, hW.wtotal, one_mul]
    _ ≤ ∑ _j ∈ Finset.range J, δ + 36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J := by
        gcongr with j hj
        exact level_bad_leW hρ hθ hδ Extra hmono hX hW hYex hKc hcard hδη hδX j
    _ = J * δ + 36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WeightedRobust
