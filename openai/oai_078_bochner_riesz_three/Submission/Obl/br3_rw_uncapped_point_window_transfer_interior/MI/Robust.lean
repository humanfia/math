/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Robust.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Lib.BR3Incidence
import Submission.Obl.br3_rw_critical_endpoint.Cells

/-!
# Cardinality incidence bounds control the bad mass of weighted configurations

A weighted configuration has points `Y` with uniform weights and, for each point,
a probability law `ν y` on a separated set `Sp y` of incident lines whose ball
masses are `s`-nonconcentrated. Its mean line law is `νbar`. If every admissible
(unweighted, exactly regular cardinality) configuration with `m` lines per point
has at least `X * m` lines, then the mass of pairs `(y, l)` with
`θ * ν y l < νbar l` is small, provided `X * θ` is large.

The proof works on dyadic levels of `ν y l`: on one level the heavy lines form an
admissible subconfiguration, which the cardinality bound makes too large for its
total mean mass.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open scoped Classical

/-- Unweighted configurations at scale `ρ` with incidence constant `K`. -/
def Adm (ρ η K s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop :=
  P.Nonempty ∧ (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
    Nonconcentrated ρ d (ρ ^ (-η)) P ∧ 0 < m ∧
    (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (ρ ^ (-η)) (T x) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ K * ρ))

/-- Weighted configurations: uniform point weights and nonconcentrated line laws,
with ball-count constant `A`. -/
structure WCfg (ρ A K s d : ℝ) (Y : Finset Plane) (Sp : Plane → Finset Plane)
    (ν : Plane → Plane → ℝ) : Prop where
  A_nonneg : 0 ≤ A
  ne : Y.Nonempty
  box : ∀ y ∈ Y, |y 0| ≤ 1 ∧ |y 1| ≤ 1
  sep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ρ ≤ dist y y'
  nc : Nonconcentrated ρ d A Y
  nonneg : ∀ y ∈ Y, ∀ l, 0 ≤ ν y l
  total : ∀ y ∈ Y, ∑ l ∈ Sp y, ν y l = 1
  lbox : ∀ y ∈ Y, ∀ l ∈ Sp y, |l 0| ≤ 1 ∧ |l 1| ≤ 1
  lsep : ∀ y ∈ Y, ∀ l ∈ Sp y, ∀ l' ∈ Sp y, l ≠ l' → ρ ≤ dist l l'
  inc : ∀ y ∈ Y, ∀ l ∈ Sp y, |y 1 - l 0 * y 0 - l 1| ≤ K * ρ
  lnc : ∀ y ∈ Y, ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ∑ l ∈ (Sp y).filter (fun l => dist l z ≤ r), ν y l ≤ A * r ^ s

/-- The mean line law of a weighted configuration. -/
noncomputable def νbar (Y : Finset Plane) (Sp : Plane → Finset Plane)
    (ν : Plane → Plane → ℝ) (l : Plane) : ℝ :=
  (∑ y ∈ Y, if l ∈ Sp y then ν y l else 0) / Y.card

theorem sum_νbar {ρ A K s d : ℝ} {Y : Finset Plane} {Sp : Plane → Finset Plane}
    {ν : Plane → Plane → ℝ} (hW : WCfg ρ A K s d Y Sp ν) :
    ∑ l ∈ Y.biUnion Sp, νbar Y Sp ν l = 1 := by
  have hY : (0 : ℝ) < Y.card := by exact_mod_cast hW.ne.card_pos
  unfold νbar
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∀ y ∈ Y, ∑ l ∈ Y.biUnion Sp, (if l ∈ Sp y then ν y l else 0) = 1 := by
    intro y hy
    rw [← Finset.sum_filter]
    have hfil : (Y.biUnion Sp).filter (fun l => l ∈ Sp y) = Sp y := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨y, hy, h⟩, h⟩
    rw [hfil, hW.total y hy]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hY.ne']

theorem νbar_nonneg {ρ A K s d : ℝ} {Y : Finset Plane} {Sp : Plane → Finset Plane}
    {ν : Plane → Plane → ℝ} (hW : WCfg ρ A K s d Y Sp ν) (l : Plane) :
    0 ≤ νbar Y Sp ν l := by
  unfold νbar
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun y hy => by
    split_ifs
    · exact hW.nonneg y hy l
    · exact le_rfl

/-- Few lines are heavy for the mean law. -/
theorem card_heavy_le {ρ A K s d : ℝ} {Y : Finset Plane} {Sp : Plane → Finset Plane}
    {ν : Plane → Plane → ℝ} (hW : WCfg ρ A K s d Y Sp ν) {t : ℝ} (ht : 0 < t) :
    (((Y.biUnion Sp).filter (fun l => t < νbar Y Sp ν l)).card : ℝ) ≤ 1 / t := by
  rw [le_div_iff₀ ht]
  have h1 : ∑ l ∈ (Y.biUnion Sp).filter (fun l => t < νbar Y Sp ν l), t ≤
      ∑ l ∈ (Y.biUnion Sp).filter (fun l => t < νbar Y Sp ν l), νbar Y Sp ν l :=
    Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2.le
  have h2 : ∑ l ∈ (Y.biUnion Sp).filter (fun l => t < νbar Y Sp ν l), νbar Y Sp ν l ≤
      ∑ l ∈ Y.biUnion Sp, νbar Y Sp ν l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun l _ _ => νbar_nonneg hW l)
  rw [sum_νbar hW, Finset.sum_const, nsmul_eq_mul] at *
  linarith

/-- The mass of one line law on any subset is at most one. -/
theorem mass_le_one {ρ A K s d : ℝ} {Y : Finset Plane} {Sp : Plane → Finset Plane}
    {ν : Plane → Plane → ℝ} (hW : WCfg ρ A K s d Y Sp ν) {y : Plane} (hy : y ∈ Y)
    (W : Finset Plane) (hWs : W ⊆ Sp y) : ∑ l ∈ W, ν y l ≤ 1 := by
  rw [← hW.total y hy]
  exact Finset.sum_le_sum_of_subset_of_nonneg hWs (fun l _ _ => hW.nonneg y hy l)

/-- One dyadic level of the line laws carries little heavy mass. -/
theorem level_bad_le {ρ A η' K s d X θ δ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hδ : 0 < δ)
    (Extra : Finset Plane → Prop) (hmono : ∀ A B, A ⊆ B → Extra B → Extra A)
    (hX : ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Adm ρ η' K s d P m T → Extra P → X * m ≤ ((P.biUnion T).card : ℝ))
    {Y : Finset Plane} {Sp : Plane → Finset Plane} {ν : Plane → Plane → ℝ}
    (hW : WCfg ρ A K s d Y Sp ν) (hYex : Extra Y)
    (hδη : 4 / δ * A ≤ ρ ^ (-η')) (hδX : 4 < δ * X * θ) (j : ℕ) :
    ∑ y ∈ Y, ∑ l ∈ (Sp y).filter (fun l => (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
        ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l), ν y l ≤
      δ * Y.card := by
  by_contra hcon
  push_neg at hcon
  set Wt : Plane → Finset Plane := fun y => (Sp y).filter (fun l =>
    (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧ ν y l ≤ (1 / 2 : ℝ) ^ j ∧
      θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l) with hWt
  set w : Plane → ℝ := fun y => ∑ l ∈ Wt y, ν y l with hw
  have hw1 : ∀ y ∈ Y, w y ≤ 1 := fun y hy => mass_le_one hW hy _ (Finset.filter_subset _ _)
  have hw0 : ∀ y ∈ Y, 0 ≤ w y := fun y hy =>
    Finset.sum_nonneg fun l _ => hW.nonneg y hy l
  set Y' := Y.filter (fun y => δ / 2 ≤ w y) with hY'
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hW.ne.card_pos
  -- many points carry level mass
  have hY'card : δ / 2 * Y.card < Y'.card := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Y (fun y => δ / 2 ≤ w y) w
    have hA : ∑ y ∈ Y', w y ≤ Y'.card := by
      calc ∑ y ∈ Y', w y ≤ ∑ _y ∈ Y', (1 : ℝ) :=
            Finset.sum_le_sum fun y hy => hw1 y (Finset.mem_filter.mp hy).1
        _ = Y'.card := by simp
    have hB : ∑ y ∈ Y.filter (fun y => ¬ δ / 2 ≤ w y), w y ≤ δ / 2 * Y.card := by
      calc ∑ y ∈ Y.filter (fun y => ¬ δ / 2 ≤ w y), w y ≤
            ∑ _y ∈ Y.filter (fun y => ¬ δ / 2 ≤ w y), δ / 2 :=
            Finset.sum_le_sum fun y hy => (not_le.mp (Finset.mem_filter.mp hy).2).le
        _ ≤ ∑ _y ∈ Y, δ / 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = δ / 2 * Y.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsum : ∑ y ∈ Y, w y = ∑ y ∈ Y, ∑ l ∈ Wt y, ν y l := rfl
    linarith
  have hY'pos : (0 : ℝ) < Y'.card := lt_of_le_of_lt (by positivity) hY'card
  -- the common number of lines kept per point
  set m' : ℕ := ⌈(2 : ℝ) ^ j * δ / 2⌉₊ with hm'
  have hm'pos : 0 < m' := Nat.ceil_pos.mpr (by positivity)
  have hm'ge : (2 : ℝ) ^ j * δ / 2 ≤ m' := Nat.le_ceil _
  have hpow : ∀ i : ℕ, (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by
    intro i; rw [← mul_pow]; norm_num
  have hWcard : ∀ y ∈ Y', m' ≤ (Wt y).card := by
    intro y hy
    obtain ⟨hyY, hwy⟩ := Finset.mem_filter.mp hy
    have hle : w y ≤ (Wt y).card * (1 / 2 : ℝ) ^ j := by
      calc w y ≤ ∑ _l ∈ Wt y, (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2.2.1
        _ = (Wt y).card * (1 / 2 : ℝ) ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
    have hreal : (2 : ℝ) ^ j * δ / 2 ≤ (Wt y).card := by
      have h2 : (2 : ℝ) ^ j * (δ / 2) ≤ (2 : ℝ) ^ j * ((Wt y).card * (1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (hwy.trans hle) (by positivity)
      have h3 : (2 : ℝ) ^ j * ((Wt y).card * (1 / 2 : ℝ) ^ j) = (Wt y).card := by
        rw [mul_comm ((Wt y).card : ℝ), ← mul_assoc, mul_comm ((2 : ℝ) ^ j), hpow, one_mul]
      linarith
    exact Nat.ceil_le.mpr hreal
  -- choose exactly `m'` level lines at every retained point
  have hchoose : ∀ y, ∃ T : Finset Plane, y ∈ Y' → T ⊆ Wt y ∧ T.card = m' := by
    intro y
    by_cases hy : y ∈ Y'
    · obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (hWcard y hy)
      exact ⟨T, fun _ => ⟨hT, hTc⟩⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose T' hT' using hchoose
  -- the subconfiguration is admissible
  have hadm : Adm ρ η' K s d Y' m' T' := by
    refine ⟨Finset.card_pos.mp (by exact_mod_cast hY'pos),
      fun x hx => hW.box x (Finset.mem_filter.mp hx).1,
      fun x hx y hy hxy => hW.sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy,
      ?_, hm'pos, ?_⟩
    · intro z r hr hr1
      have h1 := hW.nc z r hr hr1
      have hsub : ((Y'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          (Y.filter (fun x => dist x z ≤ r)).card := by
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hYle : (Y.card : ℝ) ≤ 2 / δ * Y'.card := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      have hrs : 0 ≤ r ^ d := Real.rpow_nonneg (hρ.le.trans hr) _
      have hA0 : 0 ≤ A := hW.A_nonneg
      calc ((Y'.filter (fun x => dist x z ≤ r)).card : ℝ)
          ≤ A * r ^ d * Y.card := hsub.trans h1
        _ ≤ A * r ^ d * (2 / δ * Y'.card) :=
            mul_le_mul_of_nonneg_left hYle (mul_nonneg hA0 hrs)
        _ = (2 / δ * A) * r ^ d * Y'.card := by ring
        _ ≤ ρ ^ (-η') * r ^ d * Y'.card := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            apply mul_le_mul_of_nonneg_right _ hrs
            have : 2 / δ * A ≤ 4 / δ * A :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by norm_num) hδ.le) hA0
            linarith
    · intro x hx
      obtain ⟨hTsub, hTc⟩ := hT' x hx
      have hxY := (Finset.mem_filter.mp hx).1
      refine ⟨hTc, fun l hl => hW.lbox x hxY l ((Finset.filter_subset _ _) (hTsub hl)),
        fun l hl l' hl' hll => hW.lsep x hxY l ((Finset.filter_subset _ _) (hTsub hl)) l'
          ((Finset.filter_subset _ _) (hTsub hl')) hll, ?_,
        fun l hl => hW.inc x hxY l ((Finset.filter_subset _ _) (hTsub hl))⟩
      intro z r hr hr1
      have hlnc := hW.lnc x hxY z r hr hr1
      -- every kept line has mass above the level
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
      have hhalf : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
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
        apply mul_le_mul (mul_le_mul_of_nonneg_right hδη hrs) hm'ge (by positivity)
        exact mul_nonneg (Real.rpow_pos_of_pos hρ _).le hrs
      exact hcount'.trans hm''
  -- the cardinality bound against the heavy-line count
  have hXbound := hX Y' m' T' hadm (hmono Y' Y (Finset.filter_subset _ _) hYex)
  have hsubH : Y'.biUnion T' ⊆
      (Y.biUnion Sp).filter (fun l => θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l) := by
    intro l hl
    obtain ⟨y, hy, hly⟩ := Finset.mem_biUnion.mp hl
    have hyY := (Finset.mem_filter.mp hy).1
    have hlW := (hT' y hy).1 hly
    obtain ⟨hlSp, _, _, hheavy⟩ := Finset.mem_filter.mp hlW
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hyY, hlSp⟩, hheavy⟩
  have hHcard := card_heavy_le hW (t := θ * (1 / 2 : ℝ) ^ (j + 1)) (by positivity)
  have hU : ((Y'.biUnion T').card : ℝ) ≤ 1 / (θ * (1 / 2 : ℝ) ^ (j + 1)) :=
    (by exact_mod_cast Finset.card_le_card hsubH : ((Y'.biUnion T').card : ℝ) ≤ _).trans
      hHcard
  have hXpos : 0 < X := by
    by_contra hneg
    push_neg at hneg
    have : δ * X * θ ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hδ.le hneg
      exact mul_nonpos_of_nonpos_of_nonneg this hθ.le
    linarith
  -- combine: `X * 2^j * δ / 2 ≤ 2^(j+1) / θ`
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

/-- A line mass above `(1/2)^J` lies on one of the first `J` dyadic levels. -/
theorem exists_level {v : ℝ} (hv1 : v ≤ 1) {J : ℕ} (hJ : (1 / 2 : ℝ) ^ J < v) :
    ∃ j < J, (1 / 2 : ℝ) ^ (j + 1) < v ∧ v ≤ (1 / 2 : ℝ) ^ j := by
  have hJ0 : J ≠ 0 := by
    rintro rfl
    simp at hJ
    linarith
  have hex : ∃ i, (1 / 2 : ℝ) ^ (i + 1) < v := ⟨J - 1, by rwa [Nat.sub_add_cancel
    (Nat.pos_of_ne_zero hJ0)]⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have := Nat.find_min' hex (show (1 / 2 : ℝ) ^ (J - 1 + 1) < v by
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hJ0)])
    omega
  · rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | hk
    · rw [h0]; simpa using hv1
    · have hmin := Nat.find_min hex (show (Nat.find hex).pred < Nat.find hex by omega)
      push_neg at hmin
      rw [hk]
      simpa [Nat.succ_eq_add_one] using hmin

/-- All levels together: the bad mass is at most `J * δ` per point plus the light
tail, which the packing bound controls. -/
theorem bad_mass_le {ρ A η' K s d X θ δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hθ : 0 < θ)
    (hδ : 0 < δ)
    (Extra : Finset Plane → Prop) (hmono : ∀ A B, A ⊆ B → Extra B → Extra A)
    (hX : ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Adm ρ η' K s d P m T → Extra P → X * m ≤ ((P.biUnion T).card : ℝ))
    {Y : Finset Plane} {Sp : Plane → Finset Plane} {ν : Plane → Plane → ℝ}
    (hW : WCfg ρ A K s d Y Sp ν) (hYex : Extra Y)
    (hδη : 4 / δ * A ≤ ρ ^ (-η')) (hδX : 4 < δ * X * θ) (J : ℕ) :
    ∑ y ∈ Y, ∑ l ∈ (Sp y).filter (fun l => θ * ν y l < νbar Y Sp ν l), ν y l ≤
      (J * δ + 36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J) * Y.card := by
  -- pointwise decomposition of a bad pair
  have hpt : ∀ y ∈ Y, ∀ l ∈ Sp y,
      (if θ * ν y l < νbar Y Sp ν l then ν y l else 0) ≤
        ∑ j ∈ Finset.range J, (if (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧ ν y l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l then ν y l else 0) +
        (if ν y l ≤ (1 / 2 : ℝ) ^ J then ν y l else 0) := by
    intro y hy l hl
    have hν0 := hW.nonneg y hy l
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, (if (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
        ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l
        then ν y l else 0) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hν0]
    split_ifs with hbad htail
    · linarith
    · -- a genuine level
      have hv1 : ν y l ≤ 1 := by
        have := mass_le_one hW hy {l} (Finset.singleton_subset_iff.mpr hl)
        simpa using this
      obtain ⟨j, hjJ, hlo, hhi⟩ := exists_level hv1 (not_le.mp htail)
      have hheavy : θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l :=
        lt_trans (mul_lt_mul_of_pos_left hlo hθ) hbad
      have hterm := Finset.single_le_sum (f := fun j => if (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
          ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l
          then ν y l else 0)
        (fun i _ => by split_ifs <;> simp [hν0]) (Finset.mem_range.mpr hjJ)
      simp only [hlo, hhi, hheavy, and_self, if_true] at hterm
      linarith
    · positivity
    · positivity
  -- sum over lines of one point
  have hrow : ∀ y ∈ Y,
      ∑ l ∈ (Sp y).filter (fun l => θ * ν y l < νbar Y Sp ν l), ν y l ≤
        ∑ j ∈ Finset.range J, ∑ l ∈ (Sp y).filter (fun l => (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
          ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l), ν y l +
        36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J := by
    intro y hy
    have hsplit : ∑ l ∈ Sp y, (if θ * ν y l < νbar Y Sp ν l then ν y l else 0) ≤
        ∑ l ∈ Sp y, (∑ j ∈ Finset.range J, (if (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧
          ν y l ≤ (1 / 2 : ℝ) ^ j ∧ θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l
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
  calc ∑ y ∈ Y, ∑ l ∈ (Sp y).filter (fun l => θ * ν y l < νbar Y Sp ν l), ν y l
      ≤ ∑ y ∈ Y, (∑ j ∈ Finset.range J, ∑ l ∈ (Sp y).filter (fun l =>
          (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧ ν y l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l), ν y l +
          36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J) := Finset.sum_le_sum hrow
    _ = ∑ j ∈ Finset.range J, ∑ y ∈ Y, ∑ l ∈ (Sp y).filter (fun l =>
          (1 / 2 : ℝ) ^ (j + 1) < ν y l ∧ ν y l ≤ (1 / 2 : ℝ) ^ j ∧
          θ * (1 / 2 : ℝ) ^ (j + 1) < νbar Y Sp ν l), ν y l +
          Y.card * (36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _j ∈ Finset.range J, δ * Y.card + Y.card * (36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J) := by
        gcongr with j hj
        exact level_bad_le hρ hθ hδ Extra hmono hX hW hYex hδη hδX j
    _ = (J * δ + 36 / ρ ^ 2 * (1 / 2 : ℝ) ^ J) * Y.card := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
