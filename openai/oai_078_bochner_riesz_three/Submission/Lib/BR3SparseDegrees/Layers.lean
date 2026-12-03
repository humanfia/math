import Submission.Lib.BR3Incidence
import Submission.Lib.BR3SparseDegrees.Finite

/-!
# Incidence degree layers

Adapted from: here:o144

Own proofs from x0527, 6d6a24c, DegreeLayers.lean. The library interface takes
only the accepted configuration, exact fiber sizes and the needed point cap;
no obligation-specific predicate is required.
-/

namespace Submission.Lib.BR3SparseDegrees

open scoped BigOperators
open Submission.Lib.BR3Incidence

/-- The number of original points carrying an assigned parameter. -/
def attachedDegree {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (T : X → Finset Y) (l : Y) : ℝ :=
  ((P.filter (fun x => l ∈ T x)).card : ℝ)

/-- Count only the incidences whose line lies in the chosen population. -/
theorem attachedDegree_mass {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (T : X → Finset Y) (W : Finset Y) :
    ∑ l ∈ W, attachedDegree P T l = ∑ x ∈ P, ((T x ∩ W).card : ℝ) := by
  classical
  simp only [attachedDegree, ← Finset.sum_boole]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have heq : W.filter (fun l => l ∈ T x) = T x ∩ W := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
  simp only [Finset.sum_boole, heq]

/-- A selected line population has no more collision energy than the original
configuration, even if some point fibers are empty after restriction. -/
theorem attachedDegree_cauchy {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (T : X → Finset Y) (W : Finset Y) :
    (∑ l ∈ W, attachedDegree P T l) ^ 2 ≤
      (W.card : ℝ) * ∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card : ℝ) := by
  classical
  rw [attachedDegree_mass]
  have hsub : P.biUnion (fun x => T x ∩ W) ⊆ W := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact (Finset.mem_inter.mp hl).2
  have hc : ((P.biUnion (fun x => T x ∩ W)).card : ℝ) ≤ W.card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have he : (∑ x ∈ P, ∑ y ∈ P, (((T x ∩ W) ∩ (T y ∩ W)).card : ℝ)) ≤
      ∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card : ℝ) := by
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    obtain ⟨hlx, hly⟩ := Finset.mem_inter.mp hl
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hlx).1,
      (Finset.mem_inter.mp hly).1⟩
  exact (incidence_cauchy P (fun x => T x ∩ W)).trans
    (mul_le_mul hc he (by positivity) (Nat.cast_nonneg _))

/-- A near-uniform line-degree layer retains an explicit part of the incidence
mass. The final two inequalities control its degree from the union size and
from the original collision energy, respectively. -/
theorem exists_attachedDegree_layer_of_mass {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (T : X → Finset Y) (I : ℝ) (hP : P.Nonempty) (hI : 0 < I)
    (htotalMass : (∑ x ∈ P, ((T x).card : ℝ)) = I) {q : ℝ} {N : ℕ}
    (hq : 0 < q) (hq1 : q < 1) (hN : 0 < N)
    (hcut : q ^ N * (P.card : ℝ) < 1) :
    ∃ (W : Finset Y) (K : ℝ), W ⊆ P.biUnion T ∧ W.Nonempty ∧ 0 < K ∧
      (∀ l ∈ W, K < attachedDegree P T l ∧ attachedDegree P T l ≤ K / q) ∧
      I ≤ (N : ℝ) * ∑ l ∈ W, attachedDegree P T l ∧
      q * (I) ≤ (N : ℝ) * K * (P.biUnion T).card ∧
      K * (I) ≤ (N : ℝ) *
        (∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card : ℝ)) := by
  classical
  let U := P.biUnion T
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd0 : ∀ l, 0 ≤ attachedDegree P T l := fun l => by
    dsimp [attachedDegree]
    positivity
  have hdeg : ∀ l ∈ U, 1 ≤ attachedDegree P T l ∧ attachedDegree P T l ≤ P.card := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    constructor
    · apply Nat.one_le_cast.mpr
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hl⟩⟩
    · exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have htotal : ∑ l ∈ U, attachedDegree P T l = I := by
    rw [attachedDegree_mass]
    calc
      _ = ∑ x ∈ P, ((T x).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.inter_eq_left.mpr (Finset.subset_biUnion_of_mem T hx)]
      _ = I := htotalMass
  obtain ⟨j, W, hWU, hlevels, hmass⟩ :=
    select_weight_level
      U (fun l => attachedDegree P T l / P.card) (attachedDegree P T)
      hq hq1 hN (by
        intro l hl
        constructor
        · rw [lt_div_iff₀ hp]
          exact hcut.trans_le (hdeg l hl).1
        · rw [div_le_one hp]
          exact (hdeg l hl).2)
  rw [htotal] at hmass
  let K : ℝ := q ^ (j.val + 1) * P.card
  have hK : 0 < K := by dsimp [K]; positivity
  have hW : W.Nonempty := by
    by_contra hw
    rw [Finset.not_nonempty_iff_eq_empty.mp hw, Finset.sum_empty, mul_zero] at hmass
    exact (not_le_of_gt hI) hmass
  have hw : 0 < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hrange : ∀ l ∈ W, K < attachedDegree P T l ∧ attachedDegree P T l ≤ K / q := by
    intro l hl
    obtain ⟨hl0, hl1⟩ := hlevels l hl
    constructor
    · exact (lt_div_iff₀ hp).mp hl0
    · have hh := (div_le_iff₀ hp).mp hl1
      have heq : K / q = q ^ j.val * (P.card : ℝ) := by
        dsimp [K]
        rw [pow_succ]
        field_simp
      rwa [heq]
  have hsum0 : 0 ≤ ∑ l ∈ W, attachedDegree P T l :=
    Finset.sum_nonneg (fun l hl => hd0 l)
  have hKW : K * (W.card : ℝ) ≤ ∑ l ∈ W, attachedDegree P T l := by
    calc
      K * (W.card : ℝ) = ∑ _l ∈ W, K := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun l hl => (hrange l hl).1.le)
  have hupper : (∑ l ∈ W, attachedDegree P T l) ≤ K / q * (P.biUnion T).card := by
    calc
      _ ≤ ∑ _l ∈ W, K / q := Finset.sum_le_sum (fun l hl => (hrange l hl).2)
      _ = K / q * (W.card : ℝ) := by simp [mul_comm]
      _ ≤ K / q * (U.card : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hWU)) (by positivity)
  have hKl : K * (∑ l ∈ W, attachedDegree P T l) ≤
      ∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hw).mp
    calc
      K * (∑ l ∈ W, attachedDegree P T l) * (W.card : ℝ) =
          (K * (W.card : ℝ)) * (∑ l ∈ W, attachedDegree P T l) := by ring
      _ ≤ (∑ l ∈ W, attachedDegree P T l) ^ 2 := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hKW hsum0
      _ ≤ _ := attachedDegree_cauchy P T W
      _ = _ := by ring
  refine ⟨W, K, hWU, hW, hK, hrange, hmass, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left
      (hmass.trans (mul_le_mul_of_nonneg_left hupper hN0.le)) hq.le
    have heq : q * ((N : ℝ) * (K / q * (P.biUnion T).card)) =
        (N : ℝ) * K * (P.biUnion T).card := by field_simp
    rwa [heq] at hh
  · calc
      K * (I) ≤ K * ((N : ℝ) * ∑ l ∈ W, attachedDegree P T l) :=
        mul_le_mul_of_nonneg_left hmass hK.le
      _ = (N : ℝ) * (K * ∑ l ∈ W, attachedDegree P T l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKl hN0.le

/-- The exact common-fiber specialization of degree selection. -/
theorem exists_attachedDegree_layer {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (T : X → Finset Y) (m : ℕ) (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) {q : ℝ} {N : ℕ}
    (hq : 0 < q) (hq1 : q < 1) (hN : 0 < N)
    (hcut : q ^ N * (P.card : ℝ) < 1) :
    ∃ (W : Finset Y) (K : ℝ), W ⊆ P.biUnion T ∧ W.Nonempty ∧ 0 < K ∧
      (∀ l ∈ W, K < attachedDegree P T l ∧ attachedDegree P T l ≤ K / q) ∧
      (P.card : ℝ) * m ≤ (N : ℝ) * ∑ l ∈ W, attachedDegree P T l ∧
      q * ((P.card : ℝ) * m) ≤ (N : ℝ) * K * (P.biUnion T).card ∧
      K * ((P.card : ℝ) * m) ≤ (N : ℝ) *
        (∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card : ℝ)) := by
  classical
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmass : (∑ x ∈ P, ((T x).card : ℝ)) = (P.card : ℝ) * m := by
    calc
      _ = ∑ _x ∈ P, (m : ℝ) := Finset.sum_congr rfl (fun x hx => by rw [hT x hx])
      _ = _ := by simp
  exact exists_attachedDegree_layer_of_mass P T ((P.card : ℝ) * m)
    hP (mul_pos hp hm0) hmass hq hq1 hN hcut

/-- In a sparse configuration with near-classical union size, degree selection
really gives degree exponent `d-s`, up to the displayed losses. This is only a
population statement; longitudinal ball counts still require a geometric step. -/
theorem sparse_attachedDegree_layer {ρ h s d κ : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (cfg : Configuration ρ h s d m P T) (hmpos : 0 < m)
    (hfibers : ∀ x ∈ P, (T x).card = m) (hPcap : (P.card : ℝ) ≤ ρ ^ (-d - h))
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hsd : s < d) (hs1 : s ≤ 1)
    (hUcap : ((P.biUnion T).card : ℝ) ≤ ρ ^ (-2 * s - κ))
    {q : ℝ} {N : ℕ} (hq : 0 < q) (hq1 : q < 1) (hN : 0 < N)
    (hcut : q ^ N * (P.card : ℝ) < 1) :
    ∃ (W : Finset Plane) (K : ℝ), W ⊆ P.biUnion T ∧ W.Nonempty ∧ 0 < K ∧
      (∀ l ∈ W, K < attachedDegree P T l ∧ attachedDegree P T l ≤ K / q) ∧
      (P.card : ℝ) * m ≤ (N : ℝ) * ∑ l ∈ W, attachedDegree P T l ∧
      q * ρ ^ (s - d + 2 * h + κ) ≤ (N : ℝ) * K ∧
      K ≤ 64 * (N : ℝ) * energyConstant d s * ρ ^ (s - d - 3 * h) := by
  classical
  obtain ⟨W, K, hWU, hW, hK, hrange, hmass, hlower, hupper⟩ :=
    exists_attachedDegree_layer P T m cfg.nonempty hmpos hfibers
      hq hq1 hN hcut
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr cfg.nonempty.card_pos
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr hmpos
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hC : 0 < energyConstant d s := energyConstant_pos hsd
  have hplow := cfg.card_lower_point hρ hρ1
  have hmlow : ρ ^ (h - s) ≤ (m : ℝ) := by
    obtain ⟨x, hx⟩ := cfg.nonempty
    simpa only [hfibers x hx] using cfg.card_lower_line hρ hρ1 hm hx
  have hilow : ρ ^ ((h - d) + (h - s)) ≤ (P.card : ℝ) * m := by
    rw [Real.rpow_add hρ]
    exact mul_le_mul hplow hmlow (by positivity) hp.le
  have henergy := cfg.total_collision_le hρ hρ1 hh hs hsd le_rfl hs1
  refine ⟨W, K, hWU, hW, hK, hrange, hmass, ?_, ?_⟩
  · have hraw : q * ρ ^ ((h - d) + (h - s)) ≤
        (N : ℝ) * K * ρ ^ (-2 * s - κ) :=
      (mul_le_mul_of_nonneg_left hilow hq.le).trans
        (hlower.trans (mul_le_mul_of_nonneg_left hUcap (by positivity)))
    calc
      q * ρ ^ (s - d + 2 * h + κ) =
          (q * ρ ^ ((h - d) + (h - s))) * ρ ^ (2 * s + κ) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ ((N : ℝ) * K * ρ ^ (-2 * s - κ)) * ρ ^ (2 * s + κ) :=
        mul_le_mul_of_nonneg_right hraw (by positivity)
      _ = (N : ℝ) * K := by
        rw [mul_assoc, ← Real.rpow_add hρ,
          show -2 * s - κ + (2 * s + κ) = 0 by ring, Real.rpow_zero, mul_one]
  · have hcancel : K ≤
        64 * (N : ℝ) * (ρ ^ (-h)) ^ 2 * energyConstant d s * ρ ^ s * P.card := by
      apply (mul_le_mul_iff_left₀ (mul_pos hp hm)).mp
      calc
        K * ((P.card : ℝ) * m) ≤ (N : ℝ) *
            (64 * (ρ ^ (-h)) ^ 2 * energyConstant d s * ρ ^ s * m * (P.card : ℝ) ^ 2) :=
          hupper.trans (mul_le_mul_of_nonneg_left henergy hN0)
        _ = _ := by ring
    calc
      K ≤ 64 * (N : ℝ) * (ρ ^ (-h)) ^ 2 * energyConstant d s * ρ ^ s * P.card := hcancel
      _ ≤ 64 * (N : ℝ) * (ρ ^ (-h)) ^ 2 * energyConstant d s * ρ ^ s * ρ ^ (-d - h) :=
        mul_le_mul_of_nonneg_left hPcap (by positivity)
      _ = (64 * (N : ℝ) * energyConstant d s) *
          (ρ ^ (-h) * ρ ^ (-h) * ρ ^ s * ρ ^ (-d - h)) := by ring
      _ = 64 * (N : ℝ) * energyConstant d s * ρ ^ (s - d - 3 * h) := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 2
        ring

end Submission.Lib.BR3SparseDegrees
