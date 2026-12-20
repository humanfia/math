import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.upper`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.upper`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/upper/`
belong to this obligation.
-/

namespace Submission.Obl.upper

open Imo2023P5

/-- The block of row `i` (with `i ≥ 1`): the integer `t` such that
`2 ^ (t - 1) ≤ i ≤ 2 ^ t - 1`. -/
def block (i : ℕ) : ℕ := Nat.clog 2 (i + 1)

lemma one_le_block {i : ℕ} (hi : 1 ≤ i) : 1 ≤ block i :=
  Nat.clog_pos (by norm_num) (by omega)

lemma pow_block_sub_one_le {i : ℕ} (hi : 1 ≤ i) : 2 ^ (block i - 1) ≤ i := by
  have h : 2 ^ (Nat.clog 2 (i + 1)).pred < i + 1 := by
    apply Nat.pow_pred_clog_lt_self <;> omega
  have hpos := one_le_block hi
  have hpred : (Nat.clog 2 (i + 1)).pred = block i - 1 := by
    simp [block]
  rw [hpred] at h
  omega

/-- The red dot of row `i` (with `i ≥ 1`): position `2 ^ t - 1 - i` where
`t = block i`. -/
def redPos (i : ℕ) (hi : 1 ≤ i) : Fin i :=
  ⟨2 ^ block i - 1 - i, by
    have h := pow_block_sub_one_le hi
    have hpos := one_le_block hi
    have h2 : 2 ^ block i = 2 * 2 ^ (block i - 1) := by
      calc 2 ^ block i = 2 ^ ((block i - 1) + 1) := by
            congr 1
            omega
        _ = 2 ^ (block i - 1) * 2 := Nat.pow_succ 2 (block i - 1)
        _ = 2 * 2 ^ (block i - 1) := Nat.mul_comm _ _
    rw [h2]
    omega⟩

lemma redPos_val {i : ℕ} (hi : 1 ≤ i) : (redPos i hi).val = 2 ^ block i - 1 - i := rfl

/-- The Japanese triangle of the upper bound: row `i` has its red dot at
position `2 ^ (block i) - 1 - i`. -/
def mkTriangle (n : ℕ) : JapaneseTriangle n :=
  ⟨fun i => redPos i.val (Finset.mem_Icc.mp i.property).1⟩

/-- Position of the path `p` in row `k` (for `k ≥ 1`). -/
def pathVal {n : ℕ} (p : NinjaPath n) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if h : k + 1 ≤ n then
      (p.steps ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, h⟩⟩).val
    else 0

lemma pathVal_eq {n : ℕ} (p : NinjaPath n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    pathVal p k = (p.steps ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩⟩).val := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [pathVal]
    rw [dite_eq_left hkn]

/-- One step of the path does not decrease the position. -/
lemma steps_le_next {n : ℕ} (p : NinjaPath n) (i : Finset.Icc 1 n) (h : i.val + 1 ≤ n) :
    (p.steps i).val ≤ (p.steps ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, h⟩⟩).val := by
  have hv := p.steps_valid i h
  have hsub : next_row i h = (⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, h⟩⟩ : Finset.Icc 1 n) :=
    Subtype.ext rfl
  rw [hsub] at hv
  rcases hv with hv | hv <;> omega

lemma pathVal_succ_le {n : ℕ} (p : NinjaPath n) {k : ℕ} (hk : k + 1 ≤ n) :
    pathVal p k ≤ pathVal p (k + 1) := by
  cases k with
  | zero => simp [pathVal]
  | succ k =>
    rw [pathVal_eq p (k := k + 1) (by omega) (by omega),
      pathVal_eq p (k := k + 2) (by omega) (by omega)]
    exact steps_le_next p ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ (by omega)

lemma pathVal_mono {n : ℕ} (p : NinjaPath n) {a : ℕ} :
    ∀ {b : ℕ}, a ≤ b → b ≤ n → pathVal p a ≤ pathVal p b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ b _ ih =>
      intro hb
      exact (ih (by omega)).trans (pathVal_succ_le p (k := b) (by omega))

/-- Positions along a ninja path are nondecreasing. -/
lemma steps_mono {n : ℕ} (p : NinjaPath n) (i j : Finset.Icc 1 n) (hij : i.val ≤ j.val) :
    (p.steps i).val ≤ (p.steps j).val := by
  have hi : (p.steps i).val = pathVal p i.val := by
    rw [pathVal_eq p (Finset.mem_Icc.mp i.property).1 (Finset.mem_Icc.mp i.property).2]
  have hj : (p.steps j).val = pathVal p j.val := by
    rw [pathVal_eq p (Finset.mem_Icc.mp j.property).1 (Finset.mem_Icc.mp j.property).2]
  rw [hi, hj]
  exact pathVal_mono p hij (Finset.mem_Icc.mp j.property).2

/-- Within one block the red positions strictly decrease as the row increases. -/
lemma redPos_lt_redPos {i i' : ℕ} (hi : 1 ≤ i) (hi' : 1 ≤ i') (hii : i < i')
    (hb : block i = block i') : (redPos i' hi').val < (redPos i hi).val := by
  have hle : i' + 1 ≤ 2 ^ block i' := Nat.le_pow_clog (by norm_num) (i' + 1)
  have h2 : 2 ^ block i = 2 ^ block i' := by rw [hb]
  rw [redPos_val, redPos_val, ← h2]
  omega

/-- Two red dots hit by the same path in the same block must be the same row. -/
lemma eq_of_block_eq {n : ℕ} (p : NinjaPath n) {i i' : Finset.Icc 1 n}
    (hi : (mkTriangle n).red i = p.steps i) (hi' : (mkTriangle n).red i' = p.steps i')
    (hb : block i.val = block i'.val) : i = i' := by
  have hb1 : 1 ≤ i.val := (Finset.mem_Icc.mp i.property).1
  have hb2 : 1 ≤ i'.val := (Finset.mem_Icc.mp i'.property).1
  rcases lt_trichotomy i.val i'.val with hlt | heq | hgt
  · exfalso
    have hltred : (redPos i'.val hb2).val < (redPos i.val hb1).val :=
      redPos_lt_redPos hb1 hb2 hlt hb
    have hle : (p.steps i).val ≤ (p.steps i').val := steps_mono p i i' (le_of_lt hlt)
    have hp : (p.steps i).val = (redPos i.val hb1).val := by rw [← hi]; rfl
    have hp' : (p.steps i').val = (redPos i'.val hb2).val := by rw [← hi']; rfl
    rw [hp, hp'] at hle
    omega
  · exact Subtype.ext heq
  · exfalso
    have hltred : (redPos i.val hb1).val < (redPos i'.val hb2).val :=
      redPos_lt_redPos hb2 hb1 hgt (by rw [hb])
    have hle : (p.steps i').val ≤ (p.steps i).val := steps_mono p i' i (le_of_lt hgt)
    have hp : (p.steps i).val = (redPos i.val hb1).val := by rw [← hi]; rfl
    have hp' : (p.steps i').val = (redPos i'.val hb2).val := by rw [← hi']; rfl
    rw [hp, hp'] at hle
    omega

end Submission.Obl.upper

theorem Submission.upper : ∀ (n : ℕ), ∃ (j : Imo2023P5.JapaneseTriangle n), ∀ (p : Imo2023P5.NinjaPath n), Fintype.card {i // j.red i = p.steps i} ≤ Nat.clog 2 (n + 1) := by
  intro n
  refine ⟨Submission.Obl.upper.mkTriangle n, fun p => ?_⟩
  set S : Finset (Finset.Icc 1 n) :=
    Finset.univ.filter (fun i => (Submission.Obl.upper.mkTriangle n).red i = p.steps i) with hS
  have hcard : Fintype.card {i : Finset.Icc 1 n //
      (Submission.Obl.upper.mkTriangle n).red i = p.steps i} = S.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hinj : Set.InjOn (fun i : Finset.Icc 1 n => Submission.Obl.upper.block i.val) ↑S := by
    intro i hi i' hi' hb
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hi hi'
    exact Submission.Obl.upper.eq_of_block_eq p hi.2 hi'.2 hb
  calc S.card = (S.image (fun i => Submission.Obl.upper.block i.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (Submission.Obl.upper.block n)).card := by
        apply Finset.card_le_card
        intro b hb
        obtain ⟨i, _hiS, rfl⟩ := Finset.mem_image.mp hb
        have hb1 : 1 ≤ i.val := (Finset.mem_Icc.mp i.property).1
        rw [Finset.mem_Icc]
        exact ⟨Submission.Obl.upper.one_le_block hb1, by
          have hmono := Nat.clog_mono_right 2 (show i.val + 1 ≤ n + 1 by
            have := (Finset.mem_Icc.mp i.property).2
            omega)
          simpa [Submission.Obl.upper.block] using hmono⟩
    _ = Nat.clog 2 (n + 1) := by simp [Submission.Obl.upper.block]
