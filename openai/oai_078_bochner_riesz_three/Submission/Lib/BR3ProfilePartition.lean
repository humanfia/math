/-
Finite profile partitions with controlled chords and a bounded length entropy.

Adapted from: here:o164
The partition proofs are original work by x0771, commits fec0fb0 and 74cf2b1,
Submission/Obl/br3_rw_uncapped_point_window_transfer/LinearPartition.lean.
The chord definitions and chordSlope_abs_le are from the same LOT obligation,
x0703, Submission/Obl/br3_rw_uncapped_point_window_transfer/LinearWindows.lean.
This Mathlib-only module allows the new children to import the general results.
-/
import Mathlib

set_option autoImplicit false

namespace Submission.Lib.BR3ProfilePartition

open Finset
open scoped BigOperators

/-- The slope of the chord of a discrete profile. -/
noncomputable def chordSlope (f : ℕ → ℝ) (a b : ℕ) : ℝ :=
  (f b - f a) / ((b : ℝ) - a)

/-- The entire discrete window is close to its own chord. -/
def ChordControlled (f : ℕ → ℝ) (ε : ℝ) (a b : ℕ) : Prop :=
  ∀ j : ℕ, a ≤ j → j ≤ b →
    |f j - f a - chordSlope f a b * ((j : ℝ) - a)| ≤ ε * ((b : ℝ) - a)

theorem chordSlope_abs_le {f : ℕ → ℝ} {a b : ℕ} {M : ℝ}
    (hab : a < b) (hf : |f b - f a| ≤ M * ((b : ℝ) - a)) :
    |chordSlope f a b| ≤ M := by
  have hlen : 0 < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  rw [chordSlope, abs_div, abs_of_pos hlen]
  exact (div_le_iff₀ hlen).mpr hf


/-!
A finite profile admits a partition into controlled chords whose length
distribution has bounded entropy. Discarding the short chords therefore costs
an arbitrarily small total length, with the cutoff independent of the depth.

This is a simultaneous-window alternative to `exists_dense_linear_window`.
It makes no claim about the dimensions at which incidence bounds are available.
-/

/-- The positive-length integer intervals of a partition of `[0,n)`. -/
structure IsWindowPartition (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop where
  bounds : ∀ w ∈ S, w.1 < w.2 ∧ w.2 ≤ n
  disjoint : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (Ico u.1 u.2) (Ico v.1 v.2)
  cover : S.biUnion (fun w => Ico w.1 w.2) = range n

noncomputable def windowLength (w : ℕ × ℕ) : ℝ := (w.2 : ℝ) - w.1

noncomputable def chordEnergy (f : ℕ → ℝ) (w : ℕ × ℕ) : ℝ :=
  windowLength w * (chordSlope f w.1 w.2) ^ 2

noncomputable def windowEntropy (n : ℕ) (w : ℕ × ℕ) : ℝ :=
  windowLength w * Real.log ((n : ℝ) / windowLength w)

noncomputable def partitionScore (f : ℕ → ℝ) (α : ℝ) (n : ℕ)
    (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ w ∈ S, (chordEnergy f w - α * windowEntropy n w)

theorem windowLength_pos {w : ℕ × ℕ} (hw : w.1 < w.2) : 0 < windowLength w :=
  sub_pos.mpr (Nat.cast_lt.mpr hw)

theorem IsWindowPartition.sum_length {n : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) : ∑ w ∈ S, windowLength w = n := by
  have hc := Finset.card_biUnion h.disjoint
  rw [h.cover, Finset.card_range] at hc
  have hc' : (n : ℝ) = ∑ w ∈ S, ((Ico w.1 w.2).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  apply sum_congr rfl
  intro w hw
  simp only [windowLength, Nat.card_Ico, Nat.cast_sub (h.bounds w hw).1.le]

theorem IsWindowPartition.sum_increment {n : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) (f : ℕ → ℝ) :
    ∑ w ∈ S, (f w.2 - f w.1) = f n - f 0 := by
  calc
    _ = ∑ w ∈ S, ∑ j ∈ Ico w.1 w.2, (f (j + 1) - f j) := by
      apply sum_congr rfl
      intro w hw
      exact (sum_Ico_sub f (h.bounds w hw).1.le).symm
    _ = ∑ j ∈ range n, (f (j + 1) - f j) := by
      rw [← sum_biUnion h.disjoint, h.cover]
    _ = f n - f 0 := by
      simpa only [Nat.Ico_zero_eq_range] using sum_Ico_sub f (Nat.zero_le n)

theorem IsWindowPartition.root {n : ℕ} (hn : 0 < n) :
    IsWindowPartition n {(0, n)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [mem_singleton] at hw
    subst w
    exact ⟨hn, le_rfl⟩
  · intro u hu v hv huv
    simp only [mem_singleton] at hu hv
    exact (huv (hu.trans hv.symm)).elim
  · simp

/-- Replace one interval by its two nonempty subintervals. -/
def splitPartition (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  insert (w.1, j) (insert (j, w.2) (S.erase w))

theorem IsWindowPartition.left_not_mem {n j : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) {w : ℕ × ℕ} (hw : w ∈ S)
    (haj : w.1 < j) (hjb : j < w.2) : (w.1, j) ∉ S := by
  intro hc
  have hne : w ≠ (w.1, j) := by intro he; have := congrArg Prod.snd he; simp at this; omega
  have hd := h.disjoint w hw (w.1, j) hc hne
  exact Finset.disjoint_left.mp hd
    (mem_Ico.mpr ⟨le_rfl, (h.bounds w hw).1⟩) (mem_Ico.mpr ⟨le_rfl, haj⟩)

theorem IsWindowPartition.right_not_mem {n j : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) {w : ℕ × ℕ} (hw : w ∈ S)
    (haj : w.1 < j) (hjb : j < w.2) : (j, w.2) ∉ S := by
  intro hc
  have hne : w ≠ (j, w.2) := by intro he; have := congrArg Prod.fst he; simp at this; omega
  have hd := h.disjoint w hw (j, w.2) hc hne
  exact Finset.disjoint_left.mp hd
    (mem_Ico.mpr ⟨haj.le, hjb⟩) (mem_Ico.mpr ⟨le_rfl, hjb⟩)

theorem IsWindowPartition.split {n j : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) {w : ℕ × ℕ} (hw : w ∈ S)
    (haj : w.1 < j) (hjb : j < w.2) :
    IsWindowPartition n (splitPartition S w j) := by
  have hsub₁ : Ico w.1 j ⊆ Ico w.1 w.2 := Ico_subset_Ico le_rfl hjb.le
  have hsub₂ : Ico j w.2 ⊆ Ico w.1 w.2 := Ico_subset_Ico haj.le le_rfl
  have hnew : ∀ v ∈ splitPartition S w j,
      v = (w.1, j) ∨ v = (j, w.2) ∨ (v ∈ S ∧ v ≠ w) := by
    intro v hv
    simpa only [splitPartition, mem_insert, mem_erase, ne_eq, and_comm] using hv
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases hnew v hv with rfl | rfl | hv
    · exact ⟨haj, hjb.le.trans (h.bounds w hw).2⟩
    · exact ⟨hjb, (h.bounds w hw).2⟩
    · exact h.bounds v hv.1
  · intro u hu v hv huv
    rcases hnew u hu with rfl | rfl | hu <;>
      rcases hnew v hv with rfl | rfl | hv
    · exact (huv rfl).elim
    · exact disjoint_left.mpr (fun k hk hk' => by
        obtain ⟨-, hkj⟩ := mem_Ico.mp hk
        obtain ⟨hjk, -⟩ := mem_Ico.mp hk'
        omega)
    · exact (h.disjoint w hw v hv.1 hv.2.symm).mono_left hsub₁
    · exact disjoint_left.mpr (fun k hk hk' => by
        obtain ⟨hjk, -⟩ := mem_Ico.mp hk
        obtain ⟨-, hkj⟩ := mem_Ico.mp hk'
        omega)
    · exact (huv rfl).elim
    · exact (h.disjoint w hw v hv.1 hv.2.symm).mono_left hsub₂
    · exact (h.disjoint u hu.1 w hw hu.2).mono_right hsub₁
    · exact (h.disjoint u hu.1 w hw hu.2).mono_right hsub₂
    · exact h.disjoint u hu.1 v hv.1 huv
  · apply Finset.ext
    intro k
    rw [← h.cover]
    constructor
    · intro hk
      obtain ⟨v, hv, hkv⟩ := mem_biUnion.mp hk
      rcases hnew v hv with rfl | rfl | hv
      · exact mem_biUnion.mpr ⟨w, hw, hsub₁ hkv⟩
      · exact mem_biUnion.mpr ⟨w, hw, hsub₂ hkv⟩
      · exact mem_biUnion.mpr ⟨v, hv.1, hkv⟩
    · intro hk
      obtain ⟨v, hv, hkv⟩ := mem_biUnion.mp hk
      by_cases hvw : v = w
      · subst v
        obtain ⟨hak, hkb⟩ := mem_Ico.mp hkv
        by_cases hkj : k < j
        · exact mem_biUnion.mpr ⟨(w.1, j), by simp [splitPartition], mem_Ico.mpr ⟨hak, hkj⟩⟩
        · exact mem_biUnion.mpr ⟨(j, w.2), by simp [splitPartition], mem_Ico.mpr ⟨by omega, hkb⟩⟩
      · exact mem_biUnion.mpr ⟨v, by simp [splitPartition, hv, hvw], hkv⟩

theorem IsWindowPartition.sum_split {n j : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) {w : ℕ × ℕ} (hw : w ∈ S)
    (haj : w.1 < j) (hjb : j < w.2) (G : ℕ × ℕ → ℝ) :
    ∑ v ∈ splitPartition S w j, G v =
      ∑ v ∈ S, G v + G (w.1, j) + G (j, w.2) - G w := by
  have hleft := h.left_not_mem hw haj hjb
  have hright := h.right_not_mem hw haj hjb
  have hne : (w.1, j) ≠ (j, w.2) := by
    intro he
    have := congrArg Prod.fst he
    simp at this
    omega
  rw [splitPartition, sum_insert (by simp [hleft, hne]),
    sum_insert (by simp [hright] : (j, w.2) ∉ S.erase w)]
  linarith only [sum_erase_add S G hw]

theorem IsWindowPartition.energy_upper {n : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) {f : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ a b : ℕ, a ≤ b → b ≤ n → |f b - f a| ≤ M * ((b : ℝ) - a)) :
    ∑ w ∈ S, chordEnergy f w ≤ M ^ 2 * n := by
  calc
    _ ≤ ∑ w ∈ S, M ^ 2 * windowLength w := by
      apply sum_le_sum
      intro w hw
      obtain ⟨hab, hbn⟩ := h.bounds w hw
      have hp := chordSlope_abs_le hab (hf _ _ hab.le hbn)
      have hs : (chordSlope f w.1 w.2) ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr hp
      exact (mul_le_mul_of_nonneg_left hs (windowLength_pos hab).le).trans_eq (by ring)
    _ = M ^ 2 * n := by rw [← mul_sum, h.sum_length]

/-- Splitting the length of an interval increases its entropy by at most
its length times `log 2`. -/
theorem split_length_entropy {x y L : ℝ} (hx : 0 < x) (hy : 0 < y) (hL : 0 < L) :
    x * Real.log (L / x) + y * Real.log (L / y) -
      (x + y) * Real.log (L / (x + y)) ≤ (x + y) * Real.log 2 := by
  have hsum : 0 < x + y := add_pos hx hy
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (show 0 < 2 * x / (x + y) by positivity)) hx.le
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (show 0 < 2 * y / (x + y) by positivity)) hy.le
  have h₁' : x - (x + y) / 2 ≤ x * Real.log (2 * x / (x + y)) := by
    convert h₁ using 1
    field_simp
  have h₂' : y - (x + y) / 2 ≤ y * Real.log (2 * y / (x + y)) := by
    convert h₂ using 1
    field_simp
  rw [Real.log_div hL.ne' hx.ne', Real.log_div hL.ne' hy.ne',
    Real.log_div hL.ne' hsum.ne']
  rw [Real.log_div (by positivity) hsum.ne', Real.log_mul (by norm_num) hx.ne'] at h₁'
  rw [Real.log_div (by positivity) hsum.ne', Real.log_mul (by norm_num) hy.ne'] at h₂'
  nlinarith only [h₁', h₂']

/-- Every violation of chord control pays a strict quadratic-energy gain
when that interval is split at the violating index. -/
theorem nonlinear_chord_split {f : ℕ → ℝ} {ε : ℝ} {a b : ℕ}
    (hab : a < b) (hε : 0 < ε) (hbad : ¬ ChordControlled f ε a b) :
    ∃ j : ℕ, a < j ∧ j < b ∧
      chordEnergy f (a, b) + ε ^ 2 * ((b : ℝ) - a) <
        chordEnergy f (a, j) + chordEnergy f (j, b) := by
  unfold ChordControlled at hbad
  push Not at hbad
  obtain ⟨j, haj, hjb, hdev⟩ := hbad
  have hlen : 0 < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hwhole : chordSlope f a b * ((b : ℝ) - a) = f b - f a := by
    dsimp [chordSlope]
    field_simp
  have haj' : a < j := by
    by_contra h
    have hj : j = a := by omega
    subst j
    simp only [sub_self, mul_zero, abs_zero] at hdev
    exact (not_lt_of_ge (mul_nonneg hε.le hlen.le)) hdev
  have hjb' : j < b := by
    by_contra h
    have hj : j = b := by omega
    subst j
    rw [hwhole, sub_self, abs_zero] at hdev
    exact (not_lt_of_ge (mul_nonneg hε.le hlen.le)) hdev
  have hx : 0 < (j : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr haj')
  have hy : 0 < (b : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr hjb')
  have hleft : ((j : ℝ) - a) * chordSlope f a j = f j - f a := by
    dsimp [chordSlope]
    field_simp
  have hright : ((b : ℝ) - j) * chordSlope f j b = f b - f j := by
    dsimp [chordSlope]
    field_simp
  have hdev₁ : ε < |chordSlope f a j - chordSlope f a b| := by
    have heq : f j - f a - chordSlope f a b * ((j : ℝ) - a) =
        ((j : ℝ) - a) * (chordSlope f a j - chordSlope f a b) := by
      linear_combination -hleft
    rw [heq, abs_mul, abs_of_pos hx] at hdev
    by_contra h
    have := mul_le_mul_of_nonneg_left (le_of_not_gt h) hx.le
    nlinarith only [this, hdev, mul_pos hε hy]
  have hdev₂ : ε < |chordSlope f j b - chordSlope f a b| := by
    have heq : f j - f a - chordSlope f a b * ((j : ℝ) - a) =
        -(((b : ℝ) - j) * (chordSlope f j b - chordSlope f a b)) := by
      linear_combination hright - hwhole
    rw [heq, abs_neg, abs_mul, abs_of_pos hy] at hdev
    by_contra h
    have := mul_le_mul_of_nonneg_left (le_of_not_gt h) hy.le
    nlinarith only [this, hdev, mul_pos hε hx]
  have hs₁ : ε ^ 2 < (chordSlope f a j - chordSlope f a b) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ hε.le (abs_nonneg _)).mpr hdev₁
  have hs₂ : ε ^ 2 < (chordSlope f j b - chordSlope f a b) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ hε.le (abs_nonneg _)).mpr hdev₂
  refine ⟨j, haj', hjb', ?_⟩
  have hvar : chordEnergy f (a, j) + chordEnergy f (j, b) - chordEnergy f (a, b) =
      ((j : ℝ) - a) * (chordSlope f a j - chordSlope f a b) ^ 2 +
        ((b : ℝ) - j) * (chordSlope f j b - chordSlope f a b) ^ 2 := by
    dsimp [chordEnergy, windowLength]
    linear_combination (2 * chordSlope f a b) * hleft +
      (2 * chordSlope f a b) * hright - (2 * chordSlope f a b) * hwhole
  have hh₁ := mul_lt_mul_of_pos_left hs₁ hx
  have hh₂ := mul_lt_mul_of_pos_left hs₂ hy
  linarith only [hvar, hh₁, hh₂]

theorem IsWindowPartition.score_refine {n : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) {f : ℕ → ℝ} {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hαε : α * Real.log 2 < ε ^ 2)
    {w : ℕ × ℕ} (hw : w ∈ S) (hbad : ¬ ChordControlled f ε w.1 w.2) :
    ∃ j : ℕ, w.1 < j ∧ j < w.2 ∧
      partitionScore f α n S < partitionScore f α n (splitPartition S w j) := by
  obtain ⟨hab, hbn⟩ := h.bounds w hw
  obtain ⟨j, haj, hjb, henergy⟩ := nonlinear_chord_split hab hε hbad
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx := windowLength_pos (w := (w.1, j)) haj
  have hy := windowLength_pos (w := (j, w.2)) hjb
  have hent := split_length_entropy hx hy hn
  have hlen : windowLength (w.1, j) + windowLength (j, w.2) = windowLength w := by
    simp only [windowLength]
    ring
  rw [hlen] at hent
  have hent' : windowEntropy n (w.1, j) + windowEntropy n (j, w.2) -
      windowEntropy n w ≤ windowLength w * Real.log 2 := hent
  have hpay := mul_le_mul_of_nonneg_left hent' hα
  have hstrict := mul_lt_mul_of_pos_right hαε (windowLength_pos hab)
  refine ⟨j, haj, hjb, ?_⟩
  unfold partitionScore
  rw [h.sum_split hw haj hjb]
  change chordEnergy f w + ε ^ 2 * windowLength w < _ at henergy
  nlinarith only [henergy, hpay, hstrict]

/-- A maximum of the energy minus a small entropy penalty is controlled
on every one of its chords. -/
theorem exists_controlled_partition_score {n : ℕ} (hn : 0 < n)
    (f : ℕ → ℝ) {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α)
    (hαε : α * Real.log 2 < ε ^ 2) :
    ∃ S : Finset (ℕ × ℕ), IsWindowPartition n S ∧
      (∀ w ∈ S, ChordControlled f ε w.1 w.2) ∧ 0 ≤ partitionScore f α n S := by
  classical
  let V := range (n + 1) ×ˢ range (n + 1)
  let A := V.powerset.filter (IsWindowPartition n)
  have hmem (S : Finset (ℕ × ℕ)) (hS : IsWindowPartition n S) : S ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hS⟩
    intro w hw
    obtain ⟨hab, hbn⟩ := hS.bounds w hw
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have hroot := hmem {(0, n)} (IsWindowPartition.root hn)
  obtain ⟨S, hSA, hmax⟩ := exists_max_image A (partitionScore f α n) ⟨_, hroot⟩
  have hS : IsWindowPartition n S := (mem_filter.mp hSA).2
  refine ⟨S, hS, ?_, ?_⟩
  · intro w hw
    by_contra hbad
    obtain ⟨j, haj, hjb, hscore⟩ := hS.score_refine hε hα hαε hw hbad
    exact (not_lt_of_ge (hmax _ (hmem _ (hS.split hw haj hjb)))) hscore
  · have hbound := hmax _ hroot
    have hroot0 : 0 ≤ partitionScore f α n {(0, n)} := by
      have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      simp only [partitionScore, sum_singleton, chordEnergy, windowEntropy, windowLength,
        Nat.cast_zero, sub_zero, div_self hn', Real.log_one, mul_zero, sub_zero]
      positivity
    exact hroot0.trans hbound

/-- Every Lipschitz finite profile has a partition into controlled chords
whose total length entropy is bounded independently of its depth. -/
theorem exists_controlled_partition_entropy {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ)
    (hf : ∀ a b : ℕ, a ≤ b → b ≤ n → |f b - f a| ≤ M * ((b : ℝ) - a)) :
    ∃ S : Finset (ℕ × ℕ), IsWindowPartition n S ∧
      (∀ w ∈ S, ChordControlled f ε w.1 w.2) ∧
        ε ^ 2 * (∑ w ∈ S, windowEntropy n w) ≤ 2 * M ^ 2 * n := by
  have heps : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hbudget : ε ^ 2 / 2 * Real.log 2 < ε ^ 2 := by nlinarith only [hlog, heps]
  obtain ⟨S, hS, hflat, hscore⟩ :=
    exists_controlled_partition_score hn f hε (by positivity : 0 ≤ ε ^ 2 / 2) hbudget
  refine ⟨S, hS, hflat, ?_⟩
  have hupper := hS.energy_upper hM hf
  unfold partitionScore at hscore
  rw [sum_sub_distrib, ← mul_sum] at hscore
  linarith only [hscore, hupper]

theorem IsWindowPartition.entropy_nonneg {n : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) {w : ℕ × ℕ} (hw : w ∈ S) :
    0 ≤ windowEntropy n w := by
  obtain ⟨hab, hbn⟩ := h.bounds w hw
  have hL := windowLength_pos hab
  have hLn : windowLength w ≤ n := by
    dsimp [windowLength]
    have := Nat.cast_le (α := ℝ).mpr hbn
    have := Nat.cast_nonneg (α := ℝ) w.1
    linarith
  exact mul_nonneg hL.le (Real.log_nonneg ((one_le_div hL).mpr hLn))

theorem IsWindowPartition.short_length_entropy {n : ℕ} {S : Finset (ℕ × ℕ)}
    (h : IsWindowPartition n S) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.log (1 / ℓ) *
        (∑ w ∈ S.filter (fun w => windowLength w < ℓ * n), windowLength w) ≤
      ∑ w ∈ S, windowEntropy n w := by
  classical
  calc
    _ = ∑ w ∈ S.filter (fun w => windowLength w < ℓ * n),
        Real.log (1 / ℓ) * windowLength w := mul_sum _ _ _
    _ ≤ ∑ w ∈ S.filter (fun w => windowLength w < ℓ * n), windowEntropy n w := by
      apply sum_le_sum
      intro w hw
      obtain ⟨hwS, hwshort⟩ := mem_filter.mp hw
      have hL := windowLength_pos (h.bounds w hwS).1
      have hratio : 1 / ℓ ≤ (n : ℝ) / windowLength w := by
        rw [div_le_div_iff₀ hℓ hL]
        linarith only [hwshort]
      have hlog := Real.log_le_log (one_div_pos.mpr hℓ) hratio
      exact (mul_le_mul_of_nonneg_right hlog hL.le).trans_eq (by
        dsimp [windowEntropy]
        ring)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun w hw _ => h.entropy_nonneg hw)

/-- Nearly all of a bounded-slope profile lies in finitely many disjoint
controlled windows of a fixed relative length. The cutoff and number of
windows depend only on the desired two errors and the slope bound. -/
theorem exists_macroscopic_linear_windows {M ε ω : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hω : 0 < ω) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 1 ∧ ∃ K : ℕ,
      ∀ n : ℕ, 0 < n → ∀ f : ℕ → ℝ,
        (∀ a b : ℕ, a ≤ b → b ≤ n → |f b - f a| ≤ M * ((b : ℝ) - a)) →
      ∃ W : Finset (ℕ × ℕ), W.card ≤ K ∧
        (∀ w ∈ W, w.1 < w.2 ∧ w.2 ≤ n ∧
          ℓ * n ≤ windowLength w ∧ ChordControlled f ε w.1 w.2) ∧
        (∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (Ico u.1 u.2) (Ico v.1 v.2)) ∧
        (1 - ω) * n ≤ ∑ w ∈ W, windowLength w := by
  classical
  let C : ℝ := 2 * M ^ 2 + 1
  let ℓ : ℝ := Real.exp (-C / (ε ^ 2 * ω))
  have hC : 0 < C := by dsimp [C]; positivity
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hℓ1 : ℓ ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith only [hC]) (by positivity))
  have hlog : ε ^ 2 * Real.log (1 / ℓ) * ω = C := by
    dsimp [ℓ]
    rw [one_div, Real.log_inv, Real.log_exp]
    field_simp
  refine ⟨ℓ, hℓ, hℓ1, ⌈1 / ℓ⌉₊, ?_⟩
  intro n hn f hf
  obtain ⟨S, hS, hflat, hentropy⟩ := exists_controlled_partition_entropy hM hε hn f hf
  let W := S.filter (fun w => ℓ * n ≤ windowLength w)
  let V := S.filter (fun w => windowLength w < ℓ * n)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hshort : ∑ w ∈ V, windowLength w ≤ ω * n := by
    have hbound := mul_le_mul_of_nonneg_left (hS.short_length_entropy hℓ) (sq_nonneg ε)
    have hbound' := mul_le_mul_of_nonneg_right (hbound.trans hentropy) hω.le
    have heq : ε ^ 2 * (Real.log (1 / ℓ) * (∑ w ∈ V, windowLength w)) * ω =
        C * (∑ w ∈ V, windowLength w) := by
      rw [← hlog]
      ring
    change ε ^ 2 * (Real.log (1 / ℓ) * (∑ w ∈ V, windowLength w)) * ω ≤ _ at hbound'
    rw [heq] at hbound'
    by_contra h
    have hlarge := mul_lt_mul_of_pos_left (lt_of_not_ge h) hC
    have hpos := mul_pos hω hn'
    dsimp [C] at hlarge hbound'
    nlinarith only [hlarge, hbound', hpos]
  have hsplit : (∑ w ∈ W, windowLength w) + (∑ w ∈ V, windowLength w) = n := by
    have hh := sum_filter_add_sum_filter_not S (fun w => ℓ * n ≤ windowLength w) windowLength
    simp only [not_le] at hh
    exact hh.trans hS.sum_length
  have hlong : (1 - ω) * n ≤ ∑ w ∈ W, windowLength w := by linarith only [hsplit, hshort]
  have hsumW : ∑ w ∈ W, windowLength w ≤ n := by
    have hV0 : 0 ≤ ∑ w ∈ V, windowLength w := sum_nonneg (fun w hw =>
      (windowLength_pos (hS.bounds w (mem_filter.mp hw).1).1).le)
    linarith only [hsplit, hV0]
  have hcard : (W.card : ℝ) ≤ 1 / ℓ := by
    have hlower : (W.card : ℝ) * (ℓ * n) ≤ ∑ w ∈ W, windowLength w := by
      calc
        _ = ∑ _w ∈ W, ℓ * n := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum (fun w hw => (mem_filter.mp hw).2)
    have hprod : ((W.card : ℝ) * ℓ) * n ≤ 1 * n := by
      simpa only [mul_assoc, one_mul] using hlower.trans hsumW
    exact (le_div_iff₀ hℓ).mpr (le_of_mul_le_mul_right hprod hn')
  refine ⟨W, ?_, ?_, ?_, hlong⟩
  · exact_mod_cast hcard.trans (Nat.le_ceil (1 / ℓ))
  · intro w hw
    obtain ⟨hwS, hwlen⟩ := mem_filter.mp hw
    exact ⟨(hS.bounds w hwS).1, (hS.bounds w hwS).2, hwlen, hflat w hwS⟩
  · intro u hu v hv huv
    exact hS.disjoint u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 huv

/-- Increments of a monotone sequence over disjoint integer intervals
sum to at most its total increment. No enumeration of the intervals is needed. -/
theorem disjoint_window_increment_sum_le (n : ℕ) (W : Finset (ℕ × ℕ))
    (hbound : ∀ w ∈ W, w.1 ≤ w.2 ∧ w.2 ≤ n)
    (hdisj : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (Ico u.1 u.2) (Ico v.1 v.2))
    (F : ℕ → ℝ) (hF : ∀ j < n, F j ≤ F (j + 1)) :
    ∑ w ∈ W, (F w.2 - F w.1) ≤ F n - F 0 := by
  classical
  have hsub : W.biUnion (fun w => Ico w.1 w.2) ⊆ range n := by
    intro j hj
    obtain ⟨w, hw, hjw⟩ := mem_biUnion.mp hj
    exact mem_range.mpr ((mem_Ico.mp hjw).2.trans_le (hbound w hw).2)
  calc
    _ = ∑ w ∈ W, ∑ j ∈ Ico w.1 w.2, (F (j + 1) - F j) := by
      apply sum_congr rfl
      intro w hw
      exact (sum_Ico_sub F (hbound w hw).1).symm
    _ = ∑ j ∈ W.biUnion (fun w => Ico w.1 w.2), (F (j + 1) - F j) :=
      (sum_biUnion hdisj).symm
    _ ≤ ∑ j ∈ range n, (F (j + 1) - F j) :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun j hj _ => sub_nonneg.mpr (hF j (mem_range.mp hj)))
    _ = F n - F 0 := by
      simpa only [Nat.Ico_zero_eq_range] using sum_Ico_sub F (Nat.zero_le n)

/-- Discarding a small total length loses at most the slope bound times
that length, even when the omitted intervals are not listed. -/
theorem disjoint_window_increment_sum_lower (n : ℕ) (W : Finset (ℕ × ℕ))
    (hbound : ∀ w ∈ W, w.1 ≤ w.2 ∧ w.2 ≤ n)
    (hdisj : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (Ico u.1 u.2) (Ico v.1 v.2))
    (f : ℕ → ℝ) (M : ℝ) (hf : ∀ j < n, f (j + 1) - f j ≤ M) :
    f n - f 0 - M * ((n : ℝ) - ∑ w ∈ W, windowLength w) ≤
      ∑ w ∈ W, (f w.2 - f w.1) := by
  have h := disjoint_window_increment_sum_le n W hbound hdisj
    (fun j => M * j - f j) (by
      intro j hj
      have hh := hf j hj
      push_cast
      linarith only [hh])
  have heq : ∑ w ∈ W, ((M * w.2 - f w.2) - (M * w.1 - f w.1)) =
      M * (∑ w ∈ W, windowLength w) - ∑ w ∈ W, (f w.2 - f w.1) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    dsimp [windowLength]
    ring
  rw [heq] at h
  simp only [Nat.cast_zero, mul_zero, zero_sub] at h
  linarith only [h]

end Submission.Lib.BR3ProfilePartition
