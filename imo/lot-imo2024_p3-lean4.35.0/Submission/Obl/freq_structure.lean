import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.freq_structure`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.freq_structure`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/freq_structure/`
belong to this obligation.
-/

open scoped Finset

namespace Submission.Obl.freq_structure

open Imo2024P3

/-- Number of occurrences of `v` among `a 0, ..., a (m-1)`. -/
def cnt (a : ℕ → ℕ) (v m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => a i = v)).card

variable {a : ℕ → ℕ} {N : ℕ}

lemma cnt_zero (v : ℕ) : cnt a v 0 = 0 := by simp [cnt]

lemma cnt_succ (v m : ℕ) :
    cnt a v (m + 1) = cnt a v m + (if a m = v then 1 else 0) := by
  simp only [cnt, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [h])]
  · simp

lemma cnt_mono (v : ℕ) : Monotone (cnt a v) := by
  intro m n hmn
  exact Finset.card_le_card
    (Finset.filter_subset_filter (fun i => a i = v) (Finset.range_subset_range.mpr hmn))

lemma recurrence (h : Condition a N) {n : ℕ} (hn : N < n) :
    a n = cnt a (a (n - 1)) n := by
  have h2 := h.2 n hn
  simpa [cnt] using h2

/-- max of the initial block `a 0, ..., a N`. -/
noncomputable def m0 (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  (Finset.range (N + 1)).sup a

lemma le_m0 {i : ℕ} (hi : i ≤ N) : a i ≤ m0 a N := by
  exact Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

lemma m0_pos (h : Condition a N) : 1 ≤ m0 a N := by
  have h0 : a 0 ≤ m0 a N := le_m0 (Nat.zero_le N)
  have := h.1 0
  omega

/-- Distinct occurrences (after the initial segment) of the same value have distinct
predecessors. -/
lemma pred_inj (h : Condition a N) {p q : ℕ} (hp : N < p) (hq : N < q) (hpq : p < q)
    (heq : a p = a q) : a (p - 1) ≠ a (q - 1) := by
  intro hx
  have hp' : a p = cnt a (a (p - 1)) p := recurrence h hp
  have hq' : a q = cnt a (a (q - 1)) q := recurrence h hq
  have hpq' : p ≤ q - 1 := by omega
  have h1 : cnt a (a (q - 1)) q = cnt a (a (q - 1)) (q - 1) + 1 := by
    rw [show q = (q - 1) + 1 by omega, cnt_succ]
    simp
  have h2 : cnt a (a (q - 1)) p ≤ cnt a (a (q - 1)) (q - 1) := cnt_mono _ hpq'
  have h3 : cnt a (a (q - 1)) p = cnt a (a (q - 1)) q := by
    calc cnt a (a (q - 1)) p = cnt a (a (p - 1)) p := by rw [hx]
      _ = a p := hp'.symm
      _ = a q := heq
      _ = cnt a (a (q - 1)) q := hq'
  omega

/-- Values larger than `m0` occur at most `m0` times in total. -/
lemma cnt_le_m0 (h : Condition a N) (m : ℕ) :
    ∀ k : ℕ, m0 a N < k → cnt a k m ≤ m0 a N := by
  induction m with
  | zero =>
      intro k _
      simp [cnt]
  | succ m ih =>
      intro k hk
      set P : Finset ℕ := (Finset.range (m + 1)).filter (fun p => N < p ∧ a p = k) with hPdef
      have hPcard : cnt a k (m + 1) = P.card := by
        simp only [cnt]
        rw [hPdef]
        congr 1
        apply Finset.filter_congr
        intro p hp
        simp only [Finset.mem_range] at hp
        constructor
        · intro hpk
          refine ⟨?_, hpk⟩
          by_contra hle
          have hle' : p ≤ N := by omega
          have h1 : a p ≤ m0 a N := le_m0 hle'
          omega
        · intro ⟨_, hpk⟩
          exact hpk
      let f : ℕ → ℕ := fun p => a (p - 1)
      have hinj : Set.InjOn f ↑P := by
        intro p hp q hq hpq
        simp only [hPdef, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp hq
        obtain ⟨-, hpN, hpk⟩ := hp
        obtain ⟨-, hqN, hqk⟩ := hq
        rcases lt_trichotomy p q with hlt | heq | hgt
        · exact absurd hpq (pred_inj h hpN hqN hlt (by rw [hpk, hqk]))
        · exact heq
        · exact absurd hpq.symm (pred_inj h hqN hpN hgt (by rw [hqk, hpk]))
      have hcard : (P.image f).card = P.card := Finset.card_image_of_injOn hinj
      have hsub : P.image f ⊆ Finset.Icc 1 (m0 a N) := by
        intro x hx
        simp only [Finset.mem_image, hPdef, Finset.mem_filter, Finset.mem_range] at hx
        obtain ⟨p, ⟨hpr, hpN, hpk⟩, rfl⟩ := hx
        have hxpos : 0 < a (p - 1) := h.1 (p - 1)
        have hxle : a (p - 1) ≤ m0 a N := by
          by_contra hgt
          push Not at hgt
          have hc1 : cnt a (a (p - 1)) p = a p := (recurrence h hpN).symm
          have hc2 : cnt a (a (p - 1)) p ≤ cnt a (a (p - 1)) m := cnt_mono _ (by omega)
          have hc3 : cnt a (a (p - 1)) m ≤ m0 a N := ih (a (p - 1)) hgt
          omega
        exact Finset.mem_Icc.mpr ⟨hxpos, hxle⟩
      have hbound : (P.image f).card ≤ m0 a N := by
        have h1 : (P.image f).card ≤ (Finset.Icc 1 (m0 a N)).card := Finset.card_le_card hsub
        have h2 : (Finset.Icc 1 (m0 a N)).card = m0 a N := by
          simp
        omega
      omega

/-- `v` occurs arbitrarily late in the sequence. -/
def Freq (a : ℕ → ℕ) (v : ℕ) : Prop := ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ a n = v

lemma exists_bound_of_not_freq {v : ℕ} (hv : ¬ Freq a v) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → a n ≠ v := by
  simp only [Freq, not_forall] at hv
  obtain ⟨M, hM⟩ := hv
  refine ⟨M, fun n hn => ?_⟩
  intro hnv
  exact hM ⟨n, hn, hnv⟩

/-- A monotone bounded sequence of naturals is eventually constant. -/
lemma monotone_bounded_eventually_const {f : ℕ → ℕ} (hmono : Monotone f) {B : ℕ}
    (hb : ∀ n, f n ≤ B) : ∃ M, ∀ n, M ≤ n → f n = f M := by
  classical
  set S : Finset ℕ := (Finset.range (B + 1)).filter (fun j => ∃ n, f n = j) with hSdef
  have hSne : S.Nonempty := by
    refine ⟨f 0, ?_⟩
    simp only [hSdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hb 0), ⟨0, rfl⟩⟩
  let L := S.max' hSne
  have hLS : L ∈ S := Finset.max'_mem S hSne
  have hLS' : L ∈ (Finset.range (B + 1)).filter (fun j => ∃ n, f n = j) := by
    rwa [hSdef] at hLS
  obtain ⟨M, hM⟩ := (Finset.mem_filter.mp hLS').2
  refine ⟨M, fun n hn => ?_⟩
  have h1 : f M ≤ f n := hmono hn
  have h2 : f n ≤ L := by
    apply Finset.le_max'
    simp only [hSdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hb n), ⟨n, rfl⟩⟩
  omega

lemma not_freq_of_bound {v : ℕ} (hmono : Monotone (cnt a v))
    (hb : ∀ m, cnt a v m ≤ m0 a N) : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → a n ≠ v := by
  obtain ⟨M, hM⟩ := monotone_bounded_eventually_const hmono hb
  refine ⟨M, fun n hn => ?_⟩
  intro han
  have h1 : cnt a v (n + 1) = cnt a v n + 1 := by
    rw [cnt_succ]
    simp [han]
  have h2 : cnt a v (n + 1) = cnt a v M := hM (n + 1) (by omega)
  have h3 : cnt a v n = cnt a v M := hM n hn
  omega

/-- If `x` occurs at least `u` times, some position is the `u`-th occurrence of `x`. -/
lemma exists_first_reach {x u T : ℕ} (hu : 0 < u) (hT : u ≤ cnt a x T) :
    ∃ s : ℕ, a s = x ∧ cnt a x (s + 1) = u := by
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exfalso
      rw [h] at hT
      simp [cnt] at hT
      omega
    · exact h
  have hex : ∃ p : ℕ, u ≤ cnt a x (p + 1) := by
    refine ⟨T - 1, ?_⟩
    have hTeq : T - 1 + 1 = T := Nat.sub_add_cancel hTpos
    rwa [hTeq]
  let p := Nat.find hex
  have hp : u ≤ cnt a x (p + 1) := Nat.find_spec hex
  have hpmin : ∀ q : ℕ, q < p → ¬ u ≤ cnt a x (q + 1) := fun q hq => Nat.find_min hex hq
  have hp_lt : cnt a x p < u := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, cnt_zero]
      omega
    · have := hpmin (p - 1) (by omega)
      have hpe : p - 1 + 1 = p := Nat.sub_add_cancel h
      rw [hpe] at this
      omega
  have hax : a p = x := by
    by_contra hne
    have hsucc : cnt a x (p + 1) = cnt a x p := by
      rw [cnt_succ]
      simp [hne]
    omega
  refine ⟨p, hax, ?_⟩
  have hsucc : cnt a x (p + 1) = cnt a x p + 1 := by
    rw [cnt_succ]
    simp [hax]
  rw [hsucc] at hp ⊢
  omega

/-- Occurrence of a value is downward closed: if `v` occurs infinitely often, so does
every positive `u < v`. -/
lemma freq_downward (h : Condition a N) {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (hv : Freq a v) : Freq a u := by
  intro M
  -- The set of occurrences of `v` after position `N` is infinite.
  have hocc_inf : {p : ℕ | N < p ∧ a p = v}.Infinite := by
    by_contra hfin
    have hF : {p : ℕ | N < p ∧ a p = v}.Finite := by simpa using hfin
    obtain ⟨B, hB⟩ := hF.bddAbove
    obtain ⟨p, hpge, hpv⟩ := hv (max B N + 1)
    have hpN : N < p := by omega
    have hpB : p ≤ B := hB ⟨hpN, hpv⟩
    omega
  obtain ⟨T, hTsub, hTcard⟩ := hocc_inf.exists_subset_card_eq (M + N + 1)
  -- Predecessors of distinct occurrences are distinct.
  have hinjT : Set.InjOn (fun p => a (p - 1)) ↑T := by
    intro p hp q hq hpq
    have hpOcc : N < p ∧ a p = v := hTsub (by simpa using hp)
    have hqOcc : N < q ∧ a q = v := hTsub (by simpa using hq)
    rcases lt_trichotomy p q with hlt | heq | hgt
    · exact absurd hpq (pred_inj h hpOcc.1 hqOcc.1 hlt (by rw [hpOcc.2, hqOcc.2]))
    · exact heq
    · exact absurd hpq.symm (pred_inj h hqOcc.1 hpOcc.1 hgt (by rw [hqOcc.2, hpOcc.2]))
  have hFcard : (T.image (fun p => a (p - 1))).card = M + N + 1 := by
    rw [Finset.card_image_of_injOn hinjT, hTcard]
  -- Values that are too early to be useful.
  set Bad : Finset ℕ := (Finset.range M).image a ∪ (Finset.range N).image a with hBaddef
  have hBadcard : Bad.card ≤ M + N := by
    have h1 : ((Finset.range M).image a).card ≤ M := by
      simpa using Finset.card_image_le (s := Finset.range M) (f := a)
    have h2 : ((Finset.range N).image a).card ≤ N := by
      simpa using Finset.card_image_le (s := Finset.range N) (f := a)
    calc Bad.card ≤ ((Finset.range M).image a).card + ((Finset.range N).image a).card :=
          Finset.card_union_le _ _
      _ ≤ M + N := by omega
  obtain ⟨x, hxF, hxBad⟩ : ∃ x ∈ T.image (fun p => a (p - 1)), x ∉ Bad := by
    by_contra hcon
    push Not at hcon
    have hle : (T.image (fun p => a (p - 1))).card ≤ Bad.card := Finset.card_le_card hcon
    omega
  obtain ⟨p, hpT, hxp⟩ := Finset.mem_image.mp hxF
  have hpOcc : N < p ∧ a p = v := hTsub (by simpa using hpT)
  have hxpv : cnt a x p = v := by
    rw [← hxp, ← recurrence h hpOcc.1]
    exact hpOcc.2
  have hxBad1 : x ∉ (Finset.range M).image a := by
    intro hmem
    exact hxBad (by rw [hBaddef]; exact Finset.mem_union_left _ hmem)
  have hxBad2 : x ∉ (Finset.range N).image a := by
    intro hmem
    exact hxBad (by rw [hBaddef]; exact Finset.mem_union_right _ hmem)
  have hsM : ∀ s : ℕ, a s = x → M ≤ s := by
    intro s hs
    by_contra hlt
    push Not at hlt
    exact hxBad1 (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hlt, hs⟩)
  have hsN : ∀ s : ℕ, a s = x → N ≤ s := by
    intro s hs
    by_contra hlt
    push Not at hlt
    exact hxBad2 (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hlt, hs⟩)
  obtain ⟨s, hsx, hscnt⟩ := exists_first_reach (a := a) hu (by omega : u ≤ cnt a x p)
  refine ⟨s + 1, by have := hsM s hsx; omega, ?_⟩
  have hrec := recurrence h (show N < s + 1 by have := hsN s hsx; omega)
  rw [show s + 1 - 1 = s by omega, hsx] at hrec
  rw [hrec, hscnt]

lemma freq_pos (h : Condition a N) {v : ℕ} (hv : Freq a v) : 0 < v := by
  obtain ⟨n, -, hn⟩ := hv 0
  rw [← hn]
  exact h.1 n

lemma freq_le_m0 (h : Condition a N) {v : ℕ} (hv : Freq a v) : v ≤ m0 a N := by
  by_contra hgt
  push Not at hgt
  have hbnd : ∀ m, cnt a v m ≤ m0 a N := fun m => cnt_le_m0 h m v hgt
  obtain ⟨M, hM⟩ := not_freq_of_bound (a := a) (N := N) (v := v) (cnt_mono v) hbnd
  obtain ⟨n, hnM, hnv⟩ := hv M
  exact hM n hnM hnv

end Submission.Obl.freq_structure

open Submission.Obl.freq_structure in
theorem Submission.freq_structure :
    ∀ (a : ℕ → ℕ) (N : ℕ), Imo2024P3.Condition a N → ∃ C : ℕ,
      (∀ v : ℕ, C < v → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → a n ≠ v) ∧
      (∀ v : ℕ, 0 < v → v ≤ C → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ a n = v) := by
  classical
  intro a N h
  let Sf : Finset ℕ :=
    (Finset.Icc 1 (m0 a N)).filter (fun v => Freq a v)
  by_cases hne : Sf.Nonempty
  · let C := Sf.max' hne
    have hCS : C ∈ Sf := Finset.max'_mem Sf hne
    have hCS' : C ∈ (Finset.Icc 1 (m0 a N)).filter (fun v => Freq a v) := by
      simpa only [Sf] using hCS
    have hCfreq : Freq a C := (Finset.mem_filter.mp hCS').2
    refine ⟨C, ?_, ?_⟩
    · intro v hvC
      have hnotfreq : ¬ Freq a v := by
        intro hf
        have hvpos : 0 < v := freq_pos h hf
        have hvle : v ≤ m0 a N := freq_le_m0 h hf
        have hmem : v ∈ Sf := by
          simp only [Sf, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hvpos, hvle⟩, hf⟩
        have hle : v ≤ C := Finset.le_max' Sf v hmem
        omega
      exact exists_bound_of_not_freq hnotfreq
    · intro v hvpos hvC M
      rcases lt_or_eq_of_le hvC with hlt | heq
      · exact freq_downward h hvpos hlt hCfreq M
      · rw [heq]
        exact hCfreq M
  · refine ⟨0, ?_, ?_⟩
    · intro v _
      have hnotfreq : ¬ Freq a v := by
        intro hf
        have hvpos : 0 < v := freq_pos h hf
        have hvle : v ≤ m0 a N := freq_le_m0 h hf
        have hmem : v ∈ Sf := by
          simp only [Sf, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hvpos, hvle⟩, hf⟩
        exact hne ⟨v, hmem⟩
      exact exists_bound_of_not_freq hnotfreq
    · intro v hvpos hv0
      omega
