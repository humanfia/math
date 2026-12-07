import Mathlib

open Equiv

abbrev putnam_1986_a4_solution : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  (1, 4, 2, 3, -4, 2, 1)
-- (1, 4, 2, 3, -4, 2, 1)

namespace Putnam1986A4

private def vals : Set ℤ := ({-1, 0, 1} : Set ℤ)

private def val3 (x : Fin 3) : ℤ := (x : ℕ) - 1

private def val2 (x : Fin 2) : ℤ := (x : ℕ) - 1

private def off2 (x : Fin 2) : ℤ := (x : ℕ)

private def off3 (x : Fin 3) : ℤ := (x : ℕ)

private def fin3OfVal (x : ℤ) : Fin 3 :=
  if x = -1 then 0 else if x = 0 then 1 else 2

private def fin2OfVal (x : ℤ) : Fin 2 :=
  if x = -1 then 0 else 1

private def fin2OfOff (x : ℤ) : Fin 2 :=
  if x = 0 then 0 else 1

private def fin3OfOff (x : ℤ) : Fin 3 :=
  if x = 0 then 0 else if x = 1 then 1 else 2

private lemma mem_vals_cases {x : ℤ} (hx : x ∈ vals) : x = -1 ∨ x = 0 ∨ x = 1 := by
  simpa [vals] using hx

private lemma fin3OfVal_spec {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    val3 (fin3OfVal x) = x := by
  rcases hx with rfl | rfl | rfl <;> norm_num [fin3OfVal, val3]

private lemma fin2OfVal_spec {x : ℤ} (hx : x = -1 ∨ x = 0) :
    val2 (fin2OfVal x) = x := by
  rcases hx with rfl | rfl <;> norm_num [fin2OfVal, val2]

private lemma fin2OfOff_spec {x : ℤ} (hx : x = 0 ∨ x = 1) :
    off2 (fin2OfOff x) = x := by
  rcases hx with rfl | rfl <;> norm_num [fin2OfOff, off2]

private lemma fin3OfOff_spec {x : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = 2) :
    off3 (fin3OfOff x) = x := by
  rcases hx with rfl | rfl | rfl <;> norm_num [fin3OfOff, off3]

private lemma val3_mem (x : Fin 3) : val3 x ∈ vals := by
  fin_cases x <;> norm_num [val3, vals]

private lemma val3_injective : Function.Injective val3 := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [val3] at h ⊢

private lemma val2_injective : Function.Injective val2 := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [val2] at h ⊢

private lemma off2_injective : Function.Injective off2 := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [off2] at h ⊢

private lemma off3_injective : Function.Injective off3 := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [off3] at h ⊢

private lemma off2_cases (x : Fin 2) : off2 x = 0 ∨ off2 x = 1 := by
  fin_cases x <;> norm_num [off2]

private lemma off3_sub_one_mem (x : Fin 3) : off3 x - 1 ∈ vals := by
  fin_cases x <;> norm_num [off3, vals]

private lemma off2_add_val2_mem (x : Fin 2) (y : Fin 2) :
    off2 x + val2 y ∈ vals := by
  fin_cases x <;> fin_cases y <;> norm_num [off2, val2, vals]

private lemma vals_and_one_add_vals {x : ℤ} (hx : x ∈ vals) (h1x : 1 + x ∈ vals) :
    x = -1 ∨ x = 0 := by
  rcases mem_vals_cases hx with h | h | h <;>
    rcases mem_vals_cases h1x with h1 | h1 | h1 <;> omega

private lemma vals_and_two_add_vals {x : ℤ} (hx : x ∈ vals) (h2x : 2 + x ∈ vals) :
    x = -1 := by
  rcases mem_vals_cases hx with h | h | h <;>
    rcases mem_vals_cases h2x with h2 | h2 | h2 <;> omega

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private def constFin {n k : ℕ} (a : Fin k) : Fin n → Fin k := fun _ => a

private lemma ncard_setOf_eq_card_subtype {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Set.ncard {x : α | p x} = Fintype.card {x // p x} := by
  rw [Set.ncard_eq_toFinset_card']
  rw [Fintype.card_subtype]
  simp

private lemma card_fin3_ne_zero_and_two :
    Fintype.card {x : Fin 3 // x ≠ 0 ∧ x ≠ 2} = 1 := by
  classical
  have huniq : ∀ x : {x : Fin 3 // x ≠ 0 ∧ x ≠ 2},
      x = ⟨(1 : Fin 3), by decide⟩ := by
    intro x
    cases x with
    | mk xv hx =>
        fin_cases xv <;> simp at hx ⊢
  haveI : Subsingleton {x : Fin 3 // x ≠ 0 ∧ x ≠ 2} :=
    ⟨fun a b => by rw [huniq a, huniq b]⟩
  exact Fintype.card_ofSubsingleton ⟨(1 : Fin 3), by decide⟩

private lemma card_no0 (n : ℕ) :
    Fintype.card {u : Fin n → Fin 3 // ∀ i, u i ≠ 0} = 2 ^ n := by
  calc
    Fintype.card {u : Fin n → Fin 3 // ∀ i, u i ≠ 0}
        = Fintype.card ((i : Fin n) → {x : Fin 3 // x ≠ 0}) := by
          exact Fintype.card_congr
            (Equiv.subtypePiEquivPi (p := fun (_ : Fin n) (x : Fin 3) => x ≠ 0))
    _ = 2 ^ n := by
          simp

private lemma card_no2 (n : ℕ) :
    Fintype.card {u : Fin n → Fin 3 // ∀ i, u i ≠ 2} = 2 ^ n := by
  calc
    Fintype.card {u : Fin n → Fin 3 // ∀ i, u i ≠ 2}
        = Fintype.card ((i : Fin n) → {x : Fin 3 // x ≠ 2}) := by
          exact Fintype.card_congr
            (Equiv.subtypePiEquivPi (p := fun (_ : Fin n) (x : Fin 3) => x ≠ 2))
    _ = 2 ^ n := by
          simp

private lemma card_no0_no2 (n : ℕ) :
    Fintype.card {u : Fin n → Fin 3 // (∀ i, u i ≠ 0) ∧ (∀ i, u i ≠ 2)} = 1 := by
  classical
  let e₁ : {u : Fin n → Fin 3 // (∀ i, u i ≠ 0) ∧ (∀ i, u i ≠ 2)} ≃
      {u : Fin n → Fin 3 // ∀ i, u i ≠ 0 ∧ u i ≠ 2} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by simp [forall_and])
  calc
    Fintype.card {u : Fin n → Fin 3 // (∀ i, u i ≠ 0) ∧ (∀ i, u i ≠ 2)}
        = Fintype.card {u : Fin n → Fin 3 // ∀ i, u i ≠ 0 ∧ u i ≠ 2} :=
          Fintype.card_congr e₁
    _ = Fintype.card ((i : Fin n) → {x : Fin 3 // x ≠ 0 ∧ x ≠ 2}) := by
          exact Fintype.card_congr
            (Equiv.subtypePiEquivPi
              (p := fun (_ : Fin n) (x : Fin 3) => x ≠ 0 ∧ x ≠ 2))
    _ = 1 := by
          simp [card_fin3_ne_zero_and_two]

private lemma has0has2_iff_not_missing {n : ℕ} (u : Fin n → Fin 3) :
    ((∃ i, u i = 0) ∧ (∃ i, u i = 2)) ↔
      ¬ ((∀ i, u i ≠ 0) ∨ (∀ i, u i ≠ 2)) := by
  constructor
  · rintro ⟨⟨i0, hi0⟩, ⟨i2, hi2⟩⟩ h
    rcases h with h0 | h2
    · exact h0 i0 hi0
    · exact h2 i2 hi2
  · intro h
    constructor
    · by_contra h0
      exact h (Or.inl (fun i hi => h0 ⟨i, hi⟩))
    · by_contra h2
      exact h (Or.inr (fun i hi => h2 ⟨i, hi⟩))

private lemma card_fin3_has0_has2 (n : ℕ) :
    Fintype.card {u : Fin n → Fin 3 // (∃ i, u i = 0) ∧ (∃ i, u i = 2)} =
      3 ^ n + 1 - 2 * 2 ^ n := by
  classical
  let p0 : (Fin n → Fin 3) → Prop := fun u => ∀ i, u i ≠ 0
  let p2 : (Fin n → Fin 3) → Prop := fun u => ∀ i, u i ≠ 2
  let S0 : Set (Fin n → Fin 3) := {u | p0 u}
  let S2 : Set (Fin n → Fin 3) := {u | p2 u}
  have hS0 : S0.ncard = 2 ^ n := by
    simpa [S0, p0] using (ncard_setOf_eq_card_subtype p0).trans (card_no0 n)
  have hS2 : S2.ncard = 2 ^ n := by
    simpa [S2, p2] using (ncard_setOf_eq_card_subtype p2).trans (card_no2 n)
  have hInter : (S0 ∩ S2).ncard = 1 := by
    have h := ncard_setOf_eq_card_subtype (fun u : Fin n → Fin 3 => p0 u ∧ p2 u)
    have hcard := card_no0_no2 n
    simpa [S0, S2, p0, p2, Set.inter_setOf_eq_sep, Set.sep_setOf] using h.trans hcard
  have hUnionEq := Set.ncard_union_add_ncard_inter S0 S2
  have hUnion : (S0 ∪ S2).ncard = 2 * 2 ^ n - 1 := by
    omega
  let p : (Fin n → Fin 3) → Prop := fun u => p0 u ∨ p2 u
  have hcardp : Fintype.card {u : Fin n → Fin 3 // p u} = 2 * 2 ^ n - 1 := by
    have h := ncard_setOf_eq_card_subtype p
    rw [← h]
    simpa [p, S0, S2, p0, p2, Set.union_def] using hUnion
  have hcompl : Fintype.card {u : Fin n → Fin 3 // ¬ p u} =
      3 ^ n - (2 * 2 ^ n - 1) := by
    rw [Fintype.card_subtype_compl p, hcardp]
    simp [Fintype.card_fin]
  have e : {u : Fin n → Fin 3 // (∃ i, u i = 0) ∧ (∃ i, u i = 2)} ≃
      {u : Fin n → Fin 3 // ¬ p u} :=
    Equiv.subtypeEquiv (Equiv.refl _)
      (fun u => by
        change ((∃ i, u i = 0) ∧ (∃ i, u i = 2)) ↔ ¬ (p0 u ∨ p2 u)
        exact has0has2_iff_not_missing (n := n) u)
  have hraw : Fintype.card {u : Fin n → Fin 3 // (∃ i, u i = 0) ∧ (∃ i, u i = 2)} =
      3 ^ n - (2 * 2 ^ n - 1) :=
    (Fintype.card_congr e).trans hcompl
  have hle : 2 * 2 ^ n - 1 ≤ 3 ^ n := by
    have hle' := Fintype.card_subtype_le (p := p)
    rw [hcardp] at hle'
    simpa [Fintype.card_fin] using hle'
  have hpred : (2 * 2 ^ n - 1) + 1 = 2 * 2 ^ n := by
    have hpos : 0 < 2 * 2 ^ n := Nat.mul_pos (by omega) (pow_pos (by omega) n)
    omega
  rw [hraw]
  omega

private lemma both_fin2_iff {n : ℕ} (_hn : 0 < n) (u : Fin n → Fin 2) :
    ((∃ i, u i = 0) ∧ (∃ i, u i = 1)) ↔
      ¬ (u = constFin (n := n) (0 : Fin 2) ∨
          u = constFin (n := n) (1 : Fin 2)) := by
  constructor
  · rintro ⟨⟨i0, hi0⟩, ⟨i1, hi1⟩⟩ h
    rcases h with h | h
    · have : u i1 = 0 := by rw [h]; rfl
      omega
    · have : u i0 = 1 := by rw [h]; rfl
      omega
  · intro h
    constructor
    · by_contra h0
      have hconst : u = constFin (n := n) (1 : Fin 2) := by
        funext i
        rcases fin2_eq_zero_or_one (u i) with hi | hi
        · exact False.elim (h0 ⟨i, hi⟩)
        · exact hi
      exact h (Or.inr hconst)
    · by_contra h1
      have hconst : u = constFin (n := n) (0 : Fin 2) := by
        funext i
        rcases fin2_eq_zero_or_one (u i) with hi | hi
        · exact hi
        · exact False.elim (h1 ⟨i, hi⟩)
      exact h (Or.inl hconst)

private lemma card_fin2_both (n : ℕ) (hn : 0 < n) :
    Fintype.card {u : Fin n → Fin 2 // (∃ i, u i = 0) ∧ (∃ i, u i = 1)} =
      2 ^ n - 2 := by
  let c0 : Fin n → Fin 2 := constFin (n := n) 0
  let c1 : Fin n → Fin 2 := constFin (n := n) 1
  have hne : c0 ≠ c1 := by
    intro h
    let z : Fin n := ⟨0, hn⟩
    have : c0 z = c1 z := congrFun h z
    norm_num [c0, c1, constFin] at this
  let p : (Fin n → Fin 2) → Prop := fun u => u = c0 ∨ u = c1
  have hcardp : Fintype.card {u : Fin n → Fin 2 // p u} = 2 := by
    simpa [p] using Fintype.card_subtype_eq_or_eq_of_ne (a := c0) (b := c1) hne
  have hcompl : Fintype.card {u : Fin n → Fin 2 // ¬ p u} = 2 ^ n - 2 := by
    rw [Fintype.card_subtype_compl p, hcardp]
    simp [Fintype.card_fin]
  have e : {u : Fin n → Fin 2 // (∃ i, u i = 0) ∧ (∃ i, u i = 1)} ≃
      {u : Fin n → Fin 2 // ¬ p u} :=
    Equiv.subtypeEquiv (Equiv.refl _)
      (fun u => by simpa [p, c0, c1] using both_fin2_iff hn u)
  exact (Fintype.card_congr e).trans hcompl

private lemma exists_column_min {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hentry : ∀ i j : Fin n, A i j ∈ vals) :
    let z : Fin n := ⟨0, hn⟩
    ∃ m : ℤ, (m = -1 ∨ m = 0 ∨ m = 1) ∧
      (∃ i : Fin n, A i z = m) ∧ ∀ i : Fin n, m ≤ A i z := by
  classical
  let z : Fin n := ⟨0, hn⟩
  change ∃ m : ℤ, (m = -1 ∨ m = 0 ∨ m = 1) ∧
      (∃ i : Fin n, A i z = m) ∧ ∀ i : Fin n, m ≤ A i z
  by_cases hneg : ∃ i : Fin n, A i z = -1
  · refine ⟨-1, Or.inl rfl, hneg, ?_⟩
    intro i
    rcases mem_vals_cases (hentry i z) with h | h | h <;> omega
  by_cases hzero : ∃ i : Fin n, A i z = 0
  · refine ⟨0, Or.inr (Or.inl rfl), hzero, ?_⟩
    intro i
    rcases mem_vals_cases (hentry i z) with h | h | h
    · exact False.elim (hneg ⟨i, h⟩)
    · omega
    · omega
  · have hzz : A z z = 1 := by
      rcases mem_vals_cases (hentry z z) with h | h | h
      · exact False.elim (hneg ⟨z, h⟩)
      · exact False.elim (hzero ⟨z, h⟩)
      · exact h
    refine ⟨1, Or.inr (Or.inr rfl), ⟨z, hzz⟩, ?_⟩
    intro i
    rcases mem_vals_cases (hentry i z) with h | h | h
    · exact False.elim (hneg ⟨i, h⟩)
    · exact False.elim (hzero ⟨i, h⟩)
    · omega

private abbrev Rep (n : ℕ) :=
  (Fin n → Fin 3) ⊕
    (({u : Fin n → Fin 2 // (∃ i, u i = 0) ∧ (∃ i, u i = 1)} ×
        (Fin n → Fin 2)) ⊕
      {u : Fin n → Fin 3 // (∃ i, u i = 0) ∧ (∃ i, u i = 2)})

private def repMatrix {n : ℕ} : Rep n → Matrix (Fin n) (Fin n) ℤ
  | Sum.inl v => fun _ j => val3 (v j)
  | Sum.inr (Sum.inl p) => fun i j => off2 (p.1.1 i) + val2 (p.2 j)
  | Sum.inr (Sum.inr u) => fun i _ => off3 (u.1 i) - 1

private noncomputable def matrixRep {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hentry : ∀ i j : Fin n, A i j ∈ vals) : Rep n := by
  classical
  let z : Fin n := ⟨0, hn⟩
  let ex := exists_column_min hn A hentry
  let m : ℤ := Classical.choose ex
  have hmdata := Classical.choose_spec ex
  have hmvals : m = -1 ∨ m = 0 ∨ m = 1 := hmdata.1
  have hmocc : ∃ i : Fin n, A i z = m := hmdata.2.1
  have hmle : ∀ i : Fin n, m ≤ A i z := hmdata.2.2
  have hu012 : ∀ i : Fin n, A i z - m = 0 ∨ A i z - m = 1 ∨ A i z - m = 2 := by
    intro i
    have hle := hmle i
    rcases hmvals with hm | hm | hm <;>
      rcases mem_vals_cases (hentry i z) with hi | hi | hi <;> omega
  by_cases hwidth0 : ∀ i : Fin n, A i z - m = 0
  · exact Sum.inl (fun j => fin3OfVal (A z j))
  · by_cases hhas2 : ∃ i : Fin n, A i z - m = 2
    · refine Sum.inr (Sum.inr ⟨fun i => fin3OfOff (A i z - m), ?_⟩)
      constructor
      · rcases hmocc with ⟨i0, hi0⟩
        refine ⟨i0, ?_⟩
        change fin3OfOff (A i0 z - m) = 0
        rw [hi0]
        norm_num [fin3OfOff]
      · rcases hhas2 with ⟨i2, hi2⟩
        refine ⟨i2, ?_⟩
        change fin3OfOff (A i2 z - m) = 2
        rw [hi2]
        norm_num [fin3OfOff]
    · have hhas1 : ∃ i : Fin n, A i z - m = 1 := by
        push_neg at hwidth0
        rcases hwidth0 with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        rcases hu012 i with h0 | h1 | h2
        · exact False.elim (hi h0)
        · exact h1
        · exact False.elim (hhas2 ⟨i, h2⟩)
      let u : Fin n → Fin 2 := fun i => fin2OfOff (A i z - m)
      have u0 : ∃ i, u i = 0 := by
        rcases hmocc with ⟨i0, hi0⟩
        refine ⟨i0, ?_⟩
        change fin2OfOff (A i0 z - m) = 0
        rw [hi0]
        norm_num [u, fin2OfOff]
      have u1 : ∃ i, u i = 1 := by
        rcases hhas1 with ⟨i1, hi1⟩
        refine ⟨i1, ?_⟩
        change fin2OfOff (A i1 z - m) = 1
        rw [hi1]
        norm_num [u, fin2OfOff]
      exact Sum.inr (Sum.inl (⟨u, ⟨u0, u1⟩⟩,
        fun j => fin2OfVal (A z j + m - A z z)))

private lemma repMatrix_entries {n : ℕ} (r : Rep n) :
    ∀ i j : Fin n, repMatrix r i j ∈ vals := by
  intro i j
  rcases r with v | p
  · exact val3_mem (v j)
  rcases p with p | u
  · exact off2_add_val2_mem (p.1.1 i) (p.2 j)
  · exact off3_sub_one_mem (u.1 i)

private lemma repMatrix_balanced {n : ℕ} (r : Rep n) (z : Fin n) :
    ∀ i j : Fin n, repMatrix r i j =
      repMatrix r i z + repMatrix r z j - repMatrix r z z := by
  intro i j
  rcases r with v | p
  · simp [repMatrix]
  rcases p with p | u
  · simp [repMatrix]
    ring
  · simp [repMatrix]

private lemma card_rep_raw (n : ℕ) (hn : 0 < n) :
    Fintype.card (Rep n) =
      3 ^ n + ((2 ^ n - 2) * 2 ^ n + (3 ^ n + 1 - 2 * 2 ^ n)) := by
  simp [Rep, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, card_fin2_both n hn, card_fin3_has0_has2 n]

private lemma sum_pair {α G : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid G]
    (f : α → G) {a b : α} (hab : a ≠ b) :
    (∑ x : α, f x) = f a + f b + ∑ x ∈ ((Finset.univ.erase a).erase b), f x := by
  have hbmem : b ∈ (Finset.univ.erase a : Finset α) := by simp [hab.symm]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase (Finset.univ.erase a) f hbmem]
  ac_rfl

private lemma sum_swap_pair {α β G : Type*} [Fintype α] [DecidableEq α]
    [AddCancelCommMonoid G] (F : α → β → G) (φ ψ : α → β) {a b : α}
    (hab : a ≠ b) (ha : ψ a = φ b) (hb : ψ b = φ a)
    (hrest : ∀ x, x ≠ a → x ≠ b → ψ x = φ x) :
    (∑ x : α, F x (φ x)) = (∑ x : α, F x (ψ x)) →
      F a (φ a) + F b (φ b) = F a (φ b) + F b (φ a) := by
  intro hsum
  have hleft := sum_pair (fun x => F x (φ x)) hab
  have hright := sum_pair (fun x => F x (ψ x)) hab
  rw [hleft, hright] at hsum
  have htail : (∑ x ∈ (Finset.univ.erase a).erase b, F x (ψ x)) =
      ∑ x ∈ (Finset.univ.erase a).erase b, F x (φ x) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hxa : x ≠ a := by simpa using (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxb : x ≠ b := by simpa using (Finset.mem_erase.mp hx).1
    rw [hrest x hxa hxb]
  try simp only at hsum
  rw [htail] at hsum
  simpa [ha, hb] using hsum

private lemma balanced_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n)
    (hbal : ∀ i j, A i j = A i z + A z j - A z z) :
    ∃ S : ℤ, ∀ φ : Perm (Fin n), ∑ i : Fin n, A i (φ i) = S := by
  refine ⟨(∑ i : Fin n, A i z) + (∑ j : Fin n, A z j) -
      (Fintype.card (Fin n) : ℤ) * A z z, ?_⟩
  intro φ
  calc
    ∑ i : Fin n, A i (φ i)
        = ∑ i : Fin n, (A i z + A z (φ i) - A z z) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hbal]
    _ = (∑ i : Fin n, A i z) + (∑ i : Fin n, A z (φ i)) -
          (Fintype.card (Fin n) : ℤ) * A z z := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const]
    _ = (∑ i : Fin n, A i z) + (∑ j : Fin n, A z j) -
          (Fintype.card (Fin n) : ℤ) * A z z := by
          rw [Equiv.sum_comp φ (fun j : Fin n => A z j)]

private lemma repMatrix_good {n : ℕ} (hn : 0 < n) (r : Rep n) :
    (∀ i j : Fin n, repMatrix r i j ∈ vals) ∧
    ∃ S : ℤ, ∀ φ : Perm (Fin n), ∑ i : Fin n, repMatrix r i (φ i) = S := by
  constructor
  · exact repMatrix_entries r
  · exact balanced_const (repMatrix r) (⟨0, hn⟩ : Fin n)
      (repMatrix_balanced r (⟨0, hn⟩ : Fin n))

private lemma repMatrix_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (@repMatrix n) := by
  classical
  intro r s h
  let z : Fin n := ⟨0, hn⟩
  rcases r with v | r'
  · rcases s with w | s'
    · congr
      funext j
      apply val3_injective
      have hp := congrFun (congrFun h z) j
      simpa [repMatrix] using hp
    · rcases s' with q | u
      · rcases q.1.2 with ⟨⟨i0, hi0⟩, ⟨i1, hi1⟩⟩
        have h0 := congrFun (congrFun h i0) z
        have h1 := congrFun (congrFun h i1) z
        simp [repMatrix, hi0, hi1, z] at h0 h1
        norm_num [off2, val2, val3] at h0 h1
        omega
      · rcases u.2 with ⟨⟨i0, hi0⟩, ⟨i2, hi2⟩⟩
        have h0 := congrFun (congrFun h i0) z
        have h2 := congrFun (congrFun h i2) z
        simp [repMatrix, hi0, hi2, z] at h0 h2
        norm_num [off3, val3] at h0 h2
        omega
  · rcases r' with p | u
    · rcases s with w | s'
      · rcases p.1.2 with ⟨⟨i0, hi0⟩, ⟨i1, hi1⟩⟩
        have h0 := congrFun (congrFun h i0) z
        have h1 := congrFun (congrFun h i1) z
        simp [repMatrix, hi0, hi1, z] at h0 h1
        norm_num [off2, val2, val3] at h0 h1
        omega
      · rcases s' with q | u3
        · rcases p.1.2 with ⟨⟨i0, hi0⟩, ⟨i1, hi1⟩⟩
          have h0 := congrFun (congrFun h i0) z
          have h1 := congrFun (congrFun h i1) z
          have hqdiff : off2 (q.1.1 i1) = off2 (q.1.1 i0) + 1 := by
            simp [repMatrix, hi0, hi1, z] at h0 h1
            norm_num [off2, val2] at h0 h1
            change (((q.1.1 i1 : Fin 2) : ℕ) : ℤ) =
              (((q.1.1 i0 : Fin 2) : ℕ) : ℤ) + 1
            nlinarith
          have hqi0 : q.1.1 i0 = 0 := by
            apply off2_injective
            rcases off2_cases (q.1.1 i0) with a | a <;>
              rcases off2_cases (q.1.1 i1) with b | b <;>
                simp [off2] at a b hqdiff ⊢ <;> omega
          have hqi1 : q.1.1 i1 = 1 := by
            apply off2_injective
            rcases off2_cases (q.1.1 i0) with a | a <;>
              rcases off2_cases (q.1.1 i1) with b | b <;>
                simp [off2] at a b hqdiff ⊢ <;> omega
          have hu : p.1.1 = q.1.1 := by
            funext i
            apply off2_injective
            have hi := congrFun (congrFun h i) z
            have hbase := congrFun (congrFun h i0) z
            simp [repMatrix, hi0, hqi0, z] at hi hbase
            norm_num [off2, val2] at hi hbase
            change (((p.1.1 i : Fin 2) : ℕ) : ℤ) =
              (((q.1.1 i : Fin 2) : ℕ) : ℤ)
            nlinarith
          have hv : p.2 = q.2 := by
            funext j
            apply val2_injective
            have hj := congrFun (congrFun h i0) j
            simp [repMatrix, hi0, hqi0] at hj
            exact hj
          congr
          apply Prod.ext
          · exact Subtype.ext hu
          · exact hv
        · rcases u3.2 with ⟨⟨i0, hi0⟩, ⟨i2, hi2⟩⟩
          have h0 := congrFun (congrFun h i0) z
          have h2 := congrFun (congrFun h i2) z
          simp [repMatrix, hi0, hi2, z] at h0 h2
          rcases off2_cases (p.1.1 i0) with a0 | a0 <;>
            rcases off2_cases (p.1.1 i2) with a2 | a2 <;>
              simp [off2, off3, val2] at a0 a2 h0 h2 ⊢ <;> omega
    · rcases s with w | s'
      · rcases u.2 with ⟨⟨i0, hi0⟩, ⟨i2, hi2⟩⟩
        have h0 := congrFun (congrFun h i0) z
        have h2 := congrFun (congrFun h i2) z
        simp [repMatrix, hi0, hi2, z] at h0 h2
        norm_num [off3, val3] at h0 h2
        omega
      · rcases s' with q | v3
        · rcases u.2 with ⟨⟨i0, hi0⟩, ⟨i2, hi2⟩⟩
          have h0 := congrFun (congrFun h i0) z
          have h2 := congrFun (congrFun h i2) z
          simp [repMatrix, hi0, hi2, z] at h0 h2
          rcases off2_cases (q.1.1 i0) with a0 | a0 <;>
            rcases off2_cases (q.1.1 i2) with a2 | a2 <;>
              simp [off2, off3, val2] at a0 a2 h0 h2 ⊢ <;> omega
        · congr
          apply Subtype.ext
          funext i
          apply off3_injective
          have hi := congrFun (congrFun h i) z
          simpa [repMatrix, z] using congrArg (fun x : ℤ => x + 1) hi

private lemma repMatrix_matrixRep {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hentry : ∀ i j : Fin n, A i j ∈ vals)
    (hbal : ∀ i j : Fin n, A i j =
      A i (⟨0, hn⟩ : Fin n) + A (⟨0, hn⟩ : Fin n) j -
        A (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n)) :
    repMatrix (matrixRep hn A hentry) = A := by
  classical
  let z : Fin n := ⟨0, hn⟩
  change repMatrix (matrixRep hn A hentry) = A
  funext i j
  let ex := exists_column_min hn A hentry
  let m : ℤ := Classical.choose ex
  have hmdata := Classical.choose_spec ex
  have hmvals : m = -1 ∨ m = 0 ∨ m = 1 := hmdata.1
  have hmocc : ∃ i : Fin n, A i z = m := hmdata.2.1
  have hmle : ∀ i : Fin n, m ≤ A i z := hmdata.2.2
  have hu012 : ∀ i : Fin n, A i z - m = 0 ∨ A i z - m = 1 ∨ A i z - m = 2 := by
    intro i
    have hle := hmle i
    rcases hmvals with hm | hm | hm <;>
      rcases mem_vals_cases (hentry i z) with hi | hi | hi <;> omega
  simp only [matrixRep]
  by_cases hwidth0 : ∀ i : Fin n, A i z - m = 0
  · simp [hwidth0, repMatrix, z, m]
    have hv : val3 (fin3OfVal (A z j)) = A z j :=
      fin3OfVal_spec (mem_vals_cases (hentry z j))
    have hizero := hwidth0 i
    have hzzero := hwidth0 z
    rw [hv]
    have hb := hbal i j
    change A i j = A i z + A z j - A z z at hb
    omega
  · by_cases hhas2 : ∃ i : Fin n, A i z - m = 2
    · simp [hwidth0, hhas2, repMatrix, z, m]
      have hui : off3 (fin3OfOff (A i z - m)) = A i z - m :=
        fin3OfOff_spec (hu012 i)
      rw [hui]
      have h2v : A z j + m - A z z = -1 := by
        rcases hmocc with ⟨i0, hi0⟩
        rcases hhas2 with ⟨i2, hi2⟩
        have hzj0 : A i0 j = A i0 z + A z j - A z z := by
          simpa [z] using hbal i0 j
        have hzj2 : A i2 j = A i2 z + A z j - A z z := by
          simpa [z] using hbal i2 j
        have hval0 : A z j + m - A z z ∈ vals := by
          have := hentry i0 j
          rw [hzj0, hi0] at this
          simpa [add_assoc, add_comm, add_left_comm] using this
        have hval2 : 2 + (A z j + m - A z z) ∈ vals := by
          have := hentry i2 j
          have hi2' : A i2 z = m + 2 := by omega
          rw [hzj2, hi2'] at this
          ring_nf at this ⊢
          simpa [add_assoc, add_comm, add_left_comm] using this
        exact vals_and_two_add_vals hval0 hval2
      have hb := hbal i j
      change A i j = A i z + A z j - A z z at hb
      omega
    · simp [hwidth0, hhas2, repMatrix, z, m]
      have hui : off2 (fin2OfOff (A i z - m)) = A i z - m := by
        refine fin2OfOff_spec ?_
        rcases hu012 i with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr h1
        · exact False.elim (hhas2 ⟨i, h2⟩)
      have hvj : val2 (fin2OfVal (A z j + m - A z z)) =
          A z j + m - A z z := by
        refine fin2OfVal_spec ?_
        have hhas1 : ∃ i : Fin n, A i z - m = 1 := by
          push_neg at hwidth0
          rcases hwidth0 with ⟨i1, hi1ne⟩
          refine ⟨i1, ?_⟩
          rcases hu012 i1 with h0 | h1 | h2
          · exact False.elim (hi1ne h0)
          · exact h1
          · exact False.elim (hhas2 ⟨i1, h2⟩)
        rcases hmocc with ⟨i0, hi0⟩
        rcases hhas1 with ⟨i1, hi1⟩
        have hzj0 : A i0 j = A i0 z + A z j - A z z := by
          simpa [z] using hbal i0 j
        have hzj1 : A i1 j = A i1 z + A z j - A z z := by
          simpa [z] using hbal i1 j
        have hval0 : A z j + m - A z z ∈ vals := by
          have := hentry i0 j
          rw [hzj0, hi0] at this
          simpa [add_assoc, add_comm, add_left_comm] using this
        have hval1 : 1 + (A z j + m - A z z) ∈ vals := by
          have := hentry i1 j
          have hi1' : A i1 z = m + 1 := by omega
          rw [hzj1, hi1'] at this
          ring_nf at this ⊢
          simpa [add_assoc, add_comm, add_left_comm] using this
        exact vals_and_one_add_vals hval0 hval1
      rw [hui, hvj]
      have hb := hbal i j
      change A i j = A i z + A z j - A z z at hb
      omega

private lemma constant_transversal_balanced {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hconst : ∃ S : ℤ, ∀ φ : Perm (Fin n), ∑ i : Fin n, A i (φ i) = S) :
    ∀ i j, A i j =
      A i (⟨0, hn⟩ : Fin n) + A (⟨0, hn⟩ : Fin n) j -
        A (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n) := by
  classical
  let z : Fin n := ⟨0, hn⟩
  change ∀ i j, A i j = A i z + A z j - A z z
  intro i j
  by_cases hiz : i = z
  · subst i
    ring_nf
  by_cases hjz : j = z
  · subst j
    ring_nf
  rcases hconst with ⟨S, hS⟩
  let φ : Perm (Fin n) := Equiv.swap i j
  let ψ : Perm (Fin n) := φ * Equiv.swap z i
  have hsum : (∑ x : Fin n, A x (φ x)) = (∑ x : Fin n, A x (ψ x)) := by
    rw [hS φ, hS ψ]
  have hzi : z ≠ i := fun h => hiz h.symm
  have hzj : z ≠ j := fun h => hjz h.symm
  have hzφ : φ z = z := by
    simp [φ, Equiv.swap_apply_of_ne_of_ne hzi hzj]
  have hiφ : φ i = j := by
    simp [φ]
  have hzψ : ψ z = j := by
    simp [ψ, φ, Equiv.Perm.mul_apply]
  have hiψ : ψ i = z := by
    simp [ψ, φ, Equiv.Perm.mul_apply, hzφ]
  have hzψ' : ψ z = φ i := by
    rw [hiφ]
    exact hzψ
  have hiψ' : ψ i = φ z := by
    rw [hzφ]
    exact hiψ
  have hrest : ∀ x, x ≠ z → x ≠ i → ψ x = φ x := by
    intro x hxz hxi
    simp [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxz hxi]
  have hrel := sum_swap_pair (fun x y => A x y) φ ψ hzi hzψ' hiψ' hrest hsum
  have hrel' : A z z + A i j = A z j + A i z := by
    simpa [hzφ, hiφ] using hrel
  omega

private def GoodSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℤ) :=
  {A : Matrix (Fin n) (Fin n) ℤ |
    (∀ i j : Fin n, A i j ∈ vals) ∧
    ∃ S : ℤ, ∀ φ : Perm (Fin n), ∑ i : Fin n, A i (φ i) = S}

private lemma good_ncard_eq_rep_card (n : ℕ) (hn : 0 < n) :
    (GoodSet n).ncard = Fintype.card (Rep n) := by
  classical
  have h := Set.ncard_congr
    (s := (Set.univ : Set (Rep n))) (t := GoodSet n)
    (fun r _ => repMatrix r)
    (by
      intro r _
      exact repMatrix_good hn r)
    (by
      intro a b _ _ hab
      exact repMatrix_injective hn hab)
    (by
      intro A hA
      rcases hA with ⟨hentry, hconst⟩
      refine ⟨matrixRep hn A hentry, Set.mem_univ _, ?_⟩
      exact repMatrix_matrixRep hn A hentry (constant_transversal_balanced hn A hconst))
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h
  exact h.symm

private lemma two_pow_ge_two {n : ℕ} (hn : 0 < n) : 2 ≤ 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
      rw [pow_succ]
      have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
      nlinarith

private lemma two_mul_two_pow_le_three_pow_add_one (n : ℕ) :
    2 * 2 ^ n ≤ 3 ^ n + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ, pow_succ]
      have hp : 1 ≤ 3 ^ n := Nat.succ_le_iff.mpr (pow_pos (by norm_num) n)
      nlinarith

private lemma four_pow_eq_two_pow_mul_two (n : ℕ) :
    (4 : ℚ) ^ n = (2 : ℚ) ^ (n * 2) := by
  calc
    (4 : ℚ) ^ n = ((2 : ℚ) ^ 2) ^ n := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num]
    _ = (2 : ℚ) ^ (2 * n) := by rw [pow_mul]
    _ = (2 : ℚ) ^ (n * 2) := by rw [Nat.mul_comm]

private lemma rep_card_cast_formula (n : ℕ) (hn : 0 < n) :
    (Fintype.card (Rep n) : ℚ) =
      (4 : ℚ) ^ n + 2 * (3 : ℚ) ^ n - 4 * (2 : ℚ) ^ n + 1 := by
  rw [card_rep_raw n hn]
  have h2le : 2 ≤ 2 ^ n := two_pow_ge_two hn
  have h32 : 2 * 2 ^ n ≤ 3 ^ n + 1 :=
    two_mul_two_pow_le_three_pow_add_one n
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2le, Nat.cast_sub h32]
  norm_num
  rw [four_pow_eq_two_pow_mul_two n]
  ring_nf

end Putnam1986A4
/--
A \emph{transversal} of an $n\times n$ matrix $A$ consists of $n$ entries of $A$, no two in the same row or column. Let $f(n)$ be the number of $n \times n$ matrices $A$ satisfying the following two conditions:
\begin{enumerate}
\item[(a)] Each entry $\alpha_{i,j}$ of $A$ is in the set
$\{-1,0,1\}$.
\item[(b)] The sum of the $n$ entries of a transversal is the same for all transversals of $A$.
\end{enumerate}
An example of such a matrix $A$ is
\[
A = \left( \begin{array}{ccc} -1 & 0 & -1 \\ 0 & 1 & 0 \\ 0 & 1 & 0
\end{array}
\right).
\]
Determine with proof a formula for $f(n)$ of the form
\[
f(n) = a_1 b_1^n + a_2 b_2^n + a_3 b_3^n + a_4,
\]
where the $a_i$'s and $b_i$'s are rational numbers.
-/
theorem putnam_1986_a4
  (f : ℕ → ℕ)
  (hf : f = fun n ↦
    Set.ncard {A : Matrix (Fin n) (Fin n) ℤ |
    (∀ i j : Fin n, A i j ∈ ({-1, 0, 1} : Set ℤ)) ∧
    ∃ S : ℤ, ∀ ϕ : Perm (Fin n), ∑ i : Fin n, A i (ϕ i) = S}) :
  let (a1, b1, a2, b2, a3, b3, a4) := putnam_1986_a4_solution;
  (∀ n > 0, f n = a1 * b1 ^ n + a2 * b2 ^ n + a3 * b3 ^ n + a4) :=
by
  classical
  subst f
  simp
  intro n hn
  have hgood :
      Set.ncard {A : Matrix (Fin n) (Fin n) ℤ |
        (∀ i j : Fin n, A i j ∈ ({-1, 0, 1} : Set ℤ)) ∧
        ∃ S : ℤ, ∀ ϕ : Perm (Fin n), ∑ i : Fin n, A i (ϕ i) = S} =
        Fintype.card (Putnam1986A4.Rep n) := by
    simpa [Putnam1986A4.GoodSet, Putnam1986A4.vals] using
      Putnam1986A4.good_ncard_eq_rep_card n hn
  have hgood' :
      Set.ncard {A : Matrix (Fin n) (Fin n) ℤ |
        (∀ i j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
        ∃ S : ℤ, ∀ ϕ : Perm (Fin n), ∑ i : Fin n, A i (ϕ i) = S} =
        Fintype.card (Putnam1986A4.Rep n) := by
    simpa using hgood
  rw [hgood']
  simpa [sub_eq_add_neg] using Putnam1986A4.rep_card_cast_formula n hn
