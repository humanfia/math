import Mathlib

open Combinatorics
open scoped BigOperators

namespace Submission.Helpers

lemma wallis_factor_ge_one (i : ℕ) :
    (1 : ℝ) ≤ ((2 * i + 2) / (2 * i + 1) : ℝ) * ((2 * i + 2) / (2 * i + 3) : ℝ) := by
  rw [div_mul_div_comm, one_le_div (by positivity)]
  nlinarith

lemma one_le_wallis (n : ℕ) : (1 : ℝ) ≤ Real.Wallis.W n := by
  unfold Real.Wallis.W
  apply Finset.one_le_prod₀
  intro i _
  exact wallis_factor_ge_one i

lemma cast_centralBinom (n : ℕ) :
    (n.centralBinom : ℝ) = (2 * n).factorial / (n.factorial * n.factorial) := by
  rw [Nat.centralBinom, Nat.cast_choose ℝ (by omega)]
  rw [show 2 * n - n = n by omega]

lemma centralBinom_sq_bound_real (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) * (n.centralBinom : ℝ) ^ 2 ≤ (16 : ℝ) ^ n := by
  have hW := Real.Wallis.W_eq_factorial_ratio n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have htwo : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
  have hden : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hEq : Real.Wallis.W n * (((2 * n + 1 : ℕ) : ℝ) * (n.centralBinom : ℝ) ^ 2) =
      (16 : ℝ) ^ n := by
    rw [hW, cast_centralBinom]
    push_cast
    field_simp
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, pow_mul]
  calc
    (((2 * n + 1 : ℕ) : ℝ) * (n.centralBinom : ℝ) ^ 2)
        ≤ Real.Wallis.W n * (((2 * n + 1 : ℕ) : ℝ) * (n.centralBinom : ℝ) ^ 2) := by
          exact le_mul_of_one_le_left (by positivity) (one_le_wallis n)
    _ = (16 : ℝ) ^ n := hEq

lemma centralBinom_sq_bound (n : ℕ) :
    (2 * n + 1) * n.centralBinom ^ 2 ≤ 16 ^ n := by
  exact_mod_cast centralBinom_sq_bound_real n

lemma q_mul_centralBinom_lt (q : ℕ) :
    q * (q ^ 2).centralBinom < 4 ^ (q ^ 2) := by
  have hq2 : q ^ 2 < 2 * q ^ 2 + 1 := by omega
  have hcentral := centralBinom_sq_bound (q ^ 2)
  have hsquare : (q * (q ^ 2).centralBinom) ^ 2 < (4 ^ (q ^ 2)) ^ 2 := by
    calc
      (q * (q ^ 2).centralBinom) ^ 2
          = q ^ 2 * (q ^ 2).centralBinom ^ 2 := by ring
      _ < (2 * q ^ 2 + 1) * (q ^ 2).centralBinom ^ 2 := by
        gcongr
        exact pow_pos (Nat.centralBinom_pos _) _
      _ ≤ 16 ^ (q ^ 2) := hcentral
      _ = (4 ^ (q ^ 2)) ^ 2 := by
        rw [show 16 = 4 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        omega
  exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsquare

lemma q_mul_middle_choose_lt (q : ℕ) :
    q * (2 * q ^ 2).choose ((2 * q ^ 2) / 2) < 2 ^ (2 * q ^ 2) := by
  simpa [Nat.centralBinom, pow_mul] using q_mul_centralBinom_lt q

def binarySupport {m : ℕ} (word : Fin m → Fin 2) : Finset (Fin m) :=
  Finset.univ.filter fun i => word i = 1

@[simp] lemma mem_binarySupport {m : ℕ} {word : Fin m → Fin 2} {i : Fin m} :
    i ∈ binarySupport word ↔ word i = 1 := by
  simp [binarySupport]

lemma binarySupport_injective {m : ℕ} : Function.Injective (binarySupport (m := m)) := by
  intro first second h
  funext i
  have hi : (first i = 1) = (second i = 1) := by
    apply propext
    simpa only [← mem_binarySupport] using Finset.ext_iff.mp h i
  generalize hfirst : first i = firstValue
  generalize hsecond : second i = secondValue
  fin_cases firstValue <;> fin_cases secondValue <;> simp_all

def binarySupportEmbedding (m : ℕ) : (Fin m → Fin 2) ↪ Finset (Fin m) :=
  ⟨binarySupport, binarySupport_injective⟩

def binarySupportFamily {m : ℕ} (words : Finset (Fin m → Fin 2)) :
    Finset (Finset (Fin m)) :=
  words.map (binarySupportEmbedding m)

@[simp] lemma card_binarySupportFamily {m : ℕ} (words : Finset (Fin m → Fin 2)) :
    (binarySupportFamily words).card = words.card := by
  simp [binarySupportFamily]

def binaryLineBetween {m : ℕ} (first second : Fin m → Fin 2) (hne : first ≠ second) :
    Line (Fin 2) (Fin m) where
  idxFun i := if first i = second i then some (first i) else none
  proper := by
    by_contra h
    push Not at h
    apply hne
    funext i
    apply Classical.byContradiction
    intro hi
    exact h i (by simp [hi])

lemma binaryLineBetween_zero {m : ℕ} {first second : Fin m → Fin 2}
    (hsub : binarySupport first ⊆ binarySupport second) (hne : first ≠ second) :
    binaryLineBetween first second hne 0 = first := by
  funext i
  simp only [Line.coe_apply, binaryLineBetween]
  split_ifs with heq
  · simp [heq]
  · have himp : first i = 1 → second i = 1 := by
      intro hi
      have : i ∈ binarySupport first := by simp [hi]
      have := hsub this
      simpa using this
    generalize hfirst : first i = firstValue
    generalize hsecond : second i = secondValue
    fin_cases firstValue <;> fin_cases secondValue <;> simp_all

lemma binaryLineBetween_one {m : ℕ} {first second : Fin m → Fin 2}
    (hsub : binarySupport first ⊆ binarySupport second) (hne : first ≠ second) :
    binaryLineBetween first second hne 1 = second := by
  funext i
  simp only [Line.coe_apply, binaryLineBetween]
  split_ifs with heq
  · simp [heq]
  · have himp : first i = 1 → second i = 1 := by
      intro hi
      have : i ∈ binarySupport first := by simp [hi]
      have := hsub this
      simpa using this
    generalize hfirst : first i = firstValue
    generalize hsecond : second i = secondValue
    fin_cases firstValue <;> fin_cases secondValue <;> simp_all

lemma exists_binaryLine_of_not_antichain {m : ℕ} (words : Finset (Fin m → Fin 2))
    (hanti : ¬ IsAntichain (· ⊆ ·) (binarySupportFamily words : Set (Finset (Fin m)))) :
    ∃ line : Line (Fin 2) (Fin m), ∀ j, line j ∈ words := by
  change ¬ ∀ ⦃firstSupport⦄,
    firstSupport ∈ (binarySupportFamily words : Set (Finset (Fin m))) →
      ∀ ⦃secondSupport⦄,
        secondSupport ∈ (binarySupportFamily words : Set (Finset (Fin m))) →
          firstSupport ≠ secondSupport → ¬firstSupport ⊆ secondSupport at hanti
  push Not at hanti
  obtain ⟨firstSupport, hfirst, secondSupport, hsecond, hne, hsub⟩ := hanti
  change firstSupport ∈ binarySupportFamily words at hfirst
  change secondSupport ∈ binarySupportFamily words at hsecond
  rw [binarySupportFamily, Finset.mem_map] at hfirst hsecond
  obtain ⟨first, hfirstWords, rfl⟩ := hfirst
  obtain ⟨second, hsecondWords, rfl⟩ := hsecond
  have hwords : first ≠ second := by
    intro h
    subst second
    exact hne rfl
  refine ⟨binaryLineBetween first second hwords, ?_⟩
  intro j
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · rw [binaryLineBetween_zero hsub hwords]
    exact hfirstWords
  · rw [binaryLineBetween_one hsub hwords]
    exact hsecondWords

def ContainsLine {k m : ℕ} (words : Finset (Fin m → Fin k)) : Prop :=
  ∃ line : Line (Fin k) (Fin m), ∀ j, line j ∈ words

lemma card_le_middle_of_no_binaryLine {m : ℕ} (words : Finset (Fin m → Fin 2))
    (hline : ¬ContainsLine words) :
    words.card ≤ m.choose (m / 2) := by
  have hanti : IsAntichain (· ⊆ ·)
      (binarySupportFamily words : Set (Finset (Fin m))) := by
    by_contra h
    exact hline (exists_binaryLine_of_not_antichain words h)
  rw [← card_binarySupportFamily words]
  simpa using hanti.sperner

theorem binaryDensityHalesJewett (q : ℕ) :
    ∃ m : ℕ, ∀ words : Finset (Fin m → Fin 2),
      2 ^ m ≤ q * words.card → ContainsLine words := by
  refine ⟨2 * q ^ 2, fun words hdense => ?_⟩
  by_contra hline
  have hcard := card_le_middle_of_no_binaryLine words hline
  have hlt := q_mul_middle_choose_lt q
  have : 2 ^ (2 * q ^ 2) < 2 ^ (2 * q ^ 2) :=
    hdense.trans_lt ((Nat.mul_le_mul_left q hcard).trans_lt hlt)
  exact this.false

noncomputable def wordBlockEquiv (k m n : ℕ) :
    (Fin (m + n) → Fin k) ≃ ((Fin m → Fin k) × (Fin n → Fin k)) :=
  (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin k))).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Fin k))

@[simp] lemma wordBlockEquiv_apply_castAdd {k m n : ℕ}
    (word : Fin (m + n) → Fin k) (i : Fin m) :
    (wordBlockEquiv k m n word).1 i = word (Fin.castAdd n i) := by
  rfl

@[simp] lemma wordBlockEquiv_apply_natAdd {k m n : ℕ}
    (word : Fin (m + n) → Fin k) (i : Fin n) :
    (wordBlockEquiv k m n word).2 i = word (Fin.natAdd m i) := by
  rfl

@[simp] lemma wordBlockEquiv_symm_apply_castAdd {k m n : ℕ}
    (blocks : (Fin m → Fin k) × (Fin n → Fin k)) (i : Fin m) :
    (wordBlockEquiv k m n).symm blocks (Fin.castAdd n i) = blocks.1 i := by
  rcases blocks with ⟨head, tail⟩
  simp [wordBlockEquiv, Equiv.sumArrowEquivProdArrow_symm_apply_inl]

@[simp] lemma wordBlockEquiv_symm_apply_natAdd {k m n : ℕ}
    (blocks : (Fin m → Fin k) × (Fin n → Fin k)) (i : Fin n) :
    (wordBlockEquiv k m n).symm blocks (Fin.natAdd m i) = blocks.2 i := by
  rcases blocks with ⟨head, tail⟩
  simp [wordBlockEquiv, Equiv.sumArrowEquivProdArrow_symm_apply_inr]

lemma card_wordBlockEquiv (k m n : ℕ) :
    Fintype.card (Fin (m + n) → Fin k) =
      Fintype.card ((Fin m → Fin k) × (Fin n → Fin k)) := by
  exact Fintype.card_congr (wordBlockEquiv k m n)

def suffixFiber {A B : Type*} [DecidableEq A] [Fintype B] [DecidableEq B]
    (pairs : Finset (A × B)) (head : A) : Finset B :=
  Finset.univ.filter fun tail => (head, tail) ∈ pairs

@[simp] lemma mem_suffixFiber {A B : Type*} [DecidableEq A] [Fintype B] [DecidableEq B]
    {pairs : Finset (A × B)} {head : A} {tail : B} :
    tail ∈ suffixFiber pairs head ↔ (head, tail) ∈ pairs := by
  simp [suffixFiber]

lemma card_pair_fiber_eq_suffixFiber {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (pairs : Finset (A × B)) (head : A) :
    {pair ∈ pairs | pair.1 = head}.card = (suffixFiber pairs head).card := by
  symm
  apply Finset.card_bij (fun tail _ => (head, tail))
  · intro tail htail
    simp only [Finset.mem_filter]
    exact ⟨mem_suffixFiber.mp htail, trivial⟩
  · intro first _ second _ heq
    exact Prod.mk.inj heq |>.2
  · intro pair hpair
    simp only [Finset.mem_filter] at hpair
    refine ⟨pair.2, mem_suffixFiber.mpr ?_, ?_⟩
    · have heq : (head, pair.2) = pair := Prod.ext hpair.2.symm rfl
      simpa only [heq] using hpair.1
    · exact Prod.ext hpair.2.symm rfl

lemma card_eq_sum_card_suffixFiber {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (pairs : Finset (A × B)) :
    pairs.card = ∑ head, (suffixFiber pairs head).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := pairs) (t := Finset.univ)
    (f := Prod.fst) (by simp)]
  apply Finset.sum_congr rfl
  intro head _
  exact card_pair_fiber_eq_suffixFiber pairs head

noncomputable def splitWordFinset (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin k)) :
    Finset ((Fin m → Fin k) × (Fin n → Fin k)) :=
  words.map (wordBlockEquiv k m n).toEmbedding

@[simp] lemma mem_splitWordFinset {k m n : ℕ}
    {words : Finset (Fin (m + n) → Fin k)}
    {blocks : (Fin m → Fin k) × (Fin n → Fin k)} :
    blocks ∈ splitWordFinset k m n words ↔
      (wordBlockEquiv k m n).symm blocks ∈ words := by
  simp [splitWordFinset]

@[simp] lemma card_splitWordFinset (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin k)) :
    (splitWordFinset k m n words).card = words.card := by
  simp [splitWordFinset]

noncomputable def wordSuffixFiber (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin k))
    (head : Fin m → Fin k) : Finset (Fin n → Fin k) :=
  suffixFiber (splitWordFinset k m n words) head

@[simp] lemma mem_wordSuffixFiber {k m n : ℕ}
    {words : Finset (Fin (m + n) → Fin k)}
    {head : Fin m → Fin k} {tail : Fin n → Fin k} :
    tail ∈ wordSuffixFiber k m n words head ↔
      (wordBlockEquiv k m n).symm (head, tail) ∈ words := by
  simp [wordSuffixFiber]

lemma card_eq_sum_card_wordSuffixFiber (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin k)) :
    words.card = ∑ head, (wordSuffixFiber k m n words head).card := by
  rw [← card_splitWordFinset k m n words, card_eq_sum_card_suffixFiber]
  rfl

lemma exists_dense_suffixFiber {A B : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype B] [DecidableEq B] (q : ℕ) (pairs : Finset (A × B))
    (hdense : Fintype.card A * Fintype.card B ≤ q * pairs.card) :
    ∃ head, Fintype.card B ≤ q * (suffixFiber pairs head).card := by
  by_contra h
  push Not at h
  have hsum : (∑ head, q * (suffixFiber pairs head).card) <
      ∑ _head : A, Fintype.card B :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun head _ => h head)
  rw [← Finset.mul_sum, ← card_eq_sum_card_suffixFiber,
    Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ] at hsum
  exact (not_lt_of_ge hdense) hsum

lemma exists_dense_wordSuffixFiber (k m n q : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin (m + n) → Fin k))
    (hdense : k ^ (m + n) ≤ q * words.card) :
    ∃ head, k ^ n ≤ q * (wordSuffixFiber k m n words head).card := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hdense' :
      Fintype.card (Fin m → Fin k) * Fintype.card (Fin n → Fin k) ≤
        q * (splitWordFinset k m n words).card := by
    simpa [Fintype.card_fun, pow_add] using hdense
  obtain ⟨head, hhead⟩ :=
    exists_dense_suffixFiber q (splitWordFinset k m n words) hdense'
  exact ⟨head, by simpa [Fintype.card_fun, wordSuffixFiber] using hhead⟩

noncomputable def fixedPrefixLine {k m n : ℕ} (head : Fin m → Fin k)
    (line : Line (Fin k) (Fin n)) : Line (Fin k) (Fin (m + n)) where
  idxFun i :=
    match finSumFinEquiv.symm i with
    | Sum.inl j => some (head j)
    | Sum.inr j => line.idxFun j
  proper := by
    obtain ⟨i, hi⟩ := line.proper
    refine ⟨finSumFinEquiv (Sum.inr i), ?_⟩
    simp [hi]

@[simp] lemma fixedPrefixLine_apply_castAdd {k m n : ℕ} (head : Fin m → Fin k)
    (line : Line (Fin k) (Fin n)) (j : Fin k) (i : Fin m) :
    fixedPrefixLine head line j (Fin.castAdd n i) = head i := by
  simp [Line.coe_apply, fixedPrefixLine]

@[simp] lemma fixedPrefixLine_apply_natAdd {k m n : ℕ} (head : Fin m → Fin k)
    (line : Line (Fin k) (Fin n)) (j : Fin k) (i : Fin n) :
    fixedPrefixLine head line j (Fin.natAdd m i) = line j i := by
  simp [Line.coe_apply, fixedPrefixLine]

lemma fixedPrefixLine_apply {k m n : ℕ} (head : Fin m → Fin k)
    (line : Line (Fin k) (Fin n)) (j : Fin k) :
    fixedPrefixLine head line j = (wordBlockEquiv k m n).symm (head, line j) := by
  apply (wordBlockEquiv k m n).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    exact fixedPrefixLine_apply_castAdd head line j i
  · funext i
    exact fixedPrefixLine_apply_natAdd head line j i

lemma containsLine_of_wordSuffixFiber {k m n : ℕ}
    (words : Finset (Fin (m + n) → Fin k)) (head : Fin m → Fin k)
    (hline : ContainsLine (wordSuffixFiber k m n words head)) :
    ContainsLine words := by
  obtain ⟨line, hline⟩ := hline
  refine ⟨fixedPrefixLine head line, fun j => ?_⟩
  rw [fixedPrefixLine_apply]
  exact mem_wordSuffixFiber.mp (hline j)

def DensityHalesJewett (k q : ℕ) : Prop :=
  ∃ m : ℕ, ∀ words : Finset (Fin m → Fin k),
    k ^ m ≤ q * words.card → ContainsLine words

def DensityHalesJewettFor (k : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → DensityHalesJewett k q

theorem binaryDensityHalesJewettFor : DensityHalesJewettFor 2 := by
  intro q _
  exact binaryDensityHalesJewett q

lemma densityDimension_add_left {k q n : ℕ} (hk : 1 ≤ k)
    (hn : ∀ words : Finset (Fin n → Fin k),
      k ^ n ≤ q * words.card → ContainsLine words)
    (m : ℕ) (words : Finset (Fin (m + n) → Fin k))
    (hdense : k ^ (m + n) ≤ q * words.card) :
    ContainsLine words := by
  obtain ⟨head, hhead⟩ := exists_dense_wordSuffixFiber k m n q hk words hdense
  exact containsLine_of_wordSuffixFiber words head (hn _ hhead)

end Submission.Helpers
