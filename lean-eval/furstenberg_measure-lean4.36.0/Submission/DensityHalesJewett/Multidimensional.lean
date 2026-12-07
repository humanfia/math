import Submission.DensityHalesJewett.Subspace

open Combinatorics

namespace Submission.Helpers

def MultidimensionalDensityHalesJewett (k q r : ℕ) : Prop :=
  ∃ n : ℕ, ∀ words : Finset (Fin n → Fin k),
    k ^ n ≤ q * words.card →
      ∃ subspace : Subspace (Fin r) (Fin k) (Fin n),
        ∀ parameters, subspace parameters ∈ words

def denseHeads {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (q : ℕ) (pairs : Finset (A × B)) : Finset A :=
  Finset.univ.filter fun head => Fintype.card B ≤ 2 * q * (suffixFiber pairs head).card

@[simp] lemma mem_denseHeads {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {q : ℕ} {pairs : Finset (A × B)} {head : A} :
    head ∈ denseHeads q pairs ↔
      Fintype.card B ≤ 2 * q * (suffixFiber pairs head).card := by
  simp [denseHeads]

lemma card_le_two_mul_card_denseHeads {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty B] (q : ℕ) (pairs : Finset (A × B))
    (hdense : Fintype.card A * Fintype.card B ≤ q * pairs.card) :
    Fintype.card A ≤ 2 * q * (denseHeads q pairs).card := by
  by_contra hcard
  have hcard' : 2 * q * (denseHeads q pairs).card < Fintype.card A :=
    Nat.lt_of_not_ge hcard
  have hpoint : ∀ head ∈ (Finset.univ : Finset A),
      2 * q * (suffixFiber pairs head).card ≤
        Fintype.card B + if head ∈ denseHeads q pairs
          then 2 * q * Fintype.card B else 0 := by
    intro head _
    by_cases hhead : head ∈ denseHeads q pairs
    · have hfiber := Finset.card_le_univ (suffixFiber pairs head)
      simp only [hhead, if_true]
      nlinarith
    · have hfiber : 2 * q * (suffixFiber pairs head).card < Fintype.card B := by
        simpa only [mem_denseHeads, not_le] using hhead
      simp only [hhead, if_false, add_zero]
      exact hfiber.le
  have hsum := Finset.sum_le_sum hpoint
  have hsum' : 2 * q * pairs.card ≤
      Fintype.card A * Fintype.card B +
        (denseHeads q pairs).card * (2 * q * Fintype.card B) := by
    calc
      2 * q * pairs.card = ∑ head : A, 2 * q * (suffixFiber pairs head).card := by
        rw [← Finset.mul_sum, ← card_eq_sum_card_suffixFiber]
      _ ≤ ∑ head : A, (Fintype.card B + if head ∈ denseHeads q pairs
            then 2 * q * Fintype.card B else 0) := hsum
      _ = Fintype.card A * Fintype.card B +
          (denseHeads q pairs).card * (2 * q * Fintype.card B) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite]
        have hfilter : (Finset.univ.filter fun head : A => head ∈ denseHeads q pairs) =
            denseHeads q pairs := by ext; simp
        rw [hfilter]
        simp only [Finset.sum_const_nat, Finset.mem_univ, Finset.sum_const_zero,
          add_zero, Finset.card_univ]
  have hB : 0 < Fintype.card B := Fintype.card_pos
  nlinarith

noncomputable def denseWordHeads (k m n q : ℕ)
    (words : Finset (Fin (m + n) → Fin k)) : Finset (Fin m → Fin k) :=
  denseHeads q (splitWordFinset k m n words)

@[simp] lemma mem_denseWordHeads {k m n q : ℕ}
    {words : Finset (Fin (m + n) → Fin k)} {head : Fin m → Fin k} :
    head ∈ denseWordHeads k m n q words ↔
      k ^ n ≤ 2 * q * (wordSuffixFiber k m n words head).card := by
  simp [denseWordHeads, wordSuffixFiber]

lemma card_denseWordHeads (k m n q : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin (m + n) → Fin k))
    (hdense : k ^ (m + n) ≤ q * words.card) :
    k ^ m ≤ 2 * q * (denseWordHeads k m n q words).card := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hdense' :
      Fintype.card (Fin m → Fin k) * Fintype.card (Fin n → Fin k) ≤
        q * (splitWordFinset k m n words).card := by
    simpa [Fintype.card_fun, pow_add] using hdense
  simpa [Fintype.card_fun, denseWordHeads] using
    card_le_two_mul_card_denseHeads q (splitWordFinset k m n words) hdense'

def colorFiber {X Y : Type*} [DecidableEq Y] (items : Finset X) (color : X → Y)
    (value : Y) : Finset X :=
  items.filter fun item => color item = value

@[simp] lemma mem_colorFiber {X Y : Type*} [DecidableEq Y] {items : Finset X}
    {color : X → Y} {value : Y} {item : X} :
    item ∈ colorFiber items color value ↔ item ∈ items ∧ color item = value := by
  simp [colorFiber]

lemma card_eq_sum_card_colorFiber {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (items : Finset X) (color : X → Y) :
    items.card = ∑ value, (colorFiber items color value).card := by
  symm
  simpa [colorFiber] using
    Finset.sum_card_fiberwise_eq_card_filter items Finset.univ color

lemma exists_dense_colorFiber {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (q : ℕ) (items : Finset X) (color : X → Y)
    (hdense : Fintype.card X ≤ q * items.card) :
    ∃ value, Fintype.card X ≤ q * Fintype.card Y * (colorFiber items color value).card := by
  by_contra h
  push Not at h
  have hsum : (∑ value : Y, q * Fintype.card Y * (colorFiber items color value).card) <
      ∑ _value : Y, Fintype.card X :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun value _ => h value)
  have hsum' : q * Fintype.card Y * items.card < Fintype.card Y * Fintype.card X := by
    calc
      q * Fintype.card Y * items.card =
          ∑ value : Y, q * Fintype.card Y * (colorFiber items color value).card := by
        rw [← Finset.mul_sum, ← card_eq_sum_card_colorFiber]
      _ < ∑ _value : Y, Fintype.card X := hsum
      _ = Fintype.card Y * Fintype.card X := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
  have := Nat.mul_le_mul_left (Fintype.card Y) hdense
  nlinarith

noncomputable def pointSubspace {α ι : Type*} (word : ι → α) :
    Subspace (Fin 0) α ι where
  idxFun i := Sum.inl (word i)
  proper e := Fin.elim0 e

@[simp] lemma pointSubspace_apply {α ι : Type*} (word : ι → α)
    (parameters : Fin 0 → α) : pointSubspace word parameters = word := by
  funext i
  simp [pointSubspace, Subspace.coe_apply]

noncomputable def lineSubspace {α ι : Type*} (line : Line α ι) :
    Subspace (Fin 1) α ι where
  idxFun i :=
    match line.idxFun i with
    | some value => Sum.inl value
    | none => Sum.inr 0
  proper e := by
    obtain ⟨i, hi⟩ := line.proper
    refine ⟨i, ?_⟩
    have : e = 0 := Subsingleton.elim _ _
    subst e
    simp [hi]

@[simp] lemma lineSubspace_apply {α ι : Type*} (line : Line α ι)
    (parameters : Fin 1 → α) :
    lineSubspace line parameters = line (parameters 0) := by
  funext i
  cases hi : line.idxFun i <;>
    simp [lineSubspace, Line.coe_apply, Subspace.coe_apply, hi]

noncomputable def appendLineSubspace {α : Type*} {r p n : ℕ}
    (base : Subspace (Fin r) α (Fin p)) (line : Line α (Fin n)) :
    Subspace (Fin (r + 1)) α (Fin (p + n)) where
  idxFun i := Fin.addCases
    (fun j => match base.idxFun j with
      | Sum.inl value => Sum.inl value
      | Sum.inr e => Sum.inr e.castSucc)
    (fun j => match line.idxFun j with
      | some value => Sum.inl value
      | none => Sum.inr (Fin.last r)) i
  proper e := by
    refine Fin.lastCases ?_ (fun e => ?_) e
    · obtain ⟨i, hi⟩ := line.proper
      refine ⟨Fin.natAdd p i, ?_⟩
      simp [hi]
    · obtain ⟨i, hi⟩ := base.proper e
      refine ⟨Fin.castAdd n i, ?_⟩
      simp [hi]

@[simp] lemma appendLineSubspace_apply_castAdd {α : Type*} {r p n : ℕ}
    (base : Subspace (Fin r) α (Fin p)) (line : Line α (Fin n))
    (parameters : Fin (r + 1) → α) (i : Fin p) :
    appendLineSubspace base line parameters (Fin.castAdd n i) =
      base (fun e => parameters e.castSucc) i := by
  cases hi : base.idxFun i <;>
    simp [appendLineSubspace, Subspace.coe_apply, hi]

@[simp] lemma appendLineSubspace_apply_natAdd {α : Type*} {r p n : ℕ}
    (base : Subspace (Fin r) α (Fin p)) (line : Line α (Fin n))
    (parameters : Fin (r + 1) → α) (i : Fin n) :
    appendLineSubspace base line parameters (Fin.natAdd p i) =
      line (parameters (Fin.last r)) i := by
  cases hi : line.idxFun i <;>
    simp [appendLineSubspace, Subspace.coe_apply, Line.coe_apply, hi]

lemma appendLineSubspace_apply {k r p n : ℕ}
    (base : Subspace (Fin r) (Fin k) (Fin p)) (line : Line (Fin k) (Fin n))
    (parameters : Fin (r + 1) → Fin k) :
    appendLineSubspace base line parameters =
      (wordBlockEquiv k p n).symm
        (base (fun e => parameters e.castSucc), line (parameters (Fin.last r))) := by
  apply (wordBlockEquiv k p n).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    exact appendLineSubspace_apply_castAdd base line parameters i
  · funext i
    exact appendLineSubspace_apply_natAdd base line parameters i

theorem multidimensionalDensityHalesJewett (k : ℕ) (hk : 2 ≤ k)
    (hDHJ : DensityHalesJewettFor k) (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    MultidimensionalDensityHalesJewett k q r := by
  induction r generalizing q with
  | zero =>
      obtain ⟨n, hn⟩ := hDHJ q hq
      refine ⟨n, fun words hdense => ?_⟩
      obtain ⟨line, hline⟩ := hn words hdense
      let value : Fin k := ⟨0, by omega⟩
      refine ⟨pointSubspace (line value), fun parameters => ?_⟩
      simpa using hline value
  | succ r ih =>
      have hkpos : 1 ≤ k := by omega
      have htwoq : 1 ≤ 2 * q := by omega
      obtain ⟨n, hn⟩ := hDHJ (2 * q) htwoq
      let Code := Fin n → Option (Fin k)
      let nextQ := 2 * q * Fintype.card Code
      have hnextQpos : 0 < nextQ := by
        dsimp [nextQ, Code]
        positivity
      have hnextQ : 1 ≤ nextQ := hnextQpos
      obtain ⟨p, hp⟩ := ih nextQ hnextQ
      refine ⟨p + n, fun words hdense => ?_⟩
      let heads := denseWordHeads k p n q words
      have hheads : Fintype.card (Fin p → Fin k) ≤ 2 * q * heads.card := by
        simpa [Fintype.card_fun, heads] using
          card_denseWordHeads k p n q hkpos words hdense
      have hunivDense : k ^ n ≤ 2 * q * (Finset.univ : Finset (Fin n → Fin k)).card := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        have hkpow : 0 < k ^ n := pow_pos hkpos n
        nlinarith
      obtain ⟨defaultLine, _⟩ := hn Finset.univ hunivDense
      let selectedLine : (Fin p → Fin k) → Line (Fin k) (Fin n) := fun head =>
        if hhead : head ∈ heads then
          Classical.choose (hn (wordSuffixFiber k p n words head)
            (mem_denseWordHeads.mp hhead))
        else defaultLine
      have selectedLine_spec {head : Fin p → Fin k} (hhead : head ∈ heads) :
          ∀ value, selectedLine head value ∈ wordSuffixFiber k p n words head := by
        intro value
        simp only [selectedLine, dif_pos hhead]
        exact Classical.choose_spec
          (hn (wordSuffixFiber k p n words head) (mem_denseWordHeads.mp hhead)) value
      let code : (Fin p → Fin k) → Code := fun head => (selectedLine head).idxFun
      obtain ⟨chosenCode, hclass⟩ :=
        exists_dense_colorFiber (2 * q) heads code hheads
      let chosenHeads := colorFiber heads code chosenCode
      have hclass' : k ^ p ≤ nextQ * chosenHeads.card := by
        simpa [Fintype.card_fun, nextQ, Code, chosenHeads] using hclass
      obtain ⟨base, hbase⟩ := hp chosenHeads hclass'
      have hchosenHeads : chosenHeads.Nonempty := by
        apply Finset.card_pos.mp
        by_contra hzero
        have hz : chosenHeads.card = 0 := Nat.eq_zero_of_not_pos hzero
        rw [hz, mul_zero] at hclass'
        have hpow : 0 < k ^ p := pow_pos (by omega) p
        omega
      let chosenHead := hchosenHeads.choose
      have hchosenHead : chosenHead ∈ chosenHeads := hchosenHeads.choose_spec
      let commonLine := selectedLine chosenHead
      have selectedLine_eq {head : Fin p → Fin k} (hhead : head ∈ chosenHeads) :
          selectedLine head = commonLine := by
        apply Line.ext
        have hcode := (mem_colorFiber.mp hhead).2
        have hcode0 := (mem_colorFiber.mp hchosenHead).2
        exact hcode.trans hcode0.symm
      refine ⟨appendLineSubspace base commonLine, fun parameters => ?_⟩
      rw [appendLineSubspace_apply]
      have hbaseMember : base (fun e => parameters e.castSucc) ∈ chosenHeads :=
        hbase (fun e => parameters e.castSucc)
      have hheadMember : base (fun e => parameters e.castSucc) ∈ heads :=
        (mem_colorFiber.mp hbaseMember).1
      have hsuffix := selectedLine_spec hheadMember (parameters (Fin.last r))
      rw [selectedLine_eq hbaseMember] at hsuffix
      exact mem_wordSuffixFiber.mp hsuffix

end Submission.Helpers
