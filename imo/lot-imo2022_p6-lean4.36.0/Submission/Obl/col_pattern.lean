import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.col_pattern`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.col_pattern`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/col_pattern/`
belong to this obligation.
-/

namespace Submission.Obl.col_pattern

def colPhase (m : ℕ) : ℕ := (216525349815715412 >>> (5 * (m % 12))) &&& 3
def colB2 (m : ℕ) : Bool := Nat.testBit 216525349815715412 (5 * (m % 12) + 2)
def colB3 (m : ℕ) : Bool := Nat.testBit 216525349815715412 (5 * (m % 12) + 3)
def colB4 (m : ℕ) : Bool := Nat.testBit 216525349815715412 (5 * (m % 12) + 4)

/-- The generic period-3 word with phase `d` on the prefix and three correction bits. -/
def Pf (m d : ℕ) (b2 b3 b4 : Bool) (i : ℕ) : Prop :=
  (i + 3 < m ∧ i % 3 = d) ∨ (i + 3 = m ∧ b2 = true) ∨ (i + 2 = m ∧ b3 = true) ∨ (i + 1 = m ∧ b4 = true)

/-- The canonical column pattern of order `m`, as in the frozen statement. -/
def colK (m i : ℕ) : Prop := Pf m (colPhase m) (colB2 m) (colB3 m) (colB4 m) i

lemma colK_zero {n : ℕ} (hn : n % 12 = 0) (i : ℕ) :
    colK n i ↔ Pf n 0 true false true i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  rw [hn]
  have h2 : Nat.testBit 216525349815715412 (5 * 0 + 2) = true := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 0 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 0 + 4) = true := by decide
  simp [h2, h3, h4]

lemma colK_one {n : ℕ} (hn : n % 12 = 1) (i : ℕ) :
    colK n i ↔ Pf n 2 false false true i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  rw [hn]
  have h2 : Nat.testBit 216525349815715412 (5 * 1 + 2) = false := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 1 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 1 + 4) = true := by decide
  simp [h2, h3, h4]

lemma colK_two {n : ℕ} (hn : n % 12 = 2) (i : ℕ) :
    colK n i ↔ Pf n 1 false false false i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  rw [hn]
  have h2 : Nat.testBit 216525349815715412 (5 * 2 + 2) = false := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 2 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 2 + 4) = false := by decide
  simp [h2, h3, h4]

lemma colK_three {n : ℕ} (hn : n % 12 = 3) (i : ℕ) :
    colK n i ↔ Pf n 0 true false false i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  rw [hn]
  have h2 : Nat.testBit 216525349815715412 (5 * 3 + 2) = true := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 3 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 3 + 4) = false := by decide
  simp [h2, h3, h4]

lemma colK_ten {n : ℕ} (hn : n % 12 = 10) (i : ℕ) :
    colK n i ↔ Pf n 0 false false false i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  rw [hn]
  have h2 : Nat.testBit 216525349815715412 (5 * 10 + 2) = false := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 10 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 10 + 4) = false := by decide
  simp [h2, h3, h4]

lemma colK_eleven {n : ℕ} (hn : n % 12 = 11) (i : ℕ) :
    colK n i ↔ Pf n 2 true false false i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  rw [hn]
  have h2 : Nat.testBit 216525349815715412 (5 * 11 + 2) = true := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 11 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 11 + 4) = false := by decide
  simp [h2, h3, h4]

lemma colK_succ_zero {n : ℕ} (hn : n % 12 = 0) (i : ℕ) :
    colK (n + 1) i ↔ Pf (n + 1) 2 false false true i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  have hn1 : (n + 1) % 12 = 1 := by omega
  rw [hn1]
  have h2 : Nat.testBit 216525349815715412 (5 * 1 + 2) = false := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 1 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 1 + 4) = true := by decide
  simp [h2, h3, h4]

lemma colK_succ_one {n : ℕ} (hn : n % 12 = 1) (i : ℕ) :
    colK (n + 1) i ↔ Pf (n + 1) 1 false false false i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  have hn1 : (n + 1) % 12 = 2 := by omega
  rw [hn1]
  have h2 : Nat.testBit 216525349815715412 (5 * 2 + 2) = false := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 2 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 2 + 4) = false := by decide
  simp [h2, h3, h4]

lemma colK_succ_two {n : ℕ} (hn : n % 12 = 2) (i : ℕ) :
    colK (n + 1) i ↔ Pf (n + 1) 0 true false false i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  have hn1 : (n + 1) % 12 = 3 := by omega
  rw [hn1]
  have h2 : Nat.testBit 216525349815715412 (5 * 3 + 2) = true := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 3 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 3 + 4) = false := by decide
  simp [h2, h3, h4]

lemma colK_succ_three {n : ℕ} (hn : n % 12 = 3) (i : ℕ) :
    colK (n + 1) i ↔ Pf (n + 1) 2 false true false i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  have hn1 : (n + 1) % 12 = 4 := by omega
  rw [hn1]
  have h2 : Nat.testBit 216525349815715412 (5 * 4 + 2) = false := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 4 + 3) = true := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 4 + 4) = false := by decide
  simp [h2, h3, h4]

lemma colK_succ_ten {n : ℕ} (hn : n % 12 = 10) (i : ℕ) :
    colK (n + 1) i ↔ Pf (n + 1) 2 true false false i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  have hn1 : (n + 1) % 12 = 11 := by omega
  rw [hn1]
  have h2 : Nat.testBit 216525349815715412 (5 * 11 + 2) = true := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 11 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 11 + 4) = false := by decide
  simp [h2, h3, h4]

lemma colK_succ_eleven {n : ℕ} (hn : n % 12 = 11) (i : ℕ) :
    colK (n + 1) i ↔ Pf (n + 1) 0 true false true i := by
  unfold colK Pf colPhase colB2 colB3 colB4
  have hn1 : (n + 1) % 12 = 0 := by omega
  rw [hn1]
  have h2 : Nat.testBit 216525349815715412 (5 * 0 + 2) = true := by decide
  have h3 : Nat.testBit 216525349815715412 (5 * 0 + 3) = false := by decide
  have h4 : Nat.testBit 216525349815715412 (5 * 0 + 4) = true := by decide
  simp [h2, h3, h4]

-- generic E1
lemma e1 {n c : ℕ} {qb2 qb3 qb4 : Bool} {q : Fin n → Bool}
    (hq : ∀ i : Fin n, q i = true ↔ Pf (n+1) c qb2 qb3 qb4 (i : ℕ))
    (hB : ∀ i : ℕ, i + 3 = n → i % 3 = c → qb2 = false)
    (h23 : qb2 = true → qb3 = true → False) :
    ∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) → ¬ (q i = true ∧ q j = true) := by
  intro i j hij hqij
  have hi := i.isLt
  have hj := j.isLt
  have hQi := (hq i).mp hqij.1
  have hQj := (hq j).mp hqij.2
  simp only [Pf] at hQi hQj
  have hDi : ¬ ((i:ℕ) + 1 = n + 1 ∧ qb4 = true) := by omega
  rcases hQi with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rcases hQj with ⟨g1,g2⟩ | ⟨g1,g2⟩ | ⟨g1,g2⟩ | ⟨g1,g2⟩
    · omega
    · have hi3 : (i:ℕ) + 3 = n := by omega
      have hb : qb2 = false := hB (i:ℕ) hi3 h2
      rw [hb] at g2; exact absurd g2 (by simp)
    · omega
    · omega
  · rcases hQj with ⟨g1,g2⟩ | ⟨g1,g2⟩ | ⟨g1,g2⟩ | ⟨g1,g2⟩
    · omega
    · omega
    · exact h23 h2 g2
    · omega
  · rcases hQj with ⟨g1,g2⟩ | ⟨g1,g2⟩ | ⟨g1,g2⟩ | ⟨g1,g2⟩
    · omega
    · omega
    · omega
    · omega
  · exact absurd ⟨h1,h2⟩ hDi

-- generic E2
lemma e2 {n c d : ℕ} {qb2 qb3 qb4 pb2 pb3 pb4 : Bool} {p q : Fin n → Bool}
    (hp : ∀ i : Fin n, p i = true ↔ Pf n d pb2 pb3 pb4 (i : ℕ))
    (hq : ∀ i : Fin n, q i = true ↔ Pf (n+1) c qb2 qb3 qb4 (i : ℕ))
    (hcd : c ≠ d)
    (hB : ∀ i : ℕ, i + 3 = n → i % 3 = c → pb2 = false)
    (h23 : qb2 = true → pb3 = true → False)
    (h34 : qb3 = true → pb4 = true → False) :
    ∀ i : Fin n, q i = true → p i = false := by
  intro i hqi
  have hi := i.isLt
  have hQi := (hq i).mp hqi
  simp only [Pf] at hQi
  have hnot : ¬ Pf n d pb2 pb3 pb4 (i:ℕ) := by
    intro hP
    simp only [Pf] at hP
    rcases hQi with ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2⟩
    · rcases hP with ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩
      · omega
      · have hb : pb2 = false := hB (i:ℕ) (by omega) a2
        rw [hb] at b2; exact absurd b2 (by simp)
      · omega
      · omega
    · rcases hP with ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩
      · omega
      · omega
      · exact h23 a2 b2
      · omega
    · rcases hP with ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩
      · omega
      · omega
      · omega
      · exact h34 a2 b2
    · omega
  cases hpi : p i
  · rfl
  · exact absurd ((hp i).mp hpi) hnot

lemma e3_zero {n : ℕ} (hn : 10 ≤ n) (hn12 : n % 12 = 0) {p q : Fin n → Bool}
    (hp : ∀ i : Fin n, p i = true ↔ Pf n 0 true false true (i:ℕ))
    (hq : ∀ i : Fin n, q i = true ↔ Pf (n+1) 2 false false true (i:ℕ)) :
    ∀ s : Fin n, q s = false →
      ((s:ℕ) = 0 ∨ ∃ s' : Fin n, (s':ℕ) + 1 = (s:ℕ) ∧ q s' = true) →
      ∃! j : Fin n, p j = false ∧ (s:ℕ) ≤ (j:ℕ) ∧
        ∀ k : Fin n, (s:ℕ) ≤ (k:ℕ) → (k:ℕ) ≤ (j:ℕ) → q k = false := by
  intro s hqs hstart
  have hslt : (s:ℕ) < n := s.isLt
  have hQ : ∀ k : ℕ, Pf (n+1) 2 false false true k ↔
      (k + 3 < n + 1 ∧ k % 3 = 2) ∨ k + 1 = n + 1 := by
    intro k; simp [Pf]
  have hP : ∀ k : ℕ, Pf n 0 true false true k ↔
      (k + 3 < n ∧ k % 3 = 0) ∨ k + 3 = n ∨ k + 1 = n := by
    intro k; simp [Pf]
  -- q s = false gives not the q-form
  have hQs : ¬ ((s:ℕ) + 3 < n + 1 ∧ (s:ℕ) % 3 = 2) := by
    intro h
    have hPf : Pf (n+1) 2 false false true (s:ℕ) := (hQ _).mpr (Or.inl h)
    have hqt : q s = true := (hq s).mpr hPf
    rw [hqs] at hqt
    exact absurd hqt (by simp)
  -- start gives s % 3 = 0 and s + 1 < n
  have hs3 : (s:ℕ) % 3 = 0 := by
    rcases hstart with h0 | ⟨s', hs', hq'⟩
    · omega
    · have hs'lt : (s':ℕ) < n := s'.isLt
      have hQ' : Pf (n+1) 2 false false true (s':ℕ) := (hq s').mp hq'
      rw [hQ] at hQ'
      rcases hQ' with ⟨a1,a2⟩ | a1
      · omega
      · omega
  have hs1 : (s:ℕ) + 1 < n := by
    rcases hstart with h0 | ⟨s', hs', hq'⟩
    · omega
    · have hs'lt : (s':ℕ) < n := s'.isLt
      have hQ' : Pf (n+1) 2 false false true (s':ℕ) := (hq s').mp hq'
      rw [hQ] at hQ'
      rcases hQ' with ⟨a1,a2⟩ | a1
      · omega
      · omega
  let j : Fin n := ⟨(s:ℕ)+1, hs1⟩
  have hjval : (j:ℕ) = (s:ℕ)+1 := rfl
  refine ⟨j, ⟨?h1, ?h2, ?h3⟩, ?uniq⟩
  · -- p j = false
    have hPj : ¬ Pf n 0 true false true ((s:ℕ)+1) := by
      rw [hP]
      intro h
      rcases h with ⟨a1,a2⟩ | a1 | a1
      · omega
      · omega
      · omega
    cases hpv : p j
    · rfl
    · exact absurd ((hp j).mp hpv) (by rwa [hjval])
  · -- s ≤ j
    omega
  · -- q false on [s, j]
    intro k hsk hkj
    have hnk : ¬ Pf (n+1) 2 false false true (k:ℕ) := by
      rw [hQ]
      intro h
      rcases h with ⟨a1,a2⟩ | a1
      · omega
      · omega
    cases hqk : q k
    · rfl
    · exact absurd ((hq k).mp hqk) hnk
  · -- uniqueness
    intro j' hj'
    obtain ⟨hpj', hsj', hqj'⟩ := hj'
    have hj'lt : (j':ℕ) < n := j'.isLt
    -- p s is true
    have hPs : Pf n 0 true false true (s:ℕ) := by
      rw [hP]
      have hcase : (s:ℕ) + 3 = n ∨ (s:ℕ) + 3 < n := by omega
      rcases hcase with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨h, hs3⟩
    have hps : p s = true := (hp s).mpr hPs
    have hjs : (s:ℕ) < (j':ℕ) := by
      have : (s:ℕ) ≤ (j':ℕ) := hsj'
      rcases Nat.lt_or_ge (s:ℕ) (j':ℕ) with h | h
      · exact h
      · exfalso
        have heq : (j':ℕ) = (s:ℕ) := by omega
        have hpf : p j' = false := hpj'
        rw [show j' = s by apply Fin.ext; omega] at hpf
        rw [hps] at hpf
        exact absurd hpf (by simp)
    apply Fin.ext
    change (j':ℕ) = (s:ℕ) + 1
    by_contra hne
    have hge : (s:ℕ) + 2 ≤ (j':ℕ) := by omega
    have hs2lt : (s:ℕ) + 2 < n := by omega
    rcases Nat.lt_or_ge ((s:ℕ)+4) n with h4 | h4
    · -- q (s+2) is true
      have hq2 : Pf (n+1) 2 false false true ((s:ℕ)+2) := by
        rw [hQ]
        exact Or.inl ⟨by omega, by omega⟩
      have hqt2 : q ⟨(s:ℕ)+2, hs2lt⟩ = true := (hq _).mpr hq2
      have hqf2 : q ⟨(s:ℕ)+2, hs2lt⟩ = false :=
        hqj' ⟨(s:ℕ)+2, hs2lt⟩ (by show (s:ℕ) ≤ (s:ℕ)+2; omega) (by show (s:ℕ)+2 ≤ (j':ℕ); omega)
      rw [hqt2] at hqf2
      exact absurd hqf2 (by simp)
    · -- s = n - 3, then j' = n-1 and p j' = true
      have hs4 : (s:ℕ) + 4 = n + 1 := by omega
      have hj' : (j':ℕ) = n - 1 := by omega
      have hPj' : Pf n 0 true false true (j':ℕ) := by
        rw [hP]
        exact Or.inr (Or.inr (by omega))
      have hpj't : p j' = true := (hp j').mpr hPj'
      rw [hpj't] at hpj'
      exact absurd hpj' (by simp)

lemma e3_one {n : ℕ} (hn : 10 ≤ n) (hn12 : n % 12 = 1) {p q : Fin n → Bool}
    (hp : ∀ i : Fin n, p i = true ↔ Pf n 2 false false true (i:ℕ))
    (hq : ∀ i : Fin n, q i = true ↔ Pf (n+1) 1 false false false (i:ℕ)) :
    ∀ s : Fin n, q s = false →
      ((s:ℕ) = 0 ∨ ∃ s' : Fin n, (s':ℕ) + 1 = (s:ℕ) ∧ q s' = true) →
      ∃! j : Fin n, p j = false ∧ (s:ℕ) ≤ (j:ℕ) ∧
        ∀ k : Fin n, (s:ℕ) ≤ (k:ℕ) → (k:ℕ) ≤ (j:ℕ) → q k = false := by
  intro s hqs hstart
  have hslt : (s:ℕ) < n := s.isLt
  have hQ : ∀ k : ℕ, Pf (n+1) 1 false false false k ↔ (k + 3 < n + 1 ∧ k % 3 = 1) := by
    intro k; simp [Pf]
  have hP : ∀ k : ℕ, Pf n 2 false false true k ↔ (k + 3 < n ∧ k % 3 = 2) ∨ k + 1 = n := by
    intro k; simp [Pf]
  have hQs : ¬ ((s:ℕ) + 3 < n + 1 ∧ (s:ℕ) % 3 = 1) := by
    intro h
    have hPf : Pf (n+1) 1 false false false (s:ℕ) := (hQ _).mpr h
    have hqt : q s = true := (hq s).mpr hPf
    rw [hqs] at hqt; exact absurd hqt (by simp)
  have hchar : (s:ℕ) = 0 ∨ ((s:ℕ) % 3 = 2 ∧ (s:ℕ) ≤ n - 2) := by
    rcases hstart with h0 | ⟨s', hs', hq'⟩
    · exact Or.inl h0
    · right
      have hs'lt : (s':ℕ) < n := s'.isLt
      have hQ' : Pf (n+1) 1 false false false (s':ℕ) := (hq s').mp hq'
      rw [hQ] at hQ'
      constructor <;> omega
  rcases hchar with h0 | ⟨hs3, hsle⟩
  · -- s = 0, j = 0
    let j : Fin n := ⟨0, by omega⟩
    have hjval : (j:ℕ) = 0 := rfl
    refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hpj : ¬ Pf n 2 false false true ((j:ℕ)) := by
        rw [hjval, hP]
        intro h; rcases h with ⟨a1,a2⟩ | a1 <;> omega
      cases hv : p j
      · rfl
      · exact absurd ((hp j).mp hv) hpj
    · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
    · intro k hsk hkj
      have hk0 : (k:ℕ) = 0 := by
        have h2 : (k:ℕ) ≤ (j:ℕ) := hkj
        rw [hjval] at h2; omega
      have hks : k = s := by apply Fin.ext; omega
      rw [hks]; exact hqs
    · intro j' hj'
      obtain ⟨hpj', hsj', hqj'⟩ := hj'
      apply Fin.ext
      show (j':ℕ) = (j:ℕ)
      rw [hjval]
      by_contra hne
      have h1n : 1 < n := by omega
      have hq1 : q ⟨1, h1n⟩ = true := by
        apply (hq ⟨1, h1n⟩).mpr
        show Pf (n+1) 1 false false false 1
        rw [hQ]
        exact ⟨by omega, by norm_num⟩
      have hqf1 : q ⟨1, h1n⟩ = false :=
        hqj' ⟨1, h1n⟩ (by show (s:ℕ) ≤ 1; omega) (by show (1:ℕ) ≤ (j':ℕ); omega)
      rw [hq1] at hqf1
      exact absurd hqf1 (by simp)
  · -- s % 3 = 2, s ≤ n - 2
    have hcases : (s:ℕ) = n - 2 ∨ (s:ℕ) ≤ n - 3 := by omega
    rcases hcases with hsn2 | hsle3
    · -- s = n - 2, j = n - 2
      let j : Fin n := ⟨n - 2, by omega⟩
      have hjval : (j:ℕ) = n - 2 := rfl
      refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
      · have hpj : ¬ Pf n 2 false false true ((j:ℕ)) := by
          rw [hjval, hP]
          intro h; rcases h with ⟨a1,a2⟩ | a1 <;> omega
        cases hv : p j
        · rfl
        · exact absurd ((hp j).mp hv) hpj
      · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
      · intro k hsk hkj
        have hks : k = s := by
          apply Fin.ext
          have h2 : (k:ℕ) ≤ (j:ℕ) := hkj
          rw [hjval] at h2; omega
        rw [hks]; exact hqs
      · intro j' hj'
        obtain ⟨hpj', hsj', hqj'⟩ := hj'
        apply Fin.ext
        show (j':ℕ) = (j:ℕ)
        rw [hjval]
        have hge : n - 2 ≤ (j':ℕ) := by omega
        have hle : (j':ℕ) ≤ n - 1 := by omega
        rcases (show (j':ℕ) = n - 1 ∨ (j':ℕ) = n - 2 by omega) with h | h
        · exfalso
          have hPj' : Pf n 2 false false true (j':ℕ) := by
            rw [hP]; exact Or.inr (by omega)
          have : p j' = true := (hp j').mpr hPj'
          rw [this] at hpj'
          exact absurd hpj' (by simp)
        · exact h
    · -- s ≤ n - 3, j = s+1
      let j : Fin n := ⟨(s:ℕ)+1, by omega⟩
      have hjval : (j:ℕ) = (s:ℕ)+1 := rfl
      refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
      · have hpj : ¬ Pf n 2 false false true ((j:ℕ)) := by
          rw [hjval, hP]
          intro h; rcases h with ⟨a1,a2⟩ | a1 <;> omega
        cases hv : p j
        · rfl
        · exact absurd ((hp j).mp hv) hpj
      · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
      · intro k hsk hkj
        have hnk : ¬ Pf (n+1) 1 false false false (k:ℕ) := by
          rw [hQ]
          intro h; omega
        cases hqk : q k
        · rfl
        · exact absurd ((hq k).mp hqk) hnk
      · intro j' hj'
        obtain ⟨hpj', hsj', hqj'⟩ := hj'
        apply Fin.ext
        show (j':ℕ) = (j:ℕ)
        rw [hjval]
        have hPs : Pf n 2 false false true (s:ℕ) := by
          rw [hP]
          rcases Nat.lt_or_ge ((s:ℕ)+3) n with h | h
          · exact Or.inl ⟨h, hs3⟩
          · exfalso; omega
        have hps : p s = true := (hp s).mpr hPs
        have hjs : (s:ℕ) < (j':ℕ) := by
          rcases Nat.lt_or_ge (s:ℕ) (j':ℕ) with h | h
          · exact h
          · exfalso
            have heq : (j':ℕ) = (s:ℕ) := by omega
            rw [show j' = s from Fin.ext heq] at hpj'
            rw [hps] at hpj'
            exact absurd hpj' (by simp)
        by_contra hne
        have hge : (s:ℕ) + 2 ≤ (j':ℕ) := by omega
        have hs2lt : (s:ℕ) + 2 < n := by omega
        have hq2 : Pf (n+1) 1 false false false ((s:ℕ)+2) := by
          rw [hQ]
          exact ⟨by omega, by omega⟩
        have hqt2 : q ⟨(s:ℕ)+2, hs2lt⟩ = true := (hq _).mpr hq2
        have hqf2 : q ⟨(s:ℕ)+2, hs2lt⟩ = false :=
          hqj' ⟨(s:ℕ)+2, hs2lt⟩ (by show (s:ℕ) ≤ (s:ℕ)+2; omega) (by show (s:ℕ)+2 ≤ (j':ℕ); omega)
        rw [hqt2] at hqf2
        exact absurd hqf2 (by simp)

lemma e3_two {n : ℕ} (hn : 10 ≤ n) (hn12 : n % 12 = 2) {p q : Fin n → Bool}
    (hp : ∀ i : Fin n, p i = true ↔ Pf n 1 false false false (i:ℕ))
    (hq : ∀ i : Fin n, q i = true ↔ Pf (n+1) 0 true false false (i:ℕ)) :
    ∀ s : Fin n, q s = false →
      ((s:ℕ) = 0 ∨ ∃ s' : Fin n, (s':ℕ) + 1 = (s:ℕ) ∧ q s' = true) →
      ∃! j : Fin n, p j = false ∧ (s:ℕ) ≤ (j:ℕ) ∧
        ∀ k : Fin n, (s:ℕ) ≤ (k:ℕ) → (k:ℕ) ≤ (j:ℕ) → q k = false := by
  intro s hqs hstart
  have hslt : (s:ℕ) < n := s.isLt
  have hQ : ∀ k : ℕ, Pf (n+1) 0 true false false k ↔
      (k + 3 < n + 1 ∧ k % 3 = 0) ∨ k + 3 = n + 1 := by
    intro k; simp [Pf]
  have hP : ∀ k : ℕ, Pf n 1 false false false k ↔ (k + 3 < n ∧ k % 3 = 1) := by
    intro k; simp [Pf]
  have hQs : ¬ ((s:ℕ) + 3 < n + 1 ∧ (s:ℕ) % 3 = 0) := by
    intro h
    have hPf : Pf (n+1) 0 true false false (s:ℕ) := (hQ _).mpr (Or.inl h)
    have hqt : q s = true := (hq s).mpr hPf
    rw [hqs] at hqt; exact absurd hqt (by simp)
  have hchar : ((s:ℕ) % 3 = 1 ∧ (s:ℕ) ≤ n - 4) ∨ (s:ℕ) = n - 1 := by
    rcases hstart with h0 | ⟨s', hs', hq'⟩
    · exfalso
      have hPf : Pf (n+1) 0 true false false (s:ℕ) := by
        rw [h0]
        exact (hQ 0).mpr (Or.inl ⟨by omega, by norm_num⟩)
      have hqt : q s = true := (hq s).mpr hPf
      rw [hqs] at hqt; exact absurd hqt (by simp)
    · have hs'lt : (s':ℕ) < n := s'.isLt
      have hQ' : Pf (n+1) 0 true false false (s':ℕ) := (hq s').mp hq'
      rw [hQ] at hQ'
      rcases hQ' with ⟨a1,a2⟩ | a1
      · left; constructor <;> omega
      · right; omega
  rcases hchar with ⟨hs3, hsle⟩ | hsn1
  · -- j = s+1
    let j : Fin n := ⟨(s:ℕ)+1, by omega⟩
    have hjval : (j:ℕ) = (s:ℕ)+1 := rfl
    refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hpj : ¬ Pf n 1 false false false ((j:ℕ)) := by
        rw [hjval, hP]
        intro h; omega
      cases hv : p j
      · rfl
      · exact absurd ((hp j).mp hv) hpj
    · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
    · intro k hsk hkj
      have hnk : ¬ Pf (n+1) 0 true false false (k:ℕ) := by
        rw [hQ]
        intro h; omega
      cases hqk : q k
      · rfl
      · exact absurd ((hq k).mp hqk) hnk
    · intro j' hj'
      obtain ⟨hpj', hsj', hqj'⟩ := hj'
      apply Fin.ext
      show (j':ℕ) = (j:ℕ)
      rw [hjval]
      have hPs : Pf n 1 false false false (s:ℕ) := by
        rw [hP]
        exact ⟨by omega, hs3⟩
      have hps : p s = true := (hp s).mpr hPs
      have hjs : (s:ℕ) < (j':ℕ) := by
        rcases Nat.lt_or_ge (s:ℕ) (j':ℕ) with h | h
        · exact h
        · exfalso
          have heq : (j':ℕ) = (s:ℕ) := by omega
          rw [show j' = s from Fin.ext heq] at hpj'
          rw [hps] at hpj'
          exact absurd hpj' (by simp)
      by_contra hne
      have hge : (s:ℕ) + 2 ≤ (j':ℕ) := by omega
      have hs2lt : (s:ℕ) + 2 < n := by omega
      have hq2 : Pf (n+1) 0 true false false ((s:ℕ)+2) := by
        rw [hQ]
        have hc : (s:ℕ)+5 < n+1 ∨ (s:ℕ)+5 = n+1 := by omega
        rcases hc with h | h
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr h
      have hqt2 : q ⟨(s:ℕ)+2, hs2lt⟩ = true := (hq _).mpr hq2
      have hqf2 : q ⟨(s:ℕ)+2, hs2lt⟩ = false :=
        hqj' ⟨(s:ℕ)+2, hs2lt⟩ (by show (s:ℕ) ≤ (s:ℕ)+2; omega) (by show (s:ℕ)+2 ≤ (j':ℕ); omega)
      rw [hqt2] at hqf2
      exact absurd hqf2 (by simp)
  · -- s = n - 1, j = n - 1
    let j : Fin n := ⟨n - 1, by omega⟩
    have hjval : (j:ℕ) = n - 1 := rfl
    refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hpj : ¬ Pf n 1 false false false ((j:ℕ)) := by
        rw [hjval, hP]
        intro h; omega
      cases hv : p j
      · rfl
      · exact absurd ((hp j).mp hv) hpj
    · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
    · intro k hsk hkj
      have hks : k = s := by
        apply Fin.ext
        have h2 : (k:ℕ) ≤ (j:ℕ) := hkj
        rw [hjval] at h2; omega
      rw [hks]; exact hqs
    · intro j' hj'
      obtain ⟨hpj', hsj', hqj'⟩ := hj'
      apply Fin.ext
      show (j':ℕ) = (j:ℕ)
      rw [hjval]; omega

lemma e3_three {n : ℕ} (hn : 10 ≤ n) (hn12 : n % 12 = 3) {p q : Fin n → Bool}
    (hp : ∀ i : Fin n, p i = true ↔ Pf n 0 true false false (i:ℕ))
    (hq : ∀ i : Fin n, q i = true ↔ Pf (n+1) 2 false true false (i:ℕ)) :
    ∀ s : Fin n, q s = false →
      ((s:ℕ) = 0 ∨ ∃ s' : Fin n, (s':ℕ) + 1 = (s:ℕ) ∧ q s' = true) →
      ∃! j : Fin n, p j = false ∧ (s:ℕ) ≤ (j:ℕ) ∧
        ∀ k : Fin n, (s:ℕ) ≤ (k:ℕ) → (k:ℕ) ≤ (j:ℕ) → q k = false := by
  intro s hqs hstart
  have hslt : (s:ℕ) < n := s.isLt
  have hQ : ∀ k : ℕ, Pf (n+1) 2 false true false k ↔
      (k + 3 < n + 1 ∧ k % 3 = 2) ∨ k + 2 = n + 1 := by
    intro k; simp [Pf]
  have hP : ∀ k : ℕ, Pf n 0 true false false k ↔ (k + 3 < n ∧ k % 3 = 0) ∨ k + 3 = n := by
    intro k; simp [Pf]
  have hQs : ¬ Pf (n+1) 2 false true false (s:ℕ) := by
    intro h
    have hqt : q s = true := (hq s).mpr h
    rw [hqs] at hqt; exact absurd hqt (by simp)
  have hchar : (s:ℕ) ≤ n - 3 ∧ (s:ℕ) % 3 = 0 := by
    rcases hstart with h0 | ⟨s', hs', hq'⟩
    · constructor <;> omega
    · have hs'lt : (s':ℕ) < n := s'.isLt
      have hQ' : Pf (n+1) 2 false true false (s':ℕ) := (hq s').mp hq'
      rw [hQ] at hQ'
      rcases hQ' with ⟨a1,a2⟩ | a1
      · constructor <;> omega
      · omega
  obtain ⟨hsle, hs3⟩ := hchar
  let j : Fin n := ⟨(s:ℕ)+1, by omega⟩
  have hjval : (j:ℕ) = (s:ℕ)+1 := rfl
  refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hpj : ¬ Pf n 0 true false false ((j:ℕ)) := by
      rw [hjval, hP]
      intro h; rcases h with ⟨a1,a2⟩ | a1 <;> omega
    cases hv : p j
    · rfl
    · exact absurd ((hp j).mp hv) hpj
  · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
  · intro k hsk hkj
    have hnk : ¬ Pf (n+1) 2 false true false (k:ℕ) := by
      rw [hQ]
      intro h; rcases h with ⟨a1,a2⟩ | a1 <;> omega
    cases hqk : q k
    · rfl
    · exact absurd ((hq k).mp hqk) hnk
  · intro j' hj'
    obtain ⟨hpj', hsj', hqj'⟩ := hj'
    apply Fin.ext
    show (j':ℕ) = (j:ℕ)
    rw [hjval]
    have hPs : Pf n 0 true false false (s:ℕ) := by
      rw [hP]
      rcases Nat.lt_or_ge ((s:ℕ)+3) n with h | h
      · exact Or.inl ⟨h, hs3⟩
      · exact Or.inr (by omega)
    have hps : p s = true := (hp s).mpr hPs
    have hjs : (s:ℕ) < (j':ℕ) := by
      rcases Nat.lt_or_ge (s:ℕ) (j':ℕ) with h | h
      · exact h
      · exfalso
        have heq : (j':ℕ) = (s:ℕ) := by omega
        rw [show j' = s from Fin.ext heq] at hpj'
        rw [hps] at hpj'
        exact absurd hpj' (by simp)
    by_contra hne
    have hge : (s:ℕ) + 2 ≤ (j':ℕ) := by omega
    have hs2lt : (s:ℕ) + 2 < n := by omega
    have hq2 : Pf (n+1) 2 false true false ((s:ℕ)+2) := by
      rw [hQ]
      have hc : (s:ℕ)+5 < n+1 ∨ (s:ℕ)+4 = n+1 := by omega
      rcases hc with h | h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr h
    have hqt2 : q ⟨(s:ℕ)+2, hs2lt⟩ = true := (hq _).mpr hq2
    have hqf2 : q ⟨(s:ℕ)+2, hs2lt⟩ = false :=
      hqj' ⟨(s:ℕ)+2, hs2lt⟩ (by show (s:ℕ) ≤ (s:ℕ)+2; omega) (by show (s:ℕ)+2 ≤ (j':ℕ); omega)
    rw [hqt2] at hqf2
    exact absurd hqf2 (by simp)

lemma e3_ten {n : ℕ} (hn : 10 ≤ n) (hn12 : n % 12 = 10) {p q : Fin n → Bool}
    (hp : ∀ i : Fin n, p i = true ↔ Pf n 0 false false false (i:ℕ))
    (hq : ∀ i : Fin n, q i = true ↔ Pf (n+1) 2 true false false (i:ℕ)) :
    ∀ s : Fin n, q s = false →
      ((s:ℕ) = 0 ∨ ∃ s' : Fin n, (s':ℕ) + 1 = (s:ℕ) ∧ q s' = true) →
      ∃! j : Fin n, p j = false ∧ (s:ℕ) ≤ (j:ℕ) ∧
        ∀ k : Fin n, (s:ℕ) ≤ (k:ℕ) → (k:ℕ) ≤ (j:ℕ) → q k = false := by
  intro s hqs hstart
  have hslt : (s:ℕ) < n := s.isLt
  have hQ : ∀ k : ℕ, Pf (n+1) 2 true false false k ↔
      (k + 3 < n + 1 ∧ k % 3 = 2) ∨ k + 3 = n + 1 := by
    intro k; simp [Pf]
  have hP : ∀ k : ℕ, Pf n 0 false false false k ↔ (k + 3 < n ∧ k % 3 = 0) := by
    intro k; simp [Pf]
  have hQs : ¬ ((s:ℕ) + 3 < n + 1 ∧ (s:ℕ) % 3 = 2) := by
    intro h
    have hPf : Pf (n+1) 2 true false false (s:ℕ) := (hQ _).mpr (Or.inl h)
    have hqt : q s = true := (hq s).mpr hPf
    rw [hqs] at hqt; exact absurd hqt (by simp)
  have hchar : ((s:ℕ) ≤ n - 4 ∧ (s:ℕ) % 3 = 0) ∨ (s:ℕ) = n - 1 := by
    rcases hstart with h0 | ⟨s', hs', hq'⟩
    · left; constructor <;> omega
    · have hs'lt : (s':ℕ) < n := s'.isLt
      have hQ' : Pf (n+1) 2 true false false (s':ℕ) := (hq s').mp hq'
      rw [hQ] at hQ'
      rcases hQ' with ⟨a1,a2⟩ | a1
      · left; constructor <;> omega
      · right; omega
  rcases hchar with ⟨hsle, hs3⟩ | hsn1
  · let j : Fin n := ⟨(s:ℕ)+1, by omega⟩
    have hjval : (j:ℕ) = (s:ℕ)+1 := rfl
    refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hpj : ¬ Pf n 0 false false false ((j:ℕ)) := by
        rw [hjval, hP]
        intro h; omega
      cases hv : p j
      · rfl
      · exact absurd ((hp j).mp hv) hpj
    · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
    · intro k hsk hkj
      have hnk : ¬ Pf (n+1) 2 true false false (k:ℕ) := by
        rw [hQ]
        intro h; rcases h with ⟨a1,a2⟩ | a1 <;> omega
      cases hqk : q k
      · rfl
      · exact absurd ((hq k).mp hqk) hnk
    · intro j' hj'
      obtain ⟨hpj', hsj', hqj'⟩ := hj'
      apply Fin.ext
      show (j':ℕ) = (j:ℕ)
      rw [hjval]
      have hPs : Pf n 0 false false false (s:ℕ) := by
        rw [hP]; exact ⟨by omega, hs3⟩
      have hps : p s = true := (hp s).mpr hPs
      have hjs : (s:ℕ) < (j':ℕ) := by
        rcases Nat.lt_or_ge (s:ℕ) (j':ℕ) with h | h
        · exact h
        · exfalso
          have heq : (j':ℕ) = (s:ℕ) := by omega
          rw [show j' = s from Fin.ext heq] at hpj'
          rw [hps] at hpj'
          exact absurd hpj' (by simp)
      by_contra hne
      have hge : (s:ℕ) + 2 ≤ (j':ℕ) := by omega
      have hs2lt : (s:ℕ) + 2 < n := by omega
      have hq2 : Pf (n+1) 2 true false false ((s:ℕ)+2) := by
        rw [hQ]
        have hc : (s:ℕ)+5 < n+1 ∨ (s:ℕ)+5 = n+1 := by omega
        rcases hc with h | h
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr h
      have hqt2 : q ⟨(s:ℕ)+2, hs2lt⟩ = true := (hq _).mpr hq2
      have hqf2 : q ⟨(s:ℕ)+2, hs2lt⟩ = false :=
        hqj' ⟨(s:ℕ)+2, hs2lt⟩ (by show (s:ℕ) ≤ (s:ℕ)+2; omega) (by show (s:ℕ)+2 ≤ (j':ℕ); omega)
      rw [hqt2] at hqf2
      exact absurd hqf2 (by simp)
  · let j : Fin n := ⟨n - 1, by omega⟩
    have hjval : (j:ℕ) = n - 1 := rfl
    refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hpj : ¬ Pf n 0 false false false ((j:ℕ)) := by
        rw [hjval, hP]
        intro h; omega
      cases hv : p j
      · rfl
      · exact absurd ((hp j).mp hv) hpj
    · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
    · intro k hsk hkj
      have hks : k = s := by
        apply Fin.ext
        have h2 : (k:ℕ) ≤ (j:ℕ) := hkj
        rw [hjval] at h2; omega
      rw [hks]; exact hqs
    · intro j' hj'
      obtain ⟨hpj', hsj', hqj'⟩ := hj'
      apply Fin.ext
      show (j':ℕ) = (j:ℕ)
      rw [hjval]; omega

lemma e3_eleven {n : ℕ} (hn : 10 ≤ n) (hn12 : n % 12 = 11) {p q : Fin n → Bool}
    (hp : ∀ i : Fin n, p i = true ↔ Pf n 2 true false false (i:ℕ))
    (hq : ∀ i : Fin n, q i = true ↔ Pf (n+1) 0 true false true (i:ℕ)) :
    ∀ s : Fin n, q s = false →
      ((s:ℕ) = 0 ∨ ∃ s' : Fin n, (s':ℕ) + 1 = (s:ℕ) ∧ q s' = true) →
      ∃! j : Fin n, p j = false ∧ (s:ℕ) ≤ (j:ℕ) ∧
        ∀ k : Fin n, (s:ℕ) ≤ (k:ℕ) → (k:ℕ) ≤ (j:ℕ) → q k = false := by
  intro s hqs hstart
  have hslt : (s:ℕ) < n := s.isLt
  have hQ : ∀ k : ℕ, Pf (n+1) 0 true false true k ↔
      (k + 3 < n + 1 ∧ k % 3 = 0) ∨ k + 3 = n + 1 ∨ k + 1 = n + 1 := by
    intro k; simp [Pf]
  have hP : ∀ k : ℕ, Pf n 2 true false false k ↔ (k + 3 < n ∧ k % 3 = 2) ∨ k + 3 = n := by
    intro k; simp [Pf]
  have hQs : ¬ Pf (n+1) 0 true false true (s:ℕ) := by
    intro h
    have hqt : q s = true := (hq s).mpr h
    rw [hqs] at hqt; exact absurd hqt (by simp)
  have hchar : ((s:ℕ) ≤ n - 4 ∧ (s:ℕ) % 3 = 1) ∨ (s:ℕ) = n - 1 := by
    rcases hstart with h0 | ⟨s', hs', hq'⟩
    · exfalso
      have hPf : Pf (n+1) 0 true false true (s:ℕ) := by
        rw [h0]
        exact (hQ 0).mpr (Or.inl ⟨by omega, by norm_num⟩)
      have hqt : q s = true := (hq s).mpr hPf
      rw [hqs] at hqt; exact absurd hqt (by simp)
    · have hs'lt : (s':ℕ) < n := s'.isLt
      have hQ' : Pf (n+1) 0 true false true (s':ℕ) := (hq s').mp hq'
      rw [hQ] at hQ'
      rcases hQ' with ⟨a1,a2⟩ | a1 | a1
      · left; constructor <;> omega
      · right; omega
      · omega
  rcases hchar with ⟨hsle, hs3⟩ | hsn1
  · -- j = s
    let j : Fin n := ⟨(s:ℕ), hslt⟩
    have hjval : (j:ℕ) = (s:ℕ) := rfl
    refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hpj : ¬ Pf n 2 true false false ((j:ℕ)) := by
        rw [hjval, hP]
        intro h; rcases h with ⟨a1,a2⟩ | a1 <;> omega
      cases hv : p j
      · rfl
      · exact absurd ((hp j).mp hv) hpj
    · show (s:ℕ) ≤ (j:ℕ); rw [hjval]
    · intro k hsk hkj
      have hks : k = s := by
        apply Fin.ext
        have h2 : (k:ℕ) ≤ (j:ℕ) := hkj
        rw [hjval] at h2; omega
      rw [hks]; exact hqs
    · intro j' hj'
      obtain ⟨hpj', hsj', hqj'⟩ := hj'
      apply Fin.ext
      show (j':ℕ) = (j:ℕ)
      rw [hjval]
      by_contra hne
      have hgt : (s:ℕ) < (j':ℕ) := by omega
      rcases (show (j':ℕ) = (s:ℕ)+1 ∨ (s:ℕ)+2 ≤ (j':ℕ) by omega) with h | h
      · -- P(s+1) true
        have hP1 : Pf n 2 true false false ((s:ℕ)+1) := by
          rw [hP]
          have hc : (s:ℕ)+4 < n ∨ (s:ℕ)+4 = n := by omega
          rcases hc with hh | hh
          · exact Or.inl ⟨hh, by omega⟩
          · exact Or.inr hh
        have : p j' = true := (hp j').mpr (by rw [h]; exact hP1)
        rw [this] at hpj'
        exact absurd hpj' (by simp)
      · -- Q(s+2) true
        have hs2lt : (s:ℕ)+2 < n := by omega
        have hq2 : Pf (n+1) 0 true false true ((s:ℕ)+2) := by
          rw [hQ]
          have hc : (s:ℕ)+5 < n+1 ∨ (s:ℕ)+5 = n+1 := by omega
          rcases hc with hh | hh
          · exact Or.inl ⟨hh, by omega⟩
          · exact Or.inr (Or.inl hh)
        have hqt2 : q ⟨(s:ℕ)+2, hs2lt⟩ = true := (hq _).mpr hq2
        have hqf2 : q ⟨(s:ℕ)+2, hs2lt⟩ = false :=
          hqj' ⟨(s:ℕ)+2, hs2lt⟩ (by show (s:ℕ) ≤ (s:ℕ)+2; omega) (by show (s:ℕ)+2 ≤ (j':ℕ); omega)
        rw [hqt2] at hqf2
        exact absurd hqf2 (by simp)
  · -- s = n - 1, j = n - 1
    let j : Fin n := ⟨n - 1, by omega⟩
    have hjval : (j:ℕ) = n - 1 := rfl
    refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hpj : ¬ Pf n 2 true false false ((j:ℕ)) := by
        rw [hjval, hP]
        intro h; rcases h with ⟨a1,a2⟩ | a1 <;> omega
      cases hv : p j
      · rfl
      · exact absurd ((hp j).mp hv) hpj
    · show (s:ℕ) ≤ (j:ℕ); rw [hjval]; omega
    · intro k hsk hkj
      have hks : k = s := by
        apply Fin.ext
        have h2 : (k:ℕ) ≤ (j:ℕ) := hkj
        rw [hjval] at h2; omega
      rw [hks]; exact hqs
    · intro j' hj'
      obtain ⟨hpj', hsj', hqj'⟩ := hj'
      apply Fin.ext
      show (j':ℕ) = (j:ℕ)
      rw [hjval]; omega

end Submission.Obl.col_pattern

open Submission.Obl.col_pattern

theorem Submission.col_pattern : ∀ (n : ℕ), 10 ≤ n → (n % 12 ≤ 3 ∨ n % 12 = 10 ∨ n % 12 = 11) → ∀ (p q : Fin n → Bool), (∀ i : Fin n, (p i = true ↔ ((i : ℕ) + 3 < (n) ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = (n) ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = (n) ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = (n) ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 4) = true))) → (∀ i : Fin n, (q i = true ↔ ((i : ℕ) + 3 < (n + 1) ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true))) → (∀ i j : Fin (n), (i : ℕ) + 1 = (j : ℕ) → ¬ (q i = true ∧ q j = true)) ∧ (∀ i : Fin (n), q i = true → p i = false) ∧ (∀ s : Fin (n), q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (n), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (n), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (n), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false) := by
  intro n hn hres p q hp hq
  have hpK : ∀ i : Fin n, p i = true ↔ colK n (i:ℕ) := fun i => hp i
  have hqK : ∀ i : Fin n, q i = true ↔ colK (n+1) (i:ℕ) := fun i => hq i
  rcases hres with h3 | h10 | h11
  · -- n % 12 ≤ 3
    have hc : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 := by omega
    rcases hc with hr | hr | hr | hr
    · -- residue 0
      have hP : ∀ i : Fin n, p i = true ↔ Pf n 0 true false true (i:ℕ) :=
        fun i => (hpK i).trans (colK_zero hr (i:ℕ))
      have hQ : ∀ i : Fin n, q i = true ↔ Pf (n+1) 2 false false true (i:ℕ) :=
        fun i => (hqK i).trans (colK_succ_zero hr (i:ℕ))
      refine ⟨?_, ?_, ?_⟩
      · exact e1 (c := 2) (qb2 := false) (qb3 := false) (qb4 := true) hQ (by intro i _ _; rfl) (by simp)
      · exact e2 (c := 2) (d := 0) (qb2 := false) (qb3 := false) (qb4 := true) (pb2 := true) (pb3 := false) (pb4 := true) hP hQ (by norm_num) (by intro i hi hc; exfalso; omega) (by simp) (by simp)
      · exact e3_zero hn hr hP hQ
    · -- residue 1
      have hP : ∀ i : Fin n, p i = true ↔ Pf n 2 false false true (i:ℕ) :=
        fun i => (hpK i).trans (colK_one hr (i:ℕ))
      have hQ : ∀ i : Fin n, q i = true ↔ Pf (n+1) 1 false false false (i:ℕ) :=
        fun i => (hqK i).trans (colK_succ_one hr (i:ℕ))
      refine ⟨?_, ?_, ?_⟩
      · exact e1 (c := 1) (qb2 := false) (qb3 := false) (qb4 := false) hQ (by intro i _ _; rfl) (by simp)
      · exact e2 (c := 1) (d := 2) (qb2 := false) (qb3 := false) (qb4 := false) (pb2 := false) (pb3 := false) (pb4 := true) hP hQ (by norm_num) (by intro i _ _; rfl) (by simp) (by simp)
      · exact e3_one hn hr hP hQ
    · -- residue 2
      have hP : ∀ i : Fin n, p i = true ↔ Pf n 1 false false false (i:ℕ) :=
        fun i => (hpK i).trans (colK_two hr (i:ℕ))
      have hQ : ∀ i : Fin n, q i = true ↔ Pf (n+1) 0 true false false (i:ℕ) :=
        fun i => (hqK i).trans (colK_succ_two hr (i:ℕ))
      refine ⟨?_, ?_, ?_⟩
      · exact e1 (c := 0) (qb2 := true) (qb3 := false) (qb4 := false) hQ (by intro i hi hc; exfalso; omega) (by simp)
      · exact e2 (c := 0) (d := 1) (qb2 := true) (qb3 := false) (qb4 := false) (pb2 := false) (pb3 := false) (pb4 := false) hP hQ (by norm_num) (by intro i _ _; rfl) (by simp) (by simp)
      · exact e3_two hn hr hP hQ
    · -- residue 3
      have hP : ∀ i : Fin n, p i = true ↔ Pf n 0 true false false (i:ℕ) :=
        fun i => (hpK i).trans (colK_three hr (i:ℕ))
      have hQ : ∀ i : Fin n, q i = true ↔ Pf (n+1) 2 false true false (i:ℕ) :=
        fun i => (hqK i).trans (colK_succ_three hr (i:ℕ))
      refine ⟨?_, ?_, ?_⟩
      · exact e1 (c := 2) (qb2 := false) (qb3 := true) (qb4 := false) hQ (by intro i _ _; rfl) (by simp)
      · exact e2 (c := 2) (d := 0) (qb2 := false) (qb3 := true) (qb4 := false) (pb2 := true) (pb3 := false) (pb4 := false) hP hQ (by norm_num) (by intro i hi hc; exfalso; omega) (by simp) (by simp)
      · exact e3_three hn hr hP hQ
  · -- n % 12 = 10
    have hr : n % 12 = 10 := h10
    · -- residue 10
      have hP : ∀ i : Fin n, p i = true ↔ Pf n 0 false false false (i:ℕ) :=
        fun i => (hpK i).trans (colK_ten hr (i:ℕ))
      have hQ : ∀ i : Fin n, q i = true ↔ Pf (n+1) 2 true false false (i:ℕ) :=
        fun i => (hqK i).trans (colK_succ_ten hr (i:ℕ))
      refine ⟨?_, ?_, ?_⟩
      · exact e1 (c := 2) (qb2 := true) (qb3 := false) (qb4 := false) hQ (by intro i hi hc; exfalso; omega) (by simp)
      · exact e2 (c := 2) (d := 0) (qb2 := true) (qb3 := false) (qb4 := false) (pb2 := false) (pb3 := false) (pb4 := false) hP hQ (by norm_num) (by intro i _ _; rfl) (by simp) (by simp)
      · exact e3_ten hn hr hP hQ
  · -- n % 12 = 11
    have hr : n % 12 = 11 := h11
    · -- residue 11
      have hP : ∀ i : Fin n, p i = true ↔ Pf n 2 true false false (i:ℕ) :=
        fun i => (hpK i).trans (colK_eleven hr (i:ℕ))
      have hQ : ∀ i : Fin n, q i = true ↔ Pf (n+1) 0 true false true (i:ℕ) :=
        fun i => (hqK i).trans (colK_succ_eleven hr (i:ℕ))
      refine ⟨?_, ?_, ?_⟩
      · exact e1 (c := 0) (qb2 := true) (qb3 := false) (qb4 := true) hQ (by intro i hi hc; exfalso; omega) (by simp)
      · exact e2 (c := 0) (d := 2) (qb2 := true) (qb3 := false) (qb4 := true) (pb2 := true) (pb3 := false) (pb4 := false) hP hQ (by norm_num) (by intro i hi hc; exfalso; omega) (by simp) (by simp)
      · exact e3_eleven hn hr hP hQ
