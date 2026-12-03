/-
Adapted from: here:o004
-/

import Submission.Lib.QuarticCertificate.Definitions
import Submission.Lib.QuarticCertificate.Trees

set_option autoImplicit false

noncomputable section

namespace Submission.Lib.QuarticCertificate

open QueryComplexity

/-- The self-pointer test is retained as a constant true test. -/
abbrev TestIndex (m r S : ℕ) := Fin m ⊕ (Fin m ⊕ (Fin r × Fin (S + 2)))

def bitTest {n : ℕ} (j : Fin n) (expected : Bool) : DecisionTree n :=
  .node j (.leaf (!expected)) (.leaf expected)

theorem bitTest_eval {n : ℕ} (j : Fin n) (expected : Bool) (x : Fin n → Bool) :
    (bitTest j expected).eval x = true ↔ x j = expected := by
  cases h : x j <;> cases expected <;> simp [bitTest, DecisionTree.eval, h]

theorem bitTest_depth {n : ℕ} (j : Fin n) (expected : Bool) :
    (bitTest j expected).depth = 1 := rfl

def certificateWire {m r l N S : ℕ} (i : Fin m) (s : Fin r → Bool)
    (h : Fin r) : Fin (N + S + 1) → Fin (Fintype.card (BitIndex m r l N S)) ⊕ Bool :=
  Fin.addCases
    (Fin.addCases
      (fun j => .inl (Fintype.equivFin _ (inputIndex i h j)))
      (fun g => .inl (Fintype.equivFin _ (transcriptIndex i s h g))))
    (fun _ => .inr (s h))

theorem certificateWire_eval {m r l N S : ℕ}
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) (h : Fin r) :
    (fun j => (certificateWire i s h j).elim x id) =
      Fin.append (Fin.append (columnInput (readInput x) i h)
        (columnTranscript (readInput x) i s h)) (fun _ : Fin 1 => s h) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a
      simp [certificateWire, Fin.append, columnInput, readInput, inputIndex]
    · intro g
      simp [certificateWire, Fin.append, columnTranscript, readInput, transcriptIndex]
  · intro b
    simp [certificateWire, Fin.append]

def pointerTest {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (i : Fin m) (s : Fin r → Bool) (j : Fin m) :
    DecisionTree (Fintype.card (BitIndex m r l N S)) :=
  if j = i then .leaf true else
    treeRead (fun b => Fintype.equivFin _ (pointerIndex i s j b))
      (fun bs => bitTest (Fintype.equivFin _ (flagIndex j (decode bs))) false)

theorem pointerTest_eval {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) (j : Fin m) :
    (pointerTest decode i s j).eval x = true ↔
      (j ≠ i → readInput x (flagIndex j (pointer decode (readInput x) i s j)) = false) := by
  by_cases hji : j = i
  · simp [pointerTest, hji, DecisionTree.eval]
  · rw [pointerTest, if_neg hji, treeRead_eval, bitTest_eval]
    exact ⟨fun h _ => h, fun h => h hji⟩

theorem pointerTest_depth {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (i : Fin m) (s : Fin r → Bool) (j : Fin m) :
    (pointerTest (N := N) (S := S) decode i s j).depth ≤ l + 1 := by
  unfold pointerTest
  split
  · simp [DecisionTree.depth]
  · exact treeRead_depth _ _ (fun _ => (bitTest_depth _ _).le)

def localTest {m r l N S : ℕ} (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (decode : (Fin l → Bool) ≃ Fin m) (i : Fin m) (s : Fin r → Bool) :
    TestIndex m r S → DecisionTree (Fintype.card (BitIndex m r l N S))
  | .inl j => bitTest (Fintype.equivFin _ (flagIndex i j)) true
  | .inr (.inl j) => pointerTest decode i s j
  | .inr (.inr (h, g)) => treeSubst (certificateWire i s h) (V g)

theorem localTest_count (m r S : ℕ) :
    Fintype.card (TestIndex m r S) = 2 * m + r * (S + 2) := by
  simp only [TestIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem localTest_depth {m r l N S : ℕ}
    (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (hV : ∀ g, (V g).depth ≤ 3) (decode : (Fin l → Bool) ≃ Fin m)
    (i : Fin m) (s : Fin r → Bool) (j : TestIndex m r S) :
    (localTest V decode i s j).depth ≤ l + 3 := by
  rcases j with j | (j | ⟨h, g⟩)
  · simp only [localTest, bitTest_depth]
    omega
  · exact (pointerTest_depth _ _ _ _).trans (by omega)
  · exact (treeSubst_depth _ _).trans ((hV g).trans (by omega))

/-- Lemma 2.2: the exact local tests recognize the frozen winner predicate. -/
theorem winsAt_iff_localTests {m r l N S : ℕ}
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (hV : ∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool),
      (P a = some b ∧ y = E a) ↔
        ∀ g, (V g).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true)
    (decode : (Fin l → Bool) ≃ Fin m)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) :
    WinsAt P E decode (readInput x) i s ↔
      ∀ j, (localTest V decode i s j).eval x = true := by
  constructor
  · intro hw j
    rcases j with j | (j | ⟨h, g⟩)
    · exact (bitTest_eval _ _ _).mpr (hw.1 j)
    · exact (pointerTest_eval _ _ _ _ _).mpr (hw.2.2 j)
    · change (treeSubst (certificateWire i s h) (V g)).eval x = true
      rw [treeSubst_eval, certificateWire_eval]
      exact (hV _ _ _).mp (hw.2.1 h) g
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact (bitTest_eval _ _ _).mp (hall (.inl j))
    · intro h
      apply (hV _ _ _).mpr
      intro g
      have hg := hall (.inr (.inr (h, g)))
      change (treeSubst (certificateWire i s h) (V g)).eval x = true at hg
      rwa [treeSubst_eval, certificateWire_eval] at hg
    · intro j
      exact (pointerTest_eval _ _ _ _ _).mp (hall (.inr (.inl j)))

theorem nonwinner_has_failed_test {m r l N S : ℕ}
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (hV : ∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool),
      (P a = some b ∧ y = E a) ↔
        ∀ g, (V g).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true)
    (decode : (Fin l → Bool) ≃ Fin m)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (hn : ¬ ∃ s, WinsAt P E decode (readInput x) i s)
    (s : Fin r → Bool) : ∃ j, (localTest V decode i s j).eval x = false := by
  classical
  have hnot : ¬ ∀ j, (localTest V decode i s j).eval x = true := by
    intro hall
    exact hn ⟨s, (winsAt_iff_localTests P E V hV decode x i s).mpr hall⟩
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  exact ⟨j, Bool.eq_false_iff.mpr hj⟩

end Submission.Lib.QuarticCertificate
