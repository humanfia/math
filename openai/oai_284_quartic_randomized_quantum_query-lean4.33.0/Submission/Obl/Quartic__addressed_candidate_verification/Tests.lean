import Mathlib
import Submission.Lib.QuarticCertificate

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity Submission.Lib.QuarticCertificate

/-- The input seen by one universal conjunction recognizer. The proposed answer
bits are separate inputs, so the recognizer is independent of the address. -/
abbrev ViewIndex (m r l N S : ℕ) :=
  Fin m ⊕ ((Fin m × Fin l) ⊕ ((Fin m × Fin m) ⊕
    ((Fin r × Fin N) ⊕ ((Fin r × Fin S) ⊕ Fin r))))

/-- Route a virtual bit to a real input bit or a known proposed answer.
The self-pointer has the constant value false. -/
def viewWire {m r l N S : ℕ} (i : Fin m) (s : Fin r → Bool) :
    ViewIndex m r l N S → Fin (Fintype.card (BitIndex m r l N S)) ⊕ Bool
  | .inl j => .inl (Fintype.equivFin _ (flagIndex i j))
  | .inr (.inl (j, b)) => .inl (Fintype.equivFin _ (pointerIndex i s j b))
  | .inr (.inr (.inl (j, k))) =>
      if j = i then .inr false else .inl (Fintype.equivFin _ (flagIndex j k))
  | .inr (.inr (.inr (.inl (h, j)))) =>
      .inl (Fintype.equivFin _ (inputIndex i h j))
  | .inr (.inr (.inr (.inr (.inl (h, g))))) =>
      .inl (Fintype.equivFin _ (transcriptIndex i s h g))
  | .inr (.inr (.inr (.inr (.inr h)))) => .inr (s h)

def viewInput {m r l N S : ℕ}
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) :
    Fin (Fintype.card (ViewIndex m r l N S)) → Bool :=
  fun j => (viewWire i s ((Fintype.equivFin _).symm j)).elim x id

theorem viewInput_apply {m r l N S : ℕ}
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) (j : ViewIndex m r l N S) :
    viewInput x i s (Fintype.equivFin _ j) = (viewWire i s j).elim x id := by
  simp [viewInput]

def viewCertificateWire {m r l N S : ℕ} (h : Fin r) :
    Fin (N + S + 1) → Fin (Fintype.card (ViewIndex m r l N S)) ⊕ Bool :=
  Fin.addCases
    (Fin.addCases
      (fun j => .inl (Fintype.equivFin _ (.inr (.inr (.inr (.inl (h, j)))))))
      (fun g => .inl (Fintype.equivFin _ (.inr (.inr (.inr (.inr (.inl (h, g)))))))))
    (fun _ => .inl (Fintype.equivFin _ (.inr (.inr (.inr (.inr (.inr h)))))))

theorem viewCertificateWire_eval {m r l N S : ℕ}
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) (h : Fin r) :
    (fun j => (viewCertificateWire h j).elim (viewInput x i s) id) =
      (fun j => (certificateWire i s h j).elim x id) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a
      simp [viewCertificateWire, certificateWire, viewInput_apply, viewWire]
    · intro g
      simp [viewCertificateWire, certificateWire, viewInput_apply, viewWire]
  · intro b
    simp [viewCertificateWire, certificateWire, viewInput_apply, viewWire]

/-- A fixed family of tests, shared by every column and every proposed address. -/
def viewTest {m r l N S : ℕ} (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (decode : (Fin l → Bool) ≃ Fin m) :
    TestIndex m r S → DecisionTree (Fintype.card (ViewIndex m r l N S))
  | .inl j => bitTest (Fintype.equivFin _ (.inl j)) true
  | .inr (.inl j) =>
      treeRead (fun b => Fintype.equivFin _ (.inr (.inl (j, b))))
        (fun bs => bitTest (Fintype.equivFin _ (.inr (.inr (.inl (j, decode bs))))) false)
  | .inr (.inr (h, g)) => treeSubst (viewCertificateWire h) (V g)

theorem viewTest_depth {m r l N S : ℕ}
    (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (hV : ∀ g, (V g).depth ≤ 3) (decode : (Fin l → Bool) ≃ Fin m)
    (j : TestIndex m r S) : (viewTest V decode j).depth ≤ l + 3 := by
  rcases j with j | (j | ⟨h, g⟩)
  · simp only [viewTest, bitTest_depth]
    omega
  · exact (treeRead_depth _ _ (fun _ => (bitTest_depth _ _).le)).trans (by omega)
  · exact (treeSubst_depth _ _).trans ((hV g).trans (by omega))

theorem viewTest_eval {m r l N S : ℕ}
    (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (decode : (Fin l → Bool) ≃ Fin m)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) (j : TestIndex m r S) :
    (viewTest V decode j).eval (viewInput x i s) = true ↔
      (localTest V decode i s j).eval x = true := by
  rcases j with j | (j | ⟨h, g⟩)
  · simp [viewTest, localTest, bitTest_eval, viewInput_apply, viewWire, readInput]
  · simp only [viewTest, localTest, treeRead_eval, bitTest_eval, pointerTest_eval]
    simp only [viewInput_apply, viewWire, Sum.elim_inl]
    by_cases hji : j = i
    · simp [viewWire, hji]
    · simp [viewWire, hji, pointer, readInput]
  · simp only [viewTest, localTest, treeSubst_eval, viewCertificateWire_eval]

theorem winsAt_iff_viewTests {m r l N S : ℕ}
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (hV : ∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool),
      (P a = some b ∧ y = E a) ↔
        ∀ g, (V g).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true)
    (decode : (Fin l → Bool) ≃ Fin m)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) :
    WinsAt P E decode (readInput x) i s ↔
      ∀ j, (viewTest V decode j).eval (viewInput x i s) = true := by
  rw [winsAt_iff_localTests P E V hV decode x i s]
  exact forall_congr' (fun j => (viewTest_eval V decode x i s j).symm)

end Submission.Obl.Quartic__addressed_candidate_verification
