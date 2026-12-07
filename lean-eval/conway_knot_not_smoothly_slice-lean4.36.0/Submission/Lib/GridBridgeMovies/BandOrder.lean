import Submission.Lib.GridBridgeMovies.Bands

namespace Submission.Lib.GridBridgeMovies

open Function Equiv Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

/-- The two comparisons are strict and have the same sign. -/
def agree (a b c d : ℝ) : Prop := (a < b ∧ c < d) ∨ (b < a ∧ d < c)

namespace Bands

noncomputable def key (i : ℕ) (x : ℝ) : ℝ :=
  10 * (i : ℝ) + Real.arctan (if Even i then x else -x)

theorem key_separated {i j : ℕ} (h : i < j) (x y : ℝ) : key i x < key j y := by
  unfold key
  have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  linarith [Real.arctan_lt_pi_div_two (if Even i then x else -x),
    Real.neg_pi_div_two_lt_arctan (if Even j then y else -y),Real.pi_lt_four]

theorem key_injective (i : ℕ) : Injective (key i) := by
  intro x y e
  simp only [key,add_right_inj,Real.arctan_injective.eq_iff] at e
  split at e <;> simpa using e

theorem band_of_key_eq {i j : ℕ} {x y : ℝ} (h : key i x = key j y) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((key_separated lt x y).ne h).elim
  · exact eq
  · exact ((key_separated gt y x).ne h.symm).elim

theorem continuous_key (i : ℕ) : Continuous (key i) := by
  unfold key
  split <;> fun_prop

theorem key_lt_even {i : ℕ} (hi : Even i) {a b : ℝ} : key i a < key i b ↔ a < b := by
  simp only [key,ite_eq_left hi,add_lt_add_iff_left,Real.arctan_lt_arctan_iff]

theorem key_lt_odd {i : ℕ} (hi : ¬ Even i) {a b : ℝ} : key i a < key i b ↔ b < a := by
  simp only [key,ite_eq_right hi,add_lt_add_iff_left,Real.arctan_lt_arctan_iff,neg_lt_neg_iff]

theorem reverses (i : ℕ) {a b c d : ℝ} (h : agree a b c d) :
    (key i a < key i b ∧ key (i+1) d < key (i+1) c) ∨
    (key i b < key i a ∧ key (i+1) c < key (i+1) d) := by
  by_cases hi : Even i
  · have hj : ¬ Even (i+1) := fun h => (Nat.even_add_one.mp h) hi
    simpa only [agree,key_lt_even hi,key_lt_odd hj] using h
  · have hj := Nat.even_add_one.mpr hi
    simpa only [agree,key_lt_odd hi,key_lt_even hj,Or.comm] using h

/-- All endpoints of one cap precede all endpoints of the other. Reversing
the order inside the band keeps the two intervals disjoint. -/
def apartCaps (f g : Bool → ℝ) : Prop :=
  (∀ s t, f s < g t) ∨ (∀ s t, g s < f t)

theorem apartCaps_key {f g : Bool → ℝ} (h : apartCaps f g) (i : ℕ) :
    apartCaps (key i ∘ f) (key i ∘ g) := by
  rcases h with h | h <;> by_cases hi : Even i
  · exact .inl fun s t => (key_lt_even hi).mpr (h s t)
  · exact .inr fun s t => (key_lt_odd hi).mpr (h t s)
  · exact .inr fun s t => (key_lt_even hi).mpr (h s t)
  · exact .inl fun s t => (key_lt_odd hi).mpr (h t s)

variable {C R : Type*} (D : Incidence C R) {n : ℕ+}

theorem weak_shared {a b : C} (hne : a ≠ b) (r : R ≃ Fin n.val)
    {s t : Bool} (he : D.markRow s a = D.markRow t b) : D.weakCompatible r a b := by
  rcases eq_or_ne s t with rfl | ne
  · exact (hne ((D.markRow s).injective he)).elim
  · have ht : t = !s := by cases s <;> cases t <;> simp_all
    exact .inr ⟨s, ht ▸ he⟩

theorem weak_apart {a b : C} {f : R → ℝ} {r : R ≃ Fin n.val} (rank : Refines f r)
    (h : apartCaps (fun s => f (D.markRow s a)) (fun t => f (D.markRow t b))) :
    D.weakCompatible r a b := by
  left
  let X := D.x
  let O := D.o
  change noninterleaved (r (X a)).val (r (O a)).val (r (X b)).val (r (O b)).val
  unfold noninterleaved
  rcases h with h | h
  · left
    exact max_lt (lt_min (rank _ _ (h true true)) (rank _ _ (h true false)))
      (lt_min (rank _ _ (h false true)) (rank _ _ (h false false)))
  · right; left
    exact max_lt (lt_min (rank _ _ (h true true)) (rank _ _ (h true false)))
      (lt_min (rank _ _ (h false true)) (rank _ _ (h false false)))

theorem weak_nested {a b : C} {f : R → ℝ} {r : R ≃ Fin n.val} (rank : Refines f r)
    (s t : Bool)
    (aa : f (D.markRow s a) < f (D.markRow (!s) a)) (bb : f (D.markRow t b) < f (D.markRow (!t) b))
    (h : (f (D.markRow s a) < f (D.markRow t b) ∧ f (D.markRow (!t) b) < f (D.markRow (!s) a)) ∨
         (f (D.markRow t b) < f (D.markRow s a) ∧ f (D.markRow (!s) a) < f (D.markRow (!t) b))) :
    D.weakCompatible r a b := by
  left
  have al := rank _ _ aa
  have bl := rank _ _ bb
  rcases h with ⟨hl,hh⟩ | ⟨hl,hh⟩ <;>
    have lo := rank _ _ hl <;> have hi := rank _ _ hh <;>
    cases s <;> cases t <;> unfold Incidence.compatible noninterleaved <;>
    simp only [Incidence.markRow,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,Fin.lt_def] at * <;> omega

end Bands

end Submission.Lib.GridBridgeMovies
