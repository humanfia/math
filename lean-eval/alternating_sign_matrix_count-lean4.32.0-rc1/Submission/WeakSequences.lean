import Submission.RightRefinement
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card

namespace Submission.Helpers

/-- Weakly increasing words of length `m` on the alphabet `Fin N`. -/
def WeakSequence (N m : ℕ) :=
  { f : Fin m → Fin N // Monotone f }

instance instFiniteWeakSequence (N m : ℕ) : Finite (WeakSequence N m) :=
  Finite.of_injective (fun f => f.1) Subtype.val_injective

noncomputable instance instFintypeWeakSequence (N m : ℕ) :
    Fintype (WeakSequence N m) :=
  Fintype.ofFinite _

def weakSequenceMultiset {N m : ℕ} (f : WeakSequence N m) :
    Sym (Fin N) m :=
  ⟨(List.ofFn f.1 : List (Fin N)), by simp⟩

noncomputable def sortedSymValues {N m : ℕ} (s : Sym (Fin N) m) :
    Fin m → Fin N :=
  fun i =>
    (Multiset.sort s.1).get
      ⟨i.1, by simp [Multiset.length_sort]⟩

lemma sortedSymValues_monotone {N m : ℕ} (s : Sym (Fin N) m) :
    Monotone (sortedSymValues s) := by
  intro i j hij
  exact
    (List.sortedLE_iff_pairwise.mpr
      (Multiset.pairwise_sort s.1 (· ≤ ·))).monotone_get hij

noncomputable def symWeakSequence {N m : ℕ} (s : Sym (Fin N) m) :
    WeakSequence N m :=
  ⟨sortedSymValues s, sortedSymValues_monotone s⟩

lemma sort_weakSequenceMultiset {N m : ℕ} (f : WeakSequence N m) :
    Multiset.sort (weakSequenceMultiset f).1 =
      List.ofFn f.1 := by
  change
    List.mergeSort (List.ofFn f.1) (· ≤ ·) =
      List.ofFn f.1
  apply List.mergeSort_eq_self
  exact (List.sortedLE_ofFn_iff.mpr f.property).pairwise

@[simp]
lemma weakSequenceMultiset_symWeakSequence {N m : ℕ}
    (s : Sym (Fin N) m) :
    weakSequenceMultiset (symWeakSequence s) = s := by
  apply Subtype.ext
  change
    (List.ofFn (sortedSymValues s) : List (Fin N)) =
      s.1
  rw [← Multiset.sort_eq s.1 (· ≤ ·)]
  apply congrArg (fun l : List (Fin N) => (l : Multiset (Fin N)))
  apply List.ext_get
  · simp [Multiset.length_sort]
  · intro i hi₁ hi₂
    simp [sortedSymValues]

lemma weakSequenceMultiset_injective {N m : ℕ} :
    Function.Injective
      (weakSequenceMultiset : WeakSequence N m → Sym (Fin N) m) := by
  intro f g hfg
  apply Subtype.ext
  apply List.ofFn_injective
  apply List.Perm.eq_of_sortedLE
      (List.sortedLE_ofFn_iff.mpr f.property)
      (List.sortedLE_ofFn_iff.mpr g.property)
  apply Multiset.coe_eq_coe.mp
  exact congrArg Subtype.val hfg

@[simp]
lemma symWeakSequence_weakSequenceMultiset {N m : ℕ}
    (f : WeakSequence N m) :
    symWeakSequence (weakSequenceMultiset f) = f := by
  apply weakSequenceMultiset_injective
  rw [weakSequenceMultiset_symWeakSequence]

noncomputable def weakSequenceSymEquiv (N m : ℕ) :
    WeakSequence N m ≃ Sym (Fin N) m where
  toFun := weakSequenceMultiset
  invFun := symWeakSequence
  left_inv := symWeakSequence_weakSequenceMultiset
  right_inv := weakSequenceMultiset_symWeakSequence

lemma card_weakSequence (N m : ℕ) :
    Fintype.card (WeakSequence N m) = Nat.multichoose N m := by
  calc
    Fintype.card (WeakSequence N m) =
        Fintype.card (Sym (Fin N) m) :=
      Fintype.card_congr (weakSequenceSymEquiv N m)
    _ = Nat.multichoose N m :=
      Sym.card_sym_fin_eq_multichoose N m

end Submission.Helpers
