import Mathlib
import ChallengeDeps

set_option linter.unusedVariables false

namespace Submission.Obl.hs304_diagonal_additive_nerve_linearization

open CategoryTheory Opposite

universe u

variable {V : Type u} [AddCommGroup V]

/-- Adjacent arrows of a simplex in the nerve of an additive group. -/
def edges {n : ℕ} (F : ComposableArrows (SingleObj (Multiplicative V)) n) : Fin n → V :=
  fun i => Multiplicative.toAdd (F.map (homOfLE (Fin.castSucc_le_succ i)))

/-- A string of arrows determines a simplex of the one-object nerve. -/
noncomputable def ofEdges {n : ℕ} (x : Fin n → V) :
    ComposableArrows (SingleObj (Multiplicative V)) n :=
  ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star (Multiplicative V))
    (fun i => Multiplicative.ofAdd (x i))

lemma edges_ofEdges {n : ℕ} (x : Fin n → V) : edges (ofEdges x) = x := by
  funext i
  exact congrArg Multiplicative.toAdd
    (ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt)

lemma singleObj_eqToHom {M : Type u} [Monoid M] {x y : SingleObj M} (h : x = y) :
    eqToHom h = (1 : M) := by
  cases h
  rfl

lemma ofEdges_edges {n : ℕ} (F : ComposableArrows (SingleObj (Multiplicative V)) n) :
    ofEdges (edges F) = F := by
  apply ComposableArrows.ext (fun i => Subsingleton.elim _ _)
  intro i hi
  simp only [ofEdges, ComposableArrows.mkOfObjOfMapSucc_map_succ,
    singleObj_eqToHom, SingleObj.comp_as_mul, one_mul, mul_one]
  rfl

/-- Edge coordinates for all simplices, including the unique zero simplex. -/
noncomputable def edgeEquiv (V : Type u) [AddCommGroup V] (n : ℕ) :
    ComposableArrows (SingleObj (Multiplicative V)) n ≃ (Fin n → V) where
  toFun := edges
  invFun := ofEdges
  left_inv := ofEdges_edges
  right_inv := edges_ofEdges

/-- Every arrow is the consecutive sum of its edge coordinates. -/
lemma arrow_sum {n : ℕ} (F : ComposableArrows (SingleObj (Multiplicative V)) n)
    (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    Multiplicative.toAdd (F.map' a b hab hbn) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < b), edges F j := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [F.map'_self a hbn]
      have h : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < a) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [h, Finset.sum_empty]
      rfl
  | succ b hab ih =>
      have hbn' : b ≤ n := by omega
      have hlt : b < n := by omega
      have hs : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < b + 1) =
          insert ⟨b, hlt⟩ (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < b)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hn : (⟨b, hlt⟩ : Fin n) ∉
          Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < b) := by simp
      rw [F.map'_comp a b (b + 1) hab (by omega) hbn]
      change Multiplicative.toAdd (F.map' b (b + 1)) +
          Multiplicative.toAdd (F.map' a b) = _
      rw [hs, Finset.sum_insert hn, ← ih hbn']
      rfl

end Submission.Obl.hs304_diagonal_additive_nerve_linearization
