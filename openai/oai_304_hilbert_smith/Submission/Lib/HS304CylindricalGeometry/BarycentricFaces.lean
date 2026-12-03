-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.CoefficientModels
import Submission.Lib.HS304SimplicialLocalProducts.SimplexCombinations

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

noncomputable section

namespace BarycentricFaces

abbrev Face (n : ℕ) := {s : Finset (Fin n) // s.Nonempty}

variable {n : ℕ}

def center (s : Face n) : StdSimplex ℝ (Fin n) :=
  StdSimplex.subBarycenter s.val s.property

theorem center_weights (s : Face n) (i : Fin n) :
    (center s).weights i = if i ∈ s.val then (s.val.card : ℝ)⁻¹ else 0 := by
  classical
  simp [center, StdSimplex.weights_subBarycenter, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply]

theorem center_support (s : Face n) : (center s).weights.support = s.val :=
  support_subBarycenter s.val s.property

def complex (K : PreAbstractSimplicialComplex (Fin n)) :
    PreAbstractSimplicialComplex (Face n) where
  faces := {S | S.Nonempty ∧ (∀ s ∈ S, s.val ∈ K.faces) ∧
    IsChain (· ≤ ·) (S : Set (Face n))}
  isRelLowerSet_faces := by
    intro S hS
    refine ⟨hS.1, ?_⟩
    intro T hTS hT
    exact ⟨hT, fun s hs => hS.2.1 s (hTS hs), hS.2.2.mono hTS⟩

/-- A finite chain of nonempty faces has a largest face. -/
theorem exists_largest (S : Finset (Face n)) (hS : S.Nonempty)
    (hchain : IsChain (· ≤ ·) (S : Set (Face n))) :
    ∃ s ∈ S, ∀ t ∈ S, t.val ⊆ s.val := by
  classical
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image (fun s => s.val.card) hS
  refine ⟨s, hs, ?_⟩
  intro t ht
  rcases hchain.total ht hs with hts | hst
  · exact hts
  · exact Finset.subset_of_eq (Finset.eq_of_subset_of_card_le hst (hmax t ht)).symm

theorem union_eq_largest (S : Finset (Face n)) (hS : S.Nonempty)
    (hchain : IsChain (· ≤ ·) (S : Set (Face n))) :
    ∃ s ∈ S, S.biUnion Subtype.val = s.val := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_largest S hS hchain
  refine ⟨s, hs, Finset.Subset.antisymm ?_ ?_⟩
  · intro i hi
    obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.mp hi
    exact hmax t ht hit
  · intro i hi
    exact Finset.mem_biUnion.mpr ⟨s, hs, hi⟩

/-- The largest face in a finite chain contains a vertex outside every
smaller face of that chain. -/
theorem exclusive_vertex (S : Finset (Face n))
    (hchain : IsChain (· ≤ ·) (S : Set (Face n)))
    (s : Face n) (_hs : s ∈ S) (hmax : ∀ t ∈ S, t.val ⊆ s.val) :
    ∃ i ∈ s.val, ∀ t ∈ S, t ≠ s → i ∉ t.val := by
  classical
  by_cases hE : (S.erase s).Nonempty
  · obtain ⟨t, ht, hmaxt⟩ := exists_largest (S.erase s) hE
      (hchain.mono (Finset.erase_subset _ _))
    have hst : ¬s.val ⊆ t.val := by
      intro hst
      have heq : s = t :=
        Subtype.ext (Finset.Subset.antisymm hst (hmax t (Finset.mem_erase.mp ht).2))
      exact (Finset.mem_erase.mp ht).1 heq.symm
    obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hst
    refine ⟨i, his, ?_⟩
    intro u hu hus hiu
    exact hit (hmaxt u (Finset.mem_erase.mpr ⟨hus, hu⟩) hiu)
  · obtain ⟨i, hi⟩ := s.property
    refine ⟨i, hi, ?_⟩
    intro t ht hts
    exact (hE ⟨t, Finset.mem_erase.mpr ⟨hts, ht⟩⟩).elim

def evaluate (w : StdSimplex ℝ (Face n)) : StdSimplex ℝ (Fin n) :=
  weightedSum w center

theorem evaluate_weights (w : StdSimplex ℝ (Face n)) (i : Fin n) :
    (evaluate w).weights i = ∑ s : Face n, w.weights s * (center s).weights i := rfl

theorem evaluate_lower_bound (w : StdSimplex ℝ (Face n)) (s : Face n)
    (i : Fin n) (hi : i ∈ s.val) :
    w.weights s * (s.val.card : ℝ)⁻¹ ≤ (evaluate w).weights i := by
  rw [evaluate_weights]
  have hh := Finset.single_le_sum
    (s := Finset.univ) (f := fun a : Face n => w.weights a * (center a).weights i)
    (fun a _ => mul_nonneg (w.weights_nonneg a) ((center a).weights_nonneg i))
    (Finset.mem_univ s)
  simpa only [center_weights, hi, ite_true] using hh

theorem evaluate_at_exclusive_vertex (w : StdSimplex ℝ (Face n))
    (hchain : IsChain (· ≤ ·) (w.weights.support : Set (Face n)))
    (s : Face n) (hs : s ∈ w.weights.support)
    (hmax : ∀ t ∈ w.weights.support, t.val ⊆ s.val) :
    ∃ i ∈ s.val, (evaluate w).weights i = w.weights s * (s.val.card : ℝ)⁻¹ := by
  classical
  obtain ⟨i, hi, hiex⟩ := exclusive_vertex w.weights.support hchain s hs hmax
  refine ⟨i, hi, ?_⟩
  rw [evaluate_weights, Finset.sum_eq_single s]
  · simp only [center_weights, hi, ite_true]
  · intro t ht hts
    by_cases htw : t ∈ w.weights.support
    · simp [center_weights, hiex t htw hts]
    · simp [Finsupp.notMem_support_iff.mp htw]
  · simp

/-- The coefficient of the largest face is determined by the image point:
it is the least positive coordinate times the number of face vertices. -/
theorem largest_coefficient_eq (x y : StdSimplex ℝ (Face n))
    (hx : IsChain (· ≤ ·) (x.weights.support : Set (Face n)))
    (hy : IsChain (· ≤ ·) (y.weights.support : Set (Face n)))
    (s : Face n) (hsx : s ∈ x.weights.support) (hsy : s ∈ y.weights.support)
    (hmaxx : ∀ t ∈ x.weights.support, t.val ⊆ s.val)
    (hmaxy : ∀ t ∈ y.weights.support, t.val ⊆ s.val)
    (he : evaluate x = evaluate y) : x.weights s = y.weights s := by
  obtain ⟨i, hi, hix⟩ := evaluate_at_exclusive_vertex x hx s hsx hmaxx
  obtain ⟨j, hj, hjy⟩ := evaluate_at_exclusive_vertex y hy s hsy hmaxy
  have hli := evaluate_lower_bound y s i hi
  have hlj := evaluate_lower_bound x s j hj
  have hei := congrArg (fun w : StdSimplex ℝ (Fin n) => w.weights i) he
  have hej := congrArg (fun w : StdSimplex ℝ (Fin n) => w.weights j) he
  have hprod : x.weights s * (s.val.card : ℝ)⁻¹ =
      y.weights s * (s.val.card : ℝ)⁻¹ := by linarith
  exact mul_right_cancel₀ (inv_ne_zero (by exact_mod_cast s.property.card_pos.ne')) hprod

theorem evaluate_support (w : StdSimplex ℝ (Face n)) :
    (evaluate w).weights.support = w.weights.support.biUnion Subtype.val := by
  classical
  apply Finset.Subset.antisymm
  · simpa only [evaluate, center_support] using weightedSum_support_subset w center
  · intro i hi
    obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hi
    have hwp : 0 < w.weights s :=
      lt_of_le_of_ne (w.weights_nonneg s) (Ne.symm (Finsupp.mem_support_iff.mp hs))
    have hcp : 0 < (center s).weights i := by
      simp only [center_weights, his, ite_true]
      exact inv_pos.mpr (Nat.cast_pos.mpr s.property.card_pos)
    have hle : w.weights s * (center s).weights i ≤
        ∑ a : Face n, w.weights a * (center a).weights i :=
      Finset.single_le_sum (fun a _ =>
        mul_nonneg (w.weights_nonneg a) ((center a).weights_nonneg i))
        (Finset.mem_univ s)
    exact Finsupp.mem_support_iff.mpr (ne_of_gt ((mul_pos hwp hcp).trans_le hle))

theorem evaluate_mem (K : PreAbstractSimplicialComplex (Fin n))
    (w : StdSimplex ℝ (Face n)) (hw : w ∈ realization (complex K)) :
    evaluate w ∈ realization K := by
  obtain ⟨s, hs, heq⟩ := union_eq_largest w.weights.support hw.1 hw.2.2
  change (evaluate w).weights.support ∈ K.faces
  rw [evaluate_support, heq]
  exact hw.2.1 s hs

def map (K : PreAbstractSimplicialComplex (Fin n)) :
    C(realization (complex K), realization K) where
  toFun w := ⟨evaluate w.val, evaluate_mem K w.val w.property⟩
  continuous_toFun :=
    (continuous_weightedSum Subtype.val continuous_subtype_val center).subtype_mk _

end BarycentricFaces

end

end Submission.Lib.HS304CylindricalGeometry
