-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts
import Mathlib.Topology.Homotopy.Contractible

/-!
# Canonical fibre retractions over open simplicial faces

An open target face contracts to any chosen interior point through its
barycentric straight segments. The accepted product coordinates therefore
retract its full inverse image onto the actual fibre.
-/

noncomputable section

namespace Submission.Lib.HS304SimplicialFibreGeometry.SimplicialTrivialization

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A straight segment between two points with the same exact support keeps
that support, including its endpoints. -/
theorem blend_support_eq_of_eq (x y : StdSimplex ℝ J)
    (hxy : x.weights.support = y.weights.support) (t : unitInterval) :
    (blend x y t (unitInterval.nonneg t) (unitInterval.le_one t)).weights.support =
      x.weights.support := by
  apply Finset.Subset.antisymm
  · exact (blend_support_subset x y t _ _).trans (by rw [hxy, Finset.union_self])
  · intro i hi
    apply Finsupp.mem_support_iff.mpr
    have hx : 0 < x.weights i :=
      lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp hi))
    have hy : 0 < y.weights i :=
      lt_of_le_of_ne (y.weights_nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp (hxy ▸ hi)))
    rw [blend_weights]
    apply ne_of_gt
    by_cases ht : (t : ℝ) = 0
    · simpa only [ht, sub_zero, one_mul, zero_mul, add_zero] using hx
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one t)) (x.weights_nonneg i))
        (mul_pos (lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm ht)) hy)

/-- The canonical straight contraction of a relative face interior to any
specified basepoint. -/
def faceContraction {s : Finset J} (b : FaceInterior s) :
    (ContinuousMap.id (FaceInterior s)).Homotopy (ContinuousMap.const _ b) where
  toFun z := ⟨blend z.2.val b.val z.1 (unitInterval.nonneg z.1) (unitInterval.le_one z.1), by
    rw [blend_support_eq_of_eq z.2.val b.val (z.2.property.trans b.property.symm), z.2.property]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_blend (fun z : unitInterval × FaceInterior s => z.2.val)
      (fun _ => b.val) (continuous_subtype_val.comp continuous_snd) continuous_const
      (fun z => z.1) continuous_fst
  map_zero_left x := by
    apply Subtype.ext
    exact blend_zero _ _ (by norm_num) (by norm_num)
  map_one_left x := by
    apply Subtype.ext
    exact blend_one _ _ (by norm_num) (by norm_num)

theorem faceInterior_contractible {s : Finset J} (b : FaceInterior s) :
    ContractibleSpace (FaceInterior s) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨b, ⟨faceContraction b⟩⟩

/-- The projection off a face interior is a homotopy equivalence whose
inverse is the literal inclusion at the selected basepoint. -/
def productFaceHomotopyEquiv (F : Type*) [TopologicalSpace F]
    {s : Finset J} (b : FaceInterior s) :
    ContinuousMap.HomotopyEquiv (F × FaceInterior s) F where
  toFun := ContinuousMap.fst
  invFun := (ContinuousMap.id F).prodMk (ContinuousMap.const _ b)
  left_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id F)).prodMap (faceContraction b).symm⟩
  right_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id F)

/-- The inverse image of a target face retracts onto its actual fibre. -/
def stratumFibreHomotopyEquiv {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    ContinuousMap.HomotopyEquiv (FacePreimage f (realization K) s)
      (FaceFibre f (realization K) b) :=
  (complexFaceTrivialization f K b).toHomotopyEquiv.trans
    (productFaceHomotopyEquiv _ b)

/-- Its inverse really includes the fibre into the target-face inverse image. -/
theorem stratumFibreHomotopyEquiv_inv {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s)
    (x : FaceFibre f (realization K) b) :
    (stratumFibreHomotopyEquiv f K b).invFun x =
      ⟨x.val, x.property.1, by rw [x.property.2, b.property]⟩ := by
  apply Subtype.ext
  change faceReweight f x.val (by rw [x.property.2, b.property]) b = x.val
  have hx : (x.val.map f).weights.support = s := by rw [x.property.2, b.property]
  have hb : (⟨x.val.map f, hx⟩ : FaceInterior s) = b := Subtype.ext x.property.2
  exact (congrArg (faceReweight f x.val hx) hb.symm).trans (faceReweight_map f x.val hx)

end Submission.Lib.HS304SimplicialFibreGeometry.SimplicialTrivialization
