import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PointEvaluation
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PositiveTwist
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.IndexComparison
import Submission.Lib.AbelFiberDegree.DivisorPencil
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors
open Submission.Lib.AbelFiberDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
  {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
  (hd : ∀ x : Point X, IsDiscreteValuationRing (X.presheaf.stalk x.val))
  (D : Point X →₀ ℤ) (x : Point X)
def imposePoint (U : X.Opens) [Nonempty U] :
    overSections p (weilFrames hd (D+Finsupp.single x 1)) U →ₗ[k] overSections p (weilFrames hd D) U :=
  (weilEquiv hd D p U).symm.toLinearMap.comp
    ((pointInclusion p hd D U x).comp (weilEquiv hd _ p U).toLinearMap)
theorem imposePoint_weilMap (U : X.Opens) [Nonempty U] (s : overSections p (weilFrames hd (D+Finsupp.single x 1)) U) :
    weilMap hd D p U (imposePoint p hd D x U s) = weilMap hd _ p U s :=
  congrArg Subtype.val ((weilEquiv hd D p U).apply_symm_apply _)
theorem imposePoint_restrict {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ≤ U)
    (s : overSections p (weilFrames hd (D+Finsupp.single x 1)) U) :
    restrictSections p _ i (imposePoint p hd D x U s) =
      imposePoint p hd D x V (restrictSections p _ i s) := by
  apply (weilEquiv hd D p V).injective
  apply Subtype.ext
  change weilMap hd D p U (imposePoint p hd D x U s) =
    weilMap hd D p V (imposePoint p hd D x V _)
  rw [imposePoint_weilMap,imposePoint_weilMap]
  rfl
variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 p]
open Classical in
theorem imposePoint_index (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    ChartComplex.IndexData (imposePoint p hd D x U) (-(if x.val ∈ U then 1 else 0 : ℤ)) := by
  classical
  obtain ⟨hf,hr⟩ := pointInclusion_cokernel p hd D U x hU
  let j := pointInclusion p hd D U x
  have hj := ChartComplex.indexData_of_injective (f := j) (Submodule.inclusion_injective _)
  have h := (ChartComplex.indexData_equiv (weilEquiv hd D p U).symm).comp
    (hj.comp (ChartComplex.indexData_equiv (weilEquiv hd (D + Finsupp.single x 1) p U)))
  by_cases hx : x.val ∈ U <;> simpa [imposePoint,j,hr,hx] using h
variable {p} (C : PencilCover p)
def weilEuler : ℤ := (differential C (weilFrames hd D)).index
theorem euler_add_point : weilEuler hd (D + Finsupp.single x 1) C = weilEuler hd D C - 1 := by
  classical
  let U := C.l.U
  let V := C.r.U
  let Z := U ⊓ V
  have : Nonempty Z := overlap_nonempty C
  have : Nonempty U := Nonempty.map (fun y : Z => (⟨y.val,y.prop.1⟩ : U)) ‹_›
  have : Nonempty V := Nonempty.map (fun y : Z => (⟨y.val,y.prop.2⟩ : V)) ‹_›
  let j (O : X.Opens) [Nonempty O] := imposePoint p hd D x O
  let u := (j U).prodMap (j V)
  let d := differential C (weilFrames hd D)
  let d' := differential C (weilFrames hd (D + Finsupp.single x 1))
  have sq : d.comp u = (j Z).comp d' := by
    apply LinearMap.ext
    intro s
    change restrictSections p _ inf_le_left (j U s.1) + -restrictSections p _ inf_le_right (j V s.2) =
      j Z (restrictSections p _ inf_le_left s.1 + -restrictSections p _ inf_le_right s.2)
    rw [map_add,map_neg,imposePoint_restrict,imposePoint_restrict]
  have hi := ChartComplex.index_square (differential_finiteModel C _).indexData
    (differential_finiteModel C _).indexData
    ((imposePoint_index p hd D x U C.l.affine).prodMap (imposePoint_index p hd D x V C.r.affine))
    (imposePoint_index p hd D x Z (by change IsAffineOpen (C.l.U ⊓ C.r.U); rw [C.left_basic]; exact C.l.affine.basicOpen _)) sq
  have hcov : x.val ∈ U ∨ x.val ∈ V := C.cover.ge (Set.mem_univ _)
  change d'.index = d.index - 1
  change d'.index = d.index + _ - _ at hi
  rcases hcov with hU|hV
  · by_cases hV : x.val ∈ V <;> simp [Z,hU,hV] at hi <;> omega
  · by_cases hU : x.val ∈ U <;> simp [Z,hU,hV] at hi <;> omega
theorem euler_add_multiple_point (a : ℤ) :
    weilEuler hd (D + Finsupp.single x a) C = weilEuler hd D C - a := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n h =>
    rw [Finsupp.single_add,← add_assoc,euler_add_point,h]
    omega
  | pred n h =>
    have hc := euler_add_point hd (D + Finsupp.single x (-(n : ℤ)-1)) x C
    rw [add_assoc,← Finsupp.single_add,sub_add_cancel,h] at hc
    omega
theorem euler_degree :
    weilEuler hd D C = weilEuler hd 0 C - OrderedDivisor.degree D := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add x a D _ _ ih =>
    rw [add_comm (Finsupp.single x a),euler_add_multiple_point,ih,map_add]
    simp [OrderedDivisor.degree]
    omega
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X] in
include C in
theorem finite_global_sections (e : Frames X) : Module.Finite k (overSections p e ⊤) := by
  have := (differential_finiteModel C e).indexData.kernel
  exact Module.Finite.equiv (kernelEquiv C e).symm
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] in
include C in
theorem finite_global_weil : Module.Finite k (weilSpace hd D p ⊤) := by
  have := finite_global_sections C (weilFrames hd D)
  exact Module.Finite.equiv (weilEquiv hd D p ⊤)
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] in
theorem euler_le_sections : weilEuler hd D C ≤ Module.finrank k (weilSpace hd D p ⊤) := by
  let d := differential C (weilFrames hd D)
  change d.index ≤ _
  rw [LinearMap.index_eq_finrank_sub,← (kernelEquiv C (weilFrames hd D)).finrank_eq,(weilEquiv hd D p ⊤).finrank_eq]
  omega
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] in
theorem good_iff_euler (m : ℕ) : Good C (weilFrames hd D) m ↔
    Module.finrank k (weilSpace hd D p ⊤) = m ∧ weilEuler hd D C = m := by
  let e := weilFrames hd D
  let d := differential C e
  have := (differential_finiteModel C e).cokernel_finite
  have he : weilEuler hd D C = (Module.finrank k (weilSpace hd D p ⊤) : ℤ) -
      Module.finrank k (_ ⧸ d.range) := by
    change d.index = _
    rw [LinearMap.index_eq_finrank_sub,← (kernelEquiv C e).finrank_eq,(weilEquiv hd D p ⊤).finrank_eq]
  change (Function.Surjective d ∧ Module.finrank k (overSections p e ⊤) = m) ↔ _
  rw [ChartComplex.surjective_iff_cokernel,← Module.finrank_zero_iff (R := k),(weilEquiv hd D p ⊤).finrank_eq,he]
  omega
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
