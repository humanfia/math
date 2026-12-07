import Submission.Lib.CurvePicard.Abel
namespace Submission.Lib.CurvePicardDiagonal
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Filter
open Submission.Lib.CurvePicard
noncomputable section
universe u
/-- Equations for an effective Cartier divisor on an integral scheme,
indexed by the point where the local equation was chosen. -/
structure EffectiveEquations (Y : Scheme.{u}) where
  U : Y → Y.Opens
  mem (x : Y) : x ∈ U x
  sectionAt (x : Y) : Γ(Y, U x)
  nonzero (x : Y) : sectionAt x ≠ 0
  overlap (x y : Y) (hy : y ∈ U x) :
    Associated (Y.presheaf.germ (U y) y (mem y) (sectionAt y))
      (Y.presheaf.germ (U x) y hy (sectionAt x))
namespace EffectiveEquations
variable {Y : Scheme.{u}} (E : EffectiveEquations Y)
private def frame (x : Y) : Picard.Families Y := fun y =>
  open Classical in if hy : y ∈ E.U x then (E.overlap x y hy).choose else 1
private theorem germ_mul_frame (x y : Y) (hy : y ∈ E.U x) :
    Y.presheaf.germ _ y (E.mem y) (E.sectionAt y) * (E.frame x y).val =
      Y.presheaf.germ _ y hy (E.sectionAt x) := by
  rw [frame, dite_eq_left hy]
  exact (E.overlap x y hy).choose_spec
variable [IsIntegral Y]
private def equation (x : Y) : Y.functionFieldˣ :=
  have : Nonempty (E.U x) := ⟨_, E.mem x⟩
  Units.mk0 (Y.germToFunctionField _ (E.sectionAt x))
    ((Y.germToFunctionField_injective _).ne (E.nonzero x) |>.trans_eq (map_zero _))
private theorem rational_frame (x y : Y) (hy : y ∈ E.U x) :
    rationalUnit y (E.frame x y) = E.equation x / E.equation y := by
  apply (eq_div_iff_mul_eq'').mpr
  apply Units.ext
  have h := congrArg (algebraMap (Y.presheaf.stalk y) Y.functionField) (E.germ_mul_frame x y hy)
  have : Nonempty (E.U x) := ⟨_, hy⟩
  have : Nonempty (E.U y) := ⟨_, E.mem y⟩
  rw [map_mul, Y.algebraMap_germ_eq_germToFunctionField (E.mem y), Y.algebraMap_germ_eq_germToFunctionField hy] at h
  exact h
private def frames : LocalEquations.equations (Picard.regularAt Y) := by
  refine ⟨E.frame, fun x => ?_⟩
  filter_upwards [(E.U x).isOpen.mem_nhds (E.mem x)] with y hy
  apply regularAt_iff.mpr
  filter_upwards [(E.U x).isOpen.mem_nhds hy, (E.U y).isOpen.mem_nhds (E.mem y)] with z hzx hzy
  simp only [Pi.div_apply, map_div, E.rational_frame _ _ hzx, E.rational_frame _ _ hzy,
    E.rational_frame _ _ (E.mem y), E.rational_frame _ _ hy, div_div_div_cancel_right]
/-- The line class of these effective local equations. -/
def lineClass : Picard.Group Y := QuotientGroup.mk E.frames
variable {Z : Scheme.{u}} [IsIntegral Z] (f : Z ⟶ Y)
private abbrev intoField (z : Z) : Z.presheaf.stalk z →+* Z.functionField :=
  algebraMap (Z.presheaf.stalk z) Z.functionField
/-- The pulled-back local equation regarded as a rational function on Z. -/
def pullEquation (z : Z) : Z.functionField :=
  intoField z
    (f.stalkMap z (Y.presheaf.germ _ _ (E.mem (f z)) (E.sectionAt (f z))))
omit [IsIntegral Y] in
private theorem pullEquation_at_generic (z : Z) :
    let η := genericPoint Z
    let hη := generic_of_eventually (x := z) (((E.U (f z)).isOpen.preimage f.continuous).mem_nhds (E.mem (f z)))
    E.pullEquation f z = intoField η
      (f.stalkMap η (Y.presheaf.germ _ (f η) hη (E.sectionAt (f z)))) := by
  dsimp only
  have : Nonempty (f ⁻¹ᵁ E.U (f z)) := ⟨_, E.mem (f z)⟩
  unfold pullEquation
  rw [f.germ_stalkMap_apply, f.germ_stalkMap_apply]
  let V := f ⁻¹ᵁ E.U (f z)
  have hz : z ∈ V := E.mem (f z)
  let hη : genericPoint Z ∈ V := generic_of_eventually (x := z) (V.isOpen.mem_nhds hz)
  exact (Z.algebraMap_germ_eq_germToFunctionField (U := V) hz _).trans
    (Z.algebraMap_germ_eq_germToFunctionField (U := V) hη _).symm
omit [IsIntegral Y] in
private theorem pull_frame_mul (z : Z) :
    (Cartier.genericValue Z (Picard.pullFamilies f (E.frame (f z)))).val *
      E.pullEquation f (genericPoint Z) = E.pullEquation f z := by
  let η := genericPoint Z
  have hη : f η ∈ E.U (f z) :=
    generic_of_eventually (x := z) (((E.U (f z)).isOpen.preimage f.continuous).mem_nhds (E.mem (f z)))
  have h := congrArg (fun s => intoField η (f.stalkMap η s))
    (E.germ_mul_frame (f z) (f η) hη)
  rw [E.pullEquation_at_generic f z]
  change intoField η (f.stalkMap η (E.frame (f z) (f η)).val) *
    intoField η
      (f.stalkMap η (Y.presheaf.germ _ _ (E.mem (f η)) (E.sectionAt (f η)))) = _
  dsimp only at h
  rw [map_mul, map_mul, mul_comm] at h
  exact h
theorem pull_eq_lineClass [IsLocallyNoetherian Z] [NoetherianSpace Z]
    (hd : ∀ p : CurveDivisors.Point Z, IsDiscreteValuationRing (Z.presheaf.stalk p.val))
    (D : CurveDivisors.Point Z →₀ ℤ) (hη : E.pullEquation f (genericPoint Z) ≠ 0)
    (hD : ∀ p : CurveDivisors.Point Z, Z.ord (E.pullEquation f p.val) p.val = D p) :
    Picard.pull f E.lineClass = CurveDivisors.lineClass hd (.ofAdd D) := by
  apply (Cartier.picardEquiv Z).injective
  change QuotientGroup.mk (LocalEquations.pullEquations id continuous_id (Cartier.genericValue Z) _
      (LocalEquations.pullEquations f f.continuous (Picard.pullFamilies f) _ E.frames)) =
    (Cartier.picardEquiv Z) ((Cartier.picardEquiv Z).symm _)
  rw [MulEquiv.apply_symm_apply, CurveDivisors.mk_eq_iff hd]
  refine ⟨(Units.mk0 _ hη)⁻¹, fun p => ?_⟩
  change Z.ord (Cartier.genericValue Z (Picard.pullFamilies f (E.frame (f p.val)))).val p.val -
    Z.ord _ p.val = Z.ord (E.pullEquation f (genericPoint Z))⁻¹ p.val
  rw [CurveDivisors.ord_equationsOfDivisor, show (Multiplicative.ofAdd D).toAdd = D from rfl, ← hD, ← E.pull_frame_mul f p.val,
    Scheme.ord_mul (Units.ne_zero _) hη, Scheme.ord_inv]
  abel
end EffectiveEquations
end
end Submission.Lib.CurvePicardDiagonal
