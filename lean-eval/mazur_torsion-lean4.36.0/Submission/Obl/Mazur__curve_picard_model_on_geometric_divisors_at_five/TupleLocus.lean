import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FamilyLocus
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialDivisors
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FiberPullback
import Submission.Lib.AbelDegreeSpecialization.TupleGeometry
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleLocus
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.AbelDegreeSpecialization Submission.Lib.AbelFiberDegree
open HilbertChart FrameSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R] (C : Over (Spec (.of R)))
  [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
  (P : PencilCover C.hom) (d : Picard.Group (C ⊗ C).left) (hd : IsPointClass C d)
def dualFamily (n : ℕ) : Picard.Group (C ⊗ tuple C n).left :=
  (∏ i : Fin n, Picard.pull (C ◁ coordinate C i).left d)⁻¹
variable (k : Type u) [Field k] [Algebra R k]
abbrev t : Spec (.of k) ⟶ Spec (.of R) := (affineTest R k).hom
abbrev curve := (Over.pullback (t (R := R) k)).obj C
attribute [local instance] PicardBaseChange.pbIntegral PicardBaseChange.pbSmooth PicardBaseChange.pbProper
def geometricTuple {n : ℕ} (v : Fin n → (affineTest R k ⟶ C)) : 𝟙_ _ ⟶ tuple (curve C k) n :=
  Pi.lift fun i => Over.homMk (fiberPointEquiv C (t k) (v i)).val (fiberPointEquiv C (t k) (v i)).prop
def baseCoord {n : ℕ} (i : Fin n) : (Over.map (t k)).obj (tuple (curve C k) n) ⟶ C :=
  Over.homMk ((coordinate (curve C k) i).left ≫ pullback.fst C.hom (t k)) (by
    rw [Category.assoc,pullback.condition,← Category.assoc]
    change ((coordinate (curve C k) i).left ≫ (curve C k).hom) ≫ _ = _
    rw [(coordinate (curve C k) i).w]
    rfl)
def toBase (n : ℕ) : (Over.map (t k)).obj (tuple (curve C k) n) ⟶ tuple C n :=
  Pi.lift (baseCoord C k)
def overBasePoint {T : Over (Spec (.of k))} (a : 𝟙_ _ ⟶ T) : affineTest R k ⟶ (Over.map (t k)).obj T :=
  Over.homMk a.left (by change a.left ≫ T.hom ≫ _ = _; rw [← Category.assoc,a.w]; exact Category.id_comp _)
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] in
theorem geometricTuple_toBase {n : ℕ} (v : Fin n → (affineTest R k ⟶ C)) :
    overBasePoint k (geometricTuple C k v) ≫ toBase C k n = Pi.lift v := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,Pi.lift_comp_π,toBase,Pi.lift_comp_π]
  apply Over.OverMorphism.ext
  change (geometricTuple C k v).left ≫ (coordinate (curve C k) i).left ≫ _ = _
  rw [← Category.assoc,← Over.comp_left]
  have h : geometricTuple C k v ≫ coordinate _ i = _ := Pi.lift_comp_π _ i
  rw [h]
  exact pullback.lift_fst ..
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] in
theorem geometricTuple_surjective (n : ℕ) : Function.Surjective (geometricTuple C k (n := n)) := by
  intro q
  let v (i : Fin n) := (fiberPointEquiv C (t k)).symm
    ⟨(q ≫ coordinate _ i).left,(q ≫ coordinate _ i).w⟩
  refine ⟨v,Pi.hom_ext _ _ fun i => ?_⟩
  rw [geometricTuple,Pi.lift_comp_π]
  exact Over.OverMorphism.ext (congrArg Subtype.val ((fiberPointEquiv C (t k)).apply_symm_apply _))
variable [IsAlgClosed k]
local instance curveIntegral : IsIntegral (curve C k).left := fiberIntegral C (t k)
local instance curveLocallyNoeth : IsLocallyNoetherian (curve C k).left := fiberLocallyNoetherian C (t k)
local instance curveNoeth : AlgebraicGeometry.IsNoetherian (curve C k).left := fiberNoetherian C (t k)
attribute [local instance] fiberIntegral fiberLocallyNoetherian fiberNoetherian
include hd in
theorem dualFamily_at {n : ℕ} (v : Fin n → (affineTest R k ⟶ C)) :
    Picard.pull (C ◁ Pi.lift v).left (dualFamily C d n) =
      (fiberClass C (t k) (.ofAdd (OrderedDivisor.ofTuple v)))⁻¹ := by
  simp only [dualFamily,map_inv,OrderedDivisor.ofTuple,map_prod,ofAdd_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp]
  exact (show Pi.lift v ≫ coordinate C i = v i from Pi.lift_comp_π _ i) ▸ hd k (t k) (v i)
theorem dual_tuple_class {n : ℕ} (v : Fin n → (affineTest R k ⟶ C)) :
    (fiberClass C (t k) (.ofAdd (OrderedDivisor.ofTuple v)))⁻¹ =
      CurveDivisors.lineClass (dvr_curve_point (curve C k).hom)
        (.ofAdd (-OrderedDivisor.ofTuple (fun i => pointsEquiv C (t k) (v i)))) := by
  rw [← map_inv]
  change CurveDivisors.lineClass _ (.ofAdd ((Finsupp.domCongr (M := ℤ) _) (-OrderedDivisor.ofTuple v))) = _
  rw [map_neg]
  congr 3
  simp only [OrderedDivisor.ofTuple,map_sum]
  simp [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
def goodOpen (n : ℕ) : (tuple (curve C k) n).left.Opens :=
  (toBase C k n).left ⁻¹ᵁ familyNonspecial P (tuple C n) (dualFamily C d n) 1
include hd in
theorem goodOpen_spec {n : ℕ} (v : Fin n → (affineTest R k ⟶ C)) :
    (geometricTuple C k v).left (IsLocalRing.closedPoint k) ∈ goodOpen C P d k n ↔
      classGood (pencilOn P k) (fiberClass C (t k) (.ofAdd (OrderedDivisor.ofTuple v)))⁻¹ 1 := by
  have eq := congrArg (fun f : affineTest R k ⟶ tuple C n => f.left (IsLocalRing.closedPoint k)) (geometricTuple_toBase C k v)
  change (toBase C k n).left ((geometricTuple C k v).left (IsLocalRing.closedPoint k)) ∈ familyNonspecial P (tuple C n) (dualFamily C d n) 1 ↔ _
  rw [show (toBase C k n).left ((geometricTuple C k v).left (IsLocalRing.closedPoint k)) =
    (Pi.lift v).left (IsLocalRing.closedPoint k) from eq,familyNonspecial_spec]
  change classGood _ (Picard.pull _ _) 1 ↔ _
  rw [dualFamily_at C d hd]
include hd in
theorem exists_goodOpen : ∃ n : ℕ, Nonempty (goodOpen C P d k n) := by
  let X := curve C k
  have : IsIntegral X.left := fiberIntegral C (t k)
  have : IsLocallyNoetherian X.left := fiberLocallyNoetherian C (t k)
  have : AlgebraicGeometry.IsNoetherian X.left := fiberNoetherian C (t k)
  let H := dvr_curve_point X.hom
  obtain ⟨n,hn⟩ := exists_nonspecial_tuples H (pencilOn P k)
  obtain ⟨v,hv⟩ := hn 0 (map_zero _)
  let u (i : Fin n) := (pointsEquiv C (t k)).symm (v i)
  refine ⟨n,⟨(geometricTuple C k u).left (IsLocalRing.closedPoint k),(goodOpen_spec C P d hd k u).mpr ?_⟩⟩
  rw [dual_tuple_class C k u]
  have h : (fun i => pointsEquiv C (t k) (u i)) = v := funext fun _ => Equiv.apply_symm_apply _ _
  rw [h,← weilFrames_class,classGood_mk]
  simpa only [zero_sub] using hv
include hd in
/-- A nonspecial geometric divisor can be chosen in every nonempty open
of the ordered power of the geometric fiber. -/
theorem dense_good_tuples :
    ∃ n : ℕ, ∀ (U : (tuple (curve C k) n).left.Opens), Nonempty U →
      ∃ v : Fin n → (affineTest R k ⟶ C),
        (geometricTuple C k v).left (IsLocalRing.closedPoint k) ∈ U ∧
        classGood (pencilOn P k) (fiberClass C (t k) (.ofAdd (OrderedDivisor.ofTuple v)))⁻¹ 1 := by
  obtain ⟨n,hn⟩ := exists_goodOpen C P d hd k
  let X := curve C k
  let T := tuple X n
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsIntegral T.left := tuple_integral X n
  have : LocallyOfFiniteType T.hom := tuple_property X (@LocallyOfFiniteType) inferInstance n
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  refine ⟨n,fun U hU => ?_⟩
  let O := goodOpen C P d k n
  have hO : (U.1 ∩ O.1).Nonempty := nonempty_preirreducible_inter U.isOpen O.isOpen
    (Set.nonempty_coe_sort.mp hU) (Set.nonempty_coe_sort.mp hn)
  obtain ⟨x,hx,hclosed⟩ := nonempty_inter_closedPoints hO (U.isOpen.inter O.isOpen).isLocallyClosed
  let z : 𝟙_ _ ⟶ T := Over.homMk (pointOfClosedPoint T.hom x hclosed) (pointOfClosedPoint_comp ..)
  obtain ⟨v,hv⟩ := geometricTuple_surjective C k n z
  have eq : (geometricTuple C k v).left (IsLocalRing.closedPoint k) = x := by
    rw [hv]
    exact pointOfClosedPoint_apply ..
  exact ⟨v,eq ▸ hx.1,(goodOpen_spec C P d hd k v).mp (eq ▸ hx.2)⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleLocus
