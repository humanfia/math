import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertAbel
import Submission.Lib.AbelFiberDegree.DivisorPencil
import Mathlib.LinearAlgebra.Vandermonde
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Module Polynomial
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal Submission.Lib.AbelFiberDegree
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A k : Type u} [CommRing R] [CommRing A] [Field k] [Algebra R A] [Algebra R k]
  {n : ℕ} (a : A) (y : Fin n → (k ⊗[R] A →ₐ[k] k))
abbrev parameterValue (i : Fin n) := y i (1 ⊗ₜ[R] a)
def powerValueBasis (z : Fin n → k) (hz : Function.Injective z) : Basis (Fin n) k (Fin n → k) :=
  (Pi.basisFun k _).map ((Matrix.vandermonde z).toLinearEquiv (Pi.basisFun k _)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)))
theorem powerValueBasis_apply (z : Fin n → k) (hz : Function.Injective z) (i j : Fin n) :
    powerValueBasis z hz i j = z j ^ i.val := by
  rw [powerValueBasis,Basis.map_apply,Matrix.toLinearEquiv_apply,Matrix.toLin_self]
  simp [Finset.sum_apply,Pi.basisFun_apply,Pi.single_apply,Matrix.vandermonde_apply]
def tupleFromA : A →ₐ[R] (Fin n → k) :=
  ((AlgHom.pi y).restrictScalars R).comp Algebra.TensorProduct.includeRight
variable (hy : Function.Injective (parameterValue a y))
def reducedTuplePoint : Point R (powers a n) k :=
  Point.ofBasis (tupleFromA y) (powerValueBasis _ hy) fun j => by
    ext i
    rw [powerValueBasis_apply]
    exact (congrFun (map_pow (tupleFromA y) a j.val) i).symm
theorem reducedTuplePoint_project (x : k ⊗[R] A) :
    (reducedTuplePoint a y hy).project x =
      (powerValueBasis _ hy).equivFun (AlgHom.pi y x) := by
  induction x using TensorProduct.inductionOn with
  | add x w hx hw => simp [hx,hw]
  | tmul t b =>
    change t • (powerValueBasis _ hy).equivFun (tupleFromA y b) = _
    rw [show t ⊗ₜ[R] b = t • ((1 : k) ⊗ₜ[R] b) by
      rw [TensorProduct.smul_tmul', smul_eq_mul,mul_one],map_smul,map_smul]
    rfl
def tupleQuotientEval (i : Fin n) : (reducedTuplePoint a y hy).Quot →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (y i) fun x hx => by
    change (reducedTuplePoint a y hy).project x = 0 at hx
    rw [reducedTuplePoint_project,EmbeddingLike.map_eq_zero_iff] at hx
    exact congrFun hx i
def tupleRoot (i : Fin n) : (reducedTuplePoint a y hy).Root :=
  (reducedTuplePoint a y hy).rootEquiv (tupleQuotientEval a y hy i)
theorem tupleRoot_eval (i : Fin n) : (reducedTuplePoint a y hy).rootEval (tupleRoot a y hy i) = y i := by
  unfold Point.rootEval tupleRoot
  rw [Equiv.symm_apply_apply]
  rfl
variable [IsAlgClosed k]
theorem tupleRoots :
    (reducedTuplePoint a y hy).equation.roots.attach = Finset.univ.val.map (tupleRoot a y hy) := by
  classical
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset _).mpr
    · exact fun z _ => Multiset.mem_attach _ z
    · apply Finset.univ.nodup.map
      exact fun i j h => hy (congrArg Subtype.val h)
  · simp [(reducedTuplePoint a y hy).card_roots]
variable {C : Over (Spec (.of R))} (W : AffineOpen C A)
def AffineOpen.pointInFiber (v : k ⊗[R] A →ₐ[k] k) :
    {p : Spec (.of k) ⟶ pullback C.hom (affineTest R k).hom // p ≫ pullback.snd _ _ = 𝟙 _} :=
  ⟨Spec.map (CommRingCat.ofHom v.toRingHom) ≫ W.intoCurve k,by
    rw [Category.assoc,W.intoCurve_snd,affineToBase,← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext v.comp_algebraMap)⟩
def AffineOpen.curvePointOf (v : k ⊗[R] A →ₐ[k] k) : affineTest R k ⟶ C :=
  (fiberPointEquiv C (affineTest R k).hom).symm (W.pointInFiber v)
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
attribute [local instance] fiberIntegral fiberLocallyNoetherian fiberNoetherian
omit [IsProper C.hom] in
theorem tupleCycle :
    (reducedTuplePoint a y hy).cycle (pullback.snd C.hom (affineTest R k).hom) (W.intoCurve k)
        W.intoCurve_snd =
      (Finsupp.domCongr (M := ℤ) (pointsEquiv C (affineTest R k).hom))
        (OrderedDivisor.ofTuple fun i => W.curvePointOf (y i)) := by
  classical
  let p := reducedTuplePoint a y hy
  let s := pullback.snd C.hom (affineTest R k).hom
  have h (i : Fin n) : p.curvePoint s (W.intoCurve k) W.intoCurve_snd (tupleRoot a y hy i) =
      pointsEquiv C (affineTest R k).hom (W.curvePointOf (y i)) := by
    unfold pointsEquiv AffineOpen.curvePointOf
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
    apply congrArg (geometricCurvePoints s)
    apply Subtype.ext
    change Spec.map _ ≫ _ = Spec.map _ ≫ _
    rw [tupleRoot_eval]
  rw [Point.cycle,tupleRoots]
  simp only [OrderedDivisor.ofTuple,map_sum]
  simp only [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,divisorOf,Multiset.map_map]
  change (∑ i : Fin n, Finsupp.single (p.curvePoint s (W.intoCurve k) W.intoCurve_snd
    (tupleRoot a y hy i)) (1 : ℤ)) = _
  simp_rw [h]
variable [IsNoetherianRing R] [Algebra.FiniteType R A]
theorem reducedTuplePoint_class (hu : (aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (aeval (R := R) a).toRingHom.Flat) :
    W.lineClass hu hf (reducedTuplePoint a y hy) =
      fiberClass C (affineTest R k).hom (.ofAdd (OrderedDivisor.ofTuple fun i => W.curvePointOf (y i))) := by
  let p := reducedTuplePoint a y hy
  let s := pullback.snd C.hom (affineTest R k).hom
  have := W.open_intoCurve (T := k)
  have := p.isClosedImmersion (W.intoCurve k) s W.intoCurve_snd
  exact (p.lineClass_cycle s (W.intoCurve k) W.intoCurve_snd hu (W.isCartier hu hf p)).trans
    (congrArg (fun D => CurveDivisors.lineClass (dvr_curve_point s) (.ofAdd D)) (tupleCycle a y hy W))
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
