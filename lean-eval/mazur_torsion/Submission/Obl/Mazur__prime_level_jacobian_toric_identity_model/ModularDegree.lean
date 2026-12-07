import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ModularCondition
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.EulerNeighborhood
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve.ModularPencil
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.FiniteProjectiveLineFiber Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__hecke_field_factor_rational_point_height
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction (scalarMap)
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
open CurveEuler FrameSections HilbertChart NodalCurve PicardBaseChange
noncomputable section
universe u
/-- An isomorphism of covered curves over a field preserves the index of every line. -/
theorem index_iso {k : Type u} [Field k] {X Y : Scheme.{u}} {q : X ⟶ Spec (.of k)} {r : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) [IsIso f] (hf : f ≫ r = q) (P : PencilCover q) (Q : PencilCover r)
    (hl : f ⁻¹ᵁ Q.l.U = P.l.U) (hr : f ⁻¹ᵁ Q.r.U = P.r.U) (L : Picard.Group Y) :
    classIndex P (Picard.pull f L) = classIndex Q L := by
  let H : IsPullback f q r (baseMap k k) := by
    rw [show baseMap k k = 𝟙 _ from Spec.map_id _]
    exact IsPullback.of_horiz_isIso ⟨hf.trans (Category.comp_id q).symm⟩
  let e := classFrames L
  have he : (QuotientGroup.mk (pullFrames f e) : Picard.Group X) = Picard.pull f L :=
    congrArg (Picard.pull f) (classFrames_class L)
  let d := differential Q e
  have eq : d.index = (d.baseChange k).index := EulerIndex.index_of_baseChange d
    (differential_finiteModel Q e) d LinearMap.id LinearMap.id (fun _ ↦ rfl)
    (IsBaseChange.ofEquiv (LinearEquiv.refl _ _)) (IsBaseChange.ofEquiv (LinearEquiv.refl _ _))
  have cmp : (differential (Q.baseChange H) (pullFrames f e)).index =
      (differential P (pullFrames f e)).index := by
    have l : (Q.baseChange H).l.U = P.l.U := hl
    have r' : (Q.baseChange H).r.U = P.r.U := hr
    unfold differential
    rw [l,r']
  exact (congr_frames P ((classFrames_class _).trans he.symm)).trans
    (cmp.symm.trans ((baseChange_index H Q e).trans eq.symm))
variable (p : ℕ) [Fact p.Prime]
private def integralPencil : PencilCover (model p).hom := by
  have := finite_projection p
  have := modular_projection_flat p
  exact coverOfFiniteFlat (projection p)
private def absolutePencil {k : Type} [Field k] (t : Spec (.of k) ⟶ Spec (.of ℤ)) :
    PencilCover (pullback.snd (model p).hom t) :=
  (integralPencil p).baseChange (f := pullback.fst (model p).hom t)
    ((congrArg (fun b ↦ IsPullback (pullback.fst (model p).hom t) (pullback.snd (model p).hom t)
      (model p).hom b) (over_int t (baseMap ℤ k))).mp (IsPullback.of_hasPullback (model p).hom t))
private theorem scalar_index (R E : Type) [CommRing R] [Field E] [Algebra R E]
    (L : Picard.Group ((model p) ⊗ (Over.map (scalarMap ℤ R)).obj (affineTest R E)).left) :
    classIndex (pencilOn (modular_pencil p R) E)
        (Picard.pull (fiberIso (scalarMap ℤ R) (model p) (affineTest R E)).hom L) =
      classIndex (absolutePencil p ((affineTest R E).hom ≫ scalarMap ℤ R)) L := by
  let j := scalarMap ℤ R
  let t := (affineTest R E).hom
  let C := model p
  let e := fiberIso j C (affineTest R E)
  have opens (U : C.left.Opens) :
      e.hom ⁻¹ᵁ (pullback.fst C.hom (t ≫ j) ⁻¹ᵁ U) =
        pullback.fst (fiber p R).hom t ⁻¹ᵁ (pullback.fst C.hom j ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage]
    exact congrArg (fun m ↦ m ⁻¹ᵁ U) (pullbackLeftPullbackSndIso_hom_fst ..)
  exact index_iso e.hom (pullbackLeftPullbackSndIso_hom_snd ..) _ _
    (opens (integralPencil p).l.U) (opens (integralPencil p).r.U) L
private theorem rational_of_index {E : Type} [Field E] [IsAlgClosed E] [CharZero E]
    (t : Spec (.of E) ⟶ Spec (.of ℤ)) (L : Picard.Group ((model p) ⊗ Over.mk t).left)
    (h : classIndex (absolutePencil p t) L = classIndex (absolutePencil p t) 1) :
    L ∈ integralCondition p E t := by
  let u := (affineTest ℚ E).hom
  let i := scalarMap ℤ ℚ
  obtain rfl : t = u ≫ i := over_int t _
  rw [rational_cond]
  obtain ⟨d,hd,hs⟩ := dimension_away p
  have : SmoothOfRelativeDimension 1 (fiber p ℚ).hom := hs ℚ (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd))
  have := integral_generic p
  have := proper_fiber p ℚ
  change Picard.pull (fiberIso i (model p) (affineTest ℚ E)).hom L ∈ degreeZeroClasses (fiber p ℚ) u
  apply geometric_degree_zero (modular_pencil p ℚ)
  exact (scalar_index p ℚ E L).trans <| h.trans <| (scalar_index p ℚ E 1).symm.trans (by rw [map_one])
theorem generic_of_index {E : Type} [Field E] [IsAlgClosed E] [CharZero E] [Algebra (wittRing p) E]
    (L : Picard.Group (wittCurve p ⊗ affineTest (wittRing p) E).left)
    (h : classIndex (pencilOn (modular_pencil p (wittRing p)) E) L =
      classIndex (pencilOn (modular_pencil p (wittRing p)) E) 1) :
    L ∈ wittCondition p E (affineTest (wittRing p) E).hom := by
  let R := wittRing p
  let i := scalarMap ℤ R
  let t := (affineTest R E).hom
  let e := fiberIso i (model p) (affineTest R E)
  change Picard.pull e.inv L ∈ integralCondition p E (t ≫ i)
  apply rational_of_index
  have tr := (scalar_index p R E (Picard.pull e.inv L)).symm
  rw [← Picard.pull_comp_apply,e.hom_inv_id,Picard.pull_id_apply] at tr
  exact tr.trans (h.trans ((by rw [map_one] : classIndex (pencilOn (modular_pencil p R) E) 1 =
    classIndex (pencilOn (modular_pencil p R) E) (Picard.pull e.hom 1)).trans (scalar_index p R E 1)))
/-- A family trivial along the identity section has rational degree zero near
the closed point of that section, including on nonclosed geometric parameters. -/
theorem generic_neighborhood (T : Over (Spec (.of (wittRing p)))) [IsLocallyNoetherian T.left]
    (L : Picard.Group (wittCurve p ⊗ T).left) (σ : Over.mk (𝟙 _) ⟶ T)
    (hσ : Picard.pull (wittCurve p ◁ σ).left L = 1) :
    ∃ U : T.left.Opens, σ.left (IsLocalRing.closedPoint (wittRing p)) ∈ U ∧
      ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (t : Spec (.of E) ⟶ Spec (.of (wittRing p)))
        (x : Over.mk t ⟶ T), x.left (IsLocalRing.closedPoint E) ∈ U →
          Picard.pull (wittCurve p ◁ x).left L ∈ wittCondition p E t := by
  let R := wittRing p
  let k := closedField p
  let j : affineTest R k ⟶ Over.mk (𝟙 _) := Over.homMk (closedMap p) (Category.comp_id _)
  let P := modular_pencil p R
  have h : fiberIndex P (j ≫ σ) L = fiberIndex P (j ≫ σ) 1 := by
    rw [fiberIndex_comp,fiberIndex_comp,hσ,map_one]
  obtain ⟨U,hz,hu⟩ := EulerNeighborhood.equal_near P (j ≫ σ) L 1 h
  have e : j.left (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R := IsLocalRing.PrimeSpectrum.comap_residue R _
  refine ⟨U,?_,?_⟩
  · change σ.left (j.left _) ∈ U at hz
    rwa [e] at hz
  · intro E _ _ _ t x hx
    obtain ⟨v,rfl⟩ := Spec.map_surjective t
    let := v.hom.toAlgebra
    apply generic_of_index
    simpa only [fiberIndex,map_one] using hu E x hx
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
