import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ReciprocalChart
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine Submission.Lib.FiniteProjectiveLineFiber
open Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open MarkedProjectiveLine ArithmeticCurve
open scoped TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
private theorem integral_chart_range (i : Fin 2) (x : (model p).left) :
    x ∈ Set.range (inclusion p i).left ↔ x ∈ projection p ⁻¹ᵁ coordOpen ℤ i := by
  let U := projection p ⁻¹ᵁ coordOpen ℤ i
  let e := chartIso p i
  constructor
  · rintro ⟨y,rfl⟩
    exact (e.inv y).property
  · intro h
    let y : U.toScheme := ⟨x,h⟩
    exact ⟨e.hom y,congrArg (fun f : U.toScheme ⟶ curve p ↦ f y) (e.hom_inv_id_assoc U.ι)⟩
theorem integral_overlap (y : PrimeSpectrum (chartOrder p 1)) :
    (inclusion p 1).left y ∈ Set.range (inclusion p 0).left ↔ rawParameter p ∉ y.asIdeal := by
  let m := projection p
  let U := m ⁻¹ᵁ coordOpen ℤ 1
  let V := m ⁻¹ᵁ coordOpen ℤ 0
  let r := coordSection ℤ 1 0
  let t := m.app (coordOpen ℤ 1) r
  have hfin := finite_projection p
  let hU : IsAffineOpen U := (coordAffine ℤ 1).preimage m
  let e := reciprocalSections (sourceParameter p)
  have hov : U ⊓ V = (curve p).basicOpen t := by
    rw [← m.preimage_inf,basicOpen_ratioSection (coordMem ℤ 1) (coordMem ℤ 0),Scheme.preimage_basicOpen]
  have hi : (inclusion p 1).left = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hU.fromSpec := by
    change (chartIso p 1).inv ≫ _ = _
    simp only [chartIso,dite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact Category.assoc .. 
  have ht : e t = rawParameter p := by
    let v := coordSectionsEquiv ℤ (affineEquiv ℤ)
    have hr : v r = X := (coordSectionsEquiv_apply ℤ _ _).trans (reciprocalLineEquiv_ratio ℤ)
    let := (MarkedModularOrders.lineMap (sourceParameter p)).toAlgebra
    exact (normalizationSectionEquiv_scalar (markedLinePoint (sourceParameter p)) _ (coordAffine ℤ 1)
      (markedLinePoint_reciprocal_open _) v (reciprocal_evaluation _) r).trans
      (congrArg (MarkedModularOrders.polynomialMap (sourceParameter p)) hr)
  have hmem : (inclusion p 1).left y ∈ U := (integral_chart_range p 1 _).mp ⟨y,rfl⟩
  rw [integral_chart_range]
  change (inclusion p 1).left y ∈ V ↔ _
  refine (and_iff_right hmem).symm.trans ?_
  change y ∈ (inclusion p 1).left ⁻¹ᵁ (U ⊓ V) ↔ _
  rw [hov,hi,Scheme.Hom.comp_preimage,hU.fromSpec_preimage_basicOpen]
  change e t ∉ y.asIdeal ↔ _
  rw [ht]
variable (k : Type) [Field k]
abbrev chartIn (i : Fin 2) := (specialMark ℤ k (inclusion p i)).left
local instance (i : Fin 2) : IsOpenImmersion (chartMorphism p k i).left :=
  MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ k) _ (open_inclusion p i)
local instance (i : Fin 2) : IsOpenImmersion (chartIn p k i) :=
  inferInstanceAs (IsOpenImmersion ((affineFiberIso ℤ k (chartOrder p i)).inv.left ≫ (chartMorphism p k i).left))
theorem chartIn_range (i : Fin 2) (x : (fiber p k).left) :
    x ∈ Set.range (chartIn p k i) ↔ x ∈ chartOpen p k i := by
  let e := (Over.forget _).mapIso (affineFiberIso ℤ k (chartOrder p i))
  let j := (chartMorphism p k i).left
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e.inv y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨e.hom y,congrArg (fun f : _ ⟶ (fiber p k).left ↦ f y) (e.hom_inv_id_assoc j)⟩
theorem chart_membership (i : Fin 2) (x : (fiber p k).left) :
    x ∈ chartOpen p k i ↔ pullback.fst (model p).hom (scalarMap ℤ k) x ∈ Set.range (inclusion p i).left := by
  let g := pullback.fst (model p).hom (scalarMap ℤ k)
  let j := inclusion p i
  let sq := Submission.Lib.GroupHomExtension.base_change_square (scalarMap ℤ k) j
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨pullback.fst (affine ℤ (chartOrder p i)).hom (scalarMap ℤ k) y,congrArg (fun f : _ ⟶ (model p).left ↦ f y) sq.w.symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := j.left) x y hy.symm
    exact ⟨sq.isoPullback.inv z,(congrArg (fun f : _ ⟶ (fiber p k).left ↦ f z)
      sq.isoPullback_inv_fst).trans hz⟩
theorem reciprocal_covers_boundary (x : (fiber p k).left) (hx : x ∉ chartOpen p k 0) :
    x ∈ Set.range (chartIn p k 1) := by
  obtain ⟨i,hi⟩ := cover p (pullback.fst (model p).hom (scalarMap ℤ k) x)
  have H := (chart_membership p k i x).mpr hi
  fin_cases i
  · exact (hx H).elim
  · exact (chartIn_range p k 1 x).mpr H
/-- On the special fiber the complement of the finite chart, viewed from
the reciprocal chart, is the zero set of its pure-tensor parameter. -/
theorem chart_overlap (z : PrimeSpectrum (k ⊗[ℤ] chartOrder p 1)) :
    chartIn p k 1 z ∈ chartOpen p k 0 ↔ tensorParameter p k ∉ z.asIdeal := by
  rw [chart_membership]
  have h := congrArg (fun f : _ ⟶ (model p).left ↦ f z)
    (specialMark_square ℤ k (inclusion p 1))
  change pullback.fst (model p).hom (scalarMap ℤ k) (chartIn p k 1 z) = (inclusion p 1).left _ at h
  rw [h,integral_overlap]
  rfl
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
