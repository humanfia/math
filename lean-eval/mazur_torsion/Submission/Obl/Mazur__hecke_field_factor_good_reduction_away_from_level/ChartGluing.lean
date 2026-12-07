import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
namespace ChartGluing
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.PrimeChartCusps Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve MarkedProjectiveLine MarkedModularOrders
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable (p : ℕ) [Fact p.Prime]
private theorem reciprocal_projection :
    (inclusion p 1).left ≫ projection p =
      Spec.map (CommRingCat.ofHom (polynomialMap (sourceParameter p))) ≫ affineChart ℤ := by
  let f := projection p
  let U := coordOpen ℤ 1
  let hU := coordAffine ℤ 1
  have := finite_projection p
  let hV := hU.preimage f
  let e := reciprocalSections (sourceParameter p)
  let v := coordSectionsEquiv ℤ (affineEquiv ℤ)
  have hi : (inclusion p 1).left = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hV.fromSpec := by
    change (chartIso p 1).inv ≫ _ = _
    simp only [chartIso,dite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change (_ ≫ hV.isoSpec.inv) ≫ _ = _
    exact Category.assoc ..
  have h : Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
    simpa only [← Scheme.Hom.app_eq_appLE] using hU.SpecMap_appLE_fromSpec f hV le_rfl
  have eqn : f.app U ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom v.toRingHom ≫ CommRingCat.ofHom (polynomialMap (sourceParameter p)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    let := (lineMap (sourceParameter p)).toAlgebra
    exact normalizationSectionEquiv_scalar (markedLinePoint (sourceParameter p)) U hU
      (markedLinePoint_reciprocal_open _) v (reciprocal_evaluation _) a
  rw [hi,Category.assoc,← h,← Spec.map_comp_assoc,eqn,Spec.map_comp,Category.assoc,
    coordSectionsEquiv_fromSpec]
  rfl
private theorem finite_chart_at {y : PrimeSpectrum (chartOrder p 1)}
    (hy : polynomialMap (sourceParameter p) X ∉ y.asIdeal) :
    (inclusion p 1).left y ∈ Set.range (inclusion p 0).left := by
  have h : (inclusion p 1).left y ∈ projection p ⁻¹ᵁ coordOpen ℤ 0 := by
    change y ∈ ((inclusion p 1).left ≫ projection p) ⁻¹ᵁ coordOpen ℤ 0
    rw [reciprocal_projection, Scheme.Hom.comp_preimage,
      show affineChart ℤ ⁻¹ᵁ coordOpen ℤ 0 = _ from
        Submission.Obl.Mazur__prime_level_chart_compactification.affineChart_preimage_finiteJ ℤ]
    exact hy
  let z : (projection p ⁻¹ᵁ coordOpen ℤ 0).toScheme := ⟨_, h⟩
  exact ⟨(chartIso p 0).hom z, congrArg (fun g : _ ⟶ curve p ↦ g z)
    ((chartIso p 0).hom_inv_id_assoc (projection p ⁻¹ᵁ coordOpen ℤ 0).ι)⟩
local instance : IsZariskiLocalAtSource (@Smooth.{0}) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0})
private theorem smooth_of_cover {S : Type} [CommRing S] (C : Over (Spec (.of ℤ)))
    (H : ∀ x : C.left, ∃ (T : Over (Spec (.of ℤ))) (j : T ⟶ C),
      IsOpenImmersion j.left ∧ x ∈ Set.range j.left ∧ Smooth ((baseChange S).obj T).hom) :
    Smooth ((baseChange S).obj C).hom := by
  choose T j jo covers hs using H
  let g := pullback.fst C.hom (scalarMap ℤ S)
  let i (x) := ((baseChange S).map (j x)).left
  have hi (x) : IsOpenImmersion (i x) :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ S) _ (jo x)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) (fun x ↦ (i x).opensRange)
  · apply top_unique
    intro x _
    obtain ⟨y,hy⟩ := covers (g x)
    let h := Submission.Lib.GroupHomExtension.base_change_square (scalarMap ℤ S) (j (g x))
    obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := (j (g x)).left)
      x y hy.symm
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨g x,h.isoPullback.inv w,
      (congrArg (fun f : _ ⟶ ((baseChange S).obj C).left ↦ f w) h.isoPullback_inv_fst).trans hw⟩
  · intro x
    have H' : Smooth (i x ≫ ((baseChange S).obj C).hom) :=
      ((baseChange S).map (j x)).w.symm ▸ hs x
    rw [← (i x).isoOpensRange_inv_comp,Category.assoc]
    exact IsZariskiLocalAtSource.comp (P := @Smooth) H' _
private theorem smooth_neighborhood {A : Type} [CommRing A] [Algebra.FinitePresentation ℤ A]
    (y : PrimeSpectrum A) [Algebra.IsSmoothAt ℤ y.asIdeal] :
    ∃ (U : Over (Spec (.of ℤ))) (l : U ⟶ affine ℤ A),
      IsOpenImmersion l.left ∧ y ∈ Set.range l.left ∧ Smooth U.hom := by
  obtain ⟨a,ha,hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ℤ y.asIdeal
  let B := Localization.Away a
  let l : affine ℤ B ⟶ affine ℤ A :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap A B))) (over_int (A := B) _ _)
  refine ⟨_,l,Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of A) a,?_,?_⟩
  · change y ∈ Set.range (PrimeSpectrum.comap (algebraMap A B))
    rw [PrimeSpectrum.localization_away_comap_range B a]
    exact ha
  · apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    apply RingHom.smooth_algebraMap.mpr
    convert hs using 1
    exact Subsingleton.elim _ _
set_option maxHeartbeats 800000 in
/-- Over any base, smoothness on the finite j-chart and integral smoothness
at the primes of the reciprocal order above the cusps suffice. -/
theorem smooth_of_finite_chart_and_cusps (S : Type) [CommRing S]
    (hj : Algebra.Smooth S (S ⊗[ℤ] order (sourceParameter p)⁻¹))
    (hc : ∀ (I : Ideal (order (sourceParameter p))) [I.IsPrime],
      polynomialMap (sourceParameter p) X ∈ I → Algebra.IsSmoothAt ℤ I) :
    Smooth (fiber p S).hom := by
  apply smooth_of_cover (model p)
  intro x
  by_cases hx : x ∈ Set.range (inclusion p 0).left
  · refine ⟨_,inclusion p 0,open_inclusion p 0,hx,?_⟩
    let A : Type := chartOrder p 0
    let e := affineFiberIso ℤ S A
    have : Smooth (affine S (S ⊗[ℤ] A)).hom :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hj)
    rw [← e.hom.w]
    infer_instance
  · obtain ⟨i,y,hy⟩ := cover p x
    fin_cases i
    · exact (hx ⟨y,hy⟩).elim
    · let A : Type := chartOrder p 1
      have ht : polynomialMap (sourceParameter p) X ∈ y.asIdeal := by
        by_contra ht
        exact hx (hy ▸ finite_chart_at p ht)
      have := hc y.asIdeal ht
      let := (lineMap (sourceParameter p)).toAlgebra
      have : Module.Finite ℤ[X] A := RingHom.finite_algebraMap.mp finite_orders.1
      have : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := ℤ[X]) inferInstance inferInstance
      have : Algebra.FinitePresentation ℤ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
      obtain ⟨U,l,hl,⟨z,hz⟩,hU⟩ := smooth_neighborhood (A := A) y
      have := open_inclusion p 1
      refine ⟨_, l ≫ inclusion p 1,inferInstanceAs (IsOpenImmersion (l.left ≫ (inclusion p 1).left)),
        ⟨z,(congrArg (inclusion p 1).left hz).trans hy⟩,?_⟩
      exact inferInstanceAs (Smooth (pullback.snd U.hom (scalarMap ℤ S)))
end
end ChartGluing
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
