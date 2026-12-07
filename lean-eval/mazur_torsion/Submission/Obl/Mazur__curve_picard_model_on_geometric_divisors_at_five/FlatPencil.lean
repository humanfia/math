import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FinitePencil
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PolynomialFibers
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartField
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace FlatPencil
open AlgebraicGeometry CategoryTheory Limits IsLocalRing Polynomial
open Algebra.TensorProduct Module
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Mazur__normalized_finite_j_open_smooth PencilCoordinates PolynomialFibers
open scoped TensorProduct Polynomial
universe u
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
theorem tensor_square (A B D : Type u) [CommRing A] [CommRing B] [CommRing D] [Algebra A B] [Algebra A D] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] D))))
      (Spec.map (CommRingCat.ofHom (includeRight : D →ₐ[A] B ⊗[A] D).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec.map (CommRingCat.ofHom (algebraMap A D))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B D)
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 f] [IsProper f] [GeometricallyIntegral f]
    (c : Spec (.of R) ⟶ C) (hc : c ≫ f = 𝟙 _)
include hc
/-- A nonempty affine open in the closed fiber of the pointed curve has
an integral coordinate ring of positive dimension. -/
theorem chart_reduction {M : Type u} [CommRing M] [Algebra R M]
    (l : Spec (.of M) ⟶ C) [IsOpenImmersion l]
    (hl : l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R M)))
    (z : Spec (.of M)) (hz : f (l z) = closedPoint R) :
    IsDomain (reduced (R := R) (M := M)) ∧ ¬IsField (reduced (R := R) (M := M)) := by
  let k := ResidueField R
  let N := k ⊗[R] M
  let t := Spec.map (CommRingCat.ofHom (residue R))
  let p := Spec.map (CommRingCat.ofHom (algebraMap R M))
  let e := Spec.map (CommRingCat.ofHom (reduce (R := R) (M := M)))
  let b := Spec.map (CommRingCat.ofHom (algebraMap k N))
  have hsq : IsPullback b e t p := tensor_square R k M
  have htz : t (closedPoint k) = p z := by
    refine Eq.trans (b := closedPoint R) (PrimeSpectrum.ext ?_) (hz.symm.trans (congr($(hl) z)))
    change (maximalIdeal k).comap (residue R) = maximalIdeal R
    rw [maximalIdeal_eq_bot,← RingHom.ker_eq_comap_bot,ker_residue]
  obtain ⟨z₀,hz₀,hzM⟩ := Scheme.exists_preimage_of_isPullback hsq (closedPoint k) z htz
  have : Nonempty (Spec (.of N)) := ⟨z₀⟩
  let W := pullback f t
  let π : W ⟶ Spec (.of k) := pullback.snd f t
  have : SmoothOfRelativeDimension 1 π := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f t))
  have : IsProper π := inferInstanceAs (IsProper (pullback.snd f t))
  have : IsIntegral W := pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := f)) _ _
  let i : Spec (.of N) ⟶ W := pullback.lift (e ≫ l) b (by rw [Category.assoc,hl]; exact hsq.w.symm)
  have hisq : IsPullback i e (pullback.fst f t) l := by
    apply IsPullback.of_right (h₁₂ := π) (v₁₃ := t) (h₂₂ := f)
    · rw [show i ≫ π = b from pullback.lift_snd ..,hl]
      exact hsq
    · exact pullback.lift_fst ..
    · exact (IsPullback.of_hasPullback f t).flip
  have hi : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hisq.flip inferInstance
  have hN := isIntegral_of_isOpenImmersion i
  refine ⟨(affine_isIntegral_iff (.of N)).mp hN,?_⟩
  intro hf
  let := hf.toField
  let a : Spec (.of k) ⟶ W := pullback.lift (t ≫ c) (𝟙 _) (by simp [hc])
  obtain ⟨y,hy⟩ := FinitePencil.other_point (k := k) π a (pullback.lift_snd ..)
  have hsingle : Set.range i = {i z₀} := by
    ext x
    exact ⟨fun ⟨z,h⟩ ↦ h.symm.trans (congrArg i (Subsingleton.elim z z₀)),fun h ↦ ⟨z₀,h.symm⟩⟩
  have hopen : IsOpen ({i z₀} : Set W) := hsingle ▸ i.isOpenEmbedding.isOpen_range
  have := SmoothOfRelativeDimension.smooth 1 π
  have := LocallyOfFiniteType.jacobsonSpace π
  have hclosed := isClosed_singleton_of_isLocallyClosed_singleton hopen.isLocallyClosed
  have hη : genericPoint W ∈ ({i z₀} : Set W) :=
    ((genericPoint_spec W).mem_open_set_iff hopen).mpr (by simp)
  have heq (w : W) : w = i z₀ := (genericPoint_specializes w).mem_closed hclosed hη
  exact hy ⟨closedPoint k,(heq _).trans (heq _).symm⟩
omit hc in
private theorem basic_of_reduction_one (h : R[X]) (hh : h.map (residue R) = 1)
    (p : Spec (.of R[X])) (hp : (EtalePencil.polyBase R) p = closedPoint R) :
    p ∈ PrimeSpectrum.basicOpen h := by
  have hker : RingHom.ker (Polynomial.mapRingHom (residue R)) ≤ p.asIdeal := by
    rw [ker_mapRingHom,ker_residue,Ideal.map_le_iff_le_comap]
    exact (congrArg PrimeSpectrum.asIdeal hp).ge
  have hm : h - 1 ∈ p.asIdeal := hker (show Polynomial.mapRingHom (residue R) (h - 1) = 0 by
    rw [map_sub,map_one]; exact sub_eq_zero.mpr hh)
  intro hbad
  exact p.isPrime.one_notMem (by simpa using p.asIdeal.sub_mem hbad hm)
theorem flat_neighborhood {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R)) (q : C ⟶ Y) [IsFinite q]
    (hq : q ≫ y = f) (j : Spec (.of R[X]) ⟶ Y) [IsOpenImmersion j]
    (hj : j ≫ y = EtalePencil.polyBase R) (x : C) (hx : f x = closedPoint R)
    (hqx : q x ∈ Set.range j) :
    ∃ U : C.Opens, x ∈ U ∧ AlgebraicGeometry.Flat (U.ι ≫ q) := by
  let Z := pullback q j
  let v := pullback.fst q j
  let s := pullback.snd q j
  have : IsAffine Z := isAffine_of_isAffineHom s
  let M := Γ(Z,⊤)
  let l : Spec M ⟶ C := Z.isoSpec.inv ≫ v
  let α := Spec.preimage (Z.isoSpec.inv ≫ s)
  let a := Spec.map α
  have ha : a = Z.isoSpec.inv ≫ s := Spec.map_preimage _
  have : IsFinite a := ha ▸ inferInstanceAs (IsFinite (Z.isoSpec.inv ≫ s))
  have : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (Z.isoSpec.inv ≫ v))
  have hqa : l ≫ q = a ≫ j := by rw [ha,Category.assoc,Category.assoc,pullback.condition]
  let := α.hom.toAlgebra
  let := (α.hom.comp (algebraMap R R[X])).toAlgebra
  have : IsScalarTower R R[X] M :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := M) fun _ ↦ rfl
  have hl : l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R M)) := by
    rw [← hq,← Category.assoc,hqa,Category.assoc,hj]
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R R[X])) α).symm
  have : Module.Finite R[X] M := (IsFinite.SpecMap_iff α).mp ‹IsFinite a›
  have := SmoothOfRelativeDimension.smooth 1 f
  have hflat : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap R M))) :=
    hl ▸ inferInstanceAs (AlgebraicGeometry.Flat (l ≫ f))
  have : Module.Flat R M := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)).mp hflat
  have hxs : x ∈ Set.range v := by rw [Scheme.Pullback.range_fst]; exact hqx
  obtain ⟨z',hz'⟩ := hxs
  obtain ⟨z,hz⟩ := Z.isoSpec.inv.surjective z'
  have hzC : l z = x := (congrArg v hz).trans hz'
  have hzR : f (l z) = closedPoint R := hzC ▸ hx
  obtain ⟨hd,hn⟩ := chart_reduction f c hc l hl z hzR
  obtain ⟨h,hh,hs⟩ := flat_near_special hn
  let L := Localization.Away h
  let w := Spec.map (CommRingCat.ofHom (algebraMap R[X] L))
  let B := L ⊗[R[X]] M
  let e := Spec.map (CommRingCat.ofHom (includeRight : M →ₐ[R[X]] B).toRingHom)
  let b := Spec.map (CommRingCat.ofHom (algebraMap L B))
  have sq : IsPullback b e w a := tensor_square R[X] L M
  have : AlgebraicGeometry.Flat b := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)).mpr ((RingHom.flat_algebraMap_iff).mpr hs)
  have : IsOpenImmersion w := IsOpenImmersion.of_isLocalization h
  have : IsOpenImmersion e := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq inferInstance
  have hcomp : (e ≫ l) ≫ q = b ≫ w ≫ j := by
    rw [Category.assoc,hqa,← Category.assoc,sq.w.symm,Category.assoc]
  have : AlgebraicGeometry.Flat ((e ≫ l) ≫ q) := hcomp ▸ inferInstanceAs (AlgebraicGeometry.Flat (b ≫ w ≫ j))
  have hza : EtalePencil.polyBase R (a z) = closedPoint R := by
    have eq : a ≫ EtalePencil.polyBase R = l ≫ f := by rw [← hj,← Category.assoc,← hqa,Category.assoc,hq]
    exact (congr($(eq) z)).trans hzR
  have hm : a z ∈ Set.range w := by
    change a z ∈ Set.range (PrimeSpectrum.comap (algebraMap R[X] L))
    rw [PrimeSpectrum.localization_away_comap_range _ h]
    exact basic_of_reduction_one h hh _ hza
  obtain ⟨z₁,hz₁⟩ := hm
  obtain ⟨z₂,_,hz₂⟩ := Scheme.exists_preimage_of_isPullback sq z₁ z hz₁
  refine ⟨(e ≫ l).opensRange,⟨z₂,(congrArg l hz₂).trans hzC⟩,?_⟩
  rw [← (e ≫ l).isoOpensRange_inv_comp,Category.assoc]
  infer_instance
theorem flat_of_finite (q : C ⟶ Proj (grading R)) [IsFinite q] (hq : q ≫ structureMap R = f) :
    AlgebraicGeometry.Flat q := by
  have := openImmersion_affineChart R
  have : IsIso (CommRingCat.ofHom (finiteLineEquiv R).toRingHom) :=
    (finiteLineEquiv R).toCommRingCatIso.isIso_hom
  have : IsOpenImmersion (finiteLineMap R) := by unfold finiteLineMap; infer_instance
  have hr₀ : Set.range (finiteLineMap R) = (L₀ R : Set _) := by
    rw [← (coordAffine R 0).range_fromSpec]
    unfold finiteLineMap
    rw [← coordSectionsEquiv_fromSpec R (finiteLineEquiv R)]
    have : IsIso (CommRingCat.ofHom (coordSectionsEquiv R (finiteLineEquiv R)).toRingHom) :=
      (coordSectionsEquiv R (finiteLineEquiv R)).toCommRingCatIso.isIso_hom
    change Set.range ((coordAffine R 0).fromSpec ∘ (Spec.map _)) = _
    exact Function.Surjective.range_comp (Spec.map _).surjective _
  have : IsZariskiLocalAtSource (@AlgebraicGeometry.Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @AlgebraicGeometry.Flat)
  let O := {U : C.Opens // AlgebraicGeometry.Flat (U.ι ≫ q)}
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @AlgebraicGeometry.Flat) (fun U : O ↦ U.1) ?_ (fun U ↦ U.2)
  apply Submission.Lib.ClosedFiberImmersion.opens_eq_top_of_closed_fiber f
  intro x hx
  have h := (cover R).ge (Set.mem_univ (q x))
  have good : ∃ U : C.Opens, x ∈ U ∧ AlgebraicGeometry.Flat (U.ι ≫ q) := by
    obtain h | h := h
    · exact flat_neighborhood f c hc _ q hq (affineChart R) (affineChart_structureMap R)
        x hx ((range_chart R).symm ▸ h)
    · exact flat_neighborhood f c hc _ q hq (finiteLineMap R) (finiteLineMap_structureMap R)
        x hx (hr₀.symm ▸ h)
  obtain ⟨U,hx,hU⟩ := good
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U,hU⟩,hx⟩
/-- A finite flat pencil for a smooth proper pointed trait curve. -/
theorem exists_finite_flat (K : Type u) [Field K] [PerfectField K] [Algebra R K] [IsFractionRing R K]
    [CharZero R] [PerfectField (ResidueField R)] :
    ∃ q : C ⟶ Proj (grading R), IsFinite q ∧ AlgebraicGeometry.Flat q ∧
      q ≫ structureMap R = f ∧ (∀ x, q x ∈ L₁ R ↔ x ∉ Set.range c) := by
  obtain ⟨q,hfin,hq,hs⟩ := FinitePencil.exists_finite (K := K) f c hc
  exact ⟨q,hfin,flat_of_finite f c hc q hq,hq,hs⟩
omit hc in
open Submission.Lib.ModularCuspChart in
theorem at_five (C : Over base) [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Section C) :
    ∃ q : C.left ⟶ Proj (grading BaseRing), IsFinite q ∧ AlgebraicGeometry.Flat q ∧
      q ≫ structureMap BaseRing = C.hom ∧ (∀ x, q x ∈ L₁ BaseRing ↔ x ∉ Set.range c.left) := by
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have := Mazur__normalized_finite_j_open_smooth.perfect_base_residue
  exact exists_finite_flat C.hom c.left c.w ℚ
end
end FlatPencil
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
