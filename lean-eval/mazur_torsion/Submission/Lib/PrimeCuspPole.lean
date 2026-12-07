-- Adapted from: here:o084
import Submission.Lib.CuspidalDivisorCriterion
import Submission.Lib.AbelSumDetection.SmoothLifting
namespace Submission.Lib.PrimeCuspPole
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCusps Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.CuspidalDivisorCriterion Submission.Lib.CuspidalRootObstruction
open Submission.Lib.GeometricDivisors Submission.Lib.CuspidalTorsion
open scoped TensorProduct Submission.Lib.PrimeChartNormalization
noncomputable section
set_option maxHeartbeats 700000
variable {p : ℕ}
private theorem adjoin_mem {R S L : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing L]
    (s : S) (f : Algebra.adjoin R {s} →+* L) (B : Subring L)
    (hs : f ⟨s, Algebra.subset_adjoin (Set.mem_singleton s)⟩ ∈ B)
    (hR : ∀ r : R, f (algebraMap _ _ r) ∈ B) (a : Algebra.adjoin R {s}) : f a ∈ B := by
  obtain ⟨x,hx⟩ := a
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact hs
  | algebraMap r => exact hR r
  | add x y hx hy ix iy =>
    exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ B.add_mem ix iy
  | mul x y hx hy ix iy =>
    exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ B.mul_mem ix iy
/-- Integral closure extends the reciprocal parameter from a valuation ring
to the whole normalized chart. -/
theorem chart_regular {R L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field L] [Algebra R L] [IsFractionRing R L] (g : functionField p →+* L)
    (hbase : ∀ r : BaseRing, g (chartToFunction p (algebraMap _ _ r)) ∈ (algebraMap R L).range)
    (ht : g (sourceParameter p) ∈ (algebraMap R L).range) (a : chartAlgebra p) :
    g (chartToFunction p a) ∈ (algebraMap R L).range := by
  let f := g.comp (algebraMap reciprocalLine (functionField p))
  have hline (b : reciprocalLine) : f b ∈ (algebraMap R L).range :=
    adjoin_mem (R := BaseRing) invJ f _ ht hbase b
  let e := RingEquiv.ofLeftInverse (f := algebraMap R L)
    (Function.leftInverse_invFun (IsFractionRing.injective R L))
  let v := e.symm.toRingHom.comp (f.codRestrict _ hline)
  have he : (algebraMap R L).comp v = (g.comp (chartToFunction p)).comp (lineToChart p).toRingHom :=
    RingHom.ext fun b ↦ congrArg Subtype.val (e.apply_symm_apply (f.codRestrict _ hline b))
  have := chart_isIntegralClosure p
  exact IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.map_of_comp_eq v (g.comp (chartToFunction p)) he
    (IsIntegralClosure.isIntegral reciprocalLine (functionField p) a))
private theorem spec_cast_stalk {Y : Scheme} {x y : Y} (h : x = y) :
    Spec.map (eqToHom (congrArg Y.presheaf.stalk h)) ≫ Y.fromSpecStalk x = Y.fromSpecStalk y := by
  subst y
  simp
/-- Restriction of functions is the ring map of the generic-point morphism. -/
theorem spec_restrictFunctionField {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (i : X ⟶ Y) [IsOpenImmersion i] :
    Spec.map (CommRingCat.ofHom (restrictFunctionField i).toRingHom) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ i := by
  change Spec.map (eqToHom (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion i).symm) ≫ i.stalkMap (genericPoint X)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, spec_cast_stalk (genericPoint_eq_of_isOpenImmersion i).symm, Scheme.SpecMap_stalkMap_fromSpecStalk]
variable {Y : Scheme} [IsIntegral Y] {A : Type} [CommRing A] [IsDomain A]
private local instance affineAlg :
    Algebra A (Spec (.of A)).functionField := instAlgebraCarrierFunctionFieldSpec (.of A)
/-- An affine chart coordinate as a rational function on the model. -/
def affineFunction (i : Spec (.of A) ⟶ Y) [IsOpenImmersion i] : A →+* Y.functionField :=
  (restrictFunctionField i).symm.toRingHom.comp (algebraMap A (Spec (.of A)).functionField)
theorem spec_affineFunction (i : Spec (.of A) ⟶ Y) [IsOpenImmersion i] :
    Spec.map (CommRingCat.ofHom (affineFunction i)) ≫ i = Y.fromSpecStalk (genericPoint Y) := by
  let e := restrictFunctionField i
  change Spec.map (CommRingCat.ofHom (algebraMap A (Spec (.of A)).functionField) ≫
    CommRingCat.ofHom e.symm.toRingHom) ≫ i = _
  rw [Spec.map_comp, Category.assoc]
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Spec.map (StructureSheaf.toStalk A _) ≫ i = _
  have hspec := Spec.fromSpecStalk_eq' (CommRingCat.of A) (genericPoint (Spec (.of A)))
  calc
    _ = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
          (Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A))) ≫ i :=
      congrArg (fun m ↦ Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ m ≫ i) hspec.symm
    _ = _ := ?_
  rw [← spec_restrictFunctionField i, ← Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply)
  rw [h, Spec.map_id, Category.id_comp]
/-- A chart map on the local ring that induces the generic chart inclusion
has its center at the original point of the separated model. -/
theorem center_of_extension [Y.IsSeparated] (i : Spec (.of A) ⟶ Y) [IsOpenImmersion i] (x : Y)
    (v : A →+* Y.presheaf.stalk x)
    (hv : (algebraMap (Y.presheaf.stalk x) Y.functionField).comp v = affineFunction i) :
    Spec.map (CommRingCat.ofHom v) ≫ i = Y.fromSpecStalk x := by
  let f := algebraMap (Y.presheaf.stalk x) Y.functionField
  have : IsDominant (Spec.map (CommRingCat.ofHom f)) := by
    constructor
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
      (by intro a ha
          have : a = 0 := IsFractionRing.injective _ Y.functionField ((RingHom.mem_ker.mp ha).trans (map_zero _).symm)
          simp [this])
  apply ext_of_isDominant (Spec.map (CommRingCat.ofHom f))
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (f.comp v)) ≫ i = _
  rw [hv, spec_affineFunction]
  exact (Y.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)).symm
/-- The constants on an affine chart over a field extend to every local ring of the model. -/
theorem scalar_regular {K : Type} [Field K] [Algebra K A] (s : Y ⟶ Spec (.of K))
    (i : Spec (.of A) ⟶ Y) [IsOpenImmersion i] (hi : i ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (x : Y) (c : K) : affineFunction i (algebraMap K A c) ∈
      (algebraMap (Y.presheaf.stalk x) Y.functionField).range := by
  let v := Spec.preimage (Y.fromSpecStalk x ≫ s)
  refine ⟨v c, ?_⟩
  let f := Y.presheaf.stalkSpecializes (genericPoint_specializes x)
  have h : v ≫ f = CommRingCat.ofHom (algebraMap K A) ≫ CommRingCat.ofHom (affineFunction i) := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp v f, show Spec.map v = _ from Spec.map_preimage _, ← Category.assoc]
    change (Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ Y.fromSpecStalk x) ≫ s = _
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Spec.map_comp, ← hi, ← Category.assoc, spec_affineFunction]
  exact congrArg (fun m : CommRingCat.of K ⟶ Y.functionField ↦ m c) h
private theorem tensor_mem {R A B F : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [CommRing F] (f : A ⊗[R] B →+* F) (S : Subring F)
    (hA : ∀ a, f (a ⊗ₜ[R] 1) ∈ S) (hB : ∀ b, f (1 ⊗ₜ[R] b) ∈ S)
    (u : A ⊗[R] B) : f u ∈ S := by
  induction u using TensorProduct.inductionOn with
  | add x y ix iy => rw [map_add]; exact S.add_mem ix iy
  | tmul a b =>
    simpa only [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      using S.mul_mem (hA a) (hB b)
section Geometric
variable (K : Type) [Field K] [CharZero K] {X : Over (Spec (.of ℚ))}
    (i : (Over.pullback genericInclusion).obj (chart p) ⟶ X) [IsOpenImmersion i.left]
private abbrev chartBaseMap : chartAlgebra p →+* geometricChartRing p K :=
  Algebra.TensorProduct.includeRight.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
private local instance geomDomain : IsDomain (geometricChartRing p K) :=
  Function.Injective.isDomain (geometricExpansion p K).toRingHom (geometricExpansion_injective p K)
private local instance geomOpen : IsOpenImmersion (geometricInclusion K i) := by
  have : IsOpenImmersion ((Over.pullback (baseExtension K)).map i).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (Submission.Lib.GroupHomExtension.base_change_square (baseExtension K) i).flip inferInstance
  have : IsIso (geometricChartIso p K).inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (geometricChartIso p K).inv))
  dsimp only [geometricInclusion, Over.comp_left]
  infer_instance
private abbrev geom := pullback X.hom (baseExtension K)
variable [IsIntegral (geom (X := X) K)] [Fact p.Prime]
/-- Ordinary chart coordinates agree with the functions transported by q-expansions. -/
theorem affineFunction_chart (a : chartAlgebra p) :
    affineFunction (geometricInclusion K i) (chartBaseMap K a) =
      chartFunctionOnModel K i (chartToFunction p a) := by
  apply (modelExpansion K i).injective
  rw [chartFunctionOnModel_expansion]
  let j := geometricInclusion K i
  let T := (Spec (.of (geometricChartRing p K))).functionField
  have : IsFractionRing (geometricChartRing p K) T := functionField_isFractionRing_of_affine (.of (geometricChartRing p K))
  let e := restrictFunctionField j
  change geometricFractionExpansion p K T (e (e.symm (algebraMap _ T (chartBaseMap K a)))) = _
  rw [RingEquiv.apply_symm_apply, geometricFractionExpansion_apply]
  change _ = mapBaseFraction K (algebraMap (PowerSeries BaseRing) _ a.val)
  rw [mapBaseFraction_apply]
  congr 1
  change geometricExpansion p K (1 ⊗ₜ[ℚ] (1 ⊗ₜ[BaseRing] a)) = _
  simp [geometricExpansion, extendCoefficients, PowerSeries.mapAlgHom_apply, PowerSeries.map_comp]
theorem regular_geometric_chart (x : geom (X := X) K) [IsIntegrallyClosed ((geom (X := X) K).presheaf.stalk x)]
    (ht : chartFunctionOnModel K i (sourceParameter p) ∈
      (algebraMap ((geom (X := X) K).presheaf.stalk x) (geom (X := X) K).functionField).range)
    (a : geometricChartRing p K) : affineFunction (geometricInclusion K i) a ∈
      (algebraMap ((geom (X := X) K).presheaf.stalk x) (geom (X := X) K).functionField).range := by
  let j := geometricInclusion K i
  let f := affineFunction j
  let g := chartFunctionOnModel K i
  let S := (algebraMap ((geom (X := X) K).presheaf.stalk x) (geom (X := X) K).functionField).range
  have hK (c : K) : f (algebraMap K (geometricChartRing p K) c) ∈ S :=
    scalar_regular (pullback.snd X.hom (baseExtension K)) j
      (((geometricChartIso p K).inv ≫ (Over.pullback (baseExtension K)).map i).w) x c
  let k := f.comp (algebraMap K (geometricChartRing p K))
  let r := (algebraMap ℚ K).comp (algebraMap BaseRing ℚ)
  have hbase (b : BaseRing) : g (chartToFunction p (algebraMap _ _ b)) ∈ S := by
    have h := Submission.Lib.AbelSumDetection.baseHom_ext
      ((g.comp (chartToFunction p)).comp (algebraMap BaseRing _)) (k.comp r)
    exact (RingHom.congr_fun h b).symm ▸ hK (r b)
  apply tensor_mem f S hK _ a
  let f' : ℚ ⊗[BaseRing] chartAlgebra p →+* (geom (X := X) K).functionField :=
    f.comp Algebra.TensorProduct.includeRight.toRingHom
  intro b
  apply tensor_mem f' S _ _ b
  · intro q
    have h : f'.comp (algebraMap ℚ _) = k.comp (algebraMap ℚ K) := Subsingleton.elim _ _
    exact (RingHom.congr_fun h q).symm ▸ hK (algebraMap ℚ K q)
  · intro b
    change affineFunction (geometricInclusion K i) (chartBaseMap K b) ∈ _
    rw [affineFunction_chart]
    exact chart_regular g hbase ht b
/-- At a pole of the j-invariant, the geometric point
factors through a chart point where the parameter vanishes. -/
theorem character_of_pole [IsSeparated X.hom] [PerfectField K] [SmoothOfRelativeDimension 1 X.hom]
    (w : Spec (.of K) ⟶ geom (X := X) K)
    (hj : (chartFunctionOnModel K i (sourceParameter p))⁻¹ ∉
      (algebraMap ((geom K).presheaf.stalk (w (IsLocalRing.closedPoint K))) (geom (X := X) K).functionField).range) :
    ∃ h : geometricChartRing p K →+* K,
      Spec.map (CommRingCat.ofHom h) ≫ geometricInclusion K i = w ∧
      h (1 ⊗ₜ[ℚ] (1 ⊗ₜ[BaseRing] parameter p)) = 0 := by
  let Y := geom (X := X) K
  let x := w (IsLocalRing.closedPoint K)
  let R := Y.presheaf.stalk x
  let j := geometricInclusion K i
  let t := chartFunctionOnModel K i (sourceParameter p)
  let φ := algebraMap R Y.functionField
  have : SmoothOfRelativeDimension 1 (pullback.snd X.hom (baseExtension K)) := inferInstance
  have : ValuationRing R := Submission.Lib.SmoothCurveExtension.valuationRing_stalk_of_smooth_curve
    (pullback.snd X.hom (baseExtension K)) x
  have : Y.IsSeparated := ⟨by
    rw [← terminal.comp_from (pullback.snd X.hom (baseExtension K))]
    infer_instance⟩
  have ht : t ∈ φ.range := (ValuationRing.isInteger_or_isInteger R t).resolve_right hj
  let f := affineFunction j
  let e := RingEquiv.ofLeftInverse (f := φ) (Function.leftInverse_invFun (IsFractionRing.injective R Y.functionField))
  let v := e.symm.toRingHom.comp (f.codRestrict φ.range (regular_geometric_chart K i x ht))
  have hv : φ.comp v = f := RingHom.ext fun a ↦ congrArg Subtype.val (e.apply_symm_apply _)
  let b := (Scheme.stalkClosedPointTo w).hom
  refine ⟨b.comp v, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom v ≫ Scheme.stalkClosedPointTo w) ≫ j = w
    rw [Spec.map_comp, Category.assoc, center_of_extension j x v hv]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk w
  · let T := chartBaseMap K (parameter p)
    have hvT : φ (v T) = t := (RingHom.congr_fun hv T).trans (affineFunction_chart K i (parameter p))
    change b (v T) = 0
    by_contra hn
    have hu : IsUnit (v T) := (isUnit_map_iff b _).mp (isUnit_iff_ne_zero.mpr hn)
    obtain ⟨u, hu⟩ := hu
    apply hj
    refine ⟨↑u⁻¹, ?_⟩
    change φ (↑u⁻¹ : R) = t⁻¹
    rw [← hvT, ← hu]
    exact map_units_inv φ u
end Geometric
end
end Submission.Lib.PrimeCuspPole
