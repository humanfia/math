import Submission.Lib.GeometricDivisorDescent
import Submission.Lib.GroupHomExtension
import Submission.Lib.AbelSum
/-! Smooth covers arising from divisor sums in abelian varieties.
Adapted from: here:o051
-/
namespace Submission.Lib.DominantDivisorFamily
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Lib.PointedAlbanese Lib.GeometricDivisors
universe u
variable {K : Type u} [Field K]
/-- The pairwise sums of a nonempty smooth family in an abelian variety form a smooth cover. -/
theorem product_cover_of_smooth {V : Over (Spec (.of K))} [Nonempty V.left]
    (P : AbelianScheme (Spec (.of K))) (q : V ⟶ P.group.X) [Smooth q.left] :
    Smooth (((q ⊗ₘ q) ≫ μ[P.group.X]).left) ∧ Surjective (((q ⊗ₘ q) ≫ μ[P.group.X]).left) := by
  have := P.smooth
  have : Smooth μ[P.group.X].left := by
    simpa using Lib.GroupHomExtension.smooth_product_on_open (𝟙 P.group.X)
  have : Smooth (q ⊗ₘ q).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap ‹Smooth q.left› ‹Smooth q.left› q.w.symm q.w.symm
  refine ⟨inferInstanceAs (Smooth ((q ⊗ₘ q).left ≫ μ[P.group.X].left)), ?_⟩
  let U : P.group.X.left.Opens := ⟨Set.range q.left, q.left.isOpenMap.isOpen_range⟩
  let O : Over (Spec (.of K)) := Over.mk (U.ι ≫ P.group.X.hom)
  let j : O ⟶ P.group.X := Over.homMk U.ι
  let v : V ⟶ O := Over.homMk (IsOpenImmersion.lift U.ι q.left (by rw [U.range_ι]; rfl)) (by
    change _ ≫ U.ι ≫ P.group.X.hom = _
    rw [IsOpenImmersion.lift_fac_assoc, q.w])
  have hvj : v ≫ j = q := Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)
  have : Surjective v.left := by
    constructor
    intro x
    obtain ⟨w, hw⟩ := x.property
    exact ⟨w, U.ι.isOpenEmbedding.injective (show (v ≫ j).left w = U.ι x by rw [hvj]; exact hw)⟩
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : Surjective ((j ⊗ₘ j) ≫ μ[P.group.X]).left := by
    apply Lib.GroupHomExtension.surjective_product_of_fiberwise_dense
    intro s
    let i := (Spec (.of K)).fromSpecResidueField s
    let F := Over.pullback i
    have := Lib.AbelianRigidity.geometricallyIntegral_abelianScheme P
    have : IsIntegral (F.obj P.group.X).left := GeometricallyIntegral.geometrically_isIntegral i _ _
      (IsPullback.of_hasPullback P.group.X.hom i)
    have : IsOpenImmersion (F.map j).left := MorphismProperty.of_isPullback
      (Lib.GroupHomExtension.base_change_square i j).flip ‹IsOpenImmersion j.left›
    have : Nonempty O.left := ⟨⟨_, Classical.choose_spec (Set.range_nonempty q.left)⟩⟩
    have : Nonempty (F.obj O).left := (pullback.fst O.hom i).surjective.nonempty
    exact ⟨(F.map j).left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Surjective.{u}) :=
    ⟨fun f g hf hg => ⟨hg.1.comp hf.1⟩⟩
  have : Surjective (v ⊗ₘ v).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @AlgebraicGeometry.Surjective.{u}) ‹Surjective v.left› ‹Surjective v.left› v.w.symm v.w.symm
  rw [← hvj, ← tensorHom_comp_tensorHom, Category.assoc, Over.comp_left]
  infer_instance
open Lib.GeometricDivisorDescent
/-- A single smooth point of a divisor evaluation suffices to algebraize
a homomorphism respecting the divisor relations. -/
theorem factor_of_smooth_divisor_family {X : Over (Spec (.of K))}
    [GeometricallyReduced X.hom] [LocallyOfFiniteType X.hom]
    {P B : AbelianScheme (Spec (.of K))}
    {c : Over.mk (𝟙 _) ⟶ X} {a : X ⟶ P.group.X} (ha : c ≫ a = η[P.group.X])
    {f : X ⟶ B.group.X} (hf : c ≫ f = η[B.group.X])
    (hrel : relations P a ⊆ relations B f)
    {V : Over (Spec (.of K))} (q : V ⟶ P.group.X) [LocallyOfFinitePresentation q.left]
    (x : V.left) (hx : (q.left.stalkMap x).hom.FormallySmooth)
    (E : Points V → DivisorZero X) (hq : ∀ v, v ≫ q = value P a (E v))
    (r : V ⟶ B.group.X) (hr : ∀ v, v ≫ r = value B f (E v)) :
    ∃! h : P.group.X ⟶ B.group.X, IsMonHom h ∧ a ≫ h = f := by
  obtain ⟨W, hW, hxW, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ q.left.smoothLocus from hx)
  let U : Over (Spec (.of K)) := Over.mk (W.ι ≫ V.hom)
  let t : U ⟶ V := Over.homMk W.ι
  have : Nonempty U.left := ⟨⟨x, hxW⟩⟩
  have : CompactSpace U.left := isCompact_iff_compactSpace.mp hW.isCompact
  have : QuasiCompact U.hom := inferInstance
  have : CompactSpace (U ⊗ U).left := inferInstanceAs (CompactSpace ↑(pullback U.hom U.hom))
  have := P.proper
  have : QuasiSeparatedSpace P.group.X.left :=
    quasiSeparatedSpace_of_quasiSeparated P.group.X.hom
  have : Smooth (t ≫ q).left := by
    change Smooth (W.ι ≫ q.left)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact eq_top_iff.mpr fun z _ => hsub z.property
  obtain ⟨hs, hsur⟩ := product_cover_of_smooth P (t ≫ q)
  let p₁ := fst U U ≫ t
  let p₂ := snd U U ≫ t
  let E' : Points (U ⊗ U) → DivisorZero X := fun z => E (z ≫ p₁) + E (z ≫ p₂)
  have prodValue (A : AbelianScheme (Spec (.of K))) (b : X ⟶ A.group.X) (s : V ⟶ A.group.X)
      (hs : ∀ v, v ≫ s = value A b (E v)) (z : Points (U ⊗ U)) :
      z ≫ ((t ≫ s) ⊗ₘ (t ≫ s)) ≫ μ[A.group.X] = value A b (E' z) := by
    simp only [mul_eq_mul, comp_mul, tensorHom_fst, tensorHom_snd]
    change (z ≫ p₁ ≫ s) * (z ≫ p₂ ≫ s) = _
    rw [← Category.assoc z p₁, ← Category.assoc z p₂, hs, hs]
    exact ((valueHom A b).map_mul (Multiplicative.ofAdd (E (z ≫ p₁)))
      (Multiplicative.ofAdd (E (z ≫ p₂)))).symm
  exact existsUnique_factor_of_divisor_cover ha hf hrel _ E' (prodValue P a q hq)
    _ (prodValue B f r hr)
/-- A dominant morphism between integral varieties in characteristic zero is
smooth at the generic point. -/
theorem smooth_at_generic_of_dominant [CharZero K] {V Y : Scheme.{u}}
    [IsIntegral V] [IsIntegral Y] (t : Y ⟶ Spec (.of K))
    (q : V ⟶ Y) [IsDominant q] [LocallyOfFinitePresentation q] :
    (q.stalkMap (genericPoint V)).hom.FormallySmooth := by
  have hg : q (genericPoint V) = genericPoint Y := by
    apply ((genericPoint_spec Y).eq _).symm
    simpa only [Set.image_univ, q.denseRange.closure_range] using
      (genericPoint_spec V).image q.continuous
  have hfield : IsField (Y.presheaf.stalk (q (genericPoint V))) := by
    rw [hg]
    exact Field.toIsField Y.functionField
  let : Field (Y.presheaf.stalk (q (genericPoint V))) := hfield.toField
  let e : K →+* Y.presheaf.stalk (q (genericPoint V)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ t.appTop ≫ Y.presheaf.germ ⊤ _ trivial).hom
  have : CharZero (Y.presheaf.stalk (q (genericPoint V))) :=
    charZero_of_injective_ringHom e.injective
  have := LocallyOfFiniteType.stalkMap q (genericPoint V)
  algebraize [(q.stalkMap (genericPoint V)).hom]
  exact Algebra.FormallySmooth.of_perfectField
/-- In characteristic zero, a dominant integral parameter variety for a divisor
sum suffices to algebraize every pointed map preserving the divisor relations. -/
theorem factor_of_dominant_divisor_family [CharZero K] {X : Over (Spec (.of K))}
    [GeometricallyReduced X.hom] [LocallyOfFiniteType X.hom]
    {P B : AbelianScheme (Spec (.of K))} {c : Over.mk (𝟙 _) ⟶ X}
    {a : X ⟶ P.group.X} (ha : c ≫ a = η[P.group.X])
    {f : X ⟶ B.group.X} (hf : c ≫ f = η[B.group.X])
    (hrel : relations P a ⊆ relations B f)
    {V : Over (Spec (.of K))} [IsIntegral V.left] (q : V ⟶ P.group.X)
    [LocallyOfFinitePresentation q.left] [IsDominant q.left]
    (E : Points V → DivisorZero X) (hq : ∀ v, v ≫ q = value P a (E v))
    (r : V ⟶ B.group.X) (hr : ∀ v, v ≫ r = value B f (E v)) :
    ∃! h : P.group.X ⟶ B.group.X, IsMonHom h ∧ a ≫ h = f := by
  have := P.smooth
  have := P.proper
  have := P.connected
  have : IsIntegral P.group.X.left :=
    Lib.AbelianHomExtension.integral_smooth_connected_group K P.group.X
  exact factor_of_smooth_divisor_family ha hf hrel q (genericPoint V.left)
    (smooth_at_generic_of_dominant P.group.X.hom q.left) E hq r hr
noncomputable def tupleDivisor {X : Over (Spec (.of K))} (c : Over.mk (𝟙 _) ⟶ X)
    (n : ℕ) (v : Points (piObj (fun _ : Fin n => X))) : DivisorZero X :=
  ∑ i, pointDifference (v ≫ Pi.π (fun _ : Fin n => X) i) (toUnit _ ≫ c)
/-- The regular Abel sum on ordered tuples evaluates the associated divisor. -/
theorem sumMap_eq_value {X : Over (Spec (.of K))}
    (c : Over.mk (𝟙 _) ⟶ X) (A : AbelianScheme (Spec (.of K)))
    (a : X ⟶ A.group.X) (h : c ≫ a = η[A.group.X])
    (n : ℕ) (v : Points (piObj (fun _ : Fin n => X))) :
    v ≫ Lib.AbelSum.sumMap A a n = value A a (tupleDivisor c n v) := by
  have := A.commutative
  let d := fun i : Fin n => pointDifference (v ≫ Pi.π (fun _ : Fin n => X) i) (toUnit _ ≫ c)
  change v ≫ (∏ i, Pi.π (fun _ : Fin n => X) i ≫ a) = value A a (∑ i, d i)
  let H : (piObj (fun _ : Fin n => X) ⟶ A.group.X) →* Points A.group.X :=
    ((yonedaGrp.obj A.group).map v.op).hom
  change H (∏ i, Pi.π (fun _ : Fin n => X) i ≫ a) = (valueHom A a) (Multiplicative.ofAdd (∑ i, d i))
  rw [map_prod, ofAdd_sum, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change v ≫ Pi.π (fun _ : Fin n => X) i ≫ a = value A a (d i)
  rw [value_pointDifference, Category.assoc (toUnit _) c a, h]
  change v ≫ Pi.π (fun _ : Fin n => X) i ≫ a = ((v ≫ Pi.π (fun _ : Fin n => X) i) ≫ a) / 1
  rw [div_one, Category.assoc]
end Submission.Lib.DominantDivisorFamily
