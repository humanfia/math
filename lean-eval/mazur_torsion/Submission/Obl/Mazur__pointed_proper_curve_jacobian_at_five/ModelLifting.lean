import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericModel
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory Limits
universe u
set_option backward.isDefEq.respectTransparency false
variable {S T : Scheme.{u}} {i : T ⟶ S} [QuasiCompact i] [QuasiSeparated i] [IsOpenImmersion i]
variable {A : Over S} {P : Over T} {m : P ⟶ (Over.pullback i).obj A}
/-- Lift a map to the finite model with prescribed generic value. -/
theorem FiniteModel.lift (M : FiniteModel i m) {V : Over S}
    [IsIso (pullback.fst V.hom i).fromNormalization]
    (a : (Over.pullback i).obj V ⟶ P) (b : V ⟶ A)
    (w : a ≫ m = (Over.pullback i).map b) :
    ∃ f : V ⟶ M.N, f ≫ M.inclusion = b ∧ (Over.pullback i).map f = a ≫ M.generic.hom := by
  let j := pullback.fst V.hom i
  let k := pullback.fst M.N.hom i
  let v := (a ≫ M.generic.hom).left ≫ k
  have h : v ≫ M.inclusion.left = j ≫ b.left := by
    change ((a ≫ M.generic.hom).left ≫ k) ≫ M.inclusion.left = _
    rw [Category.assoc, ← (Lib.GroupHomExtension.base_change_square i M.inclusion).w,
      ← Category.assoc, ← Over.comp_left, Category.assoc, M.generic_comp, w]
    exact (Lib.GroupHomExtension.base_change_square i b).w
  have := M.finite
  obtain ⟨l, hl, hl'⟩ := lift_of_normalization_iso j v b.left M.inclusion.left h
  let f : V ⟶ M.N := Over.homMk l (by rw [← M.inclusion.w, ← Category.assoc, hl', b.w])
  refine ⟨f, Over.OverMorphism.ext hl', Over.OverMorphism.ext ((cancel_mono k).mp ?_)⟩
  change ((Over.pullback i).map f).left ≫ k = v
  rw [(Lib.GroupHomExtension.base_change_square i f).w]
  exact hl
section DVR
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
/-- The normalization of a flat scheme in its generic fiber is trivial if its fibers
are geometrically reduced. -/
theorem normalization_iso_of_geometricallyReduced {X : Scheme.{u}} (g : X ⟶ Spec (.of R))
    [Flat g] [GeometricallyReduced g] :
    IsIso (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := fraction_away_uniformizer (K := K) hr
  have : (Ideal.span {r}).IsMaximal :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer r).mp hr) ▸ IsLocalRing.maximalIdeal.isMaximal R
  let := Ideal.Quotient.field (Ideal.span {r})
  have := Lib.GroupHomExtension.generic_point_schematically_dense R K
  let s := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))
  have : IsReduced (pullback g s) := GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback g s)
  exact isIso_fromNormalization_away (S := K) r g
variable {A : Over (Spec (.of R))} {P : Over (Spec (.of K))}
  {m : P ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A}
/-- A proper family with geometrically integral fibers, dominating the model generically,
gives geometric integrality of every fiber of the model. -/
theorem FiniteModel.geometricallyIntegral_of_cover [IsSeparated A.hom]
    (M : FiniteModel (Spec.map (CommRingCat.ofHom (algebraMap R K))) m)
    {W : Over (Spec (.of R))} [IsProper W.hom] [Flat W.hom] [GeometricallyIntegral W.hom]
    (q : W ⟶ M.N)
    [IsDominant (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map q).left)] :
    GeometricallyIntegral M.N.hom := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := fraction_away_uniformizer (K := K) hr
  have : (Ideal.span {r}).IsMaximal :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer r).mp hr) ▸ IsLocalRing.maximalIdeal.isMaximal R
  let := Ideal.Quotient.field (Ideal.span {r})
  let s := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))
  have : IsSchemeTheoreticallyDominant i := Lib.GroupHomExtension.generic_point_schematically_dense R K
  have := M.finite
  have := M.integral
  have := M.flat
  have := M.normalized
  have : IsSeparated M.N.hom := by rw [← M.inclusion.w]; infer_instance
  have : IsProper (q.left ≫ M.N.hom) := q.w ▸ inferInstanceAs (IsProper W.hom)
  have := IsProper.of_comp q.left M.N.hom
  have : IsDominant (pullback.fst W.hom i ≫ q.left) := by
    rw [← (Lib.GroupHomExtension.base_change_square i q).w]
    infer_instance
  have := IsDominant.of_comp (pullback.fst W.hom i) q.left
  have := IsSchemeTheoreticallyDominant.of_isDominant q.left
  have : Flat (q.left ≫ M.N.hom) := q.w ▸ inferInstanceAs (Flat W.hom)
  have : GeometricallyIntegral (q.left ≫ M.N.hom) := q.w ▸ inferInstanceAs (GeometricallyIntegral W.hom)
  let q' : Over.mk (q.left ≫ M.N.hom) ⟶ Over.mk M.N.hom := Over.homMk q.left
  have := dominant_on_closed_fiber (K := K) r q.left M.N.hom
  have : IsSchemeTheoreticallyDominant (((Over.pullback s).map q').left) := this
  have : QuasiCompact (((Over.pullback s).map q').left) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (Lib.GroupHomExtension.base_change_square s q').flip
      (inferInstanceAs (QuasiCompact q.left))
  have : GeometricallyIntegral ((Over.pullback s).obj (Over.mk (q.left ≫ M.N.hom))).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd (q.left ≫ M.N.hom) s))
  have : GeometricallyIntegral (pullback.snd M.N.hom s) :=
    Lib.PrimeChartGenericFiber.geometricallyIntegral_of_dense ((Over.pullback s).map q')
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization r
  have sq := (Lib.GroupHomExtension.base_change_square i q).flip
  have : IsSchemeTheoreticallyDominant (((Over.pullback i).map q).left) :=
    IsSchemeTheoreticallyDominant.of_isPullback sq
  have : QuasiCompact (((Over.pullback i).map q).left) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq (inferInstanceAs (QuasiCompact q.left))
  have : GeometricallyIntegral ((Over.pullback i).obj W).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd W.hom i))
  have : GeometricallyIntegral (pullback.snd M.N.hom i) :=
    Lib.PrimeChartGenericFiber.geometricallyIntegral_of_dense ((Over.pullback i).map q)
  exact geometricallyIntegral_of_away_closed (K := K) r M.N.hom
end DVR
/-- Flat morphisms with geometrically reduced fibers compose when the intermediate
geometric fibers are locally noetherian. -/
theorem geometricallyReduced_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [GeometricallyReduced f] [Flat f] [GeometricallyReduced g] [LocallyOfFiniteType g] :
    GeometricallyReduced (f ≫ g) := by
  constructor
  intro L _ i W a b h
  let q := pullback.lift (a ≫ f) b (by rw [Category.assoc, h.w])
  have sq : IsPullback a q f (pullback.fst g i) := by
    apply IsPullback.of_bot _ (pullback.lift_fst ..).symm (.of_hasPullback g i)
    simpa [q] using h
  have : GeometricallyReduced q := MorphismProperty.of_isPullback sq (inferInstanceAs (GeometricallyReduced f))
  have : Flat q := MorphismProperty.of_isPullback sq (inferInstanceAs (Flat f))
  have : IsReduced (pullback g i) := GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback g i)
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g i)
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian q
open MonoidalCategory in
theorem geometricallyReduced_tensor {S : Scheme.{u}} (V W : Over S) [Flat W.hom]
    [GeometricallyReduced V.hom] [GeometricallyReduced W.hom] [LocallyOfFiniteType V.hom] :
    GeometricallyReduced (V ⊗ W).hom := by
  rw [Over.tensorObj_hom]
  apply geometricallyReduced_comp
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
