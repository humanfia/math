import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.DivisorNormalization
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory Limits
universe u
set_option backward.isDefEq.respectTransparency false
/-- Relative integral closure in the localization implies contraction of the principal
ideal from every integral extension into which the ring embeds. -/
theorem dvd_of_relatively_closed {D B L : Type*} [CommRing D] [CommRing B] [CommRing L]
    [Algebra D B] [Algebra D L] (r a : D) [IsLocalization.Away r L]
    (hi : Function.Injective (algebraMap D B)) (hj : Function.Injective (algebraMap D L))
    (hc : ∀ x : L, IsIntegral D x → ∃ b, algebraMap D L b = x)
    (b : B) (hb : IsIntegral D b) (ha : algebraMap D B a = algebraMap D B r * b) : r ∣ a := by
  let B' := Localization.Away (algebraMap D B r)
  have : IsLocalization.Away ((Algebra.ofId D B) r) B' :=
    inferInstanceAs (IsLocalization.Away (algebraMap D B r) (Localization.Away _))
  let f := IsLocalization.Away.mapₐ L B' (Algebra.ofId D B) r
  have hf : Function.Injective f := IsLocalization.Away.mapₐ_injective_of_injective (f := Algebra.ofId D B) r hi
  obtain ⟨x, hx⟩ : algebraMap D L r ∣ algebraMap D L a := (IsLocalization.Away.algebraMap_isUnit r).dvd
  have he : f x = algebraMap B B' b := by
    apply (IsLocalization.Away.algebraMap_isUnit (S := B') (algebraMap D B r)).mul_right_inj.mp
    have e := congrArg f hx
    rw [map_mul, f.commutes, f.commutes] at e
    rw [IsScalarTower.algebraMap_apply D B B' a, ha, map_mul] at e
    rw [← IsScalarTower.algebraMap_apply D B B' r]
    exact e.symm
  obtain ⟨d, hd⟩ := hc x ((isIntegral_algHom_iff f hf).mp
    (he ▸ hb.map (IsScalarTower.toAlgHom D B B')))
  exact ⟨d, hj (by rw [map_mul, hd, ← hx])⟩
variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}
@[reassoc] theorem sectionMap_restrict (g : X ⟶ Spec R) {U V : X.Opens} (h : V ≤ U) :
    sectionMap g U ≫ X.presheaf.map (homOfLE h).op = sectionMap g V := by
  simp [sectionMap]
@[reassoc] theorem sectionMap_app (g : X ⟶ Spec R) (q : Y ⟶ X) (U : X.Opens) :
    sectionMap g U ≫ q.app U = sectionMap (q ≫ g) (q ⁻¹ᵁ U) := by
  simp only [sectionMap, Category.assoc, q.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
theorem sectionMap_comp_Spec (g : X ⟶ Spec S) (φ : R ⟶ S) (U : X.Opens) :
    sectionMap (g ≫ Spec.map φ) U = φ ≫ sectionMap g U := by
  simp [sectionMap, Scheme.Hom.appLE, ← Scheme.ΓSpecIso_inv_naturality_assoc]
/-- Sections on an arbitrary open of a flat scheme have no base-parameter torsion. -/
theorem regular_sectionMap {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (r : R) [IsLocalization.Away r K]
    [IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R K)))]
    (g : X ⟶ Spec (.of R)) [Flat g] (U : X.Opens) :
    IsLeftRegular (sectionMap g U r) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let j := pullback.fst g i
  let k := pullback.snd g i
  have h : j.app U (sectionMap g U r) = sectionMap k (j ⁻¹ᵁ U) (algebraMap R K r) := by
    change (sectionMap g U ≫ j.app U) r = _
    rw [sectionMap_app, show j ≫ g = k ≫ i from pullback.condition, sectionMap_comp_Spec]
    rfl
  have hu : IsUnit (j.app U (sectionMap g U r)) := h ▸
    (IsLocalization.Away.algebraMap_isUnit (S := K) r).map (sectionMap k (j ⁻¹ᵁ U)).hom
  intro a b e
  apply j.app_injective U
  exact hu.mul_right_inj.mp (by simpa only [map_mul] using congrArg (j.app U) e)
/-- A section vanishing on the closed fiber is divisible by its parameter even on
nonaffine opens. Flatness gives uniqueness of the local quotients on overlaps. -/
theorem dvd_of_closed_fiber_zero {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (r : R) [IsLocalization.Away r K]
    [IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R K)))]
    (g : X ⟶ Spec (.of R)) [Flat g] {U : X.Opens} (a : Γ(X,U))
    (ha : (pullback.fst g (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {r}))))).app U a = 0) : sectionMap g U r ∣ a := by
  classical
  let j := pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r}))))
  choose V hV hx hVU using fun x : U ↦ exists_isAffineOpen_mem_and_subset x.property
  change ∀ x, V x ≤ U at hVU
  have hcov : U ≤ iSup V := fun x h ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,h⟩, hx _⟩
  have hloc (x : U) : sectionMap g (V x) r ∣ X.presheaf.map (homOfLE (hVU x)).op a := by
    rw [← Ideal.mem_span_singleton]
    have e := ker_closed_fiber_app (Ideal.span {r}) g (hV x)
    rw [Ideal.map_span, Set.image_singleton] at e
    rw [← e, RingHom.mem_ker]
    change (X.presheaf.map (homOfLE (hVU x)).op ≫ j.app (V x)) a = 0
    rw [j.naturality, CommRingCat.comp_apply, ha, map_zero]
  choose b hb using hloc
  have hres (x : U) {W : X.Opens} (h : W ≤ V x) :
      X.presheaf.map (homOfLE (h.trans (hVU x))).op a =
        sectionMap g W r * X.presheaf.map (homOfLE h).op (b x) := by
    have e := congrArg (X.presheaf.map (homOfLE h).op) (hb x)
    rw [map_mul, show X.presheaf.map (homOfLE h).op (sectionMap g (V x) r) =
      sectionMap g W r from congr($(sectionMap_restrict g h) r),
      ← CommRingCat.comp_apply, ← Functor.map_comp] at e
    exact e
  have hcomp : TopCat.Presheaf.IsCompatible X.presheaf V b := by
    intro x y
    apply regular_sectionMap (K := K) r g (V x ⊓ V y)
    exact (hres x inf_le_left).symm.trans (hres y inf_le_right)
  obtain ⟨b', hb', -⟩ := X.sheaf.existsUnique_gluing' V U (fun x ↦ homOfLE (hVU x)) hcov b hcomp
  change ↑Γ(X,U) at b'
  refine ⟨b', X.sheaf.eq_of_locally_eq' V U (fun x ↦ homOfLE (hVU x)) hcov _ _ fun x ↦ ?_⟩
  have eb : X.presheaf.map (homOfLE (hVU x)).op b' = b x := hb' x
  change X.presheaf.map (homOfLE (hVU x)).op a = X.presheaf.map (homOfLE (hVU x)).op
    (sectionMap g U r * (b' : Γ(X,U)))
  rw [map_mul, eb, show X.presheaf.map (homOfLE (hVU x)).op (sectionMap g U r) =
      sectionMap g (V x) r from congr($(sectionMap_restrict g (hVU x)) r)]
  exact hb x
/-- Triviality of relative normalization detects integral sections on each affine chart. -/
theorem integral_sections_of_isIso_fromNormalization (j : Y ⟶ X) [QuasiCompact j]
    [QuasiSeparated j] [IsIso j.fromNormalization] {U : X.Opens} (hU : IsAffineOpen U)
    (x : Γ(Y,j ⁻¹ᵁ U)) (hx : (j.app U).hom.IsIntegralElem x) : ∃ a, j.app U a = x := by
  let := (j.app U).hom.toAlgebra
  have hi : IsIso (j.fromNormalization.app U) := inferInstance
  rw [j.fromNormalization_app hU, isIso_comp_right_iff] at hi
  obtain ⟨a, e⟩ := (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom
    (algebraMap Γ(X,U) (integralClosure Γ(X,U) Γ(Y,j ⁻¹ᵁ U))))).surjective ⟨x, hx⟩
  exact ⟨a, congrArg Subtype.val e⟩
/-- For a flat target relatively normal in the generic open, a proper dominant map
from a flat source stays schematically dominant after passing to the principal fiber. -/
theorem dominant_on_closed_fiber {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (r : R) [IsLocalization.Away r K]
    [IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R K)))]
    (q : X ⟶ Y) [UniversallyClosed q] [IsSchemeTheoreticallyDominant q]
    (g : Y ⟶ Spec (.of R)) [Flat g] [Flat (q ≫ g)]
    [IsIso (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization] :
    let s := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))
    let m : Over.mk (q ≫ g) ⟶ Over.mk g := Over.homMk q
    IsSchemeTheoreticallyDominant (((Over.pullback s).map m).left) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let s := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))
  let m : Over.mk (q ≫ g) ⟶ Over.mk g := Over.homMk q
  let p := ((Over.pullback s).map m).left
  let j := pullback.fst g s
  let j' := pullback.fst (q ≫ g) s
  let k := pullback.fst g i
  have hs : IsClosedImmersion s := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have sq : IsPullback p j' j q := Submission.Lib.GroupHomExtension.base_change_square s m
  have : QuasiCompact p := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  change IsSchemeTheoreticallyDominant p
  constructor
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens ↦ ⟨j ⁻¹ᵁ U.1, U.2.preimage j⟩)
    (TopologicalSpace.IsOpenCover.comap (iSup_affineOpens_eq_top Y) j.base.hom)
  intro U
  simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, ← le_bot_iff]
  intro z hz
  obtain ⟨a, rfl⟩ := j.app_surjective U.1 U.2 z
  change p.app _ (j.app U.1 a) = 0 at hz
  change j.app U.1 a = 0
  have hz' : j'.app _ (q.app U.1 a) = 0 := by
    change (j' ≫ q).app U.1 a = 0
    rw [← sq.w, Scheme.Hom.comp_app]
    exact hz
  obtain ⟨b, hb⟩ := dvd_of_closed_fiber_zero (K := K) r (q ≫ g) (q.app U.1 a) hz'
  have es : sectionMap (q ≫ g) (q ⁻¹ᵁ U.1) r = q.app U.1 (sectionMap g U.1 r) :=
    congr($(sectionMap_app g q U.1) r).symm
  rw [es] at hb
  let := (q.app U.1).hom.toAlgebra
  let := (k.app U.1).hom.toAlgebra
  have : IsLocalization.Away (sectionMap g U.1 r) Γ(pullback g i,k ⁻¹ᵁ U.1) :=
    isLocalization_away_app (S := K) r g U.2
  have hdiv := dvd_of_relatively_closed (sectionMap g U.1 r) a (q.app_injective U.1)
    (k.app_injective U.1) (integral_sections_of_isIso_fromNormalization k U.2) b
    (Mazur__abelian_hom_connected_finite_factor.integral_app_of_universallyClosed q U.2 b) hb
  apply RingHom.mem_ker.mp
  rw [ker_closed_fiber_app (Ideal.span {r}) g U.2, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]
  exact hdiv
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
