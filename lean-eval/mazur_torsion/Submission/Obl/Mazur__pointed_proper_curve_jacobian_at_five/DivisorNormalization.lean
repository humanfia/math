import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.RelativeNormalization
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Stein
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory Limits
universe u
set_option backward.isDefEq.respectTransparency false
/-- A radical principal ideal is contracted from any integral extension. -/
theorem dvd_of_integral_extension {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hi : Function.Injective (algebraMap R S))
    {r a : R} (hr : (Ideal.span {r}).IsRadical)
    (ha : algebraMap R S r ∣ algebraMap R S a) : r ∣ a := by
  rw [← Ideal.mem_span_singleton, ← hr.radical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
  intro p hp
  have := hp.2
  obtain ⟨Q, -, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S)
    (by simp [Ideal.under, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hi])
  have h : r ∈ p := hp.1 (Ideal.subset_span (Set.mem_singleton r))
  rw [← hQ] at h ⊢
  exact Q.mem_of_dvd ha h
/-- If a principal divisor is reduced and its complement schematically dense,
the ring is relatively integrally closed in the coordinate ring of the complement. -/
theorem exists_eq_of_integral_away {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (hi : Function.Injective (algebraMap R S))
    (hr : (Ideal.span {r}).IsRadical) {x : S} (hx : IsIntegral R x) :
    ∃ a : R, algebraMap R S a = x := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj r x
  induction n generalizing a with
  | zero => exact ⟨a, by simpa using e.symm⟩
  | succ n ih =>
    let T := integralClosure R S
    have hit : Function.Injective (algebraMap R T) := fun a b h ↦ hi (congrArg Subtype.val h)
    have hdiv : algebraMap R T r ∣ algebraMap R T a := by
      refine ⟨⟨x * algebraMap R S r ^ n, hx.mul ((isIntegral_algebraMap).pow n)⟩, Subtype.ext ?_⟩
      change algebraMap R S a = algebraMap R S r * (x * algebraMap R S r ^ n)
      rw [← e, pow_succ]
      ac_rfl
    obtain ⟨b, rfl⟩ := dvd_of_integral_extension hit hr hdiv
    apply ih b
    apply (IsLocalization.Away.algebraMap_isUnit (S := S) r).mul_left_inj.mp
    simpa only [pow_succ, map_mul, mul_assoc, mul_comm, mul_left_comm] using e
variable {X Y Z T : Scheme.{u}}
/-- A schematically dominant morphism with relatively integrally closed affine sections
has trivial relative normalization. -/
theorem isIso_fromNormalization_of_integral_sections (j : X ⟶ Y)
    [QuasiCompact j] [QuasiSeparated j] [IsSchemeTheoreticallyDominant j]
    (h : ∀ (U : Y.Opens), IsAffineOpen U →
      ∀ x : Γ(X,j ⁻¹ᵁ U), (j.app U).hom.IsIntegralElem x → ∃ a, j.app U a = x) :
    IsIso j.fromNormalization := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro y
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) (by simp)
  refine ⟨U, hy, (isIso_morphismRestrict_iff_isIso_app _ hU).mpr ?_⟩
  rw [j.fromNormalization_app hU, isIso_comp_right_iff]
  let := (j.app U).hom.toAlgebra
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fun a b e ↦ j.app_injective U (congrArg Subtype.val e), fun x ↦ ?_⟩
  obtain ⟨a, e⟩ := h U hU x.1 x.2
  exact ⟨a, Subtype.ext e⟩
/-- Maps to an integral scheme over the target extend from a relatively integrally closed
dense open whenever their composites extend. -/
theorem lift_of_normalization_iso (j : X ⟶ Y) [QuasiCompact j] [QuasiSeparated j]
    [IsIso j.fromNormalization] (a : X ⟶ T) (b : Y ⟶ Z) (m : T ⟶ Z) [IsIntegralHom m]
    (w : a ≫ m = j ≫ b) : ∃ s : Y ⟶ T, j ≫ s = a ∧ s ≫ m = b := by
  let t := j.normalizationDesc (pullback.lift a j w) (pullback.snd m b) (by simp)
  have h₁ : j.toNormalization ≫ t = pullback.lift a j w := j.toNormalization_normalizationDesc ..
  have h₂ : t ≫ pullback.snd m b = j.fromNormalization := j.normalizationDesc_comp ..
  refine ⟨inv j.fromNormalization ≫ t ≫ pullback.fst m b, ?_, ?_⟩
  · nth_rw 1 [← j.toNormalization_fromNormalization]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, h₁, pullback.lift_fst]
  · simp [pullback.condition, reassoc_of% h₂]
/-- The base ring acts on the sections of each open in a scheme over an affine base. -/
noncomputable def sectionMap {R : CommRingCat.{u}} (g : X ⟶ Spec R) (U : X.Opens) : R ⟶ Γ(X,U) :=
  (Scheme.ΓSpecIso R).inv ≫ g.appLE ⊤ U (by simp)
theorem isPushout_affine_sections {R S : CommRingCat.{u}} {φ : R ⟶ S}
    {g : X ⟶ Spec R} {g' : Y ⟶ Spec S} {j : Y ⟶ X} (H : IsPullback j g' g (Spec.map φ))
    {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout (sectionMap g U) φ (j.app U) (sectionMap g' (j ⁻¹ᵁ U)) := by
  have h := (isIso_pushoutSection_iff H (UT := ⊤) (US := ⊤) (by simp) (UX := U) (by simp)
    (UY := j ⁻¹ᵁ U) (by simp)).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hU)
  refine h.of_iso (Scheme.ΓSpecIso R) (.refl _) (Scheme.ΓSpecIso S) (.refl _) ?_ ?_ ?_ ?_
  · simp [sectionMap]
  · simp [Scheme.Hom.appLE]
  · simp [Scheme.Hom.appLE_eq_app]
  · simp [sectionMap]
/-- The kernel on affine sections of the pullback of a closed fiber is the extended ideal. -/
theorem ker_closed_fiber_app {R : Type u} [CommRing R] (I : Ideal R) (g : X ⟶ Spec (.of R))
    {U : X.Opens} (hU : IsAffineOpen U) :
    let j := pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    RingHom.ker (j.app U).hom = I.map (sectionMap g U).hom := by
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let j := pullback.fst g (Spec.map φ)
  let f := sectionMap g U
  let J := I.map f.hom
  let q := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let t := CommRingCat.ofHom (Ideal.quotientMap J f.hom Ideal.le_comap_map)
  have h := isPushout_affine_sections (.of_hasPullback g (Spec.map φ)) hU
  have he : f ≫ q = φ ≫ t := rfl
  change RingHom.ker (j.app U).hom = J
  apply le_antisymm
  · intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q a = 0
    rw [← h.inl_desc q t he, CommRingCat.comp_apply, RingHom.mem_ker.mp ha, map_zero]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change (f ≫ j.app U) a = 0
    rw [h.w, CommRingCat.comp_apply]
    change sectionMap (pullback.snd g (Spec.map φ)) (j ⁻¹ᵁ U) (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
/-- Localization at a base parameter commutes with passage to an affine chart of a scheme. -/
theorem isLocalization_away_app {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (g : X ⟶ Spec (.of R)) {U : X.Opens} (hU : IsAffineOpen U) :
    let j := pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    letI := (j.app U).hom.toAlgebra
    IsLocalization.Away (sectionMap g U r) Γ(pullback g (Spec.map (CommRingCat.ofHom (algebraMap R S))),j ⁻¹ᵁ U) := by
  let φ := CommRingCat.ofHom (algebraMap R S)
  let j := pullback.fst g (Spec.map φ)
  let k := pullback.snd g (Spec.map φ)
  let f := sectionMap g U
  let f' := sectionMap k (j ⁻¹ᵁ U)
  have h := isPushout_affine_sections (.of_hasPullback g (Spec.map φ)) hU
  let := f.hom.toAlgebra
  let := (j.app U).hom.toAlgebra
  let := f'.hom.toAlgebra
  let := (f ≫ j.app U).hom.toAlgebra
  have : IsScalarTower R Γ(X,U) Γ(pullback g (Spec.map φ),j ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower R S Γ(pullback g (Spec.map φ),j ⁻¹ᵁ U) := .of_algebraMap_eq' congr(($h.w).hom)
  have hp : Algebra.IsPushout R Γ(X,U) S Γ(pullback g (Spec.map φ),j ⁻¹ᵁ U) := CommRingCat.isPushout_iff_isPushout.mp h
  have H := (Algebra.isLocalization_iff_isPushout (.powers r) S).mpr hp
  change IsLocalization (.powers (algebraMap R Γ(X,U) r)) Γ(pullback g (Spec.map φ), j ⁻¹ᵁ U)
  simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using H
/-- A flat scheme with reduced fiber at a principal divisor is relatively normal in the
complement of that fiber. -/
theorem isIso_fromNormalization_away {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (g : X ⟶ Spec (.of R)) [Flat g]
    [IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R S)))]
    [AlgebraicGeometry.IsReduced (pullback g
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))))] :
    IsIso (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R S)))).fromNormalization := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let j := pullback.fst g i
  apply isIso_fromNormalization_of_integral_sections j
  intro U hU x hx
  let := (j.app U).hom.toAlgebra
  have : IsLocalization.Away (sectionMap g U r) Γ(pullback g i,j ⁻¹ᵁ U) :=
    isLocalization_away_app (S := S) r g hU
  refine exists_eq_of_integral_away (sectionMap g U r) (j.app_injective U) ?_ hx
  let js := pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r}))))
  have h := ker_closed_fiber_app (Ideal.span {r}) g hU
  rw [Ideal.map_span, Set.image_singleton] at h
  rw [← h, RingHom.ker_eq_comap_bot]
  exact Ideal.isRadical_bot.comap _
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
