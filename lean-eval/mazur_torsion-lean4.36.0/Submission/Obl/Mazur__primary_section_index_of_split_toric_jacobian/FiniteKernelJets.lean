import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.AugmentationJets
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GenericFiberCoordinate
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
open AlgebraicGeometry CategoryTheory MonObj GrpObj IsLocalRing Kummer
open Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
universe u
noncomputable section
set_option maxHeartbeats 100000
variable {R : Type u} [CommRing R]
variable {X Y : Over (Spec (.of R))} [GrpObj X] [GrpObj Y]
variable {f : X ⟶ Y} [IsMonHom f] (H : FiberPresentation f 1)
private def augmentation : H.ring →ₐ[R] R := (kernelPoint H R).symm 1
private theorem identityPoint (D : Type u) [CommRing D] [Algebra R D] :
    (kernelPoint H D ((Algebra.ofId R D).comp (augmentation H))).val = 1 := by
  rw [kernelPoint_natural, augmentation, Equiv.apply_symm_apply, Subgroup.coe_one, comp_one]
private theorem formallyUnramified_of_kernel_lifts
    (unique : ∀ {T U : Type u} [CommRing T] [Algebra R T] [CommRing U] [Algebra R U]
      (q : T →ₐ[R] U), RingHom.ker q.toRingHom ^ 2 = ⊥ → ∀ c : H.ring →ₐ[R] T,
      q.comp c = (Algebra.ofId R U).comp (augmentation H) →
      c = (Algebra.ofId R T).comp (augmentation H)) :
    FormallyUnramified f.left := by
  apply FormallyUnramified.of_hom_ext
  intro T U φ _ hφ g₁ g₂ hr ht
  let b := Spec.preimage (g₁ ≫ X.hom)
  let : Algebra R T := b.hom.toAlgebra
  let : Algebra R U := (b ≫ φ).hom.toAlgebra
  let q : T →ₐ[R] U := ⟨φ.hom, fun _ ↦ rfl⟩
  have hb : Spec.map b = g₁ ≫ X.hom := Spec.map_preimage _
  have hbase : g₂ ≫ X.hom = g₁ ≫ X.hom := by
    rw [← f.w, ← Category.assoc, ← ht, Category.assoc]
  let x : test R T ⟶ X := Over.homMk g₁ hb.symm
  let y : test R T ⟶ X := Over.homMk g₂ (hbase.trans hb.symm)
  have hp : testGroupMap f T x = testGroupMap f T y := Over.OverMorphism.ext ht
  have hs : testMap q ≫ x = testMap q ≫ y := Over.OverMorphism.ext hr
  let z : (testGroupMap f T).ker := ⟨x/y, by rw [MonoidHom.mem_ker, map_div, hp, div_self']⟩
  let c := (kernelPoint H T).symm z
  have hc : kernelPoint H T c = z := (kernelPoint H T).apply_symm_apply _
  have he : q.comp c = (Algebra.ofId R U).comp (augmentation H) := by
    apply (kernelPoint H U).injective
    apply Subtype.ext
    rw [kernelPoint_natural, hc, identityPoint]
    change testMap q ≫ (x/y) = 1
    rw [GrpObj.comp_div, hs, div_self']
  have e := unique q hφ c he
  have eq : x/y = 1 := (congrArg Subtype.val hc).symm.trans (e ▸ identityPoint H T)
  exact congrArg Over.Hom.left (div_eq_one.mp eq)
/-- Formal unramifiedness of the identity fiber suffices for étaleness of a flat
locally finitely presented group homomorphism. -/
theorem etale_of_unramified_kernel [Algebra.FormallyUnramified R H.ring] [Flat f.left]
    [LocallyOfFinitePresentation f.left] : Etale f.left := by
  have : FormallyUnramified f.left := formallyUnramified_of_kernel_lifts H (by
    intro T _ _ U _ _ q hq c hc
    apply Algebra.FormallyUnramified.lift_unique' q ⟨2, hq⟩
    exact hc.trans (AlgHom.ext fun r ↦ (q.commutes (augmentation H r)).symm))
  exact Etale.of_formallyUnramified_of_flat f.left
private theorem formallyUnramified_of_idempotent
    (hi : IsIdempotentElem (RingHom.ker (augmentation H).toRingHom)) :
    FormallyUnramified f.left :=
  formallyUnramified_of_kernel_lifts H (fun _ hq _ hc ↦
    AugmentationJets.eq_of_idempotent (augmentation H) hi _ hq _ hc)
variable [IsLocalRing R] [IsNoetherianRing R]
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
local instance : Module Rᵐᵒᵖ (ResidueField R) :=
  Module.compHom (ResidueField R) (RingEquiv.toOpposite R).symm.toRingHom
local instance : IsCentralScalar R (ResidueField R) := ⟨fun _ _ ↦ rfl⟩
private abbrev Thick (R : Type u) [CommRing R] [IsLocalRing R] := TrivSqZeroExt R (ResidueField R)
private def thickTestIso : thickening sR (ResidueField R) ≅ test R (Thick R) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ 𝟙 _
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
private theorem specSelf (R : Type u) [CommRing R] : (test R R).hom = 𝟙 _ := by
  have e : CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  exact (congrArg Spec.map e).trans (Spec.map_id _)
private def rebase {V W : Scheme.{u}} (g h : V ⟶ W) (e : h = g) : Over.mk g ⟶ Over.mk h :=
  Over.homMk (𝟙 V) ((Category.id_comp h).trans e)
private abbrev selfTest : Over.mk sR ⟶ test R R :=
  rebase sR (test R R).hom (specSelf R)
omit [IsNoetherianRing R] in
private theorem zeroSection_test : zeroSection sR ≫ (thickTestIso (R := R)).hom =
    (selfTest (R := R)) ≫ testMap (TrivSqZeroExt.fstHom R R (ResidueField R)) := by
  apply Over.OverMorphism.ext
  let φ := CommRingCat.ofHom (TrivSqZeroExt.fstHom R R (ResidueField R)).toRingHom
  change Spec.map φ ≫ 𝟙 (Spec (.of (Thick R))) = 𝟙 (Spec (.of R)) ≫ Spec.map φ
  exact (Category.comp_id (Spec.map φ)).trans (Category.id_comp (Spec.map φ)).symm
/-- Triviality of the tangent kernel on residue-field coefficients forces a
finite flat, locally finitely presented group homomorphism to be étale. -/
theorem etale_of_residue_tangent_kernel [AlgebraicGeometry.IsFinite f.left] [Flat f.left]
    [Surjective f.left] [LocallyOfFinitePresentation f.left]
    (hz : ∀ z : jets X (ResidueField R), mapJets (ResidueField R) f z = 1 → z = 1) :
    Etale f.left := by
  obtain ⟨P⟩ := exists_fiberPresentation f 1
  have := P.finite
  have : FormallyUnramified f.left := by
    apply formallyUnramified_of_idempotent P
    apply AugmentationJets.idempotent_of_unique_lift
    intro b hb
    let x := kernelPoint P (Thick R) b
    let i := (thickTestIso (R := R)).hom
    let j := (selfTest (R := R))
    let t := TrivSqZeroExt.fstHom R R (ResidueField R)
    have hx : testMap t ≫ x.val = 1 := by
      rw [← kernelPoint_natural, show t.comp b = augmentation P from hb, augmentation, Equiv.apply_symm_apply]
      rfl
    let z : jets X (ResidueField R) := ⟨i ≫ x.val, by
      change zeroSection sR ≫ i ≫ x.val = 1
      rw [← Category.assoc, show zeroSection sR ≫ i = j ≫ testMap t from zeroSection_test,
        Category.assoc, hx, comp_one]⟩
    have he : mapJets (ResidueField R) f z = 1 := by
      apply Subtype.ext
      change (i ≫ x.val) ≫ f = 1
      rw [Category.assoc, show x.val ≫ f = 1 from MonoidHom.mem_ker.mp x.prop, comp_one]
    have e : i ≫ x.val = i ≫ 1 := (congrArg Subtype.val (hz z he)).trans (comp_one i).symm
    apply (kernelPoint P (Thick R)).injective
    apply Subtype.ext
    exact ((cancel_epi i).mp e).trans (identityPoint P (Thick R)).symm
  exact Etale.of_formallyUnramified_of_flat f.left
/-- An isogeny with kernel killed by an integer nonzero in the residue field is étale. -/
theorem etale_of_invertible_kernel_exponent [AlgebraicGeometry.IsFinite f.left] [Flat f.left]
    [Surjective f.left] [LocallyOfFinitePresentation f.left] (n : ℕ) (hn : (n : ResidueField R) ≠ 0)
    (hk : ∀ (D : Type u) [CommRing D] [Algebra R D] (x : (testGroupMap f D).ker), x^n = 1) :
    Etale f.left := by
  apply etale_of_residue_tangent_kernel
  intro z hz
  let i := thickTestIso (R := R)
  let x : (testGroupMap f (Thick R)).ker := ⟨i.inv ≫ z.val, by
    change (i.inv ≫ z.val) ≫ f = 1
    rw [Category.assoc, show z.val ≫ f = 1 from congrArg Subtype.val hz, comp_one]⟩
  have he : i.inv ≫ z.val^n = i.inv ≫ 1 :=
    (show i.inv ≫ z.val^n = (i.inv ≫ z.val)^n by rw [MonObj.comp_pow]).trans ((congrArg Subtype.val (hk _ x)).trans (comp_one _).symm)
  have hp := (cancel_epi i.inv).mp he
  let v := n • (LinearMap.id : ResidueField R →ₗ[R] ResidueField R)
  have hv : Function.Injective v := fun a b e ↦
    mul_left_cancel₀ hn (by simpa [v, nsmul_eq_mul] using e)
  apply Subtype.ext
  apply change_injective v hv
  exact (pow_eq_change sR z.val z.prop n).symm.trans (hp.trans (comp_one _).symm)
/-- Each non-étale finite flat isogeny with injective integral tangent map
costs a factor of the residue prime in the tangent index. -/
theorem residue_prime_dvd_index_of_not_etale [IsDomain R] [IsCommMonObj X] [IsCommMonObj Y]
    [Smooth X.hom] [AlgebraicGeometry.IsFinite f.left] [Flat f.left] [Surjective f.left]
    [LocallyOfFinitePresentation f.left] (ℓ : ℕ) (hp : ℓ.Prime) (hℓ : (ℓ : R) ≠ 0)
    (hmax : maximalIdeal R = Ideal.span {(ℓ : R)}) (hne : ¬ Etale f.left)
    (hinj : Function.Injective (mapJets R f)) :
    ℓ ∣ (mapJets R f).range.index := by
  classical
  by_contra h
  exact hne (etale_of_residue_tangent_kernel fun z hz ↦ by
    by_contra hn
    exact h (prime_dvd_tangent_index X ℓ hℓ hmax hp f hinj z hn hz))
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
