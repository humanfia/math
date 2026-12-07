import Submission.ShafarevichKoch.Assembly
import Submission.ShafarevichKoch.ClassGroupTate
import Submission.ShafarevichKoch.FiniteFrontEnd
import Submission.ShafarevichKoch.UnramifiedPlaces
import Submission.ShafarevichKoch.UnitNormTateHZero
import Submission.AnthropicFLT.Theorems.Thm_M4aHerbrand_exists_fundamentalClass_ideleClassGroup
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_tateCohomology_trivial_iso_of_h1_h2
import Submission.AnthropicFLT.Theorems.Thm_NumberField_SIdele_exists_hom_classObj_ideleClassGroup_injective_range_eq
import Submission.AnthropicFLT.Theorems.Thm_NumberField_TateGlobal_index_unitIdelesOutside_sup_range_unitsMap_algebraMap_eq_classNumber
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_tateCohomology_iso_of_shortExact_of_isZero
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_tateCohomology_iso_of_iso
import Submission.AnthropicFLT.Theorems.Thm_Rep_isZero_tateCohomology_of_bijective_card_nsmul
import Submission.AnthropicFLT.Theorems.Thm_Rep_exact_tateDeltaNeg2_tateHneg1Map
import Submission.AnthropicFLT.Theorems.Thm_NumberField_PlaceDecomp_subsingleton_tateCohomology_integerUnits_of_ramificationIdx_eq_one
import Submission.AnthropicFLT.Theorems.Thm_GroupCohomology_RepPi_nonempty_tateH0_obj_linearEquiv
import Submission.AnthropicFLT.Theorems.Thm_GroupCohomology_RepPi_nonempty_tateHneg1_obj_linearEquiv
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_tateH0_coind_linearEquiv
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_tateHneg1_coind_linearEquiv
import Submission.AnthropicFLT.Theorems.Thm_NumberField_InfPlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1
import Submission.AnthropicFLT.Theorems.Thm_GroupCohomology_RepCokernel_seq_shortExact
import Submission.AnthropicFLT.Theorems.Thm_Rep_isZero_tateCohomology_of_isPGroup_of_forall
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_groupCohomology_res_iso_res_range
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_tateCohomology_iso_dimShiftDownObj
import Submission.AnthropicFLT.Theorems.Thm_NumberField_SUnits_sUnits_eq_unit
import Submission.AnthropicFLT.Theorems.Thm_GroupCohomology_RepPi_subsingleton_tateHneg1_obj
import Submission.Compat.Completion
set_option synthInstance.maxHeartbeats 200000

/-!
# Arithmetic bridge for the finite Shafarevich--Koch bound

This module integrates the licensed idèle-class formation and Tate-cohomology
infrastructure vendored from Anthropic's Fermat's Last Theorem development with
the node-local universal-coefficient and unit calculations.
-/

namespace Submission.ShafarevichKoch

open CategoryTheory CategoryTheory.Limits
open IsDedekindDomain NumberField
open UniversalCoefficient

set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000

noncomputable section

local instance schurCharactersModule (G : Type) [Group G] :
    Module (ZMod 3) (SchurCharacters G) :=
  @AddMonoidHom.instModule (ZMod 3) (IntegralH2 G) (ZMod 3)
    inferInstance inferInstance inferInstance inferInstance

local instance anthropicBridgeUnitNormQuotientCharactersModule
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] :
    Module (ZMod 3) (UnitNormQuotientCharacters F L) :=
  @AddMonoidHom.instModule (ZMod 3)
    (Additive (UnitQuotient F (unitNormImage F L))) (ZMod 3)
      inferInstance inferInstance inferInstance inferInstance

private theorem fundamentalShift
    {G : Type} [Group G] [Fintype G]
    (hP : IsPGroup 3 G)
    (C : Rep ℤ G) (u : groupCohomology C 2)
    (h1 : ∀ S : Subgroup G,
      Limits.IsZero (groupCohomology (Rep.res S.subtype C) 1))
    (h2card : ∀ (S : Subgroup G) [Fintype S],
      Nat.card (groupCohomology (Rep.res S.subtype C) 2) = Fintype.card S)
    (h2gen : ∀ S : Subgroup G,
      Submodule.span ℤ
        {(groupCohomology.map S.subtype
          (𝟙 (Rep.res S.subtype C)) 2).hom u} = ⊤)
    (q : ℤ) :
    Nonempty
      ((Rep.trivial ℤ G ℤ).tateCohomology q ≅
        C.tateCohomology (q + 2)) := by
  classical
  obtain ⟨B, i, p, w, hX, hu⟩ := Rep.exists_shortExact_map_two_eq_zero C u
  have hB : ∀ (T : Subgroup G) [Fintype T],
      Limits.IsZero (groupCohomology (Rep.res T.subtype B) 1) ∧
        Limits.IsZero (groupCohomology (Rep.res T.subtype B) 2) := by
    intro T _
    have hXT := Rep.shortExact_map_resFunctor T.subtype hX
    refine
      P2MW.S_Rep_nonempty_tateCohomology_trivial_iso_of_h1_h2.P2mS26D3.vanish
        hXT (h1 T) (Fintype.card T) Fintype.card_ne_zero (h2card T) _
          (h2gen T) ?_ ?_ ?_
    · change
        (groupCohomology.map (MonoidHom.id T)
          ((Rep.resFunctor T.subtype).map i) 2).hom
            ((groupCohomology.map T.subtype
              (𝟙 (Rep.res T.subtype C)) 2).hom u) = 0
      rw [P2MW.S_Rep_nonempty_tateCohomology_trivial_iso_of_h1_h2.P2mS26D3.natRes]
      change
        (groupCohomology.map T.subtype
          (𝟙 (Rep.res T.subtype B)) 2).hom
            (((groupCohomology.functor ℤ G 2).map i).hom u) = 0
      rw [hu]
      exact LinearMap.map_zero _
    · obtain ⟨e⟩ := Rep.nonempty_tateCohomology_res_iso_res_dimShiftDownObj
          T (Rep.trivial ℤ G ℤ) 0
      exact (Nat.card_congr e.toLinearEquiv.toEquiv).symm.trans
        (Rep.natCard_tateCohomology_zero_trivial_int (G := T))
    · obtain ⟨e⟩ := Rep.nonempty_tateCohomology_res_iso_res_dimShiftDownObj
          T (Rep.trivial ℤ G ℤ) 1
      have hzero : Limits.IsZero
          (groupCohomology.H1 (Rep.trivial ℤ T ℤ)) :=
        @ModuleCat.isZero_of_subsingleton _ _ _
          (groupCohomology.subsingleton_H1_trivial_int (G := T))
      exact Limits.IsZero.of_iso hzero e.symm
  have hct : ∀ n : ℤ, Limits.IsZero (B.tateCohomology n) := fun n =>
    Rep.isZero_tateCohomology_of_isPGroup_of_forall hP B
      (fun Q _ _ g hg =>
        ⟨1,
          Limits.IsZero.of_iso (hB g.range).1
            (Rep.nonempty_groupCohomology_res_iso_res_range g hg B 1).some,
          Limits.IsZero.of_iso (hB g.range).2
            (Rep.nonempty_groupCohomology_res_iso_res_range g hg B 2).some⟩)
      n
  obtain ⟨e1⟩ := Rep.nonempty_tateCohomology_iso_dimShiftDownObj
    (Rep.trivial ℤ G ℤ) q
  obtain ⟨e2⟩ := Rep.nonempty_tateCohomology_iso_of_shortExact_of_isZero
    hX (q + 1) (hct (q + 1)) (hct (q + 1 + 1))
  exact ⟨e1 ≪≫ e2 ≪≫ CategoryTheory.eqToIso
    (congrArg (fun n => C.tateCohomology n) (add_assoc q 1 1))⟩

private theorem eq_zero_of_isZero
    {k : Type} [CommRing k] {M : ModuleCat k}
    (h : Limits.IsZero M) (x : M) : x = 0 := by
  have hx := congrArg (fun f : M ⟶ M => f.hom x) (h.eq_of_src (𝟙 M) 0)
  simpa using hx

private theorem range_normBar_eq_submoduleOf_range_norm
    {R G : Type} [CommRing R] [Group G] [Fintype G]
    (A : Rep R G) :
    LinearMap.range A.ρ.normBar =
      (LinearMap.range A.ρ.norm).submoduleOf A.ρ.invariants := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective A.ρ z
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨Representation.Coinvariants.mk A.ρ x, ?_⟩
    apply Subtype.ext
    exact hx

private noncomputable def legacyTateH0EquivTateH0
    {R G : Type} [CommRing R] [Group G] [Fintype G]
    (A : Rep R G) : A.tateH0 ≃+ tateCohomology A 0 := by
  let h := range_normBar_eq_submoduleOf_range_norm A
  let eQ : A.tateH0 ≃ₗ[R]
      (A.ρ.invariants ⧸
        (LinearMap.range A.ρ.norm).submoduleOf A.ρ.invariants) :=
    LinearEquiv.cast
      (M := fun p : Submodule R A.ρ.invariants => A.ρ.invariants ⧸ p) h
  exact eQ.toAddEquiv.trans
    (tateH0IsoNormQuotient A).symm.toLinearEquiv.toAddEquiv

private theorem injective_of_exact
    {k M N P : Type} [CommRing k]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module k M] [Module k N] [Module k P]
    {f : M →ₗ[k] N} {g : N →ₗ[k] P}
    (h : Function.Exact f g) (hz : ∀ x : M, x = 0) :
    Function.Injective g := by
  intro x y hxy
  obtain ⟨c, hc⟩ := (h (x - y)).1 (by rw [map_sub, hxy, sub_self])
  rw [hz c, map_zero] at hc
  exact sub_eq_zero.mp hc.symm

private def characterPullbackAddHom
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : (A →+ ZMod 3) →+ (B →+ ZMod 3) where
  toFun χ := χ.comp (e.symm.toAddMonoidHom)
  map_zero' := by
    ext b
    rfl
  map_add' χ ψ := by
    ext b
    rfl

private noncomputable def emptyIntegerEquivRingOfIntegers
    (L : Type) [Field L] [NumberField L] :
    ((∅ : Set (HeightOneSpectrum (𝓞 L))).integer L) ≃ₐ[𝓞 L] 𝓞 L :=
  (Subalgebra.equivOfEq _ _
      (IsDedekindDomain.integer_empty (R := 𝓞 L) L)).trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 L) L))

private theorem algebraMap_emptyIntegerEquiv_apply
    (L : Type) [Field L] [NumberField L]
    (x : (∅ : Set (HeightOneSpectrum (𝓞 L))).integer L) :
    algebraMap (𝓞 L) L (emptyIntegerEquivRingOfIntegers L x) = x := by
  let e₀ := Subalgebra.equivOfEq
    ((∅ : Set (HeightOneSpectrum (𝓞 L))).integer L)
      (⊥ : Subalgebra (𝓞 L) L)
        (IsDedekindDomain.integer_empty (R := 𝓞 L) L)
  let e₁ := Algebra.botEquivOfInjective
    (IsFractionRing.injective (𝓞 L) L)
  change algebraMap (𝓞 L) L (e₁ (e₀ x)) = (x : L)
  calc
    algebraMap (𝓞 L) L (e₁ (e₀ x)) = ((e₀ x :
        (⊥ : Subalgebra (𝓞 L) L)) : L) :=
      congrArg Subtype.val (e₁.symm_apply_apply (e₀ x))
    _ = (x : L) := rfl

/-- A short exact inclusion induces an isomorphism on degree `-1` Tate
cohomology when the quotient has vanishing degrees `-2` and `-1`. -/
private theorem tateHneg1Map_bijective_of_quotient_isZero
    {k G : Type} [CommRing k] [Group G] [Fintype G]
    {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (hneg2 : Limits.IsZero (X.X₃.tateCohomology (-2)))
    (hneg1 : Limits.IsZero (X.X₃.tateCohomology (-1))) :
    Function.Bijective (Rep.tateHneg1Map X.f) := by
  constructor
  · apply injective_of_exact
      (Rep.exact_tateDeltaNeg2_tateHneg1Map hX)
    intro z
    exact eq_zero_of_isZero hneg2 z
  · intro y
    have hgy : Rep.tateHneg1Map X.g y = 0 :=
      eq_zero_of_isZero hneg1 _
    let y₀ : groupHomology X.X₂ 0 :=
      (groupHomology.H0Iso X.X₂).inv y.1
    have hmap :
        (groupHomology.map (MonoidHom.id G) X.g 0).hom y₀ = 0 := by
      apply (ModuleCat.mono_iff_injective
        (groupHomology.H0Iso X.X₃).hom).mp inferInstance
      rw [map_zero]
      simpa [y₀] using congrArg Subtype.val hgy
    have hyker : y₀ ∈ LinearMap.ker
        (groupHomology.map (MonoidHom.id G) X.g 0).hom := hmap
    change y₀ ∈ LinearMap.ker
      ((groupHomology.mapShortComplex₂ X 0).g).hom at hyker
    rw [← (groupHomology.mapShortComplex₂_exact hX 0).moduleCat_range_eq_ker]
      at hyker
    obtain ⟨x₀, hx₀⟩ := hyker
    change groupHomology X.X₁ 0 at x₀
    change (groupHomology.map (MonoidHom.id G) X.f 0).hom x₀ = y₀ at hx₀
    let xcoinv := (groupHomology.H0Iso X.X₁).hom x₀
    have hcoinv : Rep.coinvariantsMap X.f xcoinv = y.1 := by
      dsimp [xcoinv]
      rw [← groupHomology.map_id_comp_H0Iso_hom_apply X.f x₀, hx₀]
      simp [y₀]
    have hxnorm : X.X₁.ρ.normBar xcoinv = 0 := by
      have hinv : Function.Injective (Rep.invariantsMap X.f) := by
        intro a b hab
        apply Subtype.ext
        exact Rep.seam_f_injective hX (congrArg Subtype.val hab)
      apply hinv
      rw [map_zero]
      change (Rep.invariantsMap X.f ∘ₗ X.X₁.ρ.normBar) xcoinv = 0
      rw [← Rep.normBar_comp_coinvariantsMap X.f]
      rw [LinearMap.comp_apply, hcoinv]
      exact y.2
    refine ⟨⟨xcoinv, hxnorm⟩, ?_⟩
    apply Subtype.ext
    change Rep.coinvariantsMap X.f xcoinv = y.1
    exact hcoinv

private def emptySUnitMulEquiv
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] :
    NumberField.SUnits.sUnits F L (∅ : Finset (HeightOneSpectrum (𝓞 F))) ≃*
      FieldUnits L := by
  let e₁ : NumberField.SUnits.sUnits F L
        (∅ : Finset (HeightOneSpectrum (𝓞 F))) ≃*
      Set.unit (∅ : Set (HeightOneSpectrum (𝓞 L))) L :=
    MulEquiv.subgroupCongr (by
      rw [NumberField.SUnits.sUnits_eq_unit]
      ext w
      simp [NumberField.SUnits.placesAbove])
  let e₂ : Set.unit (∅ : Set (HeightOneSpectrum (𝓞 L))) L ≃*
      ((∅ : Set (HeightOneSpectrum (𝓞 L))).integer L)ˣ :=
    Set.unitEquivUnitsInteger
      (R := 𝓞 L) (K := L)
      (∅ : Set (HeightOneSpectrum (𝓞 L)))
  let e₃ : ((∅ : Set (HeightOneSpectrum (𝓞 L))).integer L)ˣ ≃*
      FieldUnits L :=
    Units.mapEquiv (emptyIntegerEquivRingOfIntegers L).toMulEquiv
  exact e₁.trans (e₂.trans e₃)

private def emptySUnitAddEquiv
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] :
    NumberField.SUnits.sUnitsSubmodule F L
        (∅ : Finset (HeightOneSpectrum (𝓞 F))) ≃+
      Additive (FieldUnits L) where
  toFun x := Additive.ofMul
    (emptySUnitMulEquiv F L ⟨x.1.toMul, x.2⟩)
  invFun u :=
    let x := (emptySUnitMulEquiv F L).symm u.toMul
    ⟨Additive.ofMul x.1, x.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Additive.ext
    exact congrArg Subtype.val
      ((emptySUnitMulEquiv F L).symm_apply_apply ⟨x.1.toMul, x.2⟩)
  right_inv u := by
    apply Additive.ext
    exact (emptySUnitMulEquiv F L).apply_symm_apply u.toMul
  map_add' x y := by
    apply Additive.ext
    exact map_mul (emptySUnitMulEquiv F L)
      ⟨x.1.toMul, x.2⟩ ⟨y.1.toMul, y.2⟩

private theorem emptySUnitAddEquiv_apply
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L]
    (x : NumberField.SUnits.sUnitsSubmodule F L
      (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F)))) :
    Units.map (algebraMap (NumberField.RingOfIntegers L) L)
        (emptySUnitAddEquiv F L x).toMul =
      NumberField.SUnits.val F L
        (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F))) x := by
  apply Units.ext
  change algebraMap (𝓞 L) L
      (emptyIntegerEquivRingOfIntegers L
        ((Set.unitEquivUnitsInteger
          (R := 𝓞 L) (K := L)
          (∅ : Set (HeightOneSpectrum (𝓞 L))))
            ((MulEquiv.subgroupCongr _) ⟨x.1.toMul, x.2⟩))) = _
  rw [algebraMap_emptyIntegerEquiv_apply]
  rfl

private theorem emptySUnitAddEquiv_rho
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L]
    (σ : L ≃ₐ[F] L)
    (x : NumberField.SUnits.sUnitsSubmodule F L
      (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F)))) :
    emptySUnitAddEquiv F L
        ((NumberField.SUnits.sUnitsRep F L
          (∅ : Finset (HeightOneSpectrum
            (NumberField.RingOfIntegers F)))).ρ σ x) =
      (integerUnitRep F L).ρ σ (emptySUnitAddEquiv F L x) := by
  apply Additive.ext
  apply Units.map_injective
    (IsFractionRing.injective (NumberField.RingOfIntegers L) L)
  calc
    Units.map (algebraMap (NumberField.RingOfIntegers L) L)
        (emptySUnitAddEquiv F L
          ((NumberField.SUnits.sUnitsRep F L
            (∅ : Finset (HeightOneSpectrum
              (NumberField.RingOfIntegers F)))).ρ σ x)).toMul =
      NumberField.SUnits.val F L
        (∅ : Finset (HeightOneSpectrum
          (NumberField.RingOfIntegers F)))
        ((NumberField.SUnits.sUnitsRep F L
          (∅ : Finset (HeightOneSpectrum
            (NumberField.RingOfIntegers F)))).ρ σ x) :=
      emptySUnitAddEquiv_apply F L _
    _ = σ • NumberField.SUnits.val F L
        (∅ : Finset (HeightOneSpectrum
          (NumberField.RingOfIntegers F))) x :=
      NumberField.SUnits.val_rho F L _ σ x
    _ = σ • Units.map (algebraMap (NumberField.RingOfIntegers L) L)
        (emptySUnitAddEquiv F L x).toMul := by
      rw [emptySUnitAddEquiv_apply]
    _ = Units.map (algebraMap (NumberField.RingOfIntegers L) L)
        ((integerUnitRep F L).ρ σ
          (emptySUnitAddEquiv F L x)).toMul := by
      rw [integerUnitRep_rho_apply]
      apply Units.ext
      rfl

private noncomputable def emptySUnitRepIso
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] :
    NumberField.SUnits.sUnitsRep F L
        (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F))) ≅
      integerUnitRep F L := by
  let A := NumberField.SUnits.sUnitsRep F L
    (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F)))
  let B := integerUnitRep F L
  letI : AddCommGroup A := A.hV1
  letI : Module ℤ A := A.hV2
  letI : AddCommGroup B := B.hV1
  letI : Module ℤ B := B.hV2
  let e : A ≃+ B := emptySUnitAddEquiv F L
  let eLinear : A ≃ₗ[ℤ] B := e.toIntLinearEquiv
  exact Rep.mkIso (Representation.Equiv.mk eLinear (fun σ => by
    apply LinearMap.ext
    intro x
    change emptySUnitAddEquiv F L
        ((NumberField.SUnits.sUnitsRep F L
          (∅ : Finset (HeightOneSpectrum
            (NumberField.RingOfIntegers F)))).ρ σ x) =
      (integerUnitRep F L).ρ σ (emptySUnitAddEquiv F L x)
    exact emptySUnitAddEquiv_rho F L σ x))

private theorem coindTateH0_subsingleton
    {G : Type} [Group G] [Fintype G]
    (S : Subgroup G) [Fintype S] (B : Rep ℤ S)
    (hB : Subsingleton B.tateH0) :
    Subsingleton (Rep.coind S.subtype B).tateH0 := by
  obtain ⟨e⟩ := Rep.nonempty_tateH0_coind_linearEquiv S B
  exact ⟨fun x y => e.injective (hB.elim (e x) (e y))⟩

private theorem coindTateHneg1_subsingleton
    {G : Type} [Group G] [Fintype G]
    (S : Subgroup G) [Fintype S] (B : Rep ℤ S)
    (hB : Subsingleton B.tateHneg1) :
    Subsingleton (Rep.coind S.subtype B).tateHneg1 := by
  obtain ⟨e⟩ := Rep.nonempty_tateHneg1_coind_linearEquiv S B
  exact ⟨fun x y => e.injective (hB.elim (e x) (e y))⟩

private theorem finitePlaceRamificationIdx_eq_one
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hunramified : FinitePrimeUnramified F L)
    (w : HeightOneSpectrum (𝓞 L)) :
    (w.under (𝓞 F)).asIdeal.ramificationIdx' w.asIdeal = 1 := by
  letI : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  rw [Ideal.ramificationIdx'_eq_ramificationIdx
    (w.under (𝓞 F)).asIdeal w.asIdeal (w.under (𝓞 F)).ne_bot]
  exact finitePrime_ramificationIdx_eq_one F L hunramified
    (w.under (𝓞 F)).asIdeal (w.under (𝓞 F)).isPrime
      (w.under (𝓞 F)).ne_bot w.asIdeal w.isPrime inferInstance

private theorem sIdeleTateLowDegreeIsZero
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunramified : FinitePrimeUnramified F L) :
    Limits.IsZero
        ((NumberField.SIdele.obj F L
          (∅ : Finset (HeightOneSpectrum (𝓞 F)))).tateCohomology (-1)) ∧
      Limits.IsZero
        ((NumberField.SIdele.obj F L
          (∅ : Finset (HeightOneSpectrum (𝓞 F)))).tateCohomology 0) := by
  classical
  letI : IsUnramifiedAtInfinitePlaces F L :=
    infinitePlaces_unramified_of_isPGroup_three F L hP
  let fibre := NumberField.SIdele.fibre F L
    (∅ : Finset (HeightOneSpectrum (𝓞 F)))
  have hneg : ∀ i, Subsingleton (fibre i).tateHneg1 := by
    intro i
    rcases i with i | v
    · rcases i with v | v
      · exact by cases v.2
      · let w := NumberField.PlaceAbove.above F L v.1
        have hw := finitePlaceRamificationIdx_eq_one F L hunramified w
        have hlocal :=
          NumberField.PlaceDecomp.subsingleton_tateCohomology_integerUnits_of_ramificationIdx_eq_one
            F L w hw (-1)
        exact coindTateHneg1_subsingleton
          (NumberField.FiniteSIdele.D F L v.1)
          (NumberField.FiniteSIdele.localIntegerUnits F L v.1) hlocal
    · let w := NumberField.ArchIdele.above F L v
      have hlocal :=
        (NumberField.InfPlaceDecomp.card_tateH0_units_eq_card_and_subsingleton_tateHneg1
          F L w).2
      exact coindTateHneg1_subsingleton
        (NumberField.InfPlaceDecomp.decomp F L w)
        (NumberField.InfPlaceDecomp.localUnits F L w) hlocal
  have hzero : ∀ i, Subsingleton (fibre i).tateH0 := by
    intro i
    rcases i with i | v
    · rcases i with v | v
      · exact by cases v.2
      · let w := NumberField.PlaceAbove.above F L v.1
        have hw := finitePlaceRamificationIdx_eq_one F L hunramified w
        have hlocal : Subsingleton
            (NumberField.FiniteSIdele.localIntegerUnits F L v.1).tateH0 :=
          NumberField.PlaceDecomp.subsingleton_tateCohomology_integerUnits_of_ramificationIdx_eq_one
            F L w hw 0
        exact coindTateH0_subsingleton
          (NumberField.FiniteSIdele.D F L v.1)
          (NumberField.FiniteSIdele.localIntegerUnits F L v.1) hlocal
    · let w := NumberField.ArchIdele.above F L v
      have hcard : Nat.card (NumberField.InfPlaceDecomp.decomp F L w) = 1 :=
        NumberField.InfinitePlace.isUnramified_iff_card_stabilizer_eq_one.mp
          (w.isUnramified F)
      have hcard' :=
        (NumberField.InfPlaceDecomp.card_tateH0_units_eq_card_and_subsingleton_tateHneg1
          F L w).1.trans hcard
      have hlocal : Subsingleton
          (NumberField.InfPlaceDecomp.localUnits F L w).tateH0 :=
        (Nat.card_eq_one_iff_unique.mp hcard').1
      exact coindTateH0_subsingleton
        (NumberField.InfPlaceDecomp.decomp F L w)
        (NumberField.InfPlaceDecomp.localUnits F L w) hlocal
  constructor
  · have hs : Subsingleton
        (NumberField.SIdele.obj F L
          (∅ : Finset (HeightOneSpectrum (𝓞 F)))).tateHneg1 :=
      GroupCohomology.RepPi.subsingleton_tateHneg1_obj fibre hneg
    rw [Rep.tateCohomology_neg_one]
    exact @ModuleCat.isZero_of_subsingleton _ _ _ hs
  · obtain ⟨e⟩ :=
      GroupCohomology.RepPi.nonempty_tateH0_obj_linearEquiv fibre
    letI (i : NumberField.SIdele.Index F
        (∅ : Finset (HeightOneSpectrum (𝓞 F)))) :
        AddCommGroup (fibre i).tateH0 := inferInstance
    letI (i : NumberField.SIdele.Index F
        (∅ : Finset (HeightOneSpectrum (𝓞 F)))) :
        Module ℤ (fibre i).tateH0 := inferInstance
    have hs : Subsingleton
        (NumberField.SIdele.obj F L
          (∅ : Finset (HeightOneSpectrum (𝓞 F)))).tateH0 :=
      ⟨fun x y => e.injective (funext fun i => (hzero i).elim (e x i) (e y i))⟩
    rw [Rep.tateCohomology_zero]
    exact @ModuleCat.isZero_of_subsingleton _ _ _ hs

private theorem sIdeleDiag_injective
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] :
    Function.Injective
      (NumberField.SIdele.diag F L
        (∅ : Finset (HeightOneSpectrum (𝓞 F)))).hom := by
  classical
  intro x y hxy
  let v : NumberField.InfinitePlace F := Classical.choice inferInstance
  have hv := congrArg
    (fun z : NumberField.SIdele.obj F L
        (∅ : Finset (HeightOneSpectrum (𝓞 F))) => z (Sum.inr v)) hxy
  have hg := congrArg (fun z => z.1 (1 : L ≃ₐ[F] L)) hv
  change
    Additive.ofMul
        (Units.map (NumberField.SIdele.locInf F L v).toMonoidHom
          ((1 : L ≃ₐ[F] L) • NumberField.SUnits.val F L ∅ x)) =
      Additive.ofMul
        (Units.map (NumberField.SIdele.locInf F L v).toMonoidHom
          ((1 : L ≃ₐ[F] L) • NumberField.SUnits.val F L ∅ y)) at hg
  simp only [one_smul] at hg
  have hfield := congrArg
    (fun z : Additive
        ((NumberField.ArchIdele.above F L v).UCompletion)ˣ =>
      (((z.toMul : ((NumberField.ArchIdele.above F L v).UCompletion)ˣ) :
        (NumberField.ArchIdele.above F L v).UCompletion))) hg
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  apply (algebraMap L
    (NumberField.ArchIdele.above F L v).UCompletion).injective
  exact hfield

private theorem cokernel_natCard_eq_classNumber
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    [MulDistribMulAction (L ≃ₐ[F] L)
      (M4aHerbrand.IdeleClassGroup (𝓞 L) L)]
    (iota : NumberField.SIdele.classObj F L
        (∅ : Finset (HeightOneSpectrum (𝓞 F))) ⟶
      Rep.ofMulDistribMulAction (L ≃ₐ[F] L)
        (M4aHerbrand.IdeleClassGroup (𝓞 L) L))
    (hrange : ∀ c : Rep.ofMulDistribMulAction (L ≃ₐ[F] L)
        (M4aHerbrand.IdeleClassGroup (𝓞 L) L),
      c ∈ Set.range iota.hom ↔ Additive.toMul c ∈
        (NumberField.AdeleRing.unitIdelesOutside (𝓞 L) L
          ({w | w.under (𝓞 F) ∈ (∅ : Finset (HeightOneSpectrum (𝓞 F)))} :
            Set (HeightOneSpectrum (𝓞 L)))).map
          (QuotientGroup.mk' (M4aHerbrand.principalIdeles (𝓞 L) L))) :
    Nat.card (GroupCohomology.RepCokernel.obj iota) =
      NumberField.classNumber L := by
  let C := Rep.ofMulDistribMulAction (L ≃ₐ[F] L)
    (M4aHerbrand.IdeleClassGroup (𝓞 L) L)
  let E := NumberField.SIdele.classObj F L
    (∅ : Finset (HeightOneSpectrum (𝓞 F)))
  letI : Module ℤ C := C.hV2
  letI : Module ℤ E := E.hV2
  let U := NumberField.AdeleRing.unitIdelesOutside (𝓞 L) L
    (∅ : Set (HeightOneSpectrum (𝓞 L)))
  let P := M4aHerbrand.principalIdeles (𝓞 L) L
  let q : (AdeleRing (𝓞 L) L)ˣ →* M4aHerbrand.IdeleClassGroup (𝓞 L) L :=
    QuotientGroup.mk' P
  let H := U.map q
  have hset : ({w | w.under (𝓞 F) ∈
      (∅ : Finset (HeightOneSpectrum (𝓞 F)))} :
      Set (HeightOneSpectrum (𝓞 L))) = ∅ := by
    ext w
    simp
  have hr : LinearMap.range iota.hom.toLinearMap =
      H.toAddSubgroup.toIntSubmodule := by
    ext c
    change c ∈ Set.range iota.hom ↔ Additive.toMul c ∈ H
    simpa [H, U, q, hset] using hrange c
  change Nat.card (HasQuotient.Quotient _
    (LinearMap.range iota.hom.toLinearMap)) = _
  rw [hr]
  change H.toAddSubgroup.index = NumberField.classNumber L
  change H.index = NumberField.classNumber L
  calc
    H.index = (H.comap q).index :=
      (H.index_comap_of_surjective (QuotientGroup.mk'_surjective P)).symm
    _ = (U ⊔ P).index := by
      congr 1
      simp [H, q, Subgroup.comap_map_eq]
    _ = NumberField.classNumber L :=
      NumberField.TateGlobal.index_unitIdelesOutside_sup_range_unitsMap_algebraMap_eq_classNumber L

private theorem cokernelTateIsZero
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    [MulDistribMulAction (L ≃ₐ[F] L)
      (M4aHerbrand.IdeleClassGroup (NumberField.RingOfIntegers L) L)]
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hclass : ¬ 3 ∣ NumberField.classNumber L)
    (iota : NumberField.SIdele.classObj F L
        (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F))) ⟶
      Rep.ofMulDistribMulAction (L ≃ₐ[F] L)
        (M4aHerbrand.IdeleClassGroup (NumberField.RingOfIntegers L) L))
    (hrange : ∀ c : Rep.ofMulDistribMulAction (L ≃ₐ[F] L)
        (M4aHerbrand.IdeleClassGroup (NumberField.RingOfIntegers L) L),
      c ∈ Set.range iota.hom ↔ Additive.toMul c ∈
        (NumberField.AdeleRing.unitIdelesOutside (NumberField.RingOfIntegers L) L
          ({w | w.under (NumberField.RingOfIntegers F) ∈
              (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F)))} :
            Set (HeightOneSpectrum (NumberField.RingOfIntegers L)))).map
          (QuotientGroup.mk'
            (M4aHerbrand.principalIdeles (NumberField.RingOfIntegers L) L)))
    (q : ℤ) :
    Limits.IsZero
      ((GroupCohomology.RepCokernel.obj iota).tateCohomology q) := by
  classical
  apply Rep.isZero_tateCohomology_of_bijective_card_nsmul _ _ q
  apply Nat.Coprime.nsmul_right_bijective
  rw [cokernel_natCard_eq_classNumber F L iota hrange]
  simpa [Nat.card_eq_fintype_card] using
    (pGroup_card_coprime_classNumber (L ≃ₐ[F] L) L hP hclass).symm

private noncomputable def integralH2EquivSUnitTateH0
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunramified : FinitePrimeUnramified F L)
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    IntegralH2 (L ≃ₐ[F] L) ≃+
      (NumberField.SUnits.sUnitsRep F L
        (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F)))).tateH0 := by
  classical
  let G := L ≃ₐ[F] L
  let D := M4aHerbrand.GenuineDescent.genuineDescentDatum F L
  letI : MulDistribMulAction G
      (M4aHerbrand.IdeleClassGroup (NumberField.RingOfIntegers L) L) :=
    D.classMulDistribMulAction
  let C : Rep ℤ G := Rep.ofMulDistribMulAction G
    (M4aHerbrand.IdeleClassGroup (NumberField.RingOfIntegers L) L)
  let hfund := M4aHerbrand.exists_fundamentalClass_ideleClassGroup F L D
    (fun _ _ => rfl)
  let u := Classical.choose hfund
  have hu := Classical.choose_spec hfund
  let eFund := Classical.choice
    (fundamentalShift hP C u hu.1 hu.2.1 hu.2.2 (-3))
  let hex :=
    NumberField.SIdele.exists_hom_classObj_ideleClassGroup_injective_range_eq
      F L (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F)))
        D (fun _ _ => rfl)
  let hex' := Classical.choose_spec hex
  let iota := Classical.choose hex'
  have hi := Classical.choose_spec hex'
  have hiota := hi.2.2.2.2.2.1
  have hrange := hi.2.2.2.2.2.2
  let hQneg2 := cokernelTateIsZero F L hP hclass iota hrange (-2)
  let hQneg1 := cokernelTateIsZero F L hP hclass iota hrange (-1)
  let hIota := tateHneg1Map_bijective_of_quotient_isZero
    (GroupCohomology.RepCokernel.seq_shortExact iota hiota)
      hQneg2 hQneg1
  let X := (NumberField.SIdele.classObj F L
    (∅ : Finset (HeightOneSpectrum
      (NumberField.RingOfIntegers F)))).tateCohomology (-1)
  let Y := C.tateCohomology (-1)
  let fLinear : X →ₗ[ℤ] Y := Rep.tateHneg1Map iota
  let eIota : X ≅ Y :=
    (LinearEquiv.ofBijective fLinear hIota).toModuleIso
  have hU := sIdeleTateLowDegreeIsZero F L hP hunramified
  let eUnits := Classical.choice
    (Rep.nonempty_tateCohomology_iso_of_shortExact_of_isZero
      (GroupCohomology.RepCokernel.seq_shortExact
        (NumberField.SIdele.diag F L
          (∅ : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F))))
        (sIdeleDiag_injective F L)) (-1) hU.1 hU.2)
  let eAll₁ := eFund.trans eIota.symm
  let eAll₂ := eAll₁.trans eUnits
  exact eAll₂.toLinearEquiv.toAddEquiv

/-- The arithmetic comparison in the concrete form needed by the
universal-coefficient argument. -/
noncomputable def integralH2EquivUnitNormQuotient
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunramified : FinitePrimeUnramified F L)
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    IntegralH2 (L ≃ₐ[F] L) ≃+
      Additive (UnitQuotient F (unitNormImage F L)) := by
  let eUnits := Classical.choice
    (Rep.nonempty_tateCohomology_iso_of_iso (emptySUnitRepIso F L) 0)
  exact (integralH2EquivSUnitTateH0 F L hP hunramified hclass).trans
    (eUnits.toLinearEquiv.toAddEquiv.trans
      ((legacyTateH0EquivTateH0 (integerUnitRep F L)).trans
        (unitNormQuotientTateAddEquiv F L).symm))

/-- Pull Schur characters across the idèle-class/unit-norm equivalence. -/
noncomputable def schurToUnitNormCharacters
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunramified : FinitePrimeUnramified F L)
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    SchurCharacters (L ≃ₐ[F] L) →ₗ[ZMod 3]
      UnitNormQuotientCharacters F L :=
  (characterPullbackAddHom
    (A := IntegralH2 (L ≃ₐ[F] L))
    (B := Additive (UnitQuotient F (unitNormImage F L)))
    (integralH2EquivUnitNormQuotient
      F L hP hunramified hclass)).toZModLinearMap 3

@[simp]
theorem schurToUnitNormCharacters_apply
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunramified : FinitePrimeUnramified F L)
    (hclass : ¬ 3 ∣ NumberField.classNumber L)
    (χ : SchurCharacters (L ≃ₐ[F] L))
    (u : Additive (UnitQuotient F (unitNormImage F L))) :
    schurToUnitNormCharacters F L hP hunramified hclass χ u =
      χ ((integralH2EquivUnitNormQuotient
        F L hP hunramified hclass).symm u) := by
  rfl

theorem schurToUnitNormCharacters_injective
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunramified : FinitePrimeUnramified F L)
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    Function.Injective
      (schurToUnitNormCharacters F L hP hunramified hclass) := by
  intro χ ψ h
  ext z
  let e := integralH2EquivUnitNormQuotient F L hP hunramified hclass
  have hz := congrArg
    (fun f : UnitNormQuotientCharacters F L => f (e z)) h
  simpa [e] using hz

end

end Submission.ShafarevichKoch
