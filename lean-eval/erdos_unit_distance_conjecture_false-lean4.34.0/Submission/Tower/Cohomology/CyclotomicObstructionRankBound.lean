import Submission.Tower.Cohomology.ModThreeFiniteQuotientRank
import Submission.Tower.Cohomology.MaximalTowerCocycleZeroPullback
import Submission.Tower.Cohomology.CyclotomicInvariantLocalCubeProductBound
import Submission.Tower.CyclotomicThreeNumerics
import Submission.Tower.FiniteTopologicalRank
import Submission.Tower.EverywhereUnramifiedFiniteStage

namespace Submission.Tower.ModThreeFiniteQuotientRank

open InhomogeneousCochains
open InhomogeneousClassAPI
open scoped TensorProduct

set_option linter.style.haveILetI false

/-- The obstruction-color space attached to a finite unramified three-group
extension of the fixed cubic field has at most `3 ^ 67454` elements. -/
theorem cyclotomicObstructionColorSpace_natCard_le
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hdisc : (NumberField.discr F).natAbs =
      (∏ i, ExplicitPrimeFamily.r i) ^ 2)
    (L : Type) [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hP : IsPGroup 3 Gal(L/F))
    (hunram : IsEverywhereUnramified F L)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers (CyclotomicField 3 F))))
    (hS : ∀ v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers (CyclotomicField 3 F)),
      v.asIdeal ∣ Ideal.span
        {((3 : ℕ) : NumberField.RingOfIntegers
          (CyclotomicField 3 F))} → v ∈ S)
    (hcard : S.card ≤ 6) :
    Nat.card (CyclotomicThreeObstructionColorSpace
        F L hcubic hP hunram S) ≤ 3 ^ 67454 := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup
      F L hcubic hP).toField
  letI : Algebra F E := by
    change Algebra F ((CyclotomicField 3 F) ⊗[F] L)
    infer_instance
  letI hFModule : Module F E := Algebra.toModule
  letI : Algebra K E := Algebra.TensorProduct.leftAlgebra
  letI hKModule : Module K E := Algebra.toModule
  letI : @FiniteDimensional K E _ _ hKModule := by
    change @FiniteDimensional K (K ⊗[F] L) _ _ hKModule
    exact Module.Finite.base_change F K L
  letI : IsGalois K E :=
    (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
  letI : @FiniteDimensional F E _ _ hFModule := by
    change @FiniteDimensional F (K ⊗[F] L) _ _ hFModule
    exact Module.Finite.tensorProduct F K L
  letI : NumberField E :=
    @NumberField.of_module_finite F E _ _ _ inferInstance inferInstance
  let b : ℕ := 67430
  have hb : Nat.clog 3
      (NumberField.classNumber (CyclotomicField 3 F)) ≤ b := by
    simpa only [b] using
      (CyclotomicThreeNumerics.fixed_cyclotomicThree_clog_classNumber_le
        F hcubic hdisc)
  have hclass :
      NumberField.classNumber (CyclotomicField 3 F) ≤ 3 ^ b :=
    (Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) hb)
  rw [cyclotomicThreeObstructionColorSpace_natCard]
  apply le_trans (Nat.mul_le_mul
    hclass
    (Cohomology.cyclotomicThree_invariantLocalCubeClassIndex_product_le
      F hcubic E
      (cyclotomicThree_tensor_isEverywhereUnramified
        F L hcubic hP hunram)
      (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).2
      S hS hcard))
  calc
    3 ^ b * 3 ^ 24 = 3 ^ (b + 24) := (pow_add 3 b 24).symm
    _ ≤ 3 ^ (b + 24) := le_rfl

/-- For every finite quotient of the maximal unramified pro-three group of
the fixed cubic field, the image of inflation in degree two has rank at most
`67454`. -/
theorem finiteQuotientInflation_rank_le_fixed
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hdisc : (NumberField.discr F).natAbs =
      (∏ i, ExplicitPrimeFamily.r i) ^ 2)
    (N : OpenNormalSubgroup (MaxUnramifiedProPGaloisGroup F 3)) :
    Module.rank (ZMod 3)
      (LinearMap.range
        (inflation (MaxUnramifiedProPGaloisGroup F 3) N)) ≤ 67454 := by
  classical
  let G := MaxUnramifiedProPGaloisGroup F 3
  let Kmax := maximalUnramifiedProPF F 3
  letI : IsGalois F Kmax :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F 3
  let Hc : ClosedSubgroup G :=
    { toSubgroup := N
      isClosed' := N.toOpenSubgroup.isClosed }
  have hHcNormal : (Hc : Subgroup G).Normal := by
    change (N : Subgroup G).Normal
    infer_instance
  letI : (Hc : Subgroup G).Normal := hHcNormal
  let L : IntermediateField F Kmax :=
    IntermediateField.fixedField (N : Subgroup G)
  have hfiniteGalois : FiniteDimensional F L ∧ IsGalois F L := by
    simpa only [L, Kmax, G] using
      (fixedField_openNormal_finiteGalois F Kmax N)
  letI : FiniteDimensional F L := hfiniteGalois.1
  letI : IsGalois F L := hfiniteGalois.2
  letI : NumberField L := NumberField.of_module_finite F L
  have hunram : IsEverywhereUnramified F L :=
    finite_galois_subextension_of_maximalUnramified_isEverywhereUnramified
      F 3 L
  let Q := G ⧸ (N : Subgroup G)
  have hQP : IsPGroup 3 Q :=
    FiniteTopologicalRank.isPGroup_quotient_of_open_normal
      F 3 (N : Subgroup G) N.isOpen
  let eQ : Q ≃* Gal(L/F) :=
    InfiniteGalois.normalAutEquivQuotient Hc
  have hP : IsPGroup 3 Gal(L/F) := IsPGroup.of_equiv hQP eQ
  obtain ⟨S, hS, hScard⟩ :=
    exists_finitePlaceSupport_over_three (CyclotomicField 3 F)
  have hScardSix : S.card ≤ 6 := by
    simpa only [cyclotomicThree_absolute_finrank F hcubic] using hScard
  have hcolorCard :
      Nat.card (CyclotomicThreeObstructionColorSpace
        F L hcubic hP hunram S) ≤ 3 ^ 67454 :=
    cyclotomicObstructionColorSpace_natCard_le
      F hcubic hdisc L hP hunram S hS hScardSix
  letI : Finite Q :=
    Subgroup.quotient_finite_of_isOpen (N : Subgroup G) N.isOpen
  letI : IsClosed (N : Set G) := N.toOpenSubgroup.isClosed
  letI : T1Space Q := QuotientGroup.instT1Space
  letI : DiscreteTopology Q := Finite.instDiscreteTopology
  let inf := inflation G N
  let R := LinearMap.range inf
  let preimage (z : R) : Cohomology 3 Q 2 := Classical.choose z.property
  have hpreimage (z : R) : inf (preimage z) = z.1 :=
    Classical.choose_spec z.property
  let rep (z : R) : Cocycles 3 Q 2 :=
    Classical.choose
      (Submodule.mkQ_surjective
        (coboundariesInCocycles 3 Q 2) (preimage z))
  have hrep (z : R) : classMap 3 Q 2 (rep z) = preimage z :=
    Classical.choose_spec
      (Submodule.mkQ_surjective
        (coboundariesInCocycles 3 Q 2) (preimage z))
  let raw (z : R) : Gal(L/F) × Gal(L/F) → ZMod 3 := fun gh =>
    FiniteQuotientFiveTerm.cochainToProd 3 Q (rep z).1
      (eQ.symm gh.1, eQ.symm gh.2)
  have hraw (z : R) : ∀ g h j,
      raw z (g * h, j) + raw z (g, h) =
        raw z (h, j) + raw z (g, h * j) := by
    intro g h j
    have hc := FiniteQuotientFiveTerm.cochainToProd_isCocycle2
      3 Q (rep z) (eQ.symm g) (eQ.symm h) (eQ.symm j)
    dsimp only [raw]
    rw [map_mul, map_mul]
    linear_combination -hc
  let color (z : R) :=
    cyclotomicThreeObstructionColor
      F L hcubic hP hunram S (raw z) (hraw z)
  have hcolorInjective : Function.Injective color := by
    intro z w hzw
    have hzero :=
      cyclotomicThreeObstructionColor_eq_implies_zeroPullback
        F L hcubic hP hunram S hS (raw z) (raw w)
          (hraw z) (hraw w) hzw
    obtain ⟨b, hb⟩ := zeroPullbackAlternative_global F L
      (fun gh => raw z gh - raw w gh) hzero
    apply Subtype.ext
    apply sub_eq_zero.mp
    rw [← hpreimage z, ← hpreimage w, ← map_sub]
    rw [← hrep z, ← hrep w, ← map_sub]
    dsimp only [inf, inflation]
    rw [FiniteQuotientFiveTerm.inflation_classMap]
    apply (classMap_eq_zero_iff 3 G 2 _).mpr
    let pulled := FiniteQuotientFiveTerm.cocyclePullback
      3 G Q (QuotientGroup.mk' (N : Subgroup G))
        (FiniteQuotientFiveTerm.continuous_quotientMk
          G (N : Subgroup G)) 2 (rep z - rep w)
    change (pulled : Cochain 3 G 2) ∈ Coboundaries 3 G 2
    rw [← FiniteQuotientFiveTerm.ofProd_cochainToProd 3 G pulled]
    apply ofProd_mem_coboundaries_of_isCoboundary2
    refine ⟨b, ?_⟩
    intro s t
    rw [FiniteQuotientFiveTerm.cochainToProd_apply]
    dsimp only [pulled, FiniteQuotientFiveTerm.cocyclePullback,
      InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback,
      LinearMap.coe_mk, AddHom.coe_mk]
    change (rep z - rep w).1
        (fun i => (QuotientGroup.mk' (N : Subgroup G))
          (FiniteQuotientFiveTerm.pairTuple (s, t) i)) = _
    have htuple :
        (fun i => (QuotientGroup.mk' (N : Subgroup G))
          (FiniteQuotientFiveTerm.pairTuple (s, t) i)) =
          FiniteQuotientFiveTerm.pairTuple
            ((QuotientGroup.mk s : Q), QuotientGroup.mk t) := by
      funext i
      fin_cases i <;> rfl
    rw [htuple]
    change
      (rep z).1
          (FiniteQuotientFiveTerm.pairTuple
            ((QuotientGroup.mk s : Q), QuotientGroup.mk t)) -
        (rep w).1
          (FiniteQuotientFiveTerm.pairTuple
            ((QuotientGroup.mk s : Q), QuotientGroup.mk t)) =
        b t - b (s * t) + b s
    rw [hb]
    have heQs : eQ (QuotientGroup.mk s : Q) =
        AlgEquiv.restrictNormalHom L s := by
      simpa only [eQ, L, G, Kmax, Hc] using
        (InfiniteGalois.normalAutEquivQuotient_apply Hc s)
    have heQt : eQ (QuotientGroup.mk t : Q) =
        AlgEquiv.restrictNormalHom L t := by
      simpa only [eQ, L, G, Kmax, Hc] using
        (InfiniteGalois.normalAutEquivQuotient_apply Hc t)
    have heQsinv : eQ.symm (AlgEquiv.restrictNormalHom L s) =
        (QuotientGroup.mk s : Q) := by
      rw [← heQs, eQ.symm_apply_apply]
    have heQtinv : eQ.symm (AlgEquiv.restrictNormalHom L t) =
        (QuotientGroup.mk t : Q) := by
      rw [← heQt, eQ.symm_apply_apply]
    dsimp only [raw]
    rw [heQsinv, heQtinv]
    rfl
  letI : Finite R := Finite.of_injective color hcolorInjective
  letI : FiniteDimensional (ZMod 3) R := Module.Finite.of_finite
  have hcardR : Nat.card R ≤ 3 ^ 67454 :=
    (Nat.card_le_card_of_injective color hcolorInjective).trans hcolorCard
  have hfinrank : Module.finrank (ZMod 3) R ≤ 67454 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    calc
      3 ^ Module.finrank (ZMod 3) R = Nat.card R := by
        simpa using
          (Module.natCard_eq_pow_finrank (K := ZMod 3) (V := R)).symm
      _ ≤ 3 ^ 67454 := hcardR
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hfinrank

/-- The maximal unramified pro-three group of the fixed cubic certificate
has finite degree-two cohomology and relation rank at most `67454`. -/
theorem fixed_global_relation_bound
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hdisc : (NumberField.discr F).natAbs =
      (∏ i, ExplicitPrimeFamily.r i) ^ 2) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤ 67454 := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  have hstage : FiniteQuotientInflationRankBound G 67454 := by
    intro N
    exact finiteQuotientInflation_rank_le_fixed F hcubic hdisc N
  letI : FiniteDimensional (ZMod 3) (Cohomology 3 G 2) :=
    global_finite G 67454 hstage
  let e :=
    InhomogeneousHomogeneousIsoInternal.cohomologyIso 3 G 2
  letI : FiniteDimensional (ZMod 3)
      (continuousCohomology 2 (trivialZModpRep 3 G)) :=
    e.finiteDimensional
  constructor
  · change FiniteDimensional (ZMod 3)
      (continuousCohomology 2 (trivialZModpRep 3 G))
    infer_instance
  · change Module.finrank (ZMod 3)
      (continuousCohomology 2 (trivialZModpRep 3 G)) ≤ 67454
    rw [← e.finrank_eq]
    exact global_finrank_le G 67454 hstage

end Submission.Tower.ModThreeFiniteQuotientRank
