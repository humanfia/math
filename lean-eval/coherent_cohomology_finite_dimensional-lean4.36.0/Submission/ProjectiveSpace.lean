import Submission.CechComparison
import Submission.CechBounded
import Submission.HigherDirectImage
import Submission.ProjectiveLaurent
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.MvPolynomial.Ideal

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite Simplicial TensorProduct Module

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

abbrev scheme : Scheme := Proj (homogeneousPieces R N)

noncomputable instance degreeZero_isNoetherianRing [IsNoetherianRing R] :
    IsNoetherianRing (homogeneousPieces R N 0) :=
  isNoetherianRing_of_surjective R _ (algebraMap R _) (by
    intro z
    have hz := z.2
    change z.1 ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0 at hz
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hz
    obtain ⟨r, hr⟩ := hz
    refine ⟨r, Subtype.ext ?_⟩
    change MvPolynomial.C r = z.1
    simpa [MvPolynomial.algebraMap_eq] using hr)

noncomputable def degreeZeroRingEquiv :
    R ≃+* homogeneousPieces R N 0 :=
  RingEquiv.ofBijective (algebraMap R _) ⟨by
    intro r s h
    have h' := congrArg (fun z : homogeneousPieces R N 0 =>
      MvPolynomial.constantCoeff z.1) h
    simpa [MvPolynomial.algebraMap_eq] using h', by
    intro z
    have hz := z.2
    change z.1 ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0 at hz
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hz
    obtain ⟨r, hr⟩ := hz
    refine ⟨r, Subtype.ext ?_⟩
    change MvPolynomial.C r = z.1
    simpa [MvPolynomial.algebraMap_eq] using hr⟩

noncomputable instance homogeneousPolynomial_finiteType :
    Algebra.FiniteType (homogeneousPieces R N 0)
      (MvPolynomial (Fin (N + 1)) R) := by
  letI : IsScalarTower R (homogeneousPieces R N 0)
      (MvPolynomial (Fin (N + 1)) R) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := homogeneousPieces R N 0)
      (A := MvPolynomial (Fin (N + 1)) R) fun r => rfl
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType
    (f := algebraMap R (homogeneousPieces R N 0))
    (g := algebraMap (homogeneousPieces R N 0)
      (MvPolynomial (Fin (N + 1)) R))
  rw [← IsScalarTower.algebraMap_eq R (homogeneousPieces R N 0)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

noncomputable instance scheme_isLocallyNoetherian [IsNoetherianRing R] :
    IsLocallyNoetherian (scheme R N) := by
  exact Submission.isLocallyNoetherian_of_isProper
    (Proj.toSpecZero (homogeneousPieces R N))

abbrev twist (d : ℤ) : (scheme R N).Modules :=
  Submission.ProjectiveTwist.sheaf (homogeneousPieces R N) d

def coordinate (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) R :=
  MvPolynomial.X i

lemma coordinate_mem (i : Fin (N + 1)) :
    coordinate R N i ∈ homogeneousPieces R N 1 :=
  MvPolynomial.isHomogeneous_X R i

lemma adjoin_coordinates :
    Algebra.adjoin (homogeneousPieces R N 0) (Set.range (coordinate R N)) = ⊤ := by
  let S := Algebra.adjoin
    (homogeneousPieces R N 0) (Set.range (coordinate R N))
  refine top_unique fun p hp => ?_
  clear hp
  induction p using MvPolynomial.induction_on with
  | C r =>
      exact S.algebraMap_mem
        (⟨MvPolynomial.C r,
          MvPolynomial.isHomogeneous_C (Fin (N + 1)) r⟩ :
          homogeneousPieces R N 0)
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p i hp =>
      exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

abbrev standardOpen (i : Fin (N + 1)) : (scheme R N).Opens :=
  Proj.basicOpen (homogeneousPieces R N) (coordinate R N i)

lemma iSup_standardOpen : ⨆ i, standardOpen R N i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top'
  · intro i
    exact ⟨1, coordinate_mem R N i⟩
  · exact adjoin_coordinates R N

noncomputable instance twist_isQuasicoherent (d : ℤ) :
    (twist R N d).IsQuasicoherent := by
  let unitIso :
      SheafOfModules.free PUnit ≅ SheafOfModules.unit (scheme R N).ringCatSheaf :=
    Limits.coproductUniqueIso
      (fun _ : PUnit => SheafOfModules.unit (scheme R N).ringCatSheaf)
  letI : (SheafOfModules.unit (scheme R N).ringCatSheaf).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (scheme R N).ringCatSheaf).prop_of_iso
      unitIso inferInstance
  letI : (twist R N 0).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (scheme R N).ringCatSheaf).prop_of_iso
      (Submission.ProjectiveTwist.zeroSheafIso (homogeneousPieces R N)).symm
      inferInstance
  letI (i : Fin (N + 1)) :
      ((twist R N 0).over (standardOpen R N i)).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_over _ _
  letI (i : Fin (N + 1)) :
      ((twist R N d).over (standardOpen R N i)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent
      ((scheme R N).ringCatSheaf.over (standardOpen R N i))).prop_of_iso
        (Submission.ProjectiveTwist.trivializeOverIso
          (homogeneousPieces R N) d (coordinate R N i) (coordinate_mem R N i)).symm
        inferInstance
  apply SheafOfModules.IsQuasicoherent.of_coversTop
    (twist R N d) (standardOpen R N)
  rw [Opens.coversTop_iff]
  exact TopologicalSpace.IsOpenCover.mk (iSup_standardOpen R N)

lemma standardIntersectionsAffine (p : ℕ)
    (x : Fin (p + 1) → Fin (N + 1)) :
    IsAffineOpen
      (Submission.Cech.cechIntersection (standardOpen R N) x) := by
  apply IsAffineOpen.iInf
  intro i
  exact Proj.isAffineOpen_basicOpen
    (homogeneousPieces R N) (coordinate R N (x i))
      (coordinate_mem R N (x i)) (by omega)

lemma coordinateProduct_eq_prod (S : Finset (Fin (N + 1))) :
    coordinateProduct R N S = ∏ i ∈ S, coordinate R N i := by
  classical
  rw [coordinateProduct]
  symm
  simpa [coordinate, supportNatExponent_eq_indicator] using
    (MvPolynomial.prod_X_pow (R := R) (fun _ : Fin (N + 1) => 1) S)

lemma coordinateProduct_mul_sdiff {S T : Finset (Fin (N + 1))}
    (hST : S ⊆ T) :
    coordinateProduct R N T =
      coordinateProduct R N S * coordinateProduct R N (T \ S) := by
  rw [coordinateProduct_eq_prod, coordinateProduct_eq_prod,
    coordinateProduct_eq_prod, ← Finset.prod_sdiff hST]
  ring

lemma supportExponent_add_sdiff {S T : Finset (Fin (N + 1))}
    (hST : S ⊆ T) :
    supportExponent N T = supportExponent N S + supportExponent N (T \ S) := by
  funext i
  simp only [supportExponent, Pi.add_apply]
  by_cases hiS : i ∈ S
  · have hiT := hST hiS
    simp [hiS, hiT]
  · by_cases hiT : i ∈ T <;> simp [hiS, hiT]

lemma inverseCoordinateMonomial_mul_sdiff {S T : Finset (Fin (N + 1))}
    (hST : S ⊆ T) :
    inverseCoordinateMonomial R N T =
      inverseCoordinateMonomial R N S *
        inverseCoordinateMonomial R N (T \ S) := by
  rw [inverseCoordinateMonomial, inverseCoordinateMonomial,
    inverseCoordinateMonomial, AddMonoidAlgebra.single_mul_single,
    supportExponent_add_sdiff N hST]
  simp [add_comm]

lemma awayToLaurent_awayMap {S T : Finset (Fin (N + 1))}
    (hST : S ⊆ T)
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :
    awayToLaurent R N T
        (HomogeneousLocalization.awayMap (homogeneousPieces R N)
          (coordinateProduct_mem R N (T \ S))
          (coordinateProduct_mul_sdiff R N hST) z) =
      awayToLaurent R N S z := by
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (homogeneousPieces R N) (coordinateProduct_mem R N S) z
  have hcard : T.card = S.card + (T \ S).card := by
    have hle : S.card ≤ T.card := Finset.card_le_card hST
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST]
    omega
  have hpT : p * coordinateProduct R N (T \ S) ^ n ∈
      homogeneousPieces R N (n * T.card) := by
    rw [hcard, Nat.mul_add]
    exact SetLike.mul_mem_graded hp
      (SetLike.pow_mem_graded n (coordinateProduct_mem R N (T \ S)))
  rw [HomogeneousLocalization.awayMap_mk,
    awayToLaurent_mk R N S n p hp]
  calc
    _ = polynomialToLaurent R N
          (p * coordinateProduct R N (T \ S) ^ n) *
        inverseCoordinateMonomial R N T ^ n := by
      convert awayToLaurent_mk R N T n
        (p * coordinateProduct R N (T \ S) ^ n) hpT using 1
      congr 1
      apply HomogeneousLocalization.val_injective
        (Submonoid.powers (coordinateProduct R N T))
      rfl
    _ = _ := by
      rw [map_mul, map_pow, polynomialToLaurent_coordinateProduct,
        inverseCoordinateMonomial_mul_sdiff R N hST, mul_pow]
      calc
        _ = polynomialToLaurent R N p *
            inverseCoordinateMonomial R N S ^ n *
            (AddMonoidAlgebra.single (supportExponent N (T \ S)) 1 *
              inverseCoordinateMonomial R N (T \ S)) ^ n := by ring
        _ = _ := by
          rw [← polynomialToLaurent_coordinateProduct,
            coordinateMonomial_mul_inverse, one_pow, mul_one]

lemma basicOpen_coordinateProduct (S : Finset (Fin (N + 1))) :
    Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) =
      ⨅ i ∈ S, standardOpen R N i := by
  rw [coordinateProduct_eq_prod]
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
      have hinsert :
          (⨅ j ∈ insert i S, standardOpen R N j) =
            standardOpen R N i ⊓ ⨅ j ∈ S, standardOpen R N j := by
        apply le_antisymm
        · apply le_inf
          · exact iInf_le_of_le i <| iInf_le_of_le
              (Finset.mem_insert_self i S) le_rfl
          · apply le_iInf
            intro j
            apply le_iInf
            intro hj
            exact iInf_le_of_le j <| iInf_le_of_le
              (Finset.mem_insert_of_mem hj) le_rfl
        · apply le_iInf
          intro j
          apply le_iInf
          intro hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact inf_le_left
          · exact inf_le_right.trans <| iInf_le_of_le j <|
              iInf_le_of_le hj le_rfl
      rw [Finset.prod_insert hi, Proj.basicOpen_mul, ih]
      exact hinsert.symm

lemma standardIntersection_eq_basicOpen (p : ℕ)
    (x : Fin (p + 1) → Fin (N + 1)) :
    Submission.Cech.cechIntersection (standardOpen R N) x =
      Proj.basicOpen (homogeneousPieces R N)
        (coordinateProduct R N (Finset.univ.image x)) := by
  rw [basicOpen_coordinateProduct]
  apply le_antisymm
  · apply le_iInf
    intro i
    apply le_iInf
    intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact iInf_le _ j
  · apply le_iInf
    intro j
    exact iInf_le_of_le (x j) <| iInf_le_of_le
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) le_rfl

noncomputable def basicOpenSectionsAddEquiv (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card) :
    (Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
        (op (Proj.basicOpen (homogeneousPieces R N)
          (coordinateProduct R N S)))) ≃+
      (admissibleDegreeIndex N d S →₀ R) := by
  have hU : Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S) ≤ standardOpen R N i := by
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl
  let eAway := (Proj.basicOpenIsoAway (homogeneousPieces R N)
    (coordinateProduct R N S) (coordinateProduct_mem R N S) hcard).commRingCatIsoToRingEquiv
  exact (((((Submission.ProjectiveTwist.trivializeLinearEquiv
      (homogeneousPieces R N) d (coordinate R N i) (coordinate_mem R N i) hU).toAddEquiv.trans
    (Submission.ProjectiveTwist.zeroSectionsLinearEquiv
      (homogeneousPieces R N)
      (op (Proj.basicOpen (homogeneousPieces R N)
        (coordinateProduct R N S)))).toAddEquiv).trans
    eAway.symm.toAddEquiv).trans
    (awayAdmissibleLinearEquiv R N S).toAddEquiv).trans
    (shiftAdmissibleFinsuppLinearEquiv R N d S i hi).toAddEquiv)

noncomputable def basicOpenZeroAway (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S) :=
  let hU : Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S) ≤ standardOpen R N i := by
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl
  let z := (Proj.basicOpenIsoAway (homogeneousPieces R N)
    (coordinateProduct R N S) (coordinateProduct_mem R N S) hcard).commRingCatIsoToRingEquiv.symm
      (Submission.ProjectiveTwist.zeroSectionsLinearEquiv
        (homogeneousPieces R N)
        (op (Proj.basicOpen (homogeneousPieces R N)
          (coordinateProduct R N S)))
        (Submission.ProjectiveTwist.trivializeLinearEquiv
          (homogeneousPieces R N) d (coordinate R N i)
          (coordinate_mem R N i) hU s))
  z

noncomputable def basicOpenTwistLaurentImage (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    LaurentPolynomial R N :=
  awayToLaurent R N S (basicOpenZeroAway R N d S i hi hcard s) *
    AddMonoidAlgebra.single (d • pivotExponent N i) 1

lemma basicOpenSectionsAddEquiv_apply (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S))))
    (e : admissibleDegreeIndex N d S) :
    basicOpenSectionsAddEquiv R N d S i hi hcard s e =
      (basicOpenTwistLaurentImage R N d S i hi hcard s).coeff e.1.1 := by
  let hU : Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S) ≤ standardOpen R N i := by
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl
  let z := (Proj.basicOpenIsoAway (homogeneousPieces R N)
    (coordinateProduct R N S) (coordinateProduct_mem R N S) hcard).commRingCatIsoToRingEquiv.symm
      (Submission.ProjectiveTwist.zeroSectionsLinearEquiv
        (homogeneousPieces R N)
        (op (Proj.basicOpen (homogeneousPieces R N)
          (coordinateProduct R N S)))
        (Submission.ProjectiveTwist.trivializeLinearEquiv
          (homogeneousPieces R N) d (coordinate R N i)
          (coordinate_mem R N i) hU s))
  let e₀ := (shiftAdmissibleDegreeEquiv N d S i hi).symm e
  change shiftAdmissibleFinsuppLinearEquiv R N d S i hi
      (awayAdmissibleLinearEquiv R N S z) e =
    (awayToLaurent R N S z *
      AddMonoidAlgebra.single (d • pivotExponent N i) 1).coeff e.1.1
  rw [shiftAdmissibleFinsuppLinearEquiv_apply,
    awayAdmissibleLinearEquiv_apply]
  change (awayToLaurent R N S z).coeff e₀.1.1 = _
  rw [← shiftAdmissibleDegreeEquiv_symm_add N d S i hi e,
    AddMonoidAlgebra.coeff_mul_single_add]
  simp [e₀]

lemma basicOpen_coordinateProduct_mono {S T : Finset (Fin (N + 1))}
    (hST : S ⊆ T) :
    Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N T) ≤
      Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) := by
  rw [basicOpen_coordinateProduct, basicOpen_coordinateProduct]
  apply le_iInf
  intro i
  apply le_iInf
  intro hi
  exact iInf_le_of_le i <| iInf_le_of_le (hST hi) le_rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma basicOpenZeroAway_restriction_samePivot (d : ℤ)
    (S T : Finset (Fin (N + 1))) (hST : S ⊆ T)
    (i : Fin (N + 1)) (hi : i ∈ S)
    (hS : 0 < S.card) (hT : 0 < T.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    basicOpenZeroAway R N d T i (hST hi) hT
        (Submission.ProjectiveTwist.restriction (homogeneousPieces R N) d
          (homOfLE (basicOpen_coordinateProduct_mono R N hST)).op s) =
      HomogeneousLocalization.awayMap (homogeneousPieces R N)
        (coordinateProduct_mem R N (T \ S))
        (coordinateProduct_mul_sdiff R N hST)
        (basicOpenZeroAway R N d S i hi hS s) := by
  let 𝒜 := homogeneousPieces R N
  let f := coordinateProduct R N S
  let g := coordinateProduct R N (T \ S)
  let t := coordinateProduct R N T
  let k : Proj.basicOpen 𝒜 t ⟶ Proj.basicOpen 𝒜 f :=
    homOfLE (basicOpen_coordinateProduct_mono R N hST)
  let hUS : Proj.basicOpen 𝒜 f ≤ standardOpen R N i := by
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl
  let hUT : Proj.basicOpen 𝒜 t ≤ standardOpen R N i := by
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i <| iInf_le_of_le (hST hi) le_rfl
  let eS := (Proj.basicOpenIsoAway 𝒜 f
    (coordinateProduct_mem R N S) hS).commRingCatIsoToRingEquiv
  let eT := (Proj.basicOpenIsoAway 𝒜 t
    (coordinateProduct_mem R N T) hT).commRingCatIsoToRingEquiv
  let zS := basicOpenZeroAway R N d S i hi hS s
  let zT := basicOpenZeroAway R N d T i (hST hi) hT
    (Submission.ProjectiveTwist.restriction 𝒜 d k.op s)
  change zT = HomogeneousLocalization.awayMap 𝒜
    (coordinateProduct_mem R N (T \ S))
    (coordinateProduct_mul_sdiff R N hST) zS
  apply eT.injective
  have hAway := ConcreteCategory.congr_hom
    (Proj.awayMap_awayToSection 𝒜
      (coordinateProduct_mem R N (T \ S))
      (coordinateProduct_mul_sdiff R N hST)) zS
  have hTriv := Submission.ProjectiveTwist.trivializeLinearEquiv_restriction
    𝒜 d (coordinate R N i) (coordinate_mem R N i) k hUS hUT s
  have hzS : eS zS =
      Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜
        (op (Proj.basicOpen 𝒜 f))
        (Submission.ProjectiveTwist.trivializeLinearEquiv 𝒜 d
          (coordinate R N i) (coordinate_mem R N i) hUS s) := by
    dsimp [eS, zS, basicOpenZeroAway, 𝒜, f]
    exact (Proj.basicOpenIsoAway (homogeneousPieces R N)
      (coordinateProduct R N S) (coordinateProduct_mem R N S) hS).commRingCatIsoToRingEquiv.apply_symm_apply _
  have heS (z : HomogeneousLocalization.Away 𝒜 f) :
      eS z = (Proj.awayToSection 𝒜 f) z := by
    exact ConcreteCategory.congr_hom
      (Proj.basicOpenIsoAway_hom 𝒜 f (coordinateProduct_mem R N S) hS) z
  have heT (z : HomogeneousLocalization.Away 𝒜 t) :
      eT z = (Proj.awayToSection 𝒜 t) z := by
    exact ConcreteCategory.congr_hom
      (Proj.basicOpenIsoAway_hom 𝒜 t (coordinateProduct_mem R N T) hT) z
  calc
    eT zT = Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜 (op (Proj.basicOpen 𝒜 t))
        (Submission.ProjectiveTwist.trivializeLinearEquiv 𝒜 d
          (coordinate R N i) (coordinate_mem R N i) hUT
          (Submission.ProjectiveTwist.restriction 𝒜 d k.op s)) := by
      exact eT.apply_symm_apply _
    _ = Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜 (op (Proj.basicOpen 𝒜 t))
        (Submission.ProjectiveTwist.restriction 𝒜 0 k.op
          (Submission.ProjectiveTwist.trivializeLinearEquiv 𝒜 d
            (coordinate R N i) (coordinate_mem R N i) hUS s)) := by
      rw [hTriv]
    _ = (Proj 𝒜).presheaf.map k.op
        (Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜
          (op (Proj.basicOpen 𝒜 f))
          (Submission.ProjectiveTwist.trivializeLinearEquiv 𝒜 d
            (coordinate R N i) (coordinate_mem R N i) hUS s)) :=
      Submission.ProjectiveTwist.zeroSectionsLinearEquiv_restriction 𝒜 k _
    _ = (Proj 𝒜).presheaf.map k.op (eS zS) := by
      rw [hzS]
    _ = (eT (HomogeneousLocalization.awayMap 𝒜
        (coordinateProduct_mem R N (T \ S))
        (coordinateProduct_mul_sdiff R N hST) zS) :
          (Γ(Proj 𝒜, Proj.basicOpen 𝒜 t) : Type)) := by
      rw [heS, heT]
      simpa [f, g, t, k, 𝒜] using hAway.symm

lemma basicOpenTwistLaurentImage_restriction_samePivot (d : ℤ)
    (S T : Finset (Fin (N + 1))) (hST : S ⊆ T)
    (i : Fin (N + 1)) (hi : i ∈ S)
    (hS : 0 < S.card) (hT : 0 < T.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    basicOpenTwistLaurentImage R N d T i (hST hi) hT
        (Submission.ProjectiveTwist.restriction (homogeneousPieces R N) d
          (homOfLE (basicOpen_coordinateProduct_mono R N hST)).op s) =
      basicOpenTwistLaurentImage R N d S i hi hS s := by
  rw [basicOpenTwistLaurentImage, basicOpenTwistLaurentImage,
    basicOpenZeroAway_restriction_samePivot R N d S T hST i hi hS hT s,
    awayToLaurent_awayMap R N hST]

def coordinateDegreeIndex (d : ℤ) (j : Fin (N + 1)) : degreeIndex N d :=
  ⟨d • pivotExponent N j, by
    change ∑ k, d * (if k = j then (1 : ℤ) else 0) = d
    simp⟩

def coordinateAdmissibleDegreeIndex (d : ℤ)
    (S : Finset (Fin (N + 1))) (j : Fin (N + 1)) (hj : j ∈ S) :
    admissibleDegreeIndex N d S :=
  ⟨coordinateDegreeIndex N d j, by
    intro k hk
    by_cases hkj : k = j
    · simpa [hkj] using hj
    · simp [negativeSupport, coordinateDegreeIndex, pivotExponent, hkj] at hk⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma basicOpenZeroAway_generatorSection (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (j : Fin (N + 1)) (hj : j ∈ S) (hS : 0 < S.card) :
    basicOpenZeroAway R N d S i hi hS
        (Submission.ProjectiveTwist.generatorSection (homogeneousPieces R N) d
          (coordinate R N j) (coordinate_mem R N j) (by
            rw [basicOpen_coordinateProduct]
            exact iInf_le_of_le j <| iInf_le_of_le hj le_rfl)) =
      admissibleMonomial R N S
        ((shiftAdmissibleDegreeEquiv N d S i hi).symm
          (coordinateAdmissibleDegreeIndex N d S j hj)) := by
  let hUi : Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) ≤
      standardOpen R N i := by
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl
  let hUj : Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) ≤
      standardOpen R N j := by
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le j <| iInf_le_of_le hj le_rfl
  let e := (shiftAdmissibleDegreeEquiv N d S i hi).symm
    (coordinateAdmissibleDegreeIndex N d S j hj)
  let E := (Proj.basicOpenIsoAway (homogeneousPieces R N)
    (coordinateProduct R N S) (coordinateProduct_mem R N S) hS).commRingCatIsoToRingEquiv
  apply E.injective
  rw [show E (basicOpenZeroAway R N d S i hi hS
        (Submission.ProjectiveTwist.generatorSection (homogeneousPieces R N) d
          (coordinate R N j) (coordinate_mem R N j) hUj)) =
      Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N)
        (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))
        (Submission.ProjectiveTwist.trivializeLinearEquiv (homogeneousPieces R N) d
          (coordinate R N i) (coordinate_mem R N i) hUi
          (Submission.ProjectiveTwist.generatorSection (homogeneousPieces R N) d
            (coordinate R N j) (coordinate_mem R N j) hUj)) by
      exact E.apply_symm_apply _]
  change _ = (Proj.awayToSection (homogeneousPieces R N)
    (coordinateProduct R N S)) (admissibleMonomial R N S e)
  apply Proj.ext
  funext x
  apply HomogeneousLocalization.val_injective
    x.1.asHomogeneousIdeal.toIdeal.primeCompl
  change (Submission.ProjectiveTwist.zeroLift (homogeneousPieces R N)
      (Submission.ProjectiveTwist.trivializeLinearEquiv (homogeneousPieces R N) d
        (coordinate R N i) (coordinate_mem R N i) hUi
        (Submission.ProjectiveTwist.generatorSection (homogeneousPieces R N) d
          (coordinate R N j) (coordinate_mem R N j) hUj)) x).val =
    ((((Proj.awayToSection (homogeneousPieces R N)
      (coordinateProduct R N S)) (admissibleMonomial R N S e)).1 x).val)
  rw [Submission.ProjectiveTwist.zeroLift_val]
  change ((Submission.ProjectiveTwist.trivializeToZero
      (homogeneousPieces R N) d (coordinate R N i)
      (coordinate_mem R N i) hUi).toFun
        (Submission.ProjectiveTwist.generatorSection (homogeneousPieces R N) d
          (coordinate R N j) (coordinate_mem R N j) hUj)).1 x = _
  have hAway := ProjectiveSpectrum.Proj.awayToSection_apply
    (homogeneousPieces R N) (coordinateProduct R N S)
    (admissibleMonomial R N S e) x
  change ((((Proj.awayToSection (homogeneousPieces R N)
      (coordinateProduct R N S)) (admissibleMonomial R N S e)).1 x).val) = _ at hAway
  rw [Submission.ProjectiveTwist.trivializeToZero_apply,
    Submission.ProjectiveTwist.generatorSection_apply, hAway]
  simp [e, coordinateAdmissibleDegreeIndex, coordinateDegreeIndex,
    shiftAdmissibleDegreeEquiv, shiftLaurentExponent,
    admissibleMonomial, Submission.ProjectiveTwist.generatorValue,
    Submission.ProjectiveTwist.basicOpenPower]
  conv_rhs => rw [Localization.mk_eq_mk']
  rw [IsLocalization.map_mk']
  rw [← Localization.mk_eq_mk']
  rw [Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  rw [Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul]
  simp only [RingHom.id_apply]
  simp only [SubmonoidClass.coe_pow]
  change _ =
    (coordinate R N j ^ (-d).toNat * coordinate R N i ^ d.toNat) *
      MvPolynomial.monomial _ 1
  apply polynomialToLaurent_injective R N
  simp only [map_mul, map_pow, polynomialToLaurent_coordinateProduct,
    polynomialToLaurent_monomial, coordinate, polynomialToLaurent_coordinate,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
    one_pow, mul_one]
  congr 1
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [supportExponent, shiftedNatExponent_apply, pivotExponent,
      natExponentEmbedding, hki, hkj, hi, hj] <;> omega

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
lemma basicOpenZeroAway_changePivot (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (j : Fin (N + 1)) (hj : j ∈ S) (hS : 0 < S.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    basicOpenZeroAway R N d S j hj hS s =
      basicOpenZeroAway R N d S i hi hS s *
        basicOpenZeroAway R N d S j hj hS
          (Submission.ProjectiveTwist.generatorSection (homogeneousPieces R N) d
            (coordinate R N i) (coordinate_mem R N i) (by
              rw [basicOpen_coordinateProduct]
              exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl)) := by
  let U := Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)
  let hUi : U ≤ standardOpen R N i := by
    change Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) ≤
      standardOpen R N i
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl
  let hUj : U ≤ standardOpen R N j := by
    change Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) ≤
      standardOpen R N j
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le j <| iInf_le_of_le hj le_rfl
  let ti := Submission.ProjectiveTwist.trivializeLinearEquiv
    (homogeneousPieces R N) d (coordinate R N i) (coordinate_mem R N i) hUi
  let tj := Submission.ProjectiveTwist.trivializeLinearEquiv
    (homogeneousPieces R N) d (coordinate R N j) (coordinate_mem R N j) hUj
  let zi := basicOpenZeroAway R N d S i hi hS s
  let zj := basicOpenZeroAway R N d S j hj hS s
  let gi := Submission.ProjectiveTwist.generatorSection (homogeneousPieces R N) d
    (coordinate R N i) (coordinate_mem R N i) hUi
  let zij := basicOpenZeroAway R N d S j hj hS gi
  let E := (Proj.basicOpenIsoAway (homogeneousPieces R N)
    (coordinateProduct R N S) (coordinateProduct_mem R N S)
    hS).commRingCatIsoToRingEquiv
  have hzi : E zi =
      Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N)
        (op U) (ti s) := by
    exact E.apply_symm_apply _
  have hzj : E zj =
      Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N)
        (op U) (tj s) := by
    exact E.apply_symm_apply _
  have hzij : E zij =
      Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N)
        (op U) (tj gi) := by
    exact E.apply_symm_apply _
  have htransition :=
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv_trivialize_change
      (homogeneousPieces R N) d (coordinate R N i) (coordinate R N j)
        (coordinate_mem R N i) (coordinate_mem R N j) hUi hUj s
  change zj = zi * zij
  apply E.injective
  calc
    E zj = Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N)
        (op U) (tj s) := hzj
    _ = Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N)
          (op U) (ti s) *
        Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N)
          (op U) (tj gi) := htransition
    _ = E zi * E zij := by rw [hzi, hzij]
    _ = E (zi * zij) := by rw [map_mul]

lemma basicOpenTwistLaurentImage_changePivot (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (j : Fin (N + 1)) (hj : j ∈ S) (hS : 0 < S.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    basicOpenTwistLaurentImage R N d S j hj hS s =
      basicOpenTwistLaurentImage R N d S i hi hS s := by
  rw [basicOpenTwistLaurentImage, basicOpenTwistLaurentImage,
    basicOpenZeroAway_changePivot R N d S i hi j hj hS s, map_mul,
    basicOpenZeroAway_generatorSection R N d S j hj i hi hS,
    awayToLaurent_admissibleMonomial, mul_assoc,
    AddMonoidAlgebra.single_mul_single,
    shiftAdmissibleDegreeEquiv_symm_add, one_mul]
  rfl

lemma basicOpenSectionsAddEquiv_generatorSection (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (j : Fin (N + 1)) (hj : j ∈ S) (hS : 0 < S.card) :
    basicOpenSectionsAddEquiv R N d S i hi hS
        (Submission.ProjectiveTwist.generatorSection (homogeneousPieces R N) d
          (coordinate R N j) (coordinate_mem R N j) (by
            rw [basicOpen_coordinateProduct]
            exact iInf_le_of_le j <| iInf_le_of_le hj le_rfl)) =
      Finsupp.single (coordinateAdmissibleDegreeIndex N d S j hj) 1 := by
  ext e
  rw [basicOpenSectionsAddEquiv_apply]
  simp only [Finsupp.single_apply]
  rw [basicOpenTwistLaurentImage, basicOpenZeroAway_generatorSection,
    awayToLaurent_admissibleMonomial, AddMonoidAlgebra.single_mul_single,
    shiftAdmissibleDegreeEquiv_symm_add]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [one_mul]
  congr 1
  apply propext
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun e : admissibleDegreeIndex N d S => e.1.1) h

noncomputable def standardIntersectionSectionsAddEquiv (d : ℤ) (p : ℕ)
    (x : Fin (p + 1) → Fin (N + 1)) :
    ((twist R N d).presheaf.obj
        (op (Submission.Cech.cechIntersection (standardOpen R N) x)) : Type) ≃+
      (admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) := by
  let S := Finset.univ.image x
  let U := Submission.Cech.cechIntersection (standardOpen R N) x
  let i := x 0
  have hi : i ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hEq : U = Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S) := standardIntersection_eq_basicOpen R N p x
  exact (((twist R N d).sheaf.obj.mapIso
      (eqToIso hEq.symm).op).addCommGroupIsoToAddEquiv).trans
    (basicOpenSectionsAddEquiv R N d S i hi hcard)

noncomputable def addCommGrpProductAddEquiv {ι : Type}
    (F : ι → AddCommGrpCat) :
    ((∏ᶜ F : AddCommGrpCat) : Type) ≃+ (∀ i, (F i : Type)) :=
  { Limits.Concrete.productEquiv F with
    map_add' := by
      intro a b
      ext i
      simp only [Pi.add_apply]
      have hab := Limits.Concrete.productEquiv_apply_apply F (a + b) i
      have ha := Limits.Concrete.productEquiv_apply_apply F a i
      have hb := Limits.Concrete.productEquiv_apply_apply F b i
      change (Limits.Concrete.productEquiv F).toFun (a + b) i = _ at hab
      change (Limits.Concrete.productEquiv F).toFun a i = _ at ha
      change (Limits.Concrete.productEquiv F).toFun b i = _ at hb
      rw [hab, ha, hb]
      simp }

noncomputable def standardCechCochainAddEquiv (d : ℤ) (p : ℕ) :
    ((Submission.Cech.complex (standardOpen R N) (twist R N d).sheaf.1).X p :
        AddCommGrpCat) ≃+
      (∀ x : Fin (p + 1) → Fin (N + 1),
        ((twist R N d).presheaf.obj
          (op (Submission.Cech.cechIntersection (standardOpen R N) x)) : Type)) :=
  (Submission.Cech.cechXDegreeIso
      (standardOpen R N) (twist R N d).sheaf.1 p).addCommGroupIsoToAddEquiv.trans
    (addCommGrpProductAddEquiv fun x : Fin (p + 1) → Fin (N + 1) =>
      (twist R N d).sheaf.1.obj
        (op (Submission.Cech.cechIntersection (standardOpen R N) x)))

noncomputable def standardCechLaurentDegreeAddEquiv (d : ℤ) (p : ℕ) :
    ((Submission.Cech.complex (standardOpen R N) (twist R N d).sheaf.1).X p :
        AddCommGrpCat) ≃+
      (∀ x : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) :=
  (standardCechCochainAddEquiv R N d p).trans
    (AddEquiv.piCongrRight fun x =>
      standardIntersectionSectionsAddEquiv R N d p x)

noncomputable def standardCechComplex
    (M : (scheme R N).Modules) : CochainComplex AddCommGrpCat ℕ :=
  Submission.Cech.complex (standardOpen R N) M.sheaf.obj

noncomputable def standardCechAddEquivSheafH
    [IsLocallyNoetherian (scheme R N)]
    (M : (scheme R N).Modules) [M.IsQuasicoherent] (n : ℕ) :
    ((standardCechComplex R N M).homology n : AddCommGrpCat) ≃+ M.sheaf.H n :=
  Submission.Cech.addEquivSheafH M (standardOpen R N)
    (iSup_standardOpen R N) (standardIntersectionsAffine R N) n

theorem vanishing_above_dimension [IsNoetherianRing R]
    (M : (scheme R N).Modules) [M.IsQuasicoherent]
    (degree : ℕ) (hdegree : N < degree) :
    IsZero (AddCommGrpCat.of (M.sheaf.H degree)) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, degree = q + 1 := by
    use degree - 1
    omega
  have hCech := Submission.Cech.isZero_homology_succ_of_le
    (standardOpen R N) M.sheaf.obj q (by omega)
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hCech ⊢
  let e := standardCechAddEquivSheafH R N M (q + 1)
  exact ⟨fun x y => e.symm.injective (hCech.elim _ _)⟩

def admissibleGenerators (d : ℤ) (S : Finset (Fin (N + 1))) :
    Set (degreeIndex N d →₀ R) :=
  Set.range fun e : {e : degreeIndex N d // negativeSupport N e.1 ⊆ S} =>
    Finsupp.single e.1 1

def localizedTwistPiece (d : ℤ) (S : Finset (Fin (N + 1))) :
    Submodule R (degreeIndex N d →₀ R) :=
  Submodule.span R (admissibleGenerators R N d S)

lemma localizedTwistPiece_mono (d : ℤ) {S T : Finset (Fin (N + 1))}
    (h : S ⊆ T) :
    localizedTwistPiece R N d S ≤ localizedTwistPiece R N d T := by
  apply Submodule.span_mono
  rintro _ ⟨⟨e, he⟩, rfl⟩
  exact ⟨⟨e, fun i hi => h (he hi)⟩, rfl⟩

def admissibleDegreeEmbedding (d : ℤ) {S T : Finset (Fin (N + 1))}
    (h : S ⊆ T) :
    admissibleDegreeIndex N d S ↪ admissibleDegreeIndex N d T where
  toFun e := ⟨e.1, fun i hi => h (e.2 hi)⟩
  inj' := by
    intro e e' he
    apply Subtype.ext
    exact congrArg (fun x : admissibleDegreeIndex N d T => x.1) he

def twistRestriction (d : ℤ) {S T : Finset (Fin (N + 1))}
    (h : S ⊆ T) :
    (admissibleDegreeIndex N d S →₀ R) →ₗ[R]
      (admissibleDegreeIndex N d T →₀ R) :=
  Finsupp.lmapDomain R R (admissibleDegreeEmbedding N d h)

lemma twistRestriction_apply (d : ℤ) {S T : Finset (Fin (N + 1))}
    (hST : S ⊆ T) (v : admissibleDegreeIndex N d S →₀ R)
    (e : admissibleDegreeIndex N d T) :
    twistRestriction R N d hST v e =
      if h : negativeSupport N e.1.1 ⊆ S then v ⟨e.1, h⟩ else 0 := by
  by_cases h : negativeSupport N e.1.1 ⊆ S
  · simp only [h, dite_true]
    let eS : admissibleDegreeIndex N d S := ⟨e.1, h⟩
    change twistRestriction R N d hST v e = v eS
    have he : admissibleDegreeEmbedding N d hST eS = e := by
      apply Subtype.ext
      rfl
    conv_lhs => rw [← he]
    exact Finsupp.mapDomain_apply_of_injective
      (admissibleDegreeEmbedding N d hST).injective v eS
  · simp only [h, dite_false]
    apply Finsupp.mapDomain_notin_range
    intro he
    apply h
    obtain ⟨eS, heS⟩ := he
    have hv : eS.1 = e.1 :=
      congrArg (fun z : admissibleDegreeIndex N d T => z.1) heS
    simpa [← hv] using eS.2

lemma basicOpenTwistLaurentImage_coeff_eq_zero (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hS : 0 < S.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S))))
    (e : degreeIndex N d) (he : ¬ negativeSupport N e.1 ⊆ S) :
    (basicOpenTwistLaurentImage R N d S i hi hS s).coeff e.1 = 0 := by
  let z := basicOpenZeroAway R N d S i hi hS s
  let e₀ := shiftLaurentExponent N (-d) i e.1
  have he₀_add : e₀ + d • pivotExponent N i = e.1 := by
    funext k
    simp [e₀, shiftLaurentExponent, pivotExponent]
  rw [basicOpenTwistLaurentImage, ← he₀_add,
    AddMonoidAlgebra.coeff_mul_single_add]
  simp only [mul_one]
  by_contra hcoeff
  have he₀_admissible : negativeSupport N e₀ ⊆ S :=
    (awayToLaurent_mem_supported R N S z
      (Finsupp.mem_support_iff.mpr hcoeff)).2
  apply he
  intro k hk
  by_cases hki : k = i
  · simpa [hki] using hi
  · apply he₀_admissible
    simp only [negativeSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [e₀, shiftLaurentExponent, pivotExponent, hki] using hk

lemma basicOpenSectionsAddEquiv_restriction (d : ℤ)
    (S T : Finset (Fin (N + 1))) (hST : S ⊆ T)
    (i : Fin (N + 1)) (hi : i ∈ S) (j : Fin (N + 1)) (hj : j ∈ T)
    (hS : 0 < S.card) (hT : 0 < T.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    basicOpenSectionsAddEquiv R N d T j hj hT
        (Submission.ProjectiveTwist.restriction (homogeneousPieces R N) d
          (homOfLE (basicOpen_coordinateProduct_mono R N hST)).op s) =
      twistRestriction R N d hST
        (basicOpenSectionsAddEquiv R N d S i hi hS s) := by
  ext e
  rw [basicOpenSectionsAddEquiv_apply,
    basicOpenTwistLaurentImage_changePivot R N d T i (hST hi) j hj hT,
    basicOpenTwistLaurentImage_restriction_samePivot R N d S T hST i hi hS hT s,
    twistRestriction_apply]
  by_cases he : negativeSupport N e.1.1 ⊆ S
  · simp only [he, dite_true]
    rw [basicOpenSectionsAddEquiv_apply]
  · simp only [he, dite_false]
    exact basicOpenTwistLaurentImage_coeff_eq_zero R N d S i hi hS s e.1 he

lemma standardIntersectionSectionsAddEquiv_restriction (d : ℤ) (p : ℕ)
    (x : Fin (p + 2) → Fin (N + 1)) (i : Fin (p + 2))
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Submission.Cech.cechIntersection (standardOpen R N)
        (x ∘ (SimplexCategory.δ i).toOrderHom)))) :
    standardIntersectionSectionsAddEquiv R N d (p + 1) x
        ((twist R N d).presheaf.map
          (Submission.Cech.cechFaceHom (standardOpen R N) x i).op s) =
      twistRestriction R N d
        (fun _ hj => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_image.mpr
            ⟨(SimplexCategory.δ i).toOrderHom a, Finset.mem_univ _, rfl⟩)
        (standardIntersectionSectionsAddEquiv R N d p
          (x ∘ (SimplexCategory.δ i).toOrderHom) s) := by
  let y := x ∘ (SimplexCategory.δ i).toOrderHom
  let S := Finset.univ.image y
  let T := Finset.univ.image x
  have hST : S ⊆ T := by
    intro _ hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr
      ⟨(SimplexCategory.δ i).toOrderHom a, Finset.mem_univ _, rfl⟩
  let a := y 0
  let b := x 0
  have ha : a ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hb : b ∈ T := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hT : 0 < T.card := Finset.card_pos.mpr ⟨b, hb⟩
  let P := (twist R N d).presheaf
  let Ux := Submission.Cech.cechIntersection (standardOpen R N) x
  let Uy := Submission.Cech.cechIntersection (standardOpen R N) y
  have hSy : Uy = Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S) :=
    standardIntersection_eq_basicOpen R N p y
  have hTx : Ux = Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N T) :=
    standardIntersection_eq_basicOpen R N (p + 1) x
  let ex : op Ux ≅ op (Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N T)) := (eqToIso hTx.symm).op
  let ey : op Uy ≅ op (Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S)) := (eqToIso hSy.symm).op
  let k := homOfLE (basicOpen_coordinateProduct_mono R N hST)
  let face := Submission.Cech.cechFaceHom (standardOpen R N) x i
  have hmorph : face.op ≫ ex.hom = ey.hom ≫ k.op := Subsingleton.elim _ _
  have hmap (z : P.obj (op Uy)) :
      P.map ex.hom (P.map face.op z) = P.map k.op (P.map ey.hom z) := by
    rw [← P.map_comp_apply, ← P.map_comp_apply, hmorph]
  let s' := P.map ey.hom s
  have hr := basicOpenSectionsAddEquiv_restriction R N d S T hST
    a ha b hb hS hT s'
  change basicOpenSectionsAddEquiv R N d T b hb hT
      (P.map ex.hom (P.map face.op s)) =
    twistRestriction R N d hST
      (basicOpenSectionsAddEquiv R N d S a ha hS (P.map ey.hom s))
  rw [hmap]
  exact hr

noncomputable def twistPresheaf (d : ℤ) :
    (OrderDual (Finset (Fin (N + 1))))ᵒᵖ ⥤ ModuleCat R where
  obj S := ModuleCat.of R (admissibleDegreeIndex N d S.unop →₀ R)
  map {S T} f := ModuleCat.ofHom <|
    twistRestriction R N d fun i hi => f.unop.le hi
  map_id S := by
    ext x e
    simp [twistRestriction, admissibleDegreeEmbedding]
  map_comp f g := by
    ext x e
    simp [twistRestriction, admissibleDegreeEmbedding]

def coordinateSet (i : Fin (N + 1)) :
    OrderDual (Finset (Fin (N + 1))) :=
  OrderDual.toDual {i}

def coordinateUnion {p : ℕ} (x : Fin (p + 1) → Fin (N + 1)) :
    OrderDual (Finset (Fin (N + 1))) :=
  OrderDual.toDual (Finset.univ.image x)

lemma coordinateProduct_eq {p : ℕ}
    (x : Fin (p + 1) → Fin (N + 1)) :
    ∏ᶜ (coordinateSet N ∘ x) = coordinateUnion N x := by
  apply le_antisymm
  · show OrderDual.ofDual (coordinateUnion N x) ≤
      OrderDual.ofDual (∏ᶜ (coordinateSet N ∘ x))
    intro i hi
    simp only [coordinateUnion, OrderDual.ofDual_toDual, Finset.mem_image,
      Finset.mem_univ, true_and] at hi
    obtain ⟨j, rfl⟩ := hi
    exact leOfHom (Pi.π (coordinateSet N ∘ x) j) (Finset.mem_singleton_self _)
  · apply leOfHom
    apply Pi.lift
    intro j
    apply homOfLE
    show ({x j} : Finset (Fin (N + 1))) ⊆ Finset.univ.image x
    simp

noncomputable def formalTwistCechDegreeIso (p : ℕ) :
    ((FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech).obj (op ⦋p⦌) ≅
      FormalCoproduct.mk (Fin (p + 1) → Fin (N + 1)) (coordinateUnion N) := by
  let e : ((((FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech).obj
      (op ⦋p⦌)).I) ≃ (Fin (p + 1) → Fin (N + 1)) := by
    change (Fin (p + 1) → Fin (N + 1)) ≃ (Fin (p + 1) → Fin (N + 1))
    exact Equiv.refl _
  apply FormalCoproduct.isoOfComponents e
  intro x
  exact eqToIso (coordinateProduct_eq N x)

noncomputable def twistCechComplex (d : ℤ) :
    CochainComplex (ModuleCat R) ℕ :=
  Submission.Cech.complex (coordinateSet N) (twistPresheaf R N d)

set_option synthInstance.maxHeartbeats 200000 in
noncomputable def twistCechXDegreeIso (d : ℤ) (p : ℕ) :
    (twistCechComplex R N d).X p ≅
      ModuleCat.of R (∀ x : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) := by
  let P := twistPresheaf R N d
  let e := formalTwistCechDegreeIso N p
  change ((FormalCoproduct.evalOp.{0} (OrderDual (Finset (Fin (N + 1))))
      (ModuleCat.{0} R)).obj P).obj
        (op (((FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech).obj
          (op ⦋p⦌))) ≅ _
  exact (((FormalCoproduct.evalOp.{0} (OrderDual (Finset (Fin (N + 1))))
    (ModuleCat.{0} R)).obj P).mapIso e.op).symm ≪≫
      ModuleCat.piIsoPi (fun x : Fin (p + 1) → Fin (N + 1) =>
        P.obj (op (coordinateUnion N x)))

noncomputable def twistCechLaurentDegreeAddEquiv (d : ℤ) (p : ℕ) :
    ((twistCechComplex R N d).X p : ModuleCat R) ≃+
      (∀ x : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) :=
  ((forget₂ (ModuleCat R) AddCommGrpCat).mapIso
    (twistCechXDegreeIso R N d p)).addCommGroupIsoToAddEquiv

set_option synthInstance.maxHeartbeats 200000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechXDegreeIso_hom_proj (d : ℤ) (p : ℕ)
    (x : Fin (p + 1) → Fin (N + 1)) :
    (twistCechXDegreeIso R N d p).hom ≫
      ModuleCat.ofHom (LinearMap.proj x :
        (∀ y : Fin (p + 1) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) →ₗ[R]
        (admissibleDegreeIndex N d (Finset.univ.image x) →₀ R)) =
      Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
        (twistPresheaf R N d).obj (op (∏ᶜ (coordinateSet N ∘ y)))) x ≫
        (twistPresheaf R N d).map
          (eqToHom (coordinateProduct_eq N x).symm).op := by
  let P := twistPresheaf R N d
  let e := formalTwistCechDegreeIso N p
  change ((((FormalCoproduct.evalOp.{0} (OrderDual (Finset (Fin (N + 1))))
      (ModuleCat.{0} R)).obj P).mapIso e.op).symm.hom ≫
      (ModuleCat.piIsoPi (fun y : Fin (p + 1) → Fin (N + 1) =>
        P.obj (op (coordinateUnion N y)))).hom) ≫ _ = _
  rw [Category.assoc, ModuleCat.piIsoPi_hom_ker_subtype]
  change Pi.lift (fun y : Fin (p + 1) → Fin (N + 1) =>
    Pi.π (fun z : Fin (p + 1) → Fin (N + 1) =>
      P.obj (op (∏ᶜ (coordinateSet N ∘ z)))) y ≫
      P.map (eqToHom (coordinateProduct_eq N y).symm).op) ≫ _ = _
  rw [Pi.lift_comp_π]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechComplex_d_comp_raw_proj (d : ℤ) (p : ℕ)
    (x : (((FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech).obj
      (op ⦋p + 1⦌)).I) :
    (twistCechComplex R N d).d p (p + 1) ≫
      Pi.π (fun y : (((FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech).obj
          (op ⦋p + 1⦌)).I =>
        (twistPresheaf R N d).obj (op ((((FormalCoproduct.mk (Fin (N + 1))
          (coordinateSet N)).cech).obj (op ⦋p + 1⦌)).obj y))) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (Pi.π (fun y : (((FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech).obj
              (op ⦋p⦌)).I =>
            (twistPresheaf R N d).obj (op ((((FormalCoproduct.mk (Fin (N + 1))
              (coordinateSet N)).cech).obj (op ⦋p⦌)).obj y)))
          ((((FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech).map
            (SimplexCategory.δ i).op).f x) ≫
          (twistPresheaf R N d).map (((((FormalCoproduct.mk (Fin (N + 1))
            (coordinateSet N)).cech).map (SimplexCategory.δ i).op).φ x)).op) := by
  let E := (FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech
  let G := (FormalCoproduct.cosimplicialObjectFunctor E).obj (twistPresheaf R N d)
  change ((FormalCoproduct.cochainComplexFunctor E).obj
    (twistPresheaf R N d)).d p (p + 1) ≫ _ = _
  change (AlgebraicTopology.AlternatingCofaceMapComplex.obj G).d p (p + 1) ≫ _ = _
  dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  conv_lhs =>
    enter [1]
    change CochainComplex.of.d (fun n => G.obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD G) p (p + 1)
  rw [CochainComplex.of_d]
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CategoryTheory.Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.zsmul_comp]
  congr 1
  dsimp only [G, CosimplicialObject.δ]
  rw [FormalCoproduct.cosimplicialObjectFunctor_obj_map, Pi.lift_comp_π]

def faceTuple {p : ℕ} (x : Fin (p + 2) → Fin (N + 1))
    (i : Fin (p + 2)) : Fin (p + 1) → Fin (N + 1) :=
  x ∘ (SimplexCategory.δ i).toOrderHom

def coordinateFaceHom {p : ℕ} (x : Fin (p + 2) → Fin (N + 1))
    (i : Fin (p + 2)) :
    coordinateUnion N x ⟶ coordinateUnion N (faceTuple N x i) := by
  apply homOfLE
  show Finset.univ.image (faceTuple N x i) ⊆ Finset.univ.image x
  intro a ha
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨j, rfl⟩ := ha
  exact ⟨(SimplexCategory.δ i).toOrderHom j, rfl⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma twistCechComplex_d_comp_proj (d : ℤ) (p : ℕ)
    (x : Fin (p + 2) → Fin (N + 1)) :
    (twistCechComplex R N d).d p (p + 1) ≫
      (twistCechXDegreeIso R N d (p + 1)).hom ≫
      ModuleCat.ofHom (LinearMap.proj x :
        (∀ y : Fin (p + 2) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) →ₗ[R]
          (admissibleDegreeIndex N d (Finset.univ.image x) →₀ R)) =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      ((twistCechXDegreeIso R N d p).hom ≫
        ModuleCat.ofHom (LinearMap.proj (faceTuple N x i) :
          (∀ y : Fin (p + 1) → Fin (N + 1),
            admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) →ₗ[R]
            (admissibleDegreeIndex N d
              (Finset.univ.image (faceTuple N x i)) →₀ R)) ≫
        (twistPresheaf R N d).map (coordinateFaceHom N x i).op) := by
  slice_lhs 2 3 => rw [twistCechXDegreeIso_hom_proj]
  slice_lhs 1 2 =>
    change (twistCechComplex R N d).d p (p + 1) ≫
      Pi.π (fun y : (((FormalCoproduct.mk (Fin (N + 1)) (coordinateSet N)).cech).obj
        (op ⦋p + 1⦌)).I =>
        (twistPresheaf R N d).obj (op ((((FormalCoproduct.mk (Fin (N + 1))
          (coordinateSet N)).cech).obj (op ⦋p + 1⦌)).obj y))) x
    rw [twistCechComplex_d_comp_raw_proj]
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.zsmul_comp]
  congr 1
  slice_rhs 1 2 => rw [twistCechXDegreeIso_hom_proj]
  slice_lhs 2 3 => rw [← (twistPresheaf R N d).map_comp]
  slice_rhs 2 3 => rw [← (twistPresheaf R N d).map_comp]
  congr 1

lemma moduleCat_sum_apply {β : Type*} [Fintype β]
    {X Y : ModuleCat R} (f : β → (X ⟶ Y)) (x : X) :
    (∑ i, f i) x = ∑ i, f i x := by
  classical
  have hs (s : Finset β) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change f a x + (∑ i ∈ s, f i) x = f a x + ∑ i ∈ s, f i x
        rw [ih]
  exact hs Finset.univ

def faceCoefficient (d : ℤ) (p : ℕ)
    (b : ∀ y : Fin (p + 1) → Fin (N + 1),
      admissibleDegreeIndex N d (Finset.univ.image y) →₀ R)
    (x : Fin (p + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x))
    (i : Fin (p + 2)) : R :=
  if h : negativeSupport N e.1.1 ⊆ Finset.univ.image (faceTuple N x i) then
    b (faceTuple N x i) ⟨e.1, h⟩
  else 0

lemma twistCechComplex_d_apply (d : ℤ) (p : ℕ)
    (b : (twistCechComplex R N d).X p)
    (x : Fin (p + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    ((twistCechXDegreeIso R N d (p + 1)).hom
      ((twistCechComplex R N d).d p (p + 1) b) :
        ∀ y : Fin (p + 2) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        faceCoefficient R N d p
          ((twistCechXDegreeIso R N d p).hom b) x e i := by
  have h := twistCechComplex_d_comp_proj R N d p x
  have hb := ConcreteCategory.congr_hom h b
  change _ = (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
    ((twistCechXDegreeIso R N d p).hom ≫
      ModuleCat.ofHom (LinearMap.proj (faceTuple N x i)) ≫
      (twistPresheaf R N d).map (coordinateFaceHom N x i).op)) b at hb
  rw [moduleCat_sum_apply] at hb
  have he := congrArg
    (fun v : admissibleDegreeIndex N d (Finset.univ.image x) →₀ R => v e) hb
  let g (i : Fin (p + 2)) :
      admissibleDegreeIndex N d (Finset.univ.image x) →₀ R :=
    ConcreteCategory.hom ((-1 : ℤ) ^ (i : ℕ) •
      ((twistCechXDegreeIso R N d p).hom ≫
        ModuleCat.ofHom (LinearMap.proj (faceTuple N x i)) ≫
        (twistPresheaf R N d).map (coordinateFaceHom N x i).op)) b
  change _ = (∑ i, g i) e at he
  rw [show (∑ i, g i) e = ∑ i, g i e by
    exact map_sum (Finsupp.applyAddHom e) g Finset.univ] at he
  have hg (i : Fin (p + 2)) :
      g i e = (-1 : ℤ) ^ (i : ℕ) •
        faceCoefficient R N d p
          ((twistCechXDegreeIso R N d p).hom b) x e i := by
    let hST : Finset.univ.image (faceTuple N x i) ⊆ Finset.univ.image x :=
      fun j hj => (coordinateFaceHom N x i).le hj
    let v := ((twistCechXDegreeIso R N d p).hom b :
      ∀ y : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image y) →₀ R)
          (faceTuple N x i)
    change (((-1 : ℤ) ^ (i : ℕ)) • twistRestriction R N d hST v) e = _
    rw [Finsupp.smul_apply, twistRestriction_apply]
    rfl
  rw [show (∑ i : Fin (p + 2), g i e) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      faceCoefficient R N d p
        ((twistCechXDegreeIso R N d p).hom b) x e i by
    apply Finset.sum_congr rfl
    intro i hi
    exact hg i] at he
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearMap.coe_proj, Function.eval_apply] using he

set_option maxHeartbeats 1000000 in
lemma standardCechComplex_d_apply (d : ℤ) (p : ℕ)
    (b : (standardCechComplex R N (twist R N d)).X p)
    (x : Fin (p + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    standardCechLaurentDegreeAddEquiv R N d (p + 1)
        ((standardCechComplex R N (twist R N d)).d p (p + 1) b) x e =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        faceCoefficient R N d p
          (standardCechLaurentDegreeAddEquiv R N d p b) x e i := by
  rw [show standardCechLaurentDegreeAddEquiv R N d (p + 1)
        ((standardCechComplex R N (twist R N d)).d p (p + 1) b) x =
      standardIntersectionSectionsAddEquiv R N d (p + 1) x
        (Submission.Cech.cechCochainEquiv (standardOpen R N)
          (twist R N d).sheaf.1 (p + 1)
          ((standardCechComplex R N (twist R N d)).d p (p + 1) b) x) by rfl]
  change standardIntersectionSectionsAddEquiv R N d (p + 1) x
      (Submission.Cech.cechCochainEquiv (standardOpen R N)
        (twist R N d).sheaf.obj (p + 1)
        ((Submission.Cech.complex (standardOpen R N)
          (twist R N d).sheaf.obj).d p (p + 1) b) x) e = _
  rw [Submission.Cech.complex_d_components]
  let E := standardIntersectionSectionsAddEquiv R N d (p + 1) x
  change (E (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
    (twist R N d).presheaf.map
      (Submission.Cech.cechFaceHom (standardOpen R N) x i).op
      (Submission.Cech.cechCochainEquiv (standardOpen R N)
        (twist R N d).sheaf.obj p b
          (x ∘ (SimplexCategory.δ i).toOrderHom)))) e = _
  rw [map_sum E]
  let g (i : Fin (p + 2)) := E
    ((-1 : ℤ) ^ (i : ℕ) •
      (twist R N d).presheaf.map
        (Submission.Cech.cechFaceHom (standardOpen R N) x i).op
        (Submission.Cech.cechCochainEquiv (standardOpen R N)
          (twist R N d).sheaf.obj p b
            (x ∘ (SimplexCategory.δ i).toOrderHom)))
  change (∑ i, g i) e = _
  rw [show (∑ i, g i) e = ∑ i, g i e by
    exact map_sum (Finsupp.applyAddHom (M := R) e) g Finset.univ]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [g]
  rw [map_zsmul, Finsupp.smul_apply]
  congr 1
  rw [standardIntersectionSectionsAddEquiv_restriction]
  rw [twistRestriction_apply]
  rfl

noncomputable def twistCechComplexAddCommGrp (d : ℤ) :
    CochainComplex AddCommGrpCat ℕ :=
  ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (twistCechComplex R N d)

lemma twistCechComplexAddCommGrp_d_apply (d : ℤ) (p : ℕ)
    (b : (twistCechComplexAddCommGrp R N d).X p)
    (x : Fin (p + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    twistCechLaurentDegreeAddEquiv R N d (p + 1)
        ((twistCechComplexAddCommGrp R N d).d p (p + 1) b) x e =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        faceCoefficient R N d p
          (twistCechLaurentDegreeAddEquiv R N d p b) x e i := by
  exact twistCechComplex_d_apply R N d p b x e

noncomputable def standardTwistCechXIso (d : ℤ) (p : ℕ) :
    (standardCechComplex R N (twist R N d)).X p ≅
      (twistCechComplexAddCommGrp R N d).X p :=
  ((standardCechLaurentDegreeAddEquiv R N d p).trans
    (twistCechLaurentDegreeAddEquiv R N d p).symm).toAddCommGrpIso

lemma standardTwistCechXIso_hom_apply (d : ℤ) (p : ℕ)
    (b : (standardCechComplex R N (twist R N d)).X p) :
    twistCechLaurentDegreeAddEquiv R N d p
        ((standardTwistCechXIso R N d p).hom b) =
      standardCechLaurentDegreeAddEquiv R N d p b := by
  exact (twistCechLaurentDegreeAddEquiv R N d p).apply_symm_apply _

noncomputable def standardTwistCechComplexIso (d : ℤ) :
    standardCechComplex R N (twist R N d) ≅
      twistCechComplexAddCommGrp R N d := by
  refine HomologicalComplex.Hom.isoOfComponents
    (standardTwistCechXIso R N d) ?_
  intro p q hpq
  rw [ComplexShape.up_Rel] at hpq
  subst q
  apply ConcreteCategory.hom_ext
  intro b
  apply (twistCechLaurentDegreeAddEquiv R N d (p + 1)).injective
  funext x
  ext e
  change twistCechLaurentDegreeAddEquiv R N d (p + 1)
      ((twistCechComplexAddCommGrp R N d).d p (p + 1)
        ((standardTwistCechXIso R N d p).hom b)) x e =
    twistCechLaurentDegreeAddEquiv R N d (p + 1)
      ((standardTwistCechXIso R N d (p + 1)).hom
        ((standardCechComplex R N (twist R N d)).d p (p + 1) b)) x e
  rw [twistCechComplexAddCommGrp_d_apply, standardTwistCechXIso_hom_apply,
    standardTwistCechXIso_hom_apply, standardCechComplex_d_apply]

def SupportedAt (d : ℤ) (e₀ : degreeIndex N d) (p : ℕ)
    (b : (twistCechComplex R N d).X p) : Prop :=
  ∀ (x : Fin (p + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)),
    e.1 ≠ e₀ →
      ((twistCechXDegreeIso R N d p).hom b :
        ∀ y : Fin (p + 1) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e = 0

lemma differential_supportedAt (d : ℤ) (e₀ : degreeIndex N d) (p : ℕ)
    (b : (twistCechComplex R N d).X p) (hb : SupportedAt R N d e₀ p b) :
    SupportedAt R N d e₀ (p + 1)
      ((twistCechComplex R N d).d p (p + 1) b) := by
  intro x e he
  rw [twistCechComplex_d_apply]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [faceCoefficient]
  split_ifs with h
  · rw [hb (faceTuple N x i) ⟨e.1, h⟩ he, smul_zero]
  · simp

def multidegreeSubmodule (d : ℤ) (e₀ : degreeIndex N d) (p : ℕ) :
    Submodule R ((twistCechComplex R N d).X p) where
  carrier := {b | SupportedAt R N d e₀ p b}
  zero_mem' := by
    intro x e he
    change ((twistCechXDegreeIso R N d p).hom (0 :
      (twistCechComplex R N d).X p) :
      ∀ y : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e = 0
    rw [map_zero]
    rfl
  add_mem' := by
    intro a b ha hb x e he
    change ((twistCechXDegreeIso R N d p).hom (a + b) :
      ∀ y : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e = 0
    rw [map_add, Pi.add_apply, Finsupp.add_apply, ha x e he, hb x e he, add_zero]
  smul_mem' := by
    intro r b hb x e he
    change ((twistCechXDegreeIso R N d p).hom (r • b) :
      ∀ y : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e = 0
    rw [map_smul, Pi.smul_apply, Finsupp.smul_apply, hb x e he, smul_zero]

noncomputable def multidegreeSubcomplexD (d : ℤ) (e₀ : degreeIndex N d)
    (p q : ℕ) :
    multidegreeSubmodule R N d e₀ p →ₗ[R]
      multidegreeSubmodule R N d e₀ q := by
  by_cases hpq : (ComplexShape.up ℕ).Rel p q
  · rw [ComplexShape.up_Rel] at hpq
    subst q
    exact LinearMap.codRestrict (multidegreeSubmodule R N d e₀ (p + 1))
      (((twistCechComplex R N d).d p (p + 1)).hom.comp
        (multidegreeSubmodule R N d e₀ p).subtype)
      (fun (b : multidegreeSubmodule R N d e₀ p) =>
        differential_supportedAt R N d e₀ p b.1 b.2)
  · exact 0

lemma multidegreeSubcomplexD_val_of_rel (d : ℤ) (e₀ : degreeIndex N d)
    {p q : ℕ} (hpq : (ComplexShape.up ℕ).Rel p q)
    (b : multidegreeSubmodule R N d e₀ p) :
    (multidegreeSubcomplexD R N d e₀ p q b).1 =
      (twistCechComplex R N d).d p q b.1 := by
  rw [ComplexShape.up_Rel] at hpq
  subst q
  rw [multidegreeSubcomplexD]
  simp

noncomputable def multidegreeSubcomplex (d : ℤ) (e₀ : degreeIndex N d) :
    CochainComplex (ModuleCat R) ℕ where
  X p := ModuleCat.of R (multidegreeSubmodule R N d e₀ p)
  d p q := ModuleCat.ofHom (multidegreeSubcomplexD R N d e₀ p q)
  shape p q hpq := by
    ext b
    simp only [ComplexShape.up_Rel] at hpq
    simp [multidegreeSubcomplexD, hpq]
  d_comp_d' i j k hij hjk := by
    ext b
    change (multidegreeSubcomplexD R N d e₀ j k
      (multidegreeSubcomplexD R N d e₀ i j b)).1 = 0
    rw [multidegreeSubcomplexD_val_of_rel R N d e₀ hjk,
      multidegreeSubcomplexD_val_of_rel R N d e₀ hij]
    change ((twistCechComplex R N d).d i j ≫
      (twistCechComplex R N d).d j k) b.1 = 0
    rw [HomologicalComplex.d_comp_d]
    rfl

def multidegreeTuple (d : ℤ) (p : ℕ) (e : degreeIndex N d) :=
  {x : Fin (p + 1) → Fin (N + 1) //
    negativeSupport N e.1 ⊆ Finset.univ.image x}

def tupleDegreeEquiv (d : ℤ) (p : ℕ) :
    (Σ x : Fin (p + 1) → Fin (N + 1),
      admissibleDegreeIndex N d (Finset.univ.image x)) ≃
    (Σ e : degreeIndex N d, multidegreeTuple N d p e) where
  toFun z := ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
  invFun z := ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
  left_inv z := by
    cases z with
    | mk x e => cases e; rfl
  right_inv z := by
    cases z with
    | mk e x => cases x; rfl

abbrev groupedMultidegreeCochains (d : ℤ) (p : ℕ) :=
  (Σ e : degreeIndex N d, multidegreeTuple N d p e) →₀ R

noncomputable instance finite_multidegreeTuple (d : ℤ) (p : ℕ)
    (e : degreeIndex N d) :
    Finite (multidegreeTuple N d p e) :=
  Finite.of_injective Subtype.val Subtype.val_injective

abbrev multidegreeCochains (d : ℤ) (p : ℕ) :=
  Π₀ e : degreeIndex N d, multidegreeTuple N d p e → R

noncomputable def groupedMultidegreeLinearEquiv (d : ℤ) (p : ℕ) :
    groupedMultidegreeCochains R N d p ≃ₗ[R]
      multidegreeCochains R N d p :=
  (sigmaFinsuppLequivDFinsupp R).trans <|
    DFinsupp.mapRange.linearEquiv fun e =>
      Finsupp.linearEquivFunOnFinite R R (multidegreeTuple N d p e)

def twistCechXLinearEquivMultidegree (d : ℤ) (p : ℕ) :
    (twistCechComplex R N d).X p ≃ₗ[R] multidegreeCochains R N d p :=
  (twistCechXDegreeIso R N d p).toLinearEquiv.trans <|
    (Finsupp.sigmaFinsuppLEquivPiFinsupp R).symm.trans <|
      (Finsupp.domLCongr (tupleDegreeEquiv N d p)).trans <|
        groupedMultidegreeLinearEquiv R N d p

noncomputable def twistCechXIsoMultidegree (d : ℤ) (p : ℕ) :
    (twistCechComplex R N d).X p ≅
      ModuleCat.of R (multidegreeCochains R N d p) :=
  (twistCechXLinearEquivMultidegree R N d p).toModuleIso

noncomputable def multidegreeComplex (d : ℤ) :
    CochainComplex (ModuleCat R) ℕ where
  X p := ModuleCat.of R (multidegreeCochains R N d p)
  d p q := (twistCechXIsoMultidegree R N d p).inv ≫
    (twistCechComplex R N d).d p q ≫
      (twistCechXIsoMultidegree R N d q).hom
  shape p q hpq := by
    rw [(twistCechComplex R N d).shape p q hpq]
    simp
  d_comp_d' i j k hij hjk := by
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc]
    rw [(twistCechComplex R N d).d_comp_d_assoc]
    simp

noncomputable def twistCechComplexIsoMultidegree (d : ℤ) :
    twistCechComplex R N d ≅ multidegreeComplex R N d := by
  refine HomologicalComplex.Hom.isoOfComponents
    (twistCechXIsoMultidegree R N d) (fun p q hpq => ?_)
  change (twistCechXIsoMultidegree R N d p).hom ≫
      ((twistCechXIsoMultidegree R N d p).inv ≫
        (twistCechComplex R N d).d p q ≫
          (twistCechXIsoMultidegree R N d q).hom) = _
  simp only [Iso.hom_inv_id_assoc]

def IsSurviving (e : LaurentExponent N) : Prop :=
  negativeSupport N e = ∅ ∨ negativeSupport N e = Finset.univ

def IsMixed (e : LaurentExponent N) : Prop :=
  (negativeSupport N e).Nonempty ∧ negativeSupport N e ≠ Finset.univ

def nonnegativeExponentFinsupp (e : LaurentExponent N) :
    Fin (N + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i).toNat

def negativeExponentFinsupp (e : LaurentExponent N) :
    Fin (N + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => Int.toNat (-e i - 1)

def negativeSurvivingDegree (d : ℤ) : ℕ :=
  Int.toNat (-d - (N + 1 : ℕ))

lemma nonnegativeExponentFinsupp_degree (d : ℤ) (e : degreeIndex N d)
    (h : negativeSupport N e.1 = ∅) :
    (nonnegativeExponentFinsupp N e.1).degree = d.toNat := by
  have he : ∀ i, 0 ≤ e.1 i :=
    (show negativeSupport N e.1 = ∅ ↔ ∀ i, 0 ≤ e.1 i by
      simp [negativeSupport]).mp h
  have hd : 0 ≤ d := by
    rw [← e.2]
    exact Finset.sum_nonneg fun i hi => he i
  apply Int.ofNat_injective
  rw [Finsupp.degree_eq_sum]
  change ((∑ i, (nonnegativeExponentFinsupp N e.1) i : ℕ) : ℤ) =
    (d.toNat : ℤ)
  rw [Nat.cast_sum]
  calc
    ∑ i, ((nonnegativeExponentFinsupp N e.1) i : ℤ) =
        ∑ i, e.1 i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [nonnegativeExponentFinsupp, Int.toNat_of_nonneg (he i)]
    _ = d := by simpa [totalDegree] using e.2
    _ = (d.toNat : ℤ) := (Int.toNat_of_nonneg hd).symm

lemma negativeExponentFinsupp_degree (d : ℤ) (e : degreeIndex N d)
    (h : negativeSupport N e.1 = Finset.univ) :
    (negativeExponentFinsupp N e.1).degree =
      negativeSurvivingDegree N d := by
  have he : ∀ i, e.1 i < 0 :=
    (show negativeSupport N e.1 = Finset.univ ↔ ∀ i, e.1 i < 0 by
      simp [negativeSupport, Finset.eq_univ_iff_forall]).mp h
  have hnonneg : ∀ i, 0 ≤ -e.1 i - 1 := fun i => by
    have hi := he i
    omega
  have hsum : ∑ i, (-e.1 i - 1) = -d - (N + 1 : ℕ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [show ∑ i, e.1 i = d by simpa [totalDegree] using e.2]
  have hd : 0 ≤ -d - (N + 1 : ℕ) := by
    rw [← hsum]
    exact Finset.sum_nonneg fun i hi => hnonneg i
  apply Int.ofNat_injective
  rw [Finsupp.degree_eq_sum]
  change ((∑ i, (negativeExponentFinsupp N e.1) i : ℕ) : ℤ) =
    (negativeSurvivingDegree N d : ℤ)
  rw [Nat.cast_sum]
  calc
    ∑ i, ((negativeExponentFinsupp N e.1) i : ℤ) =
        ∑ i, (-e.1 i - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      change (Int.toNat (-e.1 i - 1) : ℤ) = -e.1 i - 1
      exact Int.toNat_of_nonneg (hnonneg i)
    _ = -d - (N + 1 : ℕ) := hsum
    _ = (negativeSurvivingDegree N d : ℤ) :=
      (Int.toNat_of_nonneg hd).symm

lemma nonnegativeExponentFinsupp_injOn (d : ℤ) :
    Set.InjOn (fun e : degreeIndex N d => nonnegativeExponentFinsupp N e.1)
      {e | negativeSupport N e.1 = ∅} := by
  intro e he e' he' hmap
  apply Subtype.ext
  funext i
  have hi : (e.1 i).toNat = (e'.1 i).toNat := by
    exact congrArg (fun f : Fin (N + 1) →₀ ℕ => f i) hmap
  have hei : 0 ≤ e.1 i :=
    (show negativeSupport N e.1 = ∅ ↔ ∀ i, 0 ≤ e.1 i by
      simp [negativeSupport]).mp he i
  have he'i : 0 ≤ e'.1 i :=
    (show negativeSupport N e'.1 = ∅ ↔ ∀ i, 0 ≤ e'.1 i by
      simp [negativeSupport]).mp he' i
  have hi' := congrArg (fun n : ℕ => (n : ℤ)) hi
  simpa [Int.toNat_of_nonneg hei, Int.toNat_of_nonneg he'i] using hi'

lemma negativeExponentFinsupp_injOn (d : ℤ) :
    Set.InjOn (fun e : degreeIndex N d => negativeExponentFinsupp N e.1)
      {e | negativeSupport N e.1 = Finset.univ} := by
  intro e he e' he' hmap
  apply Subtype.ext
  funext i
  have hi : Int.toNat (-e.1 i - 1) = Int.toNat (-e'.1 i - 1) := by
    exact congrArg (fun f : Fin (N + 1) →₀ ℕ => f i) hmap
  have hei : e.1 i < 0 :=
    (show negativeSupport N e.1 = Finset.univ ↔ ∀ i, e.1 i < 0 by
      simp [negativeSupport, Finset.eq_univ_iff_forall]).mp he i
  have he'i : e'.1 i < 0 :=
    (show negativeSupport N e'.1 = Finset.univ ↔ ∀ i, e'.1 i < 0 by
      simp [negativeSupport, Finset.eq_univ_iff_forall]).mp he' i
  have hnonneg : 0 ≤ -e.1 i - 1 := by omega
  have hnonneg' : 0 ≤ -e'.1 i - 1 := by omega
  have hi' := congrArg (fun n : ℕ => (n : ℤ)) hi
  rw [Int.toNat_of_nonneg hnonneg, Int.toNat_of_nonneg hnonneg'] at hi'
  omega

lemma finite_nonnegativeDegreeIndex (d : ℤ) :
    ({e | negativeSupport N e.1 = ∅} : Set (degreeIndex N d)).Finite := by
  apply Set.Finite.of_finite_image _ (nonnegativeExponentFinsupp_injOn N d)
  apply Set.Finite.subset (Finsupp.finite_of_degree_eq d.toNat)
  rintro f ⟨e, he, rfl⟩
  exact nonnegativeExponentFinsupp_degree N d e he

lemma finite_negativeDegreeIndex (d : ℤ) :
    ({e | negativeSupport N e.1 = Finset.univ} :
      Set (degreeIndex N d)).Finite := by
  apply Set.Finite.of_finite_image _ (negativeExponentFinsupp_injOn N d)
  apply Set.Finite.subset
    (Finsupp.finite_of_degree_eq (negativeSurvivingDegree N d))
  rintro f ⟨e, he, rfl⟩
  exact negativeExponentFinsupp_degree N d e he

lemma finite_survivingDegreeIndex (d : ℤ) :
    ({e | IsSurviving N e.1} : Set (degreeIndex N d)).Finite := by
  rw [show ({e | IsSurviving N e.1} : Set (degreeIndex N d)) =
      ({e | negativeSupport N e.1 = ∅} : Set (degreeIndex N d)) ∪
        ({e | negativeSupport N e.1 = Finset.univ} : Set (degreeIndex N d)) by
    ext e
    rfl]
  exact (finite_nonnegativeDegreeIndex N d).union
    (finite_negativeDegreeIndex N d)

def SurvivingSupported (d : ℤ) (p : ℕ)
    (b : (twistCechComplex R N d).X p) : Prop :=
  ∀ (x : Fin (p + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)),
    ¬IsSurviving N e.1.1 →
      ((twistCechXDegreeIso R N d p).hom b :
        ∀ y : Fin (p + 1) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e = 0

def survivingSubmodule (d : ℤ) (p : ℕ) :
    Submodule R ((twistCechComplex R N d).X p) where
  carrier := {b | SurvivingSupported R N d p b}
  zero_mem' := by
    intro x e he
    change ((twistCechXDegreeIso R N d p).hom (0 :
      (twistCechComplex R N d).X p) :
        ∀ y : Fin (p + 1) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e = 0
    rw [map_zero]
    rfl
  add_mem' := by
    intro a b ha hb x e he
    change ((twistCechXDegreeIso R N d p).hom (a + b) :
      ∀ y : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e = 0
    rw [map_add, Pi.add_apply, Finsupp.add_apply, ha x e he, hb x e he,
      add_zero]
  smul_mem' := by
    intro r b hb x e he
    change ((twistCechXDegreeIso R N d p).hom (r • b) :
      ∀ y : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e = 0
    rw [map_smul, Pi.smul_apply, Finsupp.smul_apply, hb x e he, smul_zero]

def survivingCoefficientIndex (d : ℤ) (p : ℕ) :=
  {z : Σ x : Fin (p + 1) → Fin (N + 1),
    admissibleDegreeIndex N d (Finset.univ.image x) // IsSurviving N z.2.1.1}

noncomputable instance finite_survivingCoefficientIndex (d : ℤ) (p : ℕ) :
    Finite (survivingCoefficientIndex N d p) := by
  letI : Finite {e : degreeIndex N d // IsSurviving N e.1} :=
    (finite_survivingDegreeIndex N d).to_subtype
  let f : survivingCoefficientIndex N d p →
      (Fin (p + 1) → Fin (N + 1)) ×
        {e : degreeIndex N d // IsSurviving N e.1} := fun z =>
    (z.1.1, ⟨z.1.2.1, z.2⟩)
  exact Finite.of_injective f fun z z' h => by
    rcases z with ⟨⟨x, e⟩, he⟩
    rcases z' with ⟨⟨x', e'⟩, he'⟩
    have hx : x = x' := congrArg Prod.fst h
    have heq : e.1 = e'.1 := congrArg (fun w => w.2.1) h
    subst x'
    have : e = e' := Subtype.ext heq
    subst e'
    rfl

def survivingCoordinatesLinear (d : ℤ) (p : ℕ) :
    survivingSubmodule R N d p →ₗ[R]
      (survivingCoefficientIndex N d p → R) where
  toFun b z :=
    ((twistCechXDegreeIso R N d p).hom b.1 :
      ∀ x : Fin (p + 1) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) z.1.1 z.1.2
  map_add' a b := by
    ext z
    simp
  map_smul' r b := by
    ext z
    simp

lemma survivingCoordinatesLinear_injective (d : ℤ) (p : ℕ) :
    Function.Injective (survivingCoordinatesLinear R N d p) := by
  intro a b h
  apply Subtype.ext
  apply (twistCechXDegreeIso R N d p).toLinearEquiv.injective
  change (twistCechXDegreeIso R N d p).hom a.1 =
    (twistCechXDegreeIso R N d p).hom b.1
  ext x e
  by_cases he : IsSurviving N e.1.1
  · let z : survivingCoefficientIndex N d p := ⟨⟨x, e⟩, he⟩
    exact congrFun h z
  · rw [a.2 x e he, b.2 x e he]

noncomputable instance survivingSubmodule_finite [IsNoetherianRing R]
    (d : ℤ) (p : ℕ) : Module.Finite R (survivingSubmodule R N d p) :=
  Module.Finite.of_injective (survivingCoordinatesLinear R N d p)
    (survivingCoordinatesLinear_injective R N d p)

lemma exists_not_mem_negativeSupport (e : LaurentExponent N)
    (h : negativeSupport N e ≠ Finset.univ) :
    ∃ j, j ∉ negativeSupport N e := by
  by_contra hall
  apply h
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  by_contra hj
  exact hall ⟨j, hj⟩

noncomputable def mixedPivot (e : LaurentExponent N) : Fin (N + 1) := by
  classical
  exact if h : negativeSupport N e ≠ Finset.univ then
    Classical.choose (exists_not_mem_negativeSupport N e h)
  else 0

lemma mixedPivot_not_mem_of_ne_univ (e : LaurentExponent N)
    (h : negativeSupport N e ≠ Finset.univ) :
    mixedPivot N e ∉ negativeSupport N e := by
  classical
  rw [mixedPivot, dif_pos h]
  exact Classical.choose_spec (exists_not_mem_negativeSupport N e h)

lemma mixedPivot_not_mem (e : LaurentExponent N) (h : IsMixed N e) :
    mixedPivot N e ∉ negativeSupport N e := by
  exact mixedPivot_not_mem_of_ne_univ N e h.2

def prependTuple {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1)) :
    Fin (p + 2) → Fin (N + 1) :=
  Fin.cons j x

lemma image_subset_image_prependTuple {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1)) :
    Finset.univ.image x ⊆ Finset.univ.image (prependTuple N j x) := by
  intro a ha
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨i, rfl⟩ := ha
  exact ⟨i.succ, by simp [prependTuple]⟩

lemma faceTuple_prependTuple_zero {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1)) :
    faceTuple N (prependTuple N j x) 0 = x := by
  ext i
  simp [faceTuple, prependTuple, SimplexCategory.δ]

lemma faceTuple_prependTuple_succ {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 2) → Fin (N + 1)) (i : Fin (p + 2)) :
    faceTuple N (prependTuple N j x) i.succ =
      prependTuple N j (faceTuple N x i) := by
  ext k
  induction k using Fin.cases with
  | zero => simp [faceTuple, prependTuple, SimplexCategory.δ]
  | succ k => simp [faceTuple, prependTuple, SimplexCategory.δ]

lemma image_prependTuple {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1)) :
    Finset.univ.image (prependTuple N j x) =
      insert j (Finset.univ.image x) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => simp [prependTuple]
    | succ i => exact Or.inr ⟨i, by simp [prependTuple]⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, by simp [prependTuple]⟩
    · exact ⟨i.succ, by simp [prependTuple]⟩

lemma negativeSupport_subset_image_prependTuple_iff
    (e : LaurentExponent N) {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1))
    (hj : j ∉ negativeSupport N e) :
    negativeSupport N e ⊆ Finset.univ.image (prependTuple N j x) ↔
      negativeSupport N e ⊆ Finset.univ.image x := by
  rw [image_prependTuple]
  constructor
  · intro h a ha
    rcases Finset.mem_insert.mp (h ha) with rfl | hax
    · exact (hj ha).elim
    · exact hax
  · exact fun h => fun a ha => Finset.mem_insert_of_mem (h ha)

def prependAdmissibleEmbedding (d : ℤ) {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1)) :
    admissibleDegreeIndex N d (Finset.univ.image x) ↪
      admissibleDegreeIndex N d (Finset.univ.image (prependTuple N j x)) where
  toFun e := ⟨e.1, fun i hi => image_subset_image_prependTuple N j x (e.2 hi)⟩
  inj' := by
    intro e e' he
    apply Subtype.ext
    exact congrArg (fun z : admissibleDegreeIndex N d
      (Finset.univ.image (prependTuple N j x)) => z.1) he

@[simp]
lemma prependAdmissibleEmbedding_fst (d : ℤ) {p : ℕ}
    (j : Fin (N + 1)) (x : Fin (p + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    (prependAdmissibleEmbedding N d j x e).1 = e.1 := rfl

@[simp]
lemma prependAdmissibleEmbedding_val (d : ℤ) {p : ℕ}
    (j : Fin (N + 1)) (x : Fin (p + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    (prependAdmissibleEmbedding N d j x e).1.1 = e.1.1 := rfl

def finsuppFilterLinear {α : Type*} (P : α → Prop) [DecidablePred P] :
    (α →₀ R) →ₗ[R] (α →₀ R) where
  toFun := Finsupp.filter P
  map_add' f g := by
    ext a
    simp only [Finsupp.filter_apply, Finsupp.add_apply]
    split_ifs <;> simp
  map_smul' r f := by
    ext a
    simp only [Finsupp.filter_apply, Finsupp.smul_apply]
    split_ifs <;> simp

def mixedPivotFilter (d : ℤ) {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1)) :
    (admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) →ₗ[R]
      (admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) := by
  classical
  exact finsuppFilterLinear R fun e =>
    negativeSupport N e.1.1 ≠ Finset.univ ∧ mixedPivot N e.1.1 = j

def prependPullback (d : ℤ) {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1)) :
    (admissibleDegreeIndex N d
      (Finset.univ.image (prependTuple N j x)) →₀ R) →ₗ[R]
      (admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) :=
  Finsupp.lcomapDomain (prependAdmissibleEmbedding N d j x)
    (prependAdmissibleEmbedding N d j x).injective

lemma prependPullback_apply (d : ℤ) {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1))
    (v : admissibleDegreeIndex N d
      (Finset.univ.image (prependTuple N j x)) →₀ R)
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    prependPullback R N d j x v e =
      v (prependAdmissibleEmbedding N d j x e) := by
  simp [prependPullback, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

lemma mixedPivotFilter_apply (d : ℤ) {p : ℕ} (j : Fin (N + 1))
    (x : Fin (p + 1) → Fin (N + 1))
    (v : admissibleDegreeIndex N d (Finset.univ.image x) →₀ R)
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    mixedPivotFilter R N d j x v e =
      if negativeSupport N e.1.1 ≠ Finset.univ ∧
          mixedPivot N e.1.1 = j then v e else 0 := by
  simp [mixedPivotFilter, finsuppFilterLinear, Finsupp.filter_apply]

def concreteContractingMap (d : ℤ) (p : ℕ) :
    (∀ y : Fin (p + 2) → Fin (N + 1),
      admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) →ₗ[R]
    (∀ x : Fin (p + 1) → Fin (N + 1),
      admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) := by
  classical
  exact LinearMap.pi fun x => ∑ j : Fin (N + 1),
    (mixedPivotFilter R N d j x).comp
      ((prependPullback R N d j x).comp
        (LinearMap.proj (prependTuple N j x)))

lemma concreteContractingMap_apply (d : ℤ) (p : ℕ)
    (c : ∀ y : Fin (p + 2) → Fin (N + 1),
      admissibleDegreeIndex N d (Finset.univ.image y) →₀ R)
    (x : Fin (p + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    concreteContractingMap R N d p c x e =
      if _h : negativeSupport N e.1.1 ≠ Finset.univ then
        c (prependTuple N (mixedPivot N e.1.1) x)
          (prependAdmissibleEmbedding N d (mixedPivot N e.1.1) x e)
      else 0 := by
  rw [concreteContractingMap, LinearMap.pi_apply]
  let L (j : Fin (N + 1)) :
      (∀ y : Fin (p + 2) → Fin (N + 1),
        admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) →ₗ[R]
        (admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) :=
    (mixedPivotFilter R N d j x).comp
      ((prependPullback R N d j x).comp
        (LinearMap.proj (prependTuple N j x)))
  change ((∑ j, L j) c) e = _
  rw [show (∑ j, L j) c = ∑ j, L j c by
    exact LinearMap.sum_apply Finset.univ L c]
  have hsum : (∑ j, L j c) e = ∑ j, (L j c) e :=
    map_sum (Finsupp.applyAddHom (M := R) e) (fun j => L j c) Finset.univ
  rw [hsum]
  by_cases h : negativeSupport N e.1.1 ≠ Finset.univ
  · rw [dif_pos h]
    rw [Finset.sum_eq_single (mixedPivot N e.1.1)]
    · simp [L, LinearMap.comp_apply, mixedPivotFilter_apply,
        prependPullback_apply, h]
    · intro j hj hne
      simp [L, LinearMap.comp_apply, mixedPivotFilter_apply, h, hne.symm]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    simp [L, LinearMap.comp_apply, mixedPivotFilter_apply, h]

lemma faceCoefficient_prependTuple_zero (d : ℤ) (p : ℕ)
    (b : ∀ y : Fin (p + 1) → Fin (N + 1),
      admissibleDegreeIndex N d (Finset.univ.image y) →₀ R)
    (x : Fin (p + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x))
    (j : Fin (N + 1)) :
    faceCoefficient R N d p b (prependTuple N j x)
      (prependAdmissibleEmbedding N d j x e) 0 = b x e := by
  simp [faceCoefficient, prependAdmissibleEmbedding,
    faceTuple_prependTuple_zero, e.2]
  change b x e = b x e
  rfl

lemma faceCoefficient_prependTuple_succ (d : ℤ) (p : ℕ)
    (b : ∀ y : Fin (p + 2) → Fin (N + 1),
      admissibleDegreeIndex N d (Finset.univ.image y) →₀ R)
    (x : Fin (p + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x))
    (he : negativeSupport N e.1.1 ≠ Finset.univ) (i : Fin (p + 2)) :
    faceCoefficient R N d (p + 1) b
        (prependTuple N (mixedPivot N e.1.1) x)
        (prependAdmissibleEmbedding N d (mixedPivot N e.1.1) x e) i.succ =
      faceCoefficient R N d p (concreteContractingMap R N d p b) x e i := by
  change faceCoefficient R N d (p + 1) b
      (prependTuple N (mixedPivot N e.1.1) x)
      (⟨e.1, fun a ha => image_subset_image_prependTuple N
        (mixedPivot N e.1.1) x (e.2 ha)⟩ :
        admissibleDegreeIndex N d
          (Finset.univ.image (prependTuple N (mixedPivot N e.1.1) x))) i.succ = _
  have hiff := negativeSupport_subset_image_prependTuple_iff N e.1.1
    (mixedPivot N e.1.1) (faceTuple N x i)
    (mixedPivot_not_mem_of_ne_univ N e.1.1 he)
  rw [faceCoefficient, faceCoefficient, faceTuple_prependTuple_succ]
  by_cases h₂ : negativeSupport N e.1.1 ⊆
      Finset.univ.image (faceTuple N x i)
  · have h₁ := hiff.mpr h₂
    rw [dif_pos h₁, dif_pos h₂]
    rw [concreteContractingMap_apply, dif_pos he]
    rfl
  · have h₁ : ¬negativeSupport N e.1.1 ⊆
        Finset.univ.image
          (prependTuple N (mixedPivot N e.1.1) (faceTuple N x i)) :=
      fun h => h₂ (hiff.mp h)
    rw [dif_neg h₁, dif_neg h₂]

noncomputable def mixedContractingMap (d : ℤ) (p : ℕ) :
    (twistCechComplex R N d).X (p + 1) ⟶
      (twistCechComplex R N d).X p :=
  (twistCechXDegreeIso R N d (p + 1)).hom ≫
    ModuleCat.ofHom (concreteContractingMap R N d p) ≫
      (twistCechXDegreeIso R N d p).inv

lemma twistCechXDegreeIso_hom_mixedContractingMap (d : ℤ) (p : ℕ)
    (b : (twistCechComplex R N d).X (p + 1)) :
    ((twistCechXDegreeIso R N d p).hom
      (mixedContractingMap R N d p b) :
        ∀ x : Fin (p + 1) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) =
      concreteContractingMap R N d p
        ((twistCechXDegreeIso R N d (p + 1)).hom b) := by
  exact ConcreteCategory.congr_hom
    (show mixedContractingMap R N d p ≫
        (twistCechXDegreeIso R N d p).hom =
      (twistCechXDegreeIso R N d (p + 1)).hom ≫
        ModuleCat.ofHom (concreteContractingMap R N d p) by
      simp [mixedContractingMap]) b

lemma mixedContractingMap_apply (d : ℤ) (p : ℕ)
    (b : (twistCechComplex R N d).X (p + 1))
    (x : Fin (p + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    ((twistCechXDegreeIso R N d p).hom
      (mixedContractingMap R N d p b) :
        ∀ y : Fin (p + 1) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e =
      if _h : negativeSupport N e.1.1 ≠ Finset.univ then
        ((twistCechXDegreeIso R N d (p + 1)).hom b :
          ∀ y : Fin (p + 2) → Fin (N + 1),
            admissibleDegreeIndex N d (Finset.univ.image y) →₀ R)
          (prependTuple N (mixedPivot N e.1.1) x)
          (prependAdmissibleEmbedding N d (mixedPivot N e.1.1) x e)
      else 0 := by
  rw [twistCechXDegreeIso_hom_mixedContractingMap,
    concreteContractingMap_apply]

lemma alternating_succ_sum (n : ℕ) (f : Fin (n + 1) → R) :
    (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i.succ : ℕ) • f i) =
      -(∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f i) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (i.succ : ℕ) = (i : ℕ) + 1 by rfl, pow_succ]
  simp

lemma faceCoefficient_prependTuple_one_eq_zero (d : ℤ)
    (b : ∀ y : Fin 1 → Fin (N + 1),
      admissibleDegreeIndex N d (Finset.univ.image y) →₀ R)
    (x : Fin 1 → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x))
    (he : IsMixed N e.1.1) :
    faceCoefficient R N d 0 b
      (prependTuple N (mixedPivot N e.1.1) x)
      (prependAdmissibleEmbedding N d (mixedPivot N e.1.1) x e) 1 = 0 := by
  change faceCoefficient R N d 0 b
    (prependTuple N (mixedPivot N e.1.1) x)
    (⟨e.1, fun a ha => image_subset_image_prependTuple N
      (mixedPivot N e.1.1) x (e.2 ha)⟩ :
      admissibleDegreeIndex N d
        (Finset.univ.image (prependTuple N (mixedPivot N e.1.1) x))) 1 = 0
  rw [faceCoefficient]
  split_ifs with h
  · obtain ⟨a, ha⟩ := he.1
    have haj := h ha
    have himage : Finset.univ.image
        (faceTuple N (prependTuple N (mixedPivot N e.1.1) x) (1 : Fin 2)) =
        {mixedPivot N e.1.1} := by
      ext k
      simp [faceTuple, prependTuple, SimplexCategory.δ]
    rw [himage, Finset.mem_singleton] at haj
    subst a
    exact (mixedPivot_not_mem N e.1.1 he ha).elim
  · rfl

lemma mixedContractingMap_d_zero_apply (d : ℤ)
    (b : (twistCechComplex R N d).X 0)
    (x : Fin 1 → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x))
    (he : IsMixed N e.1.1) :
    ((twistCechXDegreeIso R N d 0).hom
      (mixedContractingMap R N d 0
        ((twistCechComplex R N d).d 0 1 b)) :
        ∀ y : Fin 1 → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e =
      ((twistCechXDegreeIso R N d 0).hom b :
        ∀ y : Fin 1 → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e := by
  rw [mixedContractingMap_apply, dif_pos he.2, twistCechComplex_d_apply,
    Fin.sum_univ_succ, faceCoefficient_prependTuple_zero]
  have hsum : (∑ i : Fin 1, (-1 : ℤ) ^ (i.succ : ℕ) •
      faceCoefficient R N d 0
        ((twistCechXDegreeIso R N d 0).hom b)
        (prependTuple N (mixedPivot N e.1.1) x)
        (prependAdmissibleEmbedding N d (mixedPivot N e.1.1) x e) i.succ) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    simp [faceCoefficient_prependTuple_one_eq_zero R N d _ x e he]
  rw [hsum]
  simp

lemma mixedContractingMap_d_succ_apply (d : ℤ) (p : ℕ)
    (b : (twistCechComplex R N d).X (p + 1))
    (x : Fin (p + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x))
    (he : negativeSupport N e.1.1 ≠ Finset.univ) :
    ((twistCechXDegreeIso R N d (p + 1)).hom
      (mixedContractingMap R N d (p + 1)
        ((twistCechComplex R N d).d (p + 1) (p + 2) b)) :
        ∀ y : Fin (p + 2) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e =
      ((twistCechXDegreeIso R N d (p + 1)).hom b :
        ∀ y : Fin (p + 2) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e -
        ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
          faceCoefficient R N d p
            (concreteContractingMap R N d p
              ((twistCechXDegreeIso R N d (p + 1)).hom b)) x e i := by
  rw [mixedContractingMap_apply, dif_pos he, twistCechComplex_d_apply,
    Fin.sum_univ_succ, faceCoefficient_prependTuple_zero]
  have hsum : (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i.succ : ℕ) •
      faceCoefficient R N d (p + 1)
        ((twistCechXDegreeIso R N d (p + 1)).hom b)
        (prependTuple N (mixedPivot N e.1.1) x)
        (prependAdmissibleEmbedding N d (mixedPivot N e.1.1) x e) i.succ) =
      -(∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        faceCoefficient R N d p
          (concreteContractingMap R N d p
            ((twistCechXDegreeIso R N d (p + 1)).hom b)) x e i) := by
    rw [← alternating_succ_sum R]
    apply Finset.sum_congr rfl
    intro i hi
    rw [faceCoefficient_prependTuple_succ R N d p _ x e he i]
  rw [hsum]
  simp only [Fin.val_zero, pow_zero, one_zsmul, sub_eq_add_neg]

lemma d_mixedContractingMap_succ_apply (d : ℤ) (p : ℕ)
    (b : (twistCechComplex R N d).X (p + 1))
    (x : Fin (p + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    ((twistCechXDegreeIso R N d (p + 1)).hom
      ((twistCechComplex R N d).d p (p + 1)
        (mixedContractingMap R N d p b)) :
        ∀ y : Fin (p + 2) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        faceCoefficient R N d p
          (concreteContractingMap R N d p
            ((twistCechXDegreeIso R N d (p + 1)).hom b)) x e i := by
  rw [twistCechComplex_d_apply,
    twistCechXDegreeIso_hom_mixedContractingMap]

lemma mixedContractingMap_supportedAt (d : ℤ) (e₀ : degreeIndex N d)
    (p : ℕ) (b : (twistCechComplex R N d).X (p + 1))
    (hb : SupportedAt R N d e₀ (p + 1) b) :
    SupportedAt R N d e₀ p (mixedContractingMap R N d p b) := by
  intro x e he
  rw [mixedContractingMap_apply]
  split_ifs with h
  · apply hb
    exact he
  · rfl

noncomputable def multidegreeContractingMap (d : ℤ) (e₀ : degreeIndex N d)
    (p : ℕ) :
    (multidegreeSubcomplex R N d e₀).X (p + 1) ⟶
      (multidegreeSubcomplex R N d e₀).X p :=
  ModuleCat.ofHom <| LinearMap.codRestrict
    (multidegreeSubmodule R N d e₀ p)
    ((mixedContractingMap R N d p).hom.comp
      (multidegreeSubmodule R N d e₀ (p + 1)).subtype)
    fun b => mixedContractingMap_supportedAt R N d e₀ p b.1 b.2

noncomputable def multidegreeContractingFamily (d : ℤ)
    (e₀ : degreeIndex N d) (i j : ℕ)
    (h : (ComplexShape.up ℕ).Rel j i) :
    (multidegreeSubcomplex R N d e₀).X i ⟶
      (multidegreeSubcomplex R N d e₀).X j := by
  rw [ComplexShape.up_Rel] at h
  subst i
  exact multidegreeContractingMap R N d e₀ j

lemma multidegreeNullHomotopicMap_eq_id (d : ℤ)
    (e₀ : degreeIndex N d) (he₀ : IsMixed N e₀.1) :
    Homotopy.nullHomotopicMap'
      (multidegreeContractingFamily R N d e₀) =
        𝟙 (multidegreeSubcomplex R N d e₀) := by
  ext degree b
  cases degree with
  | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right
        (show (ComplexShape.up ℕ).Rel 0 1 by simp)
        (fun l hl => by simp at hl)]
      apply Subtype.ext
      change mixedContractingMap R N d 0
        ((twistCechComplex R N d).d 0 1 b.1) = b.1
      apply (twistCechXDegreeIso R N d 0).toLinearEquiv.injective
      change (twistCechXDegreeIso R N d 0).hom
          (mixedContractingMap R N d 0
            ((twistCechComplex R N d).d 0 1 b.1)) =
        (twistCechXDegreeIso R N d 0).hom b.1
      ext x e
      by_cases h : e.1 = e₀
      · have he : IsMixed N e.1.1 := by simpa [h] using he₀
        exact mixedContractingMap_d_zero_apply R N d b.1 x e he
      · rw [mixedContractingMap_supportedAt R N d e₀ 0
            ((twistCechComplex R N d).d 0 1 b.1)
            (differential_supportedAt R N d e₀ 0 b.1 b.2) x e h,
          b.2 x e h]
  | succ p =>
      rw [Homotopy.nullHomotopicMap'_f
        (show (ComplexShape.up ℕ).Rel p (p + 1) by simp)
        (show (ComplexShape.up ℕ).Rel (p + 1) (p + 2) by simp)]
      simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
        LinearMap.id_apply]
      apply Subtype.ext
      simp only [multidegreeContractingFamily, multidegreeContractingMap,
        multidegreeSubcomplex, multidegreeSubcomplexD, ComplexShape.up_Rel,
        ModuleCat.hom_ofHom]
      rw [dif_pos (by omega)]
      let lhs₁ := mixedContractingMap R N d (p + 1)
          ((twistCechComplex R N d).d (p + 1) (p + 2) b.1)
      let lhs₂ := (twistCechComplex R N d).d p (p + 1)
          (mixedContractingMap R N d p b.1)
      change lhs₁ + lhs₂ = b.1
      apply (twistCechXDegreeIso R N d (p + 1)).toLinearEquiv.injective
      change (twistCechXDegreeIso R N d (p + 1)).hom (lhs₁ + lhs₂) =
        (twistCechXDegreeIso R N d (p + 1)).hom b.1
      rw [map_add]
      ext x e
      dsimp only [lhs₁, lhs₂]
      by_cases h : e.1 = e₀
      · have he : IsMixed N e.1.1 := by simpa [h] using he₀
        rw [Pi.add_apply, Finsupp.add_apply,
          mixedContractingMap_d_succ_apply R N d p b.1 x e he.2,
          d_mixedContractingMap_succ_apply R N d p b.1 x e]
        abel
      · rw [Pi.add_apply, Finsupp.add_apply,
          mixedContractingMap_supportedAt R N d e₀ (p + 1)
            ((twistCechComplex R N d).d (p + 1) (p + 2) b.1)
            (differential_supportedAt R N d e₀ (p + 1) b.1 b.2) x e h,
          differential_supportedAt R N d e₀ p
            (mixedContractingMap R N d p b.1)
            (mixedContractingMap_supportedAt R N d e₀ p b.1 b.2) x e h,
          b.2 x e h, add_zero]

noncomputable def mixedContractingFamily (d : ℤ) (i j : ℕ)
    (h : (ComplexShape.up ℕ).Rel j i) :
    (twistCechComplex R N d).X i ⟶ (twistCechComplex R N d).X j := by
  rw [ComplexShape.up_Rel] at h
  subst i
  exact mixedContractingMap R N d j

noncomputable def mixedProjectionHomotopy (d : ℤ) :
    Homotopy
      (Homotopy.nullHomotopicMap' (mixedContractingFamily R N d)) 0 :=
  Homotopy.nullHomotopy' (mixedContractingFamily R N d)

lemma mixedNullHomotopicMap_apply (d : ℤ) (degree : ℕ)
    (b : (twistCechComplex R N d).X degree)
    (x : Fin (degree + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x))
    (he : IsMixed N e.1.1) :
    ((twistCechXDegreeIso R N d degree).hom
      ((Homotopy.nullHomotopicMap'
        (mixedContractingFamily R N d)).f degree b) :
        ∀ y : Fin (degree + 1) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e =
      ((twistCechXDegreeIso R N d degree).hom b :
        ∀ y : Fin (degree + 1) → Fin (N + 1),
          admissibleDegreeIndex N d (Finset.univ.image y) →₀ R) x e := by
  cases degree with
  | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right
        (show (ComplexShape.up ℕ).Rel 0 1 by simp)
        (fun l hl => by simp at hl)]
      change ((twistCechXDegreeIso R N d 0).hom
        (mixedContractingMap R N d 0
          ((twistCechComplex R N d).d 0 1 b)) : _) x e = _
      exact mixedContractingMap_d_zero_apply R N d b x e he
  | succ p =>
      rw [Homotopy.nullHomotopicMap'_f
        (show (ComplexShape.up ℕ).Rel p (p + 1) by simp)
        (show (ComplexShape.up ℕ).Rel (p + 1) (p + 2) by simp)]
      change ((twistCechXDegreeIso R N d (p + 1)).hom
        (mixedContractingMap R N d (p + 1)
            ((twistCechComplex R N d).d (p + 1) (p + 2) b) +
          (twistCechComplex R N d).d p (p + 1)
            (mixedContractingMap R N d p b)) : _) x e = _
      rw [map_add, Pi.add_apply, Finsupp.add_apply,
        mixedContractingMap_d_succ_apply R N d p b x e he.2,
        d_mixedContractingMap_succ_apply R N d p b x e]
      abel

lemma negativeSupport_ne_univ_of_degree_ge (d : ℤ)
    (hd : -(N : ℤ) ≤ d) (e : degreeIndex N d) :
    negativeSupport N e.1 ≠ Finset.univ := by
  intro h
  have he : ∀ i, e.1 i ≤ -1 :=
    fun i => by
      have hi : e.1 i < 0 :=
        (show negativeSupport N e.1 = Finset.univ ↔
            ∀ j, e.1 j < 0 by
          simp [negativeSupport, Finset.eq_univ_iff_forall]).mp h i
      omega
  have hsum :
      ∑ i, e.1 i ≤ ∑ _i : Fin (N + 1), (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => he i
  have hdegree : ∑ i, e.1 i = d := by
    simpa [totalDegree] using e.2
  rw [hdegree] at hsum
  simp at hsum
  omega

set_option backward.isDefEq.respectTransparency false in
theorem twistCechComplex_exactAt_succ_of_degree_ge (d : ℤ)
    (hd : -(N : ℤ) ≤ d) (p : ℕ) :
    (twistCechComplex R N d).ExactAt (p + 1) := by
  rw [(twistCechComplex R N d).exactAt_iff'
    p (p + 1) (p + 2) (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  intro b hb
  change (twistCechComplex R N d).d (p + 1) (p + 2) b = 0 at hb
  refine ⟨mixedContractingMap R N d p b, ?_⟩
  change (twistCechComplex R N d).d p (p + 1)
      (mixedContractingMap R N d p b) = b
  apply (twistCechXDegreeIso R N d (p + 1)).toLinearEquiv.injective
  ext x e
  have he := negativeSupport_ne_univ_of_degree_ge N d hd e.1
  have h₁ :=
    mixedContractingMap_d_succ_apply R N d p b x e he
  have h₂ :=
    d_mixedContractingMap_succ_apply R N d p b x e
  have hb' : (twistCechComplex R N d).d (p + 1) (p + 2) b = 0 := hb
  rw [hb', map_zero, map_zero, Pi.zero_apply, Finsupp.zero_apply] at h₁
  change (((twistCechXDegreeIso R N d (p + 1)).hom
      ((twistCechComplex R N d).d p (p + 1)
        (mixedContractingMap R N d p b)) : _) x e) =
    (((twistCechXDegreeIso R N d (p + 1)).hom b : _) x e)
  rw [h₂]
  exact (sub_eq_zero.mp h₁.symm).symm

theorem isZero_twistCechHomology_succ_of_degree_ge (d : ℤ)
    (hd : -(N : ℤ) ≤ d) (p : ℕ) :
    IsZero ((twistCechComplex R N d).homology (p + 1)) :=
  (twistCechComplex_exactAt_succ_of_degree_ge R N d hd p).isZero_homology

noncomputable def survivingProjection (d : ℤ) :
    twistCechComplex R N d ⟶ twistCechComplex R N d :=
  𝟙 _ - Homotopy.nullHomotopicMap' (mixedContractingFamily R N d)

lemma survivingProjection_supported (d : ℤ) (degree : ℕ)
    (b : (twistCechComplex R N d).X degree) :
    SurvivingSupported R N d degree
      ((survivingProjection R N d).f degree b) := by
  intro x e h
  have he : IsMixed N e.1.1 := by
    simpa [IsMixed, IsSurviving, Finset.nonempty_iff_ne_empty] using h
  change ((twistCechXDegreeIso R N d degree).hom
    ((survivingProjection R N d).f degree b) : _) x e = 0
  rw [survivingProjection, HomologicalComplex.sub_f_apply]
  change ((twistCechXDegreeIso R N d degree).hom
    (b - (Homotopy.nullHomotopicMap'
      (mixedContractingFamily R N d)).f degree b) : _) x e = 0
  rw [map_sub, Pi.sub_apply, Finsupp.sub_apply,
    mixedNullHomotopicMap_apply R N d degree b x e he, sub_self]

lemma survivingProjection_homologyMap (d : ℤ) (degree : ℕ) :
    HomologicalComplex.homologyMap (survivingProjection R N d) degree = 𝟙 _ := by
  rw [survivingProjection, HomologicalComplex.homologyMap_sub,
    HomologicalComplex.homologyMap_id,
    (mixedProjectionHomotopy R N d).homologyMap_eq degree,
    HomologicalComplex.homologyMap_zero, sub_zero]

noncomputable def survivingCyclesSubmodule (d : ℤ) (degree : ℕ) :
    Submodule R ((twistCechComplex R N d).cycles degree) :=
  (survivingSubmodule R N d degree).comap
    ((twistCechComplex R N d).iCycles degree).hom

noncomputable def survivingCyclesToCochains (d : ℤ) (degree : ℕ) :
    survivingCyclesSubmodule R N d degree →ₗ[R]
      survivingSubmodule R N d degree :=
  LinearMap.codRestrict (survivingSubmodule R N d degree)
    (((twistCechComplex R N d).iCycles degree).hom.comp
      (survivingCyclesSubmodule R N d degree).subtype)
    fun c => c.2

lemma survivingCyclesToCochains_injective (d : ℤ) (degree : ℕ) :
    Function.Injective (survivingCyclesToCochains R N d degree) := by
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective
    ((twistCechComplex R N d).iCycles degree)).mp inferInstance
  exact congrArg Subtype.val h

noncomputable instance survivingCyclesSubmodule_finite [IsNoetherianRing R]
    (d : ℤ) (degree : ℕ) :
    Module.Finite R (survivingCyclesSubmodule R N d degree) :=
  Module.Finite.of_injective (survivingCyclesToCochains R N d degree)
    (survivingCyclesToCochains_injective R N d degree)

noncomputable def survivingCyclesToHomology (d : ℤ) (degree : ℕ) :
    survivingCyclesSubmodule R N d degree →ₗ[R]
      (twistCechComplex R N d).homology degree :=
  ((twistCechComplex R N d).homologyπ degree).hom.comp
    (survivingCyclesSubmodule R N d degree).subtype

lemma survivingCyclesToHomology_surjective (d : ℤ) (degree : ℕ) :
    Function.Surjective (survivingCyclesToHomology R N d degree) := by
  intro y
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective
    ((twistCechComplex R N d).homologyπ degree)).mp inferInstance y
  let c' := HomologicalComplex.cyclesMap (survivingProjection R N d) degree c
  have hc' : c' ∈ survivingCyclesSubmodule R N d degree := by
    change SurvivingSupported R N d degree
      ((twistCechComplex R N d).iCycles degree c')
    have hi := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (survivingProjection R N d) degree) c
    change (twistCechComplex R N d).iCycles degree c' =
      (survivingProjection R N d).f degree
        ((twistCechComplex R N d).iCycles degree c) at hi
    rw [hi]
    exact survivingProjection_supported R N d degree _
  refine ⟨⟨c', hc'⟩, ?_⟩
  change (twistCechComplex R N d).homologyπ degree c' = y
  rw [← hc]
  have hnat := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality
      (survivingProjection R N d) degree) c
  change HomologicalComplex.homologyMap
      (survivingProjection R N d) degree
        ((twistCechComplex R N d).homologyπ degree c) =
    (twistCechComplex R N d).homologyπ degree c' at hnat
  rw [survivingProjection_homologyMap] at hnat
  simpa using hnat.symm

theorem finite_twistCechHomology [IsNoetherianRing R] (d : ℤ)
    (degree : ℕ) :
    Module.Finite R ((twistCechComplex R N d).homology degree) :=
  Module.Finite.of_surjective (survivingCyclesToHomology R N d degree)
    (survivingCyclesToHomology_surjective R N d degree)

noncomputable def twistCohomologyAddEquiv [IsLocallyNoetherian (scheme R N)]
    (d : ℤ) (degree : ℕ) :
    ((twistCechComplex R N d).homology degree : ModuleCat R) ≃+
      (twist R N d).sheaf.H degree :=
  (((((twistCechComplex R N d).sc degree).mapHomologyIso
      (forget₂ (ModuleCat R) AddCommGrpCat)).symm ≪≫
    (HomologicalComplex.homologyMapIso
      (standardTwistCechComplexIso R N d) degree).symm).addCommGroupIsoToAddEquiv).trans
        (standardCechAddEquivSheafH R N (twist R N d) degree)

theorem isZero_twistCohomology_succ_of_degree_ge
    [IsLocallyNoetherian (scheme R N)] (d : ℤ)
    (hd : -(N : ℤ) ≤ d) (p : ℕ) :
    IsZero (AddCommGrpCat.of ((twist R N d).sheaf.H (p + 1))) := by
  have h :=
    isZero_twistCechHomology_succ_of_degree_ge R N d hd p
  rw [ModuleCat.isZero_iff_subsingleton] at h
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  let e := twistCohomologyAddEquiv R N d (p + 1)
  exact ⟨fun x y => e.symm.injective (h.elim _ _)⟩

noncomputable abbrev twistCohomologyModule
    [IsLocallyNoetherian (scheme R N)] (d : ℤ) (degree : ℕ) :
    Module R ((twist R N d).sheaf.H degree) :=
  (twistCohomologyAddEquiv R N d degree).symm.module R

noncomputable def twistCohomologyLinearEquiv
    [IsLocallyNoetherian (scheme R N)] (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    ((twistCechComplex R N d).homology degree : ModuleCat R) ≃ₗ[R]
      (twist R N d).sheaf.H degree := by
  letI := twistCohomologyModule R N d degree
  exact ((twistCohomologyAddEquiv R N d degree).symm.linearEquiv R).symm

theorem finite_twistCohomology [IsNoetherianRing R] (d : ℤ)
    (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    Module.Finite R ((twist R N d).sheaf.H degree) := by
  letI := twistCohomologyModule R N d degree
  letI := finite_twistCechHomology R N d degree
  exact Module.Finite.equiv (twistCohomologyLinearEquiv R N d degree)

abbrev twistCechBasisIndex (d : ℤ) (degree : ℕ) :=
  Σ x : Fin (degree + 1) → Fin (N + 1),
    admissibleDegreeIndex N d (Finset.univ.image x)

noncomputable def twistCechBasis (d : ℤ) (degree : ℕ) :
    Basis (twistCechBasisIndex N d degree) R
      ((twistCechComplex R N d).X degree) :=
  (Pi.basis fun _ : Fin (degree + 1) → Fin (N + 1) =>
    (Finsupp.basisSingleOne : Basis _ R (_ →₀ R))).map
      (twistCechXDegreeIso R N d degree).symm.toLinearEquiv

lemma twistCechBasis_repr (d : ℤ) (degree : ℕ)
    (b : (twistCechComplex R N d).X degree)
    (i : twistCechBasisIndex N d degree) :
    (twistCechBasis R N d degree).repr b i =
      (twistCechXDegreeIso R N d degree).hom b i.1 i.2 := by
  rfl

variable (A : Type) [CommRing A] (f : R →+* A)

noncomputable def twistCechBaseChangeXLinearEquiv (d : ℤ) (degree : ℕ) :
    letI := f.toAlgebra
    (A ⊗[R] ((twistCechComplex R N d).X degree)) ≃ₗ[A]
      (twistCechComplex A N d).X degree := by
  letI := f.toAlgebra
  exact ((twistCechBasis R N d degree).baseChange A).equiv
    (twistCechBasis A N d degree) (Equiv.refl _)

lemma twistCechBaseChangeXLinearEquiv_tmul_coeff (d : ℤ) (degree : ℕ)
    (a : A) (b : (twistCechComplex R N d).X degree)
    (x : Fin (degree + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    letI := f.toAlgebra
    (twistCechXDegreeIso A N d degree).hom
      ((twistCechBaseChangeXLinearEquiv R N A f d degree) (a ⊗ₜ[R] b)) x e =
      a * f ((twistCechXDegreeIso R N d degree).hom b x e) := by
  letI := f.toAlgebra
  change (twistCechBasis A N d degree).repr
      ((twistCechBaseChangeXLinearEquiv R N A f d degree)
        (a ⊗ₜ[R] b)) ⟨x, e⟩ = _
  simp [twistCechBaseChangeXLinearEquiv, Basis.equiv,
    Basis.baseChange_repr_tmul, twistCechBasis_repr, Algebra.smul_def, mul_comm]
  rfl

noncomputable def twistCechBaseChangedComplex (d : ℤ) :
    letI := f.toAlgebra
    CochainComplex (ModuleCat A) ℕ := by
  letI := f.toAlgebra
  exact
    { X := fun degree =>
        ModuleCat.of A (A ⊗[R] ((twistCechComplex R N d).X degree))
      d := fun p q => ModuleCat.ofHom
        (LinearMap.baseChange A ((twistCechComplex R N d).d p q).hom)
      shape := by
        intro p q hpq
        rw [(twistCechComplex R N d).shape p q hpq]
        simp
      d_comp_d' := by
        intro p q r hpq hqr
        rw [← ModuleCat.ofHom_comp, ← LinearMap.baseChange_comp]
        have h := congrArg ModuleCat.Hom.hom
          ((twistCechComplex R N d).d_comp_d p q r)
        rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
        rw [h]
        simp }

noncomputable abbrev twistCechBaseChangeXIso (d : ℤ) (degree : ℕ) :
    letI := f.toAlgebra
    (twistCechBaseChangedComplex R N A f d).X degree ≅
      (twistCechComplex A N d).X degree := by
  letI := f.toAlgebra
  dsimp [twistCechBaseChangedComplex]
  exact (twistCechBaseChangeXLinearEquiv R N A f d degree).toModuleIso

lemma twistCechBaseChangeXIso_hom_tmul_coeff (d : ℤ) (degree : ℕ)
    (a : A) (b : (twistCechComplex R N d).X degree)
    (x : Fin (degree + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    letI := f.toAlgebra
    (twistCechXDegreeIso A N d degree).hom
      ((twistCechBaseChangeXIso R N A f d degree).hom (a ⊗ₜ[R] b)) x e =
      a * f ((twistCechXDegreeIso R N d degree).hom b x e) := by
  letI := f.toAlgebra
  change (twistCechXDegreeIso A N d degree).hom
    ((twistCechBaseChangeXLinearEquiv R N A f d degree)
      (a ⊗ₜ[R] b)) x e = _
  exact twistCechBaseChangeXLinearEquiv_tmul_coeff
    R N A f d degree a b x e

lemma faceCoefficient_baseChange (d : ℤ) (degree : ℕ)
    (b : (twistCechComplex R N d).X degree)
    (x : Fin (degree + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x))
    (i : Fin (degree + 2)) :
    letI := f.toAlgebra
    faceCoefficient A N d degree
      ((twistCechXDegreeIso A N d degree).hom
        ((twistCechBaseChangeXIso R N A f d degree).hom
          ((1 : A) ⊗ₜ[R] b))) x e i =
      f (faceCoefficient R N d degree
        ((twistCechXDegreeIso R N d degree).hom b) x e i) := by
  letI := f.toAlgebra
  simp only [faceCoefficient]
  split_ifs
  · rw [twistCechBaseChangeXIso_hom_tmul_coeff]
    simp
  · simp

noncomputable def twistCechBaseChangedBasis (d : ℤ) (degree : ℕ) :
    letI := f.toAlgebra
    Basis (twistCechBasisIndex N d degree) A
      ((twistCechBaseChangedComplex R N A f d).X degree) := by
  letI := f.toAlgebra
  dsimp [twistCechBaseChangedComplex]
  exact (twistCechBasis R N d degree).baseChange A

lemma twistCechBaseChangeXIso_hom_basis (d : ℤ) (degree : ℕ)
    (i : twistCechBasisIndex N d degree) :
    letI := f.toAlgebra
    (twistCechBaseChangeXIso R N A f d degree).hom
        (twistCechBaseChangedBasis R N A f d degree i) =
      twistCechBasis A N d degree i := by
  letI := f.toAlgebra
  change ((twistCechBasis R N d degree).baseChange A).equiv
      (twistCechBasis A N d degree) (Equiv.refl _)
        (((twistCechBasis R N d degree).baseChange A) i) = _
  simpa using Basis.equiv_apply
    ((twistCechBasis R N d degree).baseChange A) i
      (twistCechBasis A N d degree) (Equiv.refl _)

lemma twistCechBasis_coeff_map (d : ℤ) (degree : ℕ)
    (i : twistCechBasisIndex N d degree)
    (x : Fin (degree + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    (twistCechXDegreeIso A N d degree).hom
        (twistCechBasis A N d degree i) x e =
      f ((twistCechXDegreeIso R N d degree).hom
        (twistCechBasis R N d degree i) x e) := by
  rcases i with ⟨y, ey⟩
  change (twistCechXDegreeIso A N d degree).hom
      ((twistCechXDegreeIso A N d degree).inv
        (Pi.basis (fun _ : Fin (degree + 1) → Fin (N + 1) =>
          (Finsupp.basisSingleOne : Basis _ A (_ →₀ A))) ⟨y, ey⟩)) x e =
    f ((twistCechXDegreeIso R N d degree).hom
      ((twistCechXDegreeIso R N d degree).inv
        (Pi.basis (fun _ : Fin (degree + 1) → Fin (N + 1) =>
          (Finsupp.basisSingleOne : Basis _ R (_ →₀ R))) ⟨y, ey⟩)) x e)
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  rw [Pi.basis_apply, Pi.basis_apply]
  classical
  by_cases hxy : x = y
  · subst y
    by_cases he : e = ey
    · subst ey
      simp
    · simp [he]
  · simp [hxy]

lemma twistCechBaseChange_d_basis_coeff (d : ℤ) (degree : ℕ)
    (i : twistCechBasisIndex N d degree)
    (x : Fin (degree + 2) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    letI := f.toAlgebra
    (twistCechXDegreeIso A N d (degree + 1)).hom
      ((twistCechBaseChangeXIso R N A f d (degree + 1)).hom
        ((twistCechBaseChangedComplex R N A f d).d degree (degree + 1)
          (twistCechBaseChangedBasis R N A f d degree i))) x e =
      f ((twistCechXDegreeIso R N d (degree + 1)).hom
        ((twistCechComplex R N d).d degree (degree + 1)
          (twistCechBasis R N d degree i)) x e) := by
  letI := f.toAlgebra
  change (twistCechXDegreeIso A N d (degree + 1)).hom
    ((twistCechBaseChangeXLinearEquiv R N A f d (degree + 1))
      ((LinearMap.baseChange A
        ((twistCechComplex R N d).d degree (degree + 1)).hom)
          (((twistCechBasis R N d degree).baseChange A) i))) x e = _
  rw [Basis.baseChange_apply, LinearMap.baseChange_tmul]
  rw [twistCechBaseChangeXLinearEquiv_tmul_coeff]
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechBaseChangeXIso_d (d : ℤ) (p q : ℕ)
    (hpq : (ComplexShape.up ℕ).Rel p q) :
    letI := f.toAlgebra
    (twistCechBaseChangeXIso R N A f d p).hom ≫
        (twistCechComplex A N d).d p q =
      (twistCechBaseChangedComplex R N A f d).d p q ≫
        (twistCechBaseChangeXIso R N A f d q).hom := by
  letI := f.toAlgebra
  rw [ComplexShape.up_Rel] at hpq
  subst q
  apply ModuleCat.hom_ext
  apply (twistCechBaseChangedBasis R N A f d p).ext
  intro i
  apply (twistCechXDegreeIso A N d (p + 1)).toLinearEquiv.injective
  ext x e
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  change (twistCechXDegreeIso A N d (p + 1)).hom
      ((twistCechComplex A N d).d p (p + 1)
        ((twistCechBaseChangeXIso R N A f d p).hom
          (twistCechBaseChangedBasis R N A f d p i))) x e =
    (twistCechXDegreeIso A N d (p + 1)).hom
      ((twistCechBaseChangeXIso R N A f d (p + 1)).hom
        ((twistCechBaseChangedComplex R N A f d).d p (p + 1)
          (twistCechBaseChangedBasis R N A f d p i))) x e
  rw [twistCechComplex_d_apply]
  rw [twistCechBaseChange_d_basis_coeff]
  rw [twistCechComplex_d_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul]
  congr 1
  simp only [faceCoefficient]
  split_ifs
  · rw [twistCechBaseChangeXIso_hom_basis]
    exact twistCechBasis_coeff_map R N A f d p i _ _
  · simp

noncomputable def twistCechBaseChangeComplexIso (d : ℤ) :
    letI := f.toAlgebra
    twistCechBaseChangedComplex R N A f d ≅
      twistCechComplex A N d := by
  letI := f.toAlgebra
  exact HomologicalComplex.Hom.isoOfComponents
    (twistCechBaseChangeXIso R N A f d)
    (twistCechBaseChangeXIso_d R N A f d)

noncomputable def twistCechHomologyBaseChangeIso (hf : f.Flat)
    (d : ℤ) (degree : ℕ) :
    letI := f.toAlgebra
    (ModuleCat.extendScalars f).obj
        ((twistCechComplex R N d).homology degree) ≅
      (twistCechComplex A N d).homology degree := by
  letI := f.toAlgebra
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  exact (((twistCechComplex R N d).sc degree).mapHomologyIso
      (ModuleCat.extendScalars f)).symm ≪≫
    HomologicalComplex.homologyMapIso
      (twistCechBaseChangeComplexIso R N A f d) degree

noncomputable def twistCohomologyBaseChangeLinearEquiv
    [IsNoetherianRing R] [IsNoetherianRing A] (hf : f.Flat)
    (d : ℤ) (degree : ℕ) :
    letI := f.toAlgebra
    letI := twistCohomologyModule R N d degree
    letI := twistCohomologyModule A N d degree
    (A ⊗[R] (twist R N d).sheaf.H degree) ≃ₗ[A]
      (twist A N d).sheaf.H degree := by
  letI := f.toAlgebra
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  exact ((twistCohomologyLinearEquiv R N d degree).symm.baseChange
      R A _ _).trans
    ((twistCechHomologyBaseChangeIso R N A f hf d degree).toLinearEquiv.trans
      (twistCohomologyLinearEquiv A N d degree))

theorem twistCohomologyLocalizationTypeEq [IsNoetherianRing R]
    (S : Submonoid R) (A : Type) [CommRing A] [Algebra R A]
    [IsLocalization S A] (d : ℤ) (degree : ℕ) :
    letI : IsNoetherianRing A :=
      IsLocalization.isNoetherianRing S A (by infer_instance)
    letI := twistCohomologyModule R N d degree
    letI := twistCohomologyModule A N d degree
    ((A ⊗[R] (twist R N d).sheaf.H degree) ≃ₗ[A]
      (twist A N d).sheaf.H degree) =
      (letI := (algebraMap R A).toAlgebra
       letI := twistCohomologyModule R N d degree
       letI := twistCohomologyModule A N d degree
       (A ⊗[R] (twist R N d).sheaf.H degree) ≃ₗ[A]
        (twist A N d).sheaf.H degree) := by
  rw [toAlgebra_algebraMap]

noncomputable def twistCohomologyLocalization [IsNoetherianRing R]
    (S : Submonoid R) (A : Type) [CommRing A] [Algebra R A]
    [IsLocalization S A] (d : ℤ) (degree : ℕ) :
    letI : IsNoetherianRing A :=
      IsLocalization.isNoetherianRing S A (by infer_instance)
    letI := twistCohomologyModule R N d degree
    letI := twistCohomologyModule A N d degree
    (A ⊗[R] (twist R N d).sheaf.H degree) ≃ₗ[A]
      (twist A N d).sheaf.H degree := by
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing S A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  have hf : (algebraMap R A).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat A S
  exact (twistCohomologyLocalizationTypeEq R N S A d degree).mpr
    (twistCohomologyBaseChangeLinearEquiv
      R N A (algebraMap R A) hf d degree)

noncomputable def coefficientGradedMap (A : Type) [CommRing A] [Algebra R A] :
    homogeneousPieces R N →+*ᵍ homogeneousPieces A N where
  toRingHom := MvPolynomial.map (algebraMap R A)
  map_mem hx := MvPolynomial.IsHomogeneous.map hx (algebraMap R A)

lemma irrelevant_le_coefficientGradedMap
    (A : Type) [CommRing A] [Algebra R A] :
    HomogeneousIdeal.irrelevant (homogeneousPieces A N) ≤
      (HomogeneousIdeal.irrelevant (homogeneousPieces R N)).map (coefficientGradedMap R N A) := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro degree hdegree p hp
  rw [show ((HomogeneousIdeal.irrelevant (homogeneousPieces R N)).map
      (coefficientGradedMap R N A)).toAddSubmonoid =
      ((HomogeneousIdeal.irrelevant (homogeneousPieces R N)).toIdeal.map
        (coefficientGradedMap R N A)).toAddSubmonoid by rfl]
  have hpVars : p ∈ MvPolynomial.idealOfVars (Fin (N + 1)) A := by
    change p ∈ Ideal.span (Set.range (MvPolynomial.X :
      Fin (N + 1) → MvPolynomial (Fin (N + 1)) A))
    rw [show Set.range (MvPolynomial.X :
      Fin (N + 1) → MvPolynomial (Fin (N + 1)) A) =
        MvPolynomial.X '' Set.univ by ext; simp]
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro exponent hexponent
    have hsum := hp.degree_eq_sum_deg_support hexponent
    have hnonempty : exponent.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
      exact (Nat.ne_of_gt hdegree) hsum
    obtain ⟨i, hi⟩ := hnonempty
    exact ⟨i, Set.mem_univ i, Finsupp.mem_support_iff.mp hi⟩
  refine (show MvPolynomial.idealOfVars (Fin (N + 1)) A ≤
      (HomogeneousIdeal.irrelevant (homogeneousPieces R N)).toIdeal.map (coefficientGradedMap R N A) from ?_) hpVars
  rw [MvPolynomial.idealOfVars, Ideal.span_le, Set.range_subset_iff]
  intro i
  have hi : MvPolynomial.X i ∈ HomogeneousIdeal.irrelevant (homogeneousPieces R N) :=
    HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousPieces R N) zero_lt_one
      (coordinate_mem R N i)
  have := Ideal.mem_map_of_mem (coefficientGradedMap R N A) hi
  simpa [coefficientGradedMap] using this

noncomputable def localizationProjMap (r : R) :
    scheme (Localization.Away r) N ⟶ scheme R N :=
  Proj.map (coefficientGradedMap R N (Localization.Away r))
    (irrelevant_le_coefficientGradedMap R N (Localization.Away r))

lemma localizationProjMap_injective (r : R) :
    Function.Injective (localizationProjMap R N r) := by
  let A := Localization.Away r
  let M := Submonoid.powers r
  let f := coefficientGradedMap R N A
  haveI : IsLocalization (M.map (MvPolynomial.C :
      R →+* MvPolynomial (Fin (N + 1)) R))
      (MvPolynomial (Fin (N + 1)) A) := inferInstance
  intro p q hpq
  let p' : PrimeSpectrum (MvPolynomial (Fin (N + 1)) A) :=
    ⟨p.asHomogeneousIdeal.toIdeal, p.isPrime⟩
  let q' : PrimeSpectrum (MvPolynomial (Fin (N + 1)) A) :=
    ⟨q.asHomogeneousIdeal.toIdeal, q.isPrime⟩
  have hcomap : PrimeSpectrum.comap (algebraMap
      (MvPolynomial (Fin (N + 1)) R)
      (MvPolynomial (Fin (N + 1)) A)) p' =
      PrimeSpectrum.comap (algebraMap
        (MvPolynomial (Fin (N + 1)) R)
        (MvPolynomial (Fin (N + 1)) A)) q' := by
    apply PrimeSpectrum.ext
    have h := congrArg (fun z => z.asHomogeneousIdeal.toIdeal) hpq
    exact h
  have hp'q' := PrimeSpectrum.localization_comap_injective
    (MvPolynomial (Fin (N + 1)) A)
    (M.map (MvPolynomial.C : R →+* MvPolynomial (Fin (N + 1)) R)) hcomap
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  exact congrArg PrimeSpectrum.asIdeal hp'q'

lemma polynomialToLaurent_coefficientMap
    (A : Type) [CommRing A] [Algebra R A]
    (p : MvPolynomial (Fin (N + 1)) R) :
    AddMonoidAlgebra.mapRingHom (LaurentExponent N) (algebraMap R A)
        (polynomialToLaurent R N p) =
      polynomialToLaurent A N (MvPolynomial.map (algebraMap R A) p) := by
  have h : (AddMonoidAlgebra.mapRingHom (LaurentExponent N) (algebraMap R A)).comp
        (polynomialToLaurent R N) =
      (polynomialToLaurent A N).comp (MvPolynomial.map (algebraMap R A)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [polynomialToLaurent_C]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X]
      rw [polynomialToLaurent_coordinate, polynomialToLaurent_coordinate,
        AddMonoidAlgebra.mapRingHom_single, map_one]
  exact RingHom.congr_fun h p

lemma inverseCoordinateMonomial_coefficientMap
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    AddMonoidAlgebra.mapRingHom (LaurentExponent N) (algebraMap R A)
        (inverseCoordinateMonomial R N S) =
      inverseCoordinateMonomial A N S := by
  simp [inverseCoordinateMonomial]

lemma coefficientGradedMap_coordinateProduct
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    coefficientGradedMap R N A (coordinateProduct R N S) =
      coordinateProduct A N S := by
  simp [coefficientGradedMap, coordinateProduct]


noncomputable def awayCongrRingEquiv {A : Type} [CommRing A]
    {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (h : f = g) :
    HomogeneousLocalization.Away 𝒜 f ≃+*
      HomogeneousLocalization.Away 𝒜 g where
  toFun := HomogeneousLocalization.map (.id 𝒜) (by
    intro x hx
    simpa only [GradedRingHom.coe_id, id_eq, Submonoid.mem_comap] using h ▸ hx)
  invFun := HomogeneousLocalization.map (.id 𝒜) (by
    intro x hx
    simpa only [GradedRingHom.coe_id, id_eq, Submonoid.mem_comap] using h.symm ▸ hx)
  left_inv x := by
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective x
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.map_mk]
  right_inv x := by
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective x
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.map_mk]
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] lemma awayCongrRingEquiv_mk {A : Type} [CommRing A]
    {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (h : f = g)
    (c : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f)) :
    (awayCongrRingEquiv 𝒜 h).toRingHom (HomogeneousLocalization.mk c) =
      HomogeneousLocalization.mk
        { deg := c.deg
          num := c.num
          den := c.den
          den_mem := h ▸ c.den_mem } := by
  rfl

noncomputable def coordinateAwayMap
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    HomogeneousLocalization.Away (homogeneousPieces R N)
        (coordinateProduct R N S) →+*
      HomogeneousLocalization.Away (homogeneousPieces A N)
        (coordinateProduct A N S) :=
  (awayCongrRingEquiv (homogeneousPieces A N)
    (coefficientGradedMap_coordinateProduct R N A S)).toRingHom.comp
      (HomogeneousLocalization.Away.map
        (coefficientGradedMap R N A) (coordinateProduct R N S))


@[simp] lemma coordinateAwayMap_mk
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) (n : ℕ)
    (p : MvPolynomial (Fin (N + 1)) R)
    (hp : p ∈ homogeneousPieces R N (n * S.card)) :
    coordinateAwayMap R N A S
        (HomogeneousLocalization.Away.mk (homogeneousPieces R N)
          (coordinateProduct_mem R N S) n p hp) =
      HomogeneousLocalization.Away.mk (homogeneousPieces A N)
        (coordinateProduct_mem A N S) n
        (MvPolynomial.map (algebraMap R A) p)
        (MvPolynomial.IsHomogeneous.map hp (algebraMap R A)) := by
  unfold coordinateAwayMap
  simp only [RingHom.comp_apply]
  rw [HomogeneousLocalization.Away.map_mk]
  unfold HomogeneousLocalization.Away.mk
  rw [awayCongrRingEquiv_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change coordinateProduct A N S ^ n *
      MvPolynomial.map (algebraMap R A) p =
    MvPolynomial.map (algebraMap R A) (coordinateProduct R N S) ^ n *
      MvPolynomial.map (algebraMap R A) p
  have hcp : MvPolynomial.map (algebraMap R A) (coordinateProduct R N S) =
      coordinateProduct A N S := coefficientGradedMap_coordinateProduct R N A S
  rw [hcp]


lemma awayToLaurent_coordinateAwayMap
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1)))
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :
    awayToLaurent A N S (coordinateAwayMap R N A S z) =
      AddMonoidAlgebra.mapRingHom (LaurentExponent N) (algebraMap R A)
        (awayToLaurent R N S z) := by
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (homogeneousPieces R N) (coordinateProduct_mem R N S) z
  rw [coordinateAwayMap_mk, awayToLaurent_mk, awayToLaurent_mk]
  rw [map_mul, map_pow, polynomialToLaurent_coefficientMap R N A p,
    inverseCoordinateMonomial_coefficientMap R N A S]

lemma awayAdmissibleLinearEquiv_coefficientMap
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1)))
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :
    awayAdmissibleLinearEquiv A N S
        (coordinateAwayMap R N A S z) =
      Finsupp.mapRange (algebraMap R A) (map_zero (algebraMap R A))
        (awayAdmissibleLinearEquiv R N S z) := by
  ext e
  change (awayToLaurent A N S (coordinateAwayMap R N A S z)).coeff e.1.1 =
    algebraMap R A ((awayToLaurent R N S z).coeff e.1.1)
  rw [awayToLaurent_coordinateAwayMap, AddMonoidAlgebra.coeff_mapRingHom]
noncomputable def coordinateAwayLinearMap
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
        (coordinateProduct A N S)) :=
      Module.compHom _ (algebraMap R A)
    HomogeneousLocalization.Away (homogeneousPieces R N)
        (coordinateProduct R N S) →ₗ[R]
      HomogeneousLocalization.Away (homogeneousPieces A N)
        (coordinateProduct A N S) := by
  letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)) := Module.compHom _ (algebraMap R A)
  exact
    { toFun := coordinateAwayMap R N A S
      map_add' := map_add (coordinateAwayMap R N A S)
      map_smul' := by
        intro r z
        apply (awayAdmissibleLinearEquiv A N S).injective
        ext e
        rw [awayAdmissibleLinearEquiv_coefficientMap R N A S]
        rw [map_smul]
        change _ = (awayAdmissibleLinearEquiv A N S
          ((algebraMap R A r) • coordinateAwayMap R N A S z)) e
        rw [map_smul]
        rw [awayAdmissibleLinearEquiv_coefficientMap R N A S]
        simp [Algebra.smul_def] }

noncomputable def coordinateAwayAdmissibleLinearEquiv
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
        (coordinateProduct A N S)) :=
      Module.compHom _ (algebraMap R A)
    HomogeneousLocalization.Away (homogeneousPieces A N)
        (coordinateProduct A N S) ≃ₗ[R]
      (admissibleDegreeIndex N 0 S →₀ A) := by
  letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)) := Module.compHom _ (algebraMap R A)
  letI : IsScalarTower R A (HomogeneousLocalization.Away
      (homogeneousPieces A N) (coordinateProduct A N S)) :=
    IsScalarTower.of_compHom R A _
  exact (awayAdmissibleLinearEquiv A N S).restrictScalars R

lemma coordinateAwayLinearMap_eq
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
        (coordinateProduct A N S)) :=
      Module.compHom _ (algebraMap R A)
    (coordinateAwayAdmissibleLinearEquiv R N A S).toLinearMap ∘ₗ
        coordinateAwayLinearMap R N A S =
      Finsupp.mapRange.linearMap (α := admissibleDegreeIndex N 0 S)
        (Algebra.linearMap R A) ∘ₗ
        (awayAdmissibleLinearEquiv R N S).toLinearMap := by
  letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)) := Module.compHom _ (algebraMap R A)
  ext z e
  exact DFunLike.congr_fun
    (awayAdmissibleLinearEquiv_coefficientMap R N A S z) e

noncomputable instance coordinateAwayLinearMap_isLocalized
    (r : R) (S : Finset (Fin (N + 1))) :
    let A := Localization.Away r
    letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
        (coordinateProduct A N S)) :=
      Module.compHom _ (algebraMap R A)
    IsLocalizedModule (Submonoid.powers r)
      (coordinateAwayLinearMap R N A S) := by
  let A := Localization.Away r
  letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)) := Module.compHom _ (algebraMap R A)
  let sourceEquiv := awayAdmissibleLinearEquiv R N S
  let targetEquiv := coordinateAwayAdmissibleLinearEquiv R N A S
  let coefficientMap := Finsupp.mapRange.linearMap
    (α := admissibleDegreeIndex N 0 S) (Algebra.linearMap R A)
  have hCoefficient : IsLocalizedModule (Submonoid.powers r) coefficientMap :=
    inferInstance
  have hRight : IsLocalizedModule (Submonoid.powers r)
      (coefficientMap ∘ₗ sourceEquiv.toLinearMap) :=
    (IsLocalizedModule.comp_iff_of_bijective_right
      (Submonoid.powers r) sourceEquiv.toLinearMap sourceEquiv.bijective).mpr
        hCoefficient
  rw [← coordinateAwayLinearMap_eq R N A S] at hRight
  exact (IsLocalizedModule.comp_iff_of_bijective_left
    (Submonoid.powers r) targetEquiv.toLinearMap targetEquiv.bijective).mp hRight
noncomputable abbrev coordinateAwayAlgebra
    (S : Finset (Fin (N + 1))) :
    Algebra R (HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :=
  Algebra.ofModule
    (fun r x y => by
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_smul]
      exact smul_mul_assoc r x.val y.val)
    (fun r x y => by
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_smul]
      exact mul_smul_comm r x.val y.val)

noncomputable abbrev coordinateAwayRestrictedAlgebra
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
        (coordinateProduct A N S)) :=
      Module.compHom _ (algebraMap R A)
    Algebra R (HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)) := by
  letI : Module R (HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)) := Module.compHom _ (algebraMap R A)
  exact Algebra.ofModule
    (fun r x y => by
      change (algebraMap R A r • x) * y =
        algebraMap R A r • (x * y)
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_smul]
      exact smul_mul_assoc (algebraMap R A r) x.val y.val)
    (fun r x y => by
      change x * (algebraMap R A r • y) =
        algebraMap R A r • (x * y)
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_smul]
      exact mul_smul_comm (algebraMap R A r) x.val y.val)

noncomputable def coordinateAwayAlgHom
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    let source := HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)
    let target := HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)
    letI : Algebra R source := coordinateAwayAlgebra R N S
    letI : Module R target := Module.compHom _ (algebraMap R A)
    letI : Algebra R target := coordinateAwayRestrictedAlgebra R N A S
    source →ₐ[R] target := by
  let source := HomogeneousLocalization.Away (homogeneousPieces R N)
    (coordinateProduct R N S)
  let target := HomogeneousLocalization.Away (homogeneousPieces A N)
    (coordinateProduct A N S)
  letI : Algebra R source := coordinateAwayAlgebra R N S
  letI : Module R target := Module.compHom _ (algebraMap R A)
  letI : Algebra R target := coordinateAwayRestrictedAlgebra R N A S
  exact
    { toRingHom := coordinateAwayMap R N A S
      commutes' := fun x => by
        change coordinateAwayMap R N A S (x • (1 : source)) =
          x • (1 : target)
        have h := (coordinateAwayLinearMap R N A S).map_smul x (1 : source)
        change coordinateAwayMap R N A S (x • (1 : source)) =
          x • coordinateAwayMap R N A S (1 : source) at h
        simpa using h }

section

set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false

theorem coordinateAwayIsScalarTower
    (A : Type) [CommRing A] [Algebra R A]
    (S : Finset (Fin (N + 1))) :
    let source := HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)
    let target := HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)
    letI : Algebra R source := coordinateAwayAlgebra R N S
    letI : Module R target := Module.compHom _ (algebraMap R A)
    letI : Algebra R target := coordinateAwayRestrictedAlgebra R N A S
    letI : Algebra source target :=
      (coordinateAwayAlgHom R N A S).toRingHom.toAlgebra
    IsScalarTower R source target := by
  let source := HomogeneousLocalization.Away (homogeneousPieces R N)
    (coordinateProduct R N S)
  let target := HomogeneousLocalization.Away (homogeneousPieces A N)
    (coordinateProduct A N S)
  letI : Algebra R source := coordinateAwayAlgebra R N S
  letI : Module R target := Module.compHom _ (algebraMap R A)
  letI : Algebra R target := coordinateAwayRestrictedAlgebra R N A S
  letI : Algebra source target :=
    (coordinateAwayAlgHom R N A S).toRingHom.toAlgebra
  exact IsScalarTower.of_algHom (coordinateAwayAlgHom R N A S)

noncomputable instance coordinateAwayMap_isLocalization
    (r : R) (S : Finset (Fin (N + 1))) :
    let A := Localization.Away r
    let source := HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)
    let target := HomogeneousLocalization.Away (homogeneousPieces A N)
      (coordinateProduct A N S)
    letI : Algebra R source := coordinateAwayAlgebra R N S
    letI : Module R target := Module.compHom _ (algebraMap R A)
    letI : Algebra R target := coordinateAwayRestrictedAlgebra R N A S
    letI : Algebra source target :=
      (coordinateAwayAlgHom R N A S).toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid source (Submonoid.powers r))
      target := by
  let A := Localization.Away r
  let source := HomogeneousLocalization.Away (homogeneousPieces R N)
    (coordinateProduct R N S)
  let target := HomogeneousLocalization.Away (homogeneousPieces A N)
    (coordinateProduct A N S)
  letI : Algebra R source := coordinateAwayAlgebra R N S
  letI : Module R target := Module.compHom _ (algebraMap R A)
  letI : Algebra R target := coordinateAwayRestrictedAlgebra R N A S
  letI : Algebra source target :=
    (coordinateAwayAlgHom R N A S).toRingHom.toAlgebra
  letI : IsScalarTower R source target :=
    coordinateAwayIsScalarTower R N A S
  apply isLocalizedModule_iff_isLocalization.mp
  convert coordinateAwayLinearMap_isLocalized R N r S using 1
  all_goals first
    | (ext r x; rfl)
    | (ext; rfl)
    | rfl
noncomputable instance coordinateRawAwayMap_isOpenImmersion
    (r : R) (S : Finset (Fin (N + 1))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.Away.map
        (coefficientGradedMap R N (Localization.Away r))
        (coordinateProduct R N S)))) := by
  let A := Localization.Away r
  let source := HomogeneousLocalization.Away (homogeneousPieces R N)
    (coordinateProduct R N S)
  let target := HomogeneousLocalization.Away (homogeneousPieces A N)
    (coordinateProduct A N S)
  letI : Algebra R source := coordinateAwayAlgebra R N S
  letI : Module R target := Module.compHom _ (algebraMap R A)
  letI : Algebra R target := coordinateAwayRestrictedAlgebra R N A S
  letI : Algebra source target :=
    (coordinateAwayAlgHom R N A S).toRingHom.toAlgebra
  letI : IsScalarTower R source target :=
    coordinateAwayIsScalarTower R N A S
  haveI : IsLocalization.Away (algebraMap R source r) target := by
    change IsLocalization (Submonoid.powers (algebraMap R source r)) target
    rw [← Submonoid.map_powers]
    exact coordinateAwayMap_isLocalization R N r S
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (coordinateAwayMap R N A S))) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization
      (algebraMap R source r)
  let h := coefficientGradedMap_coordinateProduct R N A S
  let e := awayCongrRingEquiv (homogeneousPieces A N) h
  rw [show Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.Away.map
        (coefficientGradedMap R N A) (coordinateProduct R N S))) =
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (coordinateAwayMap R N A S)) by
    rw [← Spec.map_comp]
    rw [Spec.map_inj]
    ext x
    simp [e, coordinateAwayMap, ← CommRingCat.ofHom_comp]]
  haveI : IsIso (CommRingCat.ofHom e.symm.toRingHom) := by
    exact (inferInstance : IsIso e.toCommRingCatIso.inv)
  infer_instance

end

abbrev localizationStandardOpen (r : R) (i : Fin (N + 1)) :
    (scheme (Localization.Away r) N).Opens :=
  Proj.basicOpen (homogeneousPieces (Localization.Away r) N)
    (coefficientGradedMap R N (Localization.Away r)
      (coordinateProduct R N {i}))

lemma iSup_localizationStandardOpen (r : R) :
    ⨆ i, localizationStandardOpen R N r i = ⊤ := by
  have hcoord (i : Fin (N + 1)) :
      coefficientGradedMap R N (Localization.Away r)
          (coordinateProduct R N {i}) =
        coordinate (Localization.Away r) N i := by
    rw [coefficientGradedMap_coordinateProduct]
    simp [coordinateProduct_eq_prod]
  simp_rw [localizationStandardOpen, hcoord]
  exact iSup_standardOpen (Localization.Away r) N

noncomputable instance localizationProjMap_isOpenImmersion (r : R) :
    IsOpenImmersion (localizationProjMap R N r) := by
  let A := Localization.Away r
  let f := coefficientGradedMap R N A
  let hf := irrelevant_le_coefficientGradedMap R N A
  let U := localizationStandardOpen R N r
  let 𝒰 := (scheme A N).openCoverOfIsOpenCover U
    (TopologicalSpace.IsOpenCover.mk (iSup_localizationStandardOpen R N r))
  apply IsOpenImmersion.of_openCover_source (localizationProjMap R N r) 𝒰
    (localizationProjMap_injective R N r)
  intro i
  let S : Finset (Fin (N + 1)) := {i}
  have hcard : S.card = 1 := Finset.card_singleton i
  have hmem' := coordinateProduct_mem R N S
  change MvPolynomial.IsHomogeneous (coordinateProduct R N S) S.card at hmem'
  rw [hcard] at hmem'
  have hmem : coordinateProduct R N S ∈ homogeneousPieces R N 1 := hmem'
  have hpos : 0 < (1 : ℕ) := zero_lt_one
  change IsOpenImmersion
    ((Proj.basicOpen (homogeneousPieces A N)
      (f (coordinateProduct R N S))).ι ≫ Proj.map f hf)
  let e := Proj.basicOpenIsoSpec (homogeneousPieces A N)
    (f (coordinateProduct R N S)) (f.map_mem hmem) hpos
  rw [show (Proj.basicOpen (homogeneousPieces A N)
      (f (coordinateProduct R N S))).ι =
      e.hom ≫ Proj.awayι (homogeneousPieces A N)
        (f (coordinateProduct R N S)) (f.map_mem hmem) hpos by
    simp [e, Proj.awayι]]
  rw [Category.assoc, Proj.awayι_comp_map f hf hpos (coordinateProduct R N S) hmem]
  infer_instance

lemma isFraction_smul_base (d : ℤ)
    {U : Opens (ProjectiveSpectrum.top (homogeneousPieces R N))}
    (r : R)
    (g : ∀ x : U, Localization
      ((HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x.1) :
        Ideal (MvPolynomial (Fin (N + 1)) R)).primeCompl))
    (hg : Submission.ProjectiveTwist.IsFraction (homogeneousPieces R N) d g) :
    Submission.ProjectiveTwist.IsFraction (homogeneousPieces R N) d
      (fun x => r • g x) := by
  rcases hg with rfl | ⟨m, n, p, q, hq, hmn, hg⟩
  · exact Or.inl (by ext x; simp)
  · let p' : homogeneousPieces R N m :=
      ⟨MvPolynomial.C r * p.1, by
        simpa using SetLike.mul_mem_graded
          (MvPolynomial.isHomogeneous_C (Fin (N + 1)) r) p.2⟩
    refine Or.inr ⟨m, n, p', q, hq, hmn, ?_⟩
    intro x
    change r • g x = _
    rw [hg x]
    rw [Algebra.smul_def]
    change algebraMap R _ r * Localization.mk p.1 ⟨q.1, hq x⟩ =
      Localization.mk (MvPolynomial.C r * p.1) ⟨q.1, hq x⟩
    rw [IsScalarTower.algebraMap_apply R
      (MvPolynomial (Fin (N + 1)) R)]
    rw [MvPolynomial.algebraMap_eq]
    change Localization.mk (MvPolynomial.C r) 1 *
      Localization.mk p.1 ⟨q.1, hq x⟩ = _
    rw [Localization.mk_mul]
    simp

lemma isLocallyFraction_smul_base (d : ℤ)
    {U : Opens (ProjectiveSpectrum.top (homogeneousPieces R N))}
    (r : R)
    (g : ∀ x : U, Localization
      ((HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x.1) :
        Ideal (MvPolynomial (Fin (N + 1)) R)).primeCompl))
    (hg : (Submission.ProjectiveTwist.isLocallyFraction
      (homogeneousPieces R N) d).pred g) :
    (Submission.ProjectiveTwist.isLocallyFraction
      (homogeneousPieces R N) d).pred (fun x => r • g x) := by
  exact (Submission.ProjectiveTwist.isFractionPrelocal
    (homogeneousPieces R N) d).sheafify_inductionOn'
      (fun g => r • g)
      (fun {_} {_} hg => isFraction_smul_base R N d r _ hg) hg

noncomputable def twistSectionsBaseSmul (d : ℤ)
    (U : (Opens (scheme R N))ᵒᵖ) (r : R)
    (s : Submission.ProjectiveTwist.Sections
      (homogeneousPieces R N) d U) :
    Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d U :=
  ⟨fun x => r • s.1 x,
    isLocallyFraction_smul_base R N d r s.1 s.2⟩

noncomputable instance twistSectionsModuleBase (d : ℤ)
    (U : (Opens (scheme R N))ᵒᵖ) :
    Module R (Submission.ProjectiveTwist.Sections
      (homogeneousPieces R N) d U) where
  smul := twistSectionsBaseSmul R N d U
  one_smul s := by
    apply Subtype.ext
    funext x
    exact one_smul R (s.1 x)
  mul_smul r t s := by
    apply Subtype.ext
    funext x
    exact mul_smul r t (s.1 x)
  smul_zero r := by
    apply Subtype.ext
    funext x
    exact smul_zero r
  smul_add r s t := by
    apply Subtype.ext
    funext x
    exact smul_add r (s.1 x) (t.1 x)
  zero_smul s := by
    apply Subtype.ext
    funext x
    exact zero_smul R (s.1 x)
  add_smul r t s := by
    apply Subtype.ext
    funext x
    exact add_smul r t (s.1 x)

noncomputable def baseToAway
    (S : Finset (Fin (N + 1))) :
    R →+* HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S) :=
  (algebraMap (homogeneousPieces R N 0)
    (HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S))).comp
        (algebraMap R (homogeneousPieces R N 0))

lemma baseToAway_mul (S : Finset (Fin (N + 1))) (r : R)
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :
    baseToAway R N S r * z = r • z := by
  letI : IsScalarTower R (homogeneousPieces R N 0)
      (MvPolynomial (Fin (N + 1)) R) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := homogeneousPieces R N 0)
      (A := MvPolynomial (Fin (N + 1)) R) fun q => rfl
  apply HomogeneousLocalization.val_injective
    (Submonoid.powers (coordinateProduct R N S))
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_smul]
  change algebraMap (homogeneousPieces R N 0)
      (Localization (Submonoid.powers (coordinateProduct R N S)))
        (algebraMap R (homogeneousPieces R N 0) r) * _ = r • _
  rw [← IsScalarTower.algebraMap_apply R (homogeneousPieces R N 0)]
  rw [Algebra.smul_def]

noncomputable def basicOpenBaseSection
    (S : Finset (Fin (N + 1))) (hcard : 0 < S.card) (r : R) :
    Γ(scheme R N, Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S)) :=
  (Proj.basicOpenIsoAway (homogeneousPieces R N)
      (coordinateProduct R N S) (coordinateProduct_mem R N S) hcard).hom
    (baseToAway R N S r)

lemma basicOpenBaseSection_smul (d : ℤ)
    (S : Finset (Fin (N + 1))) (hcard : 0 < S.card) (r : R)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    twistSectionsBaseSmul R N d _ r s =
      (((twist R N d).smul (basicOpenBaseSection R N S hcard r)).asHom).hom s := by
  apply Subtype.ext
  funext x
  change r • s.1 x =
    ((basicOpenBaseSection R N S hcard r).1 x).val * s.1 x
  rw [Algebra.smul_def]
  congr 1


lemma trivialize_baseSmul (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (_hcard : 0 < S.card) (r : R)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    let hU : Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) ≤
        standardOpen R N i := by
      rw [basicOpen_coordinateProduct]
      exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl
    Submission.ProjectiveTwist.trivializeLinearEquiv
        (homogeneousPieces R N) d (coordinate R N i) (coordinate_mem R N i) hU
        (twistSectionsBaseSmul R N d _ r s) =
      twistSectionsBaseSmul R N 0 _ r
        (Submission.ProjectiveTwist.trivializeLinearEquiv
          (homogeneousPieces R N) d (coordinate R N i) (coordinate_mem R N i) hU s) := by
  dsimp only
  apply Subtype.ext
  funext x
  change ((Submission.ProjectiveTwist.trivializeToZero
      (homogeneousPieces R N) d (coordinate R N i) (coordinate_mem R N i) _).toFun
        (twistSectionsBaseSmul R N d _ r s)).1 x =
    r • ((Submission.ProjectiveTwist.trivializeToZero
      (homogeneousPieces R N) d (coordinate R N i) (coordinate_mem R N i) _).toFun s).1 x
  rw [Submission.ProjectiveTwist.trivializeToZero_apply]
  rw [Submission.ProjectiveTwist.trivializeToZero_apply]
  change (r • s.1 x) * _ = r • (s.1 x * _)
  rw [smul_mul_assoc]

lemma zeroSections_baseSmul
    (S : Finset (Fin (N + 1))) (hcard : 0 < S.card) (r : R)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) 0
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N) _
        (twistSectionsBaseSmul R N 0 _ r s) =
      (show ((ProjectiveSpectrum.Proj.structureSheaf
        (homogeneousPieces R N)).obj.obj
          (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S))) : Type)
        from basicOpenBaseSection R N S hcard r) *
        Submission.ProjectiveTwist.zeroSectionsLinearEquiv
          (homogeneousPieces R N) _ s := by
  rw [basicOpenBaseSection_smul]
  exact LinearEquiv.map_smul
    (Submission.ProjectiveTwist.zeroSectionsLinearEquiv
      (homogeneousPieces R N) _) (basicOpenBaseSection R N S hcard r) s

lemma basicOpenZeroAway_baseSmul (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card) (r : R)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    basicOpenZeroAway R N d S i hi hcard
        (twistSectionsBaseSmul R N d _ r s) =
      baseToAway R N S r * basicOpenZeroAway R N d S i hi hcard s := by
  rw [basicOpenZeroAway, basicOpenZeroAway]
  rw [trivialize_baseSmul, zeroSections_baseSmul]
  let E := (Proj.basicOpenIsoAway (homogeneousPieces R N)
    (coordinateProduct R N S) (coordinateProduct_mem R N S)
    hcard).commRingCatIsoToRingEquiv
  let z : Γ(scheme R N, Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S)) :=
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv
      (homogeneousPieces R N) _
      (Submission.ProjectiveTwist.trivializeLinearEquiv
        (homogeneousPieces R N) d (coordinate R N i)
        (coordinate_mem R N i) (by
          rw [basicOpen_coordinateProduct]
          exact iInf_le_of_le i <| iInf_le_of_le hi le_rfl) s)
  change E.symm (basicOpenBaseSection R N S hcard r * z) =
    baseToAway R N S r * E.symm z
  rw [map_mul]
  congr 1
  exact E.symm_apply_apply _
  all_goals assumption

lemma basicOpenTwistLaurentImage_baseSmul (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card) (r : R)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    basicOpenTwistLaurentImage R N d S i hi hcard
        (twistSectionsBaseSmul R N d _ r s) =
      r • basicOpenTwistLaurentImage R N d S i hi hcard s := by
  rw [basicOpenTwistLaurentImage, basicOpenTwistLaurentImage]
  rw [basicOpenZeroAway_baseSmul, baseToAway_mul, awayToLaurent_smul]
  exact smul_mul_assoc r _ _

lemma basicOpenSectionsAddEquiv_baseSmul (d : ℤ)
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card) (r : R)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    basicOpenSectionsAddEquiv R N d S i hi hcard
        (twistSectionsBaseSmul R N d _ r s) =
      r • basicOpenSectionsAddEquiv R N d S i hi hcard s := by
  ext e
  rw [basicOpenSectionsAddEquiv_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [basicOpenSectionsAddEquiv_apply]
  rw [basicOpenTwistLaurentImage_baseSmul]
  rfl

lemma restriction_baseSmul (d : ℤ)
    {U V : (Opens (scheme R N))ᵒᵖ} (k : U ⟶ V) (r : R)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d U) :
    Submission.ProjectiveTwist.restriction (homogeneousPieces R N) d k
        (twistSectionsBaseSmul R N d U r s) =
      twistSectionsBaseSmul R N d V r
        (Submission.ProjectiveTwist.restriction
          (homogeneousPieces R N) d k s) := by
  apply Subtype.ext
  funext x
  rfl

lemma standardIntersectionSectionsAddEquiv_baseSmul (d : ℤ) (p : ℕ)
    (x : Fin (p + 1) → Fin (N + 1)) (r : R)
    (s : (twist R N d).presheaf.obj
      (op (Submission.Cech.cechIntersection (standardOpen R N) x))) :
    standardIntersectionSectionsAddEquiv R N d p x
        (twistSectionsBaseSmul R N d _ r s) =
      r • standardIntersectionSectionsAddEquiv R N d p x s := by
  let S := Finset.univ.image x
  let i := x 0
  have hi : i ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  let U := Submission.Cech.cechIntersection (standardOpen R N) x
  have hEq : U = Proj.basicOpen (homogeneousPieces R N)
      (coordinateProduct R N S) := standardIntersection_eq_basicOpen R N p x
  change basicOpenSectionsAddEquiv R N d S i hi hcard
      ((twist R N d).presheaf.map (eqToHom hEq.symm).op
        (twistSectionsBaseSmul R N d _ r s)) = _
  have hmap :
      (twist R N d).presheaf.map (eqToHom hEq.symm).op
          (twistSectionsBaseSmul R N d _ r s) =
        twistSectionsBaseSmul R N d _ r
          ((twist R N d).presheaf.map (eqToHom hEq.symm).op s) := by
    apply Subtype.ext
    funext y
    rfl
  rw [hmap]
  change basicOpenSectionsAddEquiv R N d S i hi hcard
      (twistSectionsBaseSmul R N d _ r
        ((twist R N d).presheaf.map (eqToHom hEq.symm).op s)) =
    r • basicOpenSectionsAddEquiv R N d S i hi hcard
      ((twist R N d).presheaf.map (eqToHom hEq.symm).op s)
  exact basicOpenSectionsAddEquiv_baseSmul R N d S i hi hcard r
    ((twist R N d).presheaf.map (eqToHom hEq.symm).op s)

noncomputable def twistBaseScalarHom (d : ℤ) (r : R) :
    twist R N d ⟶ twist R N d where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := twistSectionsBaseSmul R N d U r
          map_add' := by
            intro s t
            apply Subtype.ext
            funext x
            exact smul_add r (s.1 x) (t.1 x)
          map_smul' := by
            intro a s
            apply Subtype.ext
            funext x
            change r • ((a.1 x).val * s.1 x) =
              (a.1 x).val * (r • s.1 x)
            rw [Algebra.smul_def, Algebra.smul_def]
            ring }
      naturality := by
        intro U V k
        ext s
        apply Subtype.ext
        funext x
        rfl }

noncomputable def twistGlobalBaseSection (r : R) : Γ(scheme R N, ⊤) :=
  Submission.ProjectiveTwist.zeroSectionsLinearEquiv (homogeneousPieces R N) (.op ⊤)
    (twistSectionsBaseSmul R N 0 (.op ⊤) r
      ((Submission.ProjectiveTwist.zeroSectionsLinearEquiv
        (homogeneousPieces R N) (.op ⊤)).symm 1))

lemma twistGlobalBaseSection_val (r : R)
    (x : (⊤ : Opens (ProjectiveSpectrum.top (homogeneousPieces R N)))) :
    ((twistGlobalBaseSection R N r).1 x).val =
      algebraMap R (Localization
        x.1.asHomogeneousIdeal.toIdeal.primeCompl) r := by
  let E := Submission.ProjectiveTwist.zeroSectionsLinearEquiv
    (homogeneousPieces R N) (.op ⊤)
  let u := E.symm 1
  have hEu : E u = 1 := E.apply_symm_apply 1
  have hu := congrArg (fun a : Γ(scheme R N, ⊤) => (a.1 x).val)
    hEu
  change (Submission.ProjectiveTwist.zeroLift (homogeneousPieces R N)
    (twistSectionsBaseSmul R N 0 (.op ⊤) r u) x).val = _
  rw [Submission.ProjectiveTwist.zeroLift_val]
  change r • u.1 x = _
  have hu' : u.1 x = 1 := by
    have hpoint : (E u).1 x = Submission.ProjectiveTwist.zeroLift
        (homogeneousPieces R N) u x := rfl
    rw [hpoint] at hu
    rw [Submission.ProjectiveTwist.zeroLift_val] at hu
    have hone : (1 : Γ(scheme R N, ⊤)).1 x = 1 := rfl
    have hvalone := congrArg HomogeneousLocalization.val hone
    rw [HomogeneousLocalization.val_one] at hvalone
    exact hu.trans hvalone
  rw [hu']
  simp only [Algebra.smul_def, mul_one]

noncomputable def twistGlobalBaseRingHom : R →+* Γ(scheme R N, ⊤) where
  toFun := twistGlobalBaseSection R N
  map_zero' := by
    apply Proj.ext
    funext x
    apply HomogeneousLocalization.val_injective
      x.1.asHomogeneousIdeal.toIdeal.primeCompl
    have hz : (0 : Γ(scheme R N, ⊤)).1 x = 0 := rfl
    rw [twistGlobalBaseSection_val, hz, HomogeneousLocalization.val_zero]
    exact map_zero _
  map_one' := by
    apply Proj.ext
    funext x
    apply HomogeneousLocalization.val_injective
      x.1.asHomogeneousIdeal.toIdeal.primeCompl
    have ho : (1 : Γ(scheme R N, ⊤)).1 x = 1 := rfl
    rw [twistGlobalBaseSection_val, ho, HomogeneousLocalization.val_one]
    exact map_one _
  map_add' r s := by
    apply Proj.ext
    funext x
    apply HomogeneousLocalization.val_injective
      x.1.asHomogeneousIdeal.toIdeal.primeCompl
    have ha : (twistGlobalBaseSection R N r +
        twistGlobalBaseSection R N s).1 x =
      (twistGlobalBaseSection R N r).1 x +
        (twistGlobalBaseSection R N s).1 x := rfl
    rw [twistGlobalBaseSection_val, ha, HomogeneousLocalization.val_add,
      twistGlobalBaseSection_val, twistGlobalBaseSection_val]
    exact map_add _ r s
  map_mul' r s := by
    apply Proj.ext
    funext x
    apply HomogeneousLocalization.val_injective
      x.1.asHomogeneousIdeal.toIdeal.primeCompl
    have hm : (twistGlobalBaseSection R N r *
        twistGlobalBaseSection R N s).1 x =
      (twistGlobalBaseSection R N r).1 x *
        (twistGlobalBaseSection R N s).1 x := rfl
    rw [twistGlobalBaseSection_val, hm, HomogeneousLocalization.val_mul,
      twistGlobalBaseSection_val, twistGlobalBaseSection_val]
    exact map_mul _ r s

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistGlobalBaseSection_restrict
    (S : Finset (Fin (N + 1))) (hcard : 0 < S.card) (r : R) :
    (scheme R N).presheaf.map
        (homOfLE (show Proj.basicOpen (homogeneousPieces R N)
          (coordinateProduct R N S) ≤ ⊤ from le_top)).op
        (twistGlobalBaseSection R N r) =
      basicOpenBaseSection R N S hcard r := by
  apply Proj.ext
  funext x
  apply HomogeneousLocalization.val_injective
    x.1.asHomogeneousIdeal.toIdeal.primeCompl
  change HomogeneousLocalization.val
      ((twistGlobalBaseSection R N r).1 ⟨x.1, by simp⟩) = _
  rw [twistGlobalBaseSection_val]
  change _ = HomogeneousLocalization.val
    ((Proj.basicOpenIsoAway (homogeneousPieces R N)
      (coordinateProduct R N S) (coordinateProduct_mem R N S) hcard).hom
        (baseToAway R N S r) |>.1 x)
  rw [Proj.basicOpenIsoAway_hom]
  change _ = HomogeneousLocalization.val
    (((ProjectiveSpectrum.Proj.awayToSection (homogeneousPieces R N)
      (coordinateProduct R N S)).1 (baseToAway R N S r)).1 x)
  rw [ProjectiveSpectrum.Proj.awayToSection_apply]
  dsimp [baseToAway]
  change algebraMap R (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) r =
    IsLocalization.map (M := Submonoid.powers (coordinateProduct R N S))
      (T := x.1.asHomogeneousIdeal.toIdeal.primeCompl) _ (RingHom.id _)
      (Submonoid.powers_le.mpr x.2) (algebraMap R _ r)
  change algebraMap (MvPolynomial (Fin (N + 1)) R)
      (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
        (MvPolynomial.C r) =
    IsLocalization.map
      (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (RingHom.id (MvPolynomial (Fin (N + 1)) R)) _
      (algebraMap (MvPolynomial (Fin (N + 1)) R)
        (Localization (Submonoid.powers (coordinateProduct R N S)))
          (MvPolynomial.C r))
  rw [IsLocalization.map_eq]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma toSpecZero_baseSection_restrict
    (S : Finset (Fin (N + 1))) (hcard : 0 < S.card) (r : R) :
    (scheme R N).presheaf.map
        (homOfLE (show Proj.basicOpen (homogeneousPieces R N)
          (coordinateProduct R N S) ≤ ⊤ from le_top)).op
        ((Proj.toSpecZero (homogeneousPieces R N)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (homogeneousPieces R N 0))).inv
            (algebraMap R (homogeneousPieces R N 0) r))) =
      basicOpenBaseSection R N S hcard r := by
  let f := coordinateProduct R N S
  let U := Proj.basicOpen (homogeneousPieces R N) f
  let e := Proj.basicOpenIsoSpec (homogeneousPieces R N) f
    (coordinateProduct_mem R N S) hcard
  let z : homogeneousPieces R N 0 := algebraMap R _ r
  have hmor : U.ι ≫ Proj.toSpecZero (homogeneousPieces R N) =
      e.hom ≫ Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.fromZeroRingHom (homogeneousPieces R N)
          (Submonoid.powers f))) := by
    rw [← Iso.inv_comp_eq]
    exact Proj.awayι_toSpecZero (homogeneousPieces R N) f
      (coordinateProduct_mem R N S) hcard
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).1
  change U.topIso.inv
      ((scheme R N).presheaf.map (homOfLE le_top).op
        ((Proj.toSpecZero (homogeneousPieces R N)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (homogeneousPieces R N 0))).inv z))) =
    U.topIso.inv (basicOpenBaseSection R N S hcard r)
  have hleft : (scheme R N).presheaf.map (homOfLE le_top).op ≫
      U.topIso.inv = U.ι.appTop := by
    ext q
    rfl
  rw [← CategoryTheory.comp_apply, hleft]
  rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop, hmor,
    Scheme.Hom.comp_appTop]
  let baseMap := CommRingCat.ofHom
    (HomogeneousLocalization.fromZeroRingHom (homogeneousPieces R N)
      (Submonoid.powers f))
  have hspec := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality baseMap) z
  rw [show e.hom = Proj.basicOpenToSpec (homogeneousPieces R N) f from
    Proj.basicOpenIsoSpec_hom (homogeneousPieces R N) f
      (coordinateProduct_mem R N S) hcard]
  change (Proj.basicOpenToSpec (homogeneousPieces R N) f).app ⊤
      ((Spec.map baseMap).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (homogeneousPieces R N 0))).inv z)) =
    U.topIso.inv (basicOpenBaseSection R N S hcard r)
  rw [Proj.basicOpenToSpec_app_top]
  change ((Scheme.ΓSpecIso (CommRingCat.of
      (HomogeneousLocalization.Away (homogeneousPieces R N) f))).hom ≫
      Proj.awayToSection (homogeneousPieces R N) f ≫ U.topIso.inv)
        (((Scheme.ΓSpecIso (CommRingCat.of (homogeneousPieces R N 0))).inv ≫
          (Spec.map baseMap).appTop) z) =
    U.topIso.inv (basicOpenBaseSection R N S hcard r)
  rw [← hspec]
  simp only [CategoryTheory.comp_apply, Iso.inv_hom_id_apply]
  change U.topIso.inv
      ((Proj.awayToSection (homogeneousPieces R N) f)
        ((HomogeneousLocalization.fromZeroRingHom (homogeneousPieces R N)
          (Submonoid.powers f)) z)) =
    U.topIso.inv (basicOpenBaseSection R N S hcard r)
  congr 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma toSpecZero_appTop_base (r : R) :
    (Proj.toSpecZero (homogeneousPieces R N)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (homogeneousPieces R N 0))).inv
          (algebraMap R (homogeneousPieces R N 0) r)) =
      twistGlobalBaseSection R N r := by
  apply (scheme R N).IsSheaf.section_ext
  intro x hx
  have hx' : x ∈ ⨆ i, standardOpen R N i := by
    rw [iSup_standardOpen R N]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  let S : Finset (Fin (N + 1)) := {i}
  have hcard : 0 < S.card := by simp [S]
  have hExp : supportNatExponent N S = Finsupp.single i 1 := by
    ext j
    by_cases h : j = i
    · subst j
      simp [supportNatExponent, S]
    · simp [supportNatExponent, S, h]
  have hCoord : coordinateProduct R N S = coordinate R N i := by
    simp [coordinateProduct, coordinate, hExp, MvPolynomial.X]
  have hU : standardOpen R N i =
      Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) := by
    rw [hCoord]
  refine ⟨Proj.basicOpen (homogeneousPieces R N)
    (coordinateProduct R N S), le_top, hU ▸ hi, ?_⟩
  exact (toSpecZero_baseSection_restrict R N S hcard r).trans
    (twistGlobalBaseSection_restrict R N S hcard r).symm

noncomputable def toSpec : scheme R N ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (homogeneousPieces R N) ≫
    Spec.map (degreeZeroRingEquiv R N).toCommRingCatIso.hom

noncomputable instance toSpec_isProper : IsProper (toSpec R N) := by
  dsimp [toSpec]
  let f := Proj.toSpecZero (homogeneousPieces R N)
  let g := Spec.map (degreeZeroRingEquiv R N).toCommRingCatIso.hom
  change IsProper (f ≫ g)
  haveI : IsProper f := inferInstance
  haveI : IsProper g := inferInstance
  exact
    { toIsSeparated := inferInstance
      toUniversallyClosed :=
        MorphismProperty.comp_mem _ f g
          (inferInstance : UniversallyClosed f)
          (inferInstance : UniversallyClosed g)
      toLocallyOfFiniteType := locallyOfFiniteType_comp f g }

lemma toSpec_appTop (r : R) :
    (toSpec R N).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      twistGlobalBaseSection R N r := by
  let f := (degreeZeroRingEquiv R N).toCommRingCatIso.hom
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality f) r
  have h' : (Spec.map f).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      (Scheme.ΓSpecIso (CommRingCat.of (homogeneousPieces R N 0))).inv
        (f.hom r) := by
    simpa only [CategoryTheory.comp_apply] using h.symm
  change (Proj.toSpecZero (homogeneousPieces R N)).appTop
      ((Spec.map f).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = _
  rw [h']
  exact toSpecZero_appTop_base R N r

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationProjMap_appTop_base (r a : R) :
    (localizationProjMap R N r).appTop (twistGlobalBaseSection R N a) =
      twistGlobalBaseSection (Localization.Away r) N
        (algebraMap R (Localization.Away r) a) := by
  let f := coefficientGradedMap R N (Localization.Away r)
  let hf := irrelevant_le_coefficientGradedMap R N (Localization.Away r)
  apply Subtype.ext
  funext p
  change Proj.comapStructureSheafFun f hf ⊤ ⊤ (by rfl)
      (twistGlobalBaseSection R N a).1 p =
    (twistGlobalBaseSection (Localization.Away r) N
      (algebraMap R (Localization.Away r) a)).1 p
  apply HomogeneousLocalization.val_injective
    p.1.asHomogeneousIdeal.toIdeal.primeCompl
  unfold Proj.comapStructureSheafFun
  rw [HomogeneousLocalization.val_localRingHom]
  rw [twistGlobalBaseSection_val, twistGlobalBaseSection_val]
  have hI : (ProjectiveSpectrum.comap f hf p.1).asHomogeneousIdeal.toIdeal =
      Ideal.comap f p.1.asHomogeneousIdeal.toIdeal := rfl
  cases hI
  have hin : algebraMap R
      (Localization (ProjectiveSpectrum.comap f hf
        p.1).asHomogeneousIdeal.toIdeal.primeCompl) a =
    algebraMap (MvPolynomial (Fin (N + 1)) R)
      (Localization (ProjectiveSpectrum.comap f hf
        p.1).asHomogeneousIdeal.toIdeal.primeCompl) (MvPolynomial.C a) := by
    simpa [MvPolynomial.algebraMap_eq] using
      (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin (N + 1)) R)
        (Localization (ProjectiveSpectrum.comap f hf
          p.1).asHomogeneousIdeal.toIdeal.primeCompl) a)
  rw [hin]
  erw [Localization.localRingHom_to_map]
  simp only [f, coefficientGradedMap]
  simpa [MvPolynomial.algebraMap_eq] using
    (IsScalarTower.algebraMap_apply (Localization.Away r)
      (MvPolynomial (Fin (N + 1)) (Localization.Away r))
      (Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (algebraMap R (Localization.Away r) a)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationProjMap_toSpec (r : R) :
    localizationProjMap R N r ≫ toSpec R N =
      toSpec (Localization.Away r) N ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R (Localization.Away r))) := by
  apply AlgebraicGeometry.ext_to_Spec
  ext a
  change (localizationProjMap R N r ≫ toSpec R N).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) =
    (toSpec (Localization.Away r) N ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away r)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  change (localizationProjMap R N r).appTop
      ((toSpec R N).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)) =
    (toSpec (Localization.Away r) N).appTop
      ((Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away r)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a))
  rw [toSpec_appTop]
  rw [localizationProjMap_appTop_base]
  let f := CommRingCat.ofHom (algebraMap R (Localization.Away r))
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality f) a
  have h' : (Spec.map f).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).inv
        (f.hom a) := by
    simpa only [CategoryTheory.comp_apply] using h.symm
  rw [h']
  rw [toSpec_appTop]
  congr 1

lemma basicOpen_twistGlobalBaseSection (r : R) :
    (scheme R N).basicOpen (twistGlobalBaseSection R N r) =
      Proj.basicOpen (homogeneousPieces R N) (MvPolynomial.C r) := by
  apply SetLike.coe_injective
  ext x
  have hleft := Scheme.mem_basicOpen_top
    (scheme R N) (twistGlobalBaseSection R N r) x
  have hright := Proj.mem_basicOpen
    (homogeneousPieces R N) (MvPolynomial.C r) x
  have hunit : IsUnit ((scheme R N).presheaf.germ ⊤ x trivial
      (twistGlobalBaseSection R N r)) ↔
      MvPolynomial.C r ∉ x.asHomogeneousIdeal := by
    calc
      IsUnit ((scheme R N).presheaf.germ ⊤ x trivial
          (twistGlobalBaseSection R N r)) ↔
        IsUnit ((Proj.stalkIso (homogeneousPieces R N) x).hom
          ((scheme R N).presheaf.germ ⊤ x trivial
            (twistGlobalBaseSection R N r))) :=
        by
        constructor
        · intro h
          exact h.map (Proj.stalkIso (homogeneousPieces R N) x).hom.hom
        · intro h
          have h' := h.map (Proj.stalkIso (homogeneousPieces R N) x).inv.hom
          simpa using h'
      _ ↔ IsUnit ((twistGlobalBaseSection R N r).1 ⟨x, trivial⟩) := by
        have hgerm : (Proj.stalkIso (homogeneousPieces R N) x).hom
            ((scheme R N).presheaf.germ ⊤ x trivial
              (twistGlobalBaseSection R N r)) =
            (twistGlobalBaseSection R N r).1 ⟨x, trivial⟩ := by
          exact Proj.stalkIso'_germ (homogeneousPieces R N) ⊤ x trivial _
        rw [hgerm]
      _ ↔ IsUnit ((twistGlobalBaseSection R N r).1 ⟨x, trivial⟩).val :=
        (HomogeneousLocalization.isUnit_iff_isUnit_val
          (homogeneousPieces R N) x.asHomogeneousIdeal.toIdeal _).symm
      _ ↔ IsUnit (algebraMap R
          (Localization x.asHomogeneousIdeal.toIdeal.primeCompl) r) := by
        rw [twistGlobalBaseSection_val]
      _ ↔ MvPolynomial.C r ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := by
        have hr : algebraMap R
            (Localization x.asHomogeneousIdeal.toIdeal.primeCompl) r =
          algebraMap (MvPolynomial (Fin (N + 1)) R)
            (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
              (MvPolynomial.C r) := by
          simpa [MvPolynomial.algebraMap_eq] using
            (IsScalarTower.algebraMap_apply R
              (MvPolynomial (Fin (N + 1)) R)
              (Localization x.asHomogeneousIdeal.toIdeal.primeCompl) r)
        rw [hr, ← IsLocalization.mk'_one (M := x.asHomogeneousIdeal.toIdeal.primeCompl)]
        exact IsLocalization.AtPrime.isUnit_mk'_iff _ _ _ _
      _ ↔ MvPolynomial.C r ∉ x.asHomogeneousIdeal := Iff.rfl
  exact hleft.trans (hunit.trans hright.symm)

lemma preimage_base_basicOpen (r : R) :
    toSpec R N ⁻¹ᵁ (Spec (CommRingCat.of R)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      Proj.basicOpen (homogeneousPieces R N) (MvPolynomial.C r) := by
  rw [Scheme.preimage_basicOpen_top]
  rw [show (toSpec R N).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
        twistGlobalBaseSection R N r from toSpec_appTop R N r]
  exact basicOpen_twistGlobalBaseSection R N r

lemma localizationProjMap_opensRange (r : R) :
    (localizationProjMap R N r).opensRange =
      Proj.basicOpen (homogeneousPieces R N) (MvPolynomial.C r) := by
  apply SetLike.coe_injective
  ext q
  rw [Scheme.Hom.coe_opensRange, Set.mem_range]
  let A := Localization.Away r
  let f := coefficientGradedMap R N A
  let hf := irrelevant_le_coefficientGradedMap R N A
  constructor
  · rintro ⟨p, hp⟩
    apply (Proj.mem_basicOpen (homogeneousPieces R N) (MvPolynomial.C r) q).2
    intro hCr
    have hp' : ProjectiveSpectrum.comapFun f hf p = q := hp
    have hpCr : f (MvPolynomial.C r) ∈ p.asHomogeneousIdeal := by
      have hqCr : MvPolynomial.C r ∈
          (ProjectiveSpectrum.comapFun f hf p).asHomogeneousIdeal := by
        rw [hp']
        exact hCr
      exact hqCr
    have hunitCoeff : IsUnit (algebraMap R A r) :=
      IsLocalization.Away.algebraMap_isUnit r
    have hunit : IsUnit (f (MvPolynomial.C r)) := by
      have hfC : f (MvPolynomial.C r) =
          MvPolynomial.C (algebraMap R A r) := by
        simp [f, coefficientGradedMap]
      rw [hfC]
      exact hunitCoeff.map MvPolynomial.C
    exact p.isPrime.ne_top
      (p.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem hpCr hunit)
  · intro hq
    have hCr := (Proj.mem_basicOpen
      (homogeneousPieces R N) (MvPolynomial.C r) q).1 hq
    let M : Submonoid (MvPolynomial (Fin (N + 1)) R) :=
      (Submonoid.powers r).map (MvPolynomial.C :
        R →+* MvPolynomial (Fin (N + 1)) R)
    haveI : IsLocalization M (MvPolynomial (Fin (N + 1)) A) := inferInstance
    have hdisj : Disjoint (M : Set (MvPolynomial (Fin (N + 1)) R))
        q.asHomogeneousIdeal.toIdeal := by
      dsimp only [M]
      rw [Submonoid.map_powers]
      rw [Set.disjoint_left]
      intro z hzM hzq
      obtain ⟨n, rfl⟩ := hzM
      exact hCr (q.isPrime.mem_of_pow_mem n hzq)
    let pHom := q.asHomogeneousIdeal.map f
    have hpPrime : pHom.toIdeal.IsPrime := by
      change (q.asHomogeneousIdeal.toIdeal.map
        (algebraMap (MvPolynomial (Fin (N + 1)) R)
          (MvPolynomial (Fin (N + 1)) A))).IsPrime
      exact IsLocalization.isPrime_of_isPrime_disjoint M
        (MvPolynomial (Fin (N + 1)) A)
          q.asHomogeneousIdeal.toIdeal q.isPrime hdisj
    have hcomap : pHom.comap f = q.asHomogeneousIdeal := by
      apply HomogeneousIdeal.ext
      change Ideal.comap
        (algebraMap (MvPolynomial (Fin (N + 1)) R)
          (MvPolynomial (Fin (N + 1)) A))
        (q.asHomogeneousIdeal.toIdeal.map
          (algebraMap (MvPolynomial (Fin (N + 1)) R)
            (MvPolynomial (Fin (N + 1)) A))) =
          q.asHomogeneousIdeal.toIdeal
      exact IsLocalization.under_map_of_isPrime_disjoint M
        (MvPolynomial (Fin (N + 1)) A) q.isPrime hdisj
    have hpRelevant : ¬ HomogeneousIdeal.irrelevant
        (homogeneousPieces A N) ≤ pHom := by
      intro hp
      apply q.not_irrelevant_le
      rw [HomogeneousIdeal.irrelevant_le]
      intro degree hdegree z hz
      have hfz : f z ∈ HomogeneousIdeal.irrelevant
          (homogeneousPieces A N) :=
        HomogeneousIdeal.mem_irrelevant_of_mem
          (homogeneousPieces A N) hdegree (f.map_mem hz)
      have : z ∈ pHom.comap f := hp hfz
      rw [hcomap] at this
      exact this
    let p : ProjectiveSpectrum (homogeneousPieces A N) :=
      { asHomogeneousIdeal := pHom
        isPrime := hpPrime
        not_irrelevant_le := hpRelevant }
    refine ⟨p, ?_⟩
    apply ProjectiveSpectrum.ext
    exact hcomap
abbrev basePrincipalOpen (r : R) : (Spec (CommRingCat.of R)).Opens :=
  (Spec (CommRingCat.of R)).basicOpen
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

noncomputable def basePrincipalOpenSectionsRingHom (r : R) :
    Localization.Away r →+*
      Γ(Spec (CommRingCat.of R), basePrincipalOpen R r) := by
  let X := Spec (CommRingCat.of R)
  let s := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r
  let g : R →+* Γ(X, X.basicOpen s) :=
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
  have hg : IsUnit (g r) := by
    change IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s)
    exact X.toRingedSpace.isUnit_res_basicOpen s
  exact IsLocalization.Away.lift (S := Localization.Away r) r hg

lemma localizationProjMap_opensRange_eq_preimage (r : R) :
    (localizationProjMap R N r).opensRange =
      toSpec R N ⁻¹ᵁ basePrincipalOpen R r := by
  rw [localizationProjMap_opensRange, preimage_base_basicOpen]

noncomputable def localizationProjIsoPrincipalOpen (r : R) :
    scheme (Localization.Away r) N ≅
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).toScheme :=
  IsOpenImmersion.isoOfRangeEq (localizationProjMap R N r)
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).ι (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι]
      exact congrArg Opens.carrier
        (localizationProjMap_opensRange_eq_preimage R N r))

@[reassoc (attr := simp)]
lemma localizationProjIsoPrincipalOpen_hom_ι (r : R) :
    (localizationProjIsoPrincipalOpen R N r).hom ≫
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).ι =
        localizationProjMap R N r :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

open AlgebraicGeometry.ProjectiveSpectrum
open HomogeneousIdeal HomogeneousLocalization Graded

variable {A B σ τ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f)

noncomputable def mapTwistSectionsFun
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (s : ∀ x : U, Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
    (y : V) : Localization y.1.asHomogeneousIdeal.toIdeal.primeCompl :=
  Localization.localRingHom
    (ProjectiveSpectrum.comap f hf y.1).asHomogeneousIdeal.toIdeal
    y.1.asHomogeneousIdeal.toIdeal f rfl <|
      s ⟨.comap f hf y.1, hUV y.2⟩

set_option backward.isDefEq.respectTransparency false in
lemma mapTwistSectionsFun_mul
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (a : ∀ x : U, HomogeneousLocalization.AtPrime 𝒜
      x.1.asHomogeneousIdeal.toIdeal)
    (s : ∀ x : U, Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
    (p : V) :
    mapTwistSectionsFun f hf U V hUV (fun x => (a x).val * s x) p =
      (Proj.comapStructureSheafFun f hf U V hUV a p).val *
        mapTwistSectionsFun f hf U V hUV s p := by
  rw [mapTwistSectionsFun, mapTwistSectionsFun, map_mul]
  simp [Proj.comapStructureSheafFun]
  have hI : (ProjectiveSpectrum.comap f hf p.1).asHomogeneousIdeal.toIdeal =
      Ideal.comap f p.1.asHomogeneousIdeal.toIdeal := rfl
  cases hI
  rfl

lemma mapTwistSectionsFun_generatorValue (d : ℤ) (q : A)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (hV : V ≤ ProjectiveSpectrum.basicOpen ℬ (f q)) (p : V) :
    Localization.localRingHom
        (ProjectiveSpectrum.comap f hf p.1).asHomogeneousIdeal.toIdeal
        p.1.asHomogeneousIdeal.toIdeal f rfl
        (Submission.ProjectiveTwist.generatorValue 𝒜 d q hU
          ⟨ProjectiveSpectrum.comap f hf p.1, hUV p.2⟩) =
      Submission.ProjectiveTwist.generatorValue ℬ d (f q) hV p := by
  simp [Submission.ProjectiveTwist.generatorValue,
    Submission.ProjectiveTwist.basicOpenPower]
  congr 1

set_option backward.isDefEq.respectTransparency false in
lemma isLocallyFraction_mapTwistSectionsFun (d : ℤ)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (s : ∀ x : U, Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
    (hs : (Submission.ProjectiveTwist.isLocallyFraction 𝒜 d).pred s) :
    (Submission.ProjectiveTwist.isLocallyFraction ℬ d).pred
      (mapTwistSectionsFun f hf U V hUV s) := by
  rintro ⟨p, hpV⟩
  rcases hs ⟨.comap f hf p, hUV hpV⟩ with ⟨W, hpW, iWU, hsW⟩
  refine ⟨W.comap (ProjectiveSpectrum.comap f hf) ⊓ V, ⟨hpW, hpV⟩,
    Opens.infLERight _ _, ?_⟩
  rcases hsW with hsW | ⟨m, n, a, b, hb, hmn, h_frac⟩
  · left
    funext ⟨q, ⟨hqW, hqV⟩⟩
    simp_all [mapTwistSectionsFun]
    have hz := congrFun hsW ⟨ProjectiveSpectrum.comap f hf q, hqW⟩
    simp only [Pi.zero_apply] at hz
    have hz' : s ⟨ProjectiveSpectrum.comap f hf q, hUV hqV⟩ = 0 := by
      simpa using hz
    rw [hz']
    exact map_zero _
  · right
    refine ⟨m, n, f.gradedAddHom m a, f.gradedAddHom n b, ?_, hmn, ?_⟩
    · exact fun ⟨q, ⟨hqW, hqV⟩⟩ => hb ⟨_, hqW⟩
    · rintro ⟨q, ⟨hqW, hqV⟩⟩
      simp_all [mapTwistSectionsFun]
      rw [h_frac _ hqW]
      simp

noncomputable def mapTwistSectionsOn (d : ℤ)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1) :
    Submission.ProjectiveTwist.Sections 𝒜 d (.op U) →+
      Submission.ProjectiveTwist.Sections ℬ d (.op V) where
  toFun s := ⟨mapTwistSectionsFun f hf U V hUV s.1,
    isLocallyFraction_mapTwistSectionsFun f hf d U V hUV s.1 s.2⟩
  map_zero' := by
    apply Subtype.ext
    funext p
    exact map_zero _
  map_add' s t := by
    apply Subtype.ext
    funext p
    exact map_add _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma mapTwistSectionsOn_zero
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (s : Submission.ProjectiveTwist.Sections 𝒜 0 (.op U)) :
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv ℬ (.op V)
        (mapTwistSectionsOn f hf 0 U V hUV s) =
      Proj.comapStructureSheaf f hf U V hUV
        (Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜 (.op U) s) := by
  apply Proj.ext
  funext p
  apply HomogeneousLocalization.val_injective
    p.1.asHomogeneousIdeal.toIdeal.primeCompl
  change (Submission.ProjectiveTwist.zeroLift ℬ
      (mapTwistSectionsOn f hf 0 U V hUV s) p).val =
    (HomogeneousLocalization.localRingHom f
      (ProjectiveSpectrum.comap f hf p.1).asHomogeneousIdeal.toIdeal
      p.1.asHomogeneousIdeal.toIdeal rfl
      (Submission.ProjectiveTwist.zeroLift 𝒜 s
        ⟨ProjectiveSpectrum.comap f hf p.1, hUV p.2⟩)).val
  rw [Submission.ProjectiveTwist.zeroLift_val,
    HomogeneousLocalization.val_localRingHom,
    Submission.ProjectiveTwist.zeroLift_val]
  have hI : (ProjectiveSpectrum.comap f hf p.1).asHomogeneousIdeal.toIdeal =
      Ideal.comap f p.1.asHomogeneousIdeal.toIdeal := rfl
  cases hI
  rfl

lemma mapTwistSectionsOn_trivialize (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (hV : V ≤ ProjectiveSpectrum.basicOpen ℬ (f q))
    (s : Submission.ProjectiveTwist.Sections 𝒜 d (.op U)) :
    Submission.ProjectiveTwist.trivializeLinearEquiv ℬ d (f q)
        (f.map_mem hq) hV (mapTwistSectionsOn f hf d U V hUV s) =
      mapTwistSectionsOn f hf 0 U V hUV
        (Submission.ProjectiveTwist.trivializeLinearEquiv 𝒜 d q hq hU s) := by
  apply Subtype.ext
  funext p
  change ((Submission.ProjectiveTwist.trivializeToZero ℬ d (f q)
      (f.map_mem hq) hV).toFun (mapTwistSectionsOn f hf d U V hUV s)).1 p =
    (mapTwistSectionsOn f hf 0 U V hUV
      ((Submission.ProjectiveTwist.trivializeToZero 𝒜 d q hq hU).toFun s)).1 p
  rw [Submission.ProjectiveTwist.trivializeToZero_apply]
  change mapTwistSectionsFun f hf U V hUV s.1 p *
      Submission.ProjectiveTwist.generatorValue ℬ (-d) (f q) hV p =
    mapTwistSectionsFun f hf U V hUV
      ((Submission.ProjectiveTwist.trivializeToZero 𝒜 d q hq hU).toFun s).1 p
  rw [mapTwistSectionsFun, mapTwistSectionsFun,
    Submission.ProjectiveTwist.trivializeToZero_apply, map_mul]
  congr 1
  exact (mapTwistSectionsFun_generatorValue f hf (-d) q U V hUV hU hV p).symm

def twistSectionsSmul (d : ℤ)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a : ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj (.op U))
    (s : Submission.ProjectiveTwist.Sections 𝒜 d (.op U)) :
    Submission.ProjectiveTwist.Sections 𝒜 d (.op U) :=
  ⟨fun x => (a.1 x).val * s.1 x,
    Submission.ProjectiveTwist.isLocallyFraction_smul 𝒜 d a.1 s.1 a.2 s.2⟩

lemma twistSectionsSmul_eq_smul (d : ℤ)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a : ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj (.op U))
    (s : Submission.ProjectiveTwist.Sections 𝒜 d (.op U)) :
    twistSectionsSmul (𝒜 := 𝒜) d U a s = a • s := rfl

lemma mapTwistSectionsOn_smul (d : ℤ)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (a : ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj (.op U))
    (s : Submission.ProjectiveTwist.Sections 𝒜 d (.op U)) :
    mapTwistSectionsOn f hf d U V hUV
        (twistSectionsSmul (𝒜 := 𝒜) d U a s) =
      twistSectionsSmul (𝒜 := ℬ) d V (Proj.comapStructureSheaf f hf U V hUV a)
        (mapTwistSectionsOn f hf d U V hUV s) := by
  apply Subtype.ext
  funext p
  exact mapTwistSectionsFun_mul f hf U V hUV a.1 s.1 p

variable (r : R)

lemma mem_localizationProjMap_image
    (V : (scheme (Localization.Away r) N).Opens) :
    V.1 ⊆ ProjectiveSpectrum.comap
        (coefficientGradedMap R N (Localization.Away r))
        (irrelevant_le_coefficientGradedMap R N
          (Localization.Away r)) ⁻¹'
      ((localizationProjMap R N r) ''ᵁ V).1 := by
  intro p hp
  exact ⟨p, hp, rfl⟩

lemma coefficientGradedMap_coordinate (i : Fin (N + 1)) :
    coefficientGradedMap R N (Localization.Away r)
        (coordinate R N i) =
      coordinate (Localization.Away r) N i := by
  simp [coefficientGradedMap,
    coordinate]

lemma localizationProjMap_preimage_standardOpen (i : Fin (N + 1)) :
    localizationProjMap R N r ⁻¹ᵁ
        standardOpen R N i =
      standardOpen (Localization.Away r) N i := by
  change Proj.map
      (coefficientGradedMap R N (Localization.Away r))
      (irrelevant_le_coefficientGradedMap R N
        (Localization.Away r)) ⁻¹ᵁ
      Proj.basicOpen (homogeneousPieces R N)
        (coordinate R N i) = _
  rw [Proj.map_preimage_basicOpen, coefficientGradedMap_coordinate]

lemma localizationProjMap_image_le_standardOpen (i : Fin (N + 1))
    (V : (scheme (Localization.Away r) N).Opens)
    (hV : V ≤ standardOpen
      (Localization.Away r) N i) :
    localizationProjMap R N r ''ᵁ V ≤
      standardOpen R N i := by
  let j := localizationProjMap R N r
  apply (j.image_mono ?_).trans (j.image_preimage_le _)
  rw [localizationProjMap_preimage_standardOpen]
  exact hV

lemma localizationProjMap_appIso_hom
    (V : (scheme (Localization.Away r) N).Opens) :
    Proj.comapStructureSheaf
        (coefficientGradedMap R N (Localization.Away r))
        (irrelevant_le_coefficientGradedMap R N
          (Localization.Away r))
        (localizationProjMap R N r ''ᵁ V) V
        (mem_localizationProjMap_image R N r V) =
      ((localizationProjMap R N r).appIso V).hom.hom := by
  rw [Scheme.Hom.appIso_hom']
  rfl

noncomputable def localizationTwistSections (d : ℤ)
    (V : (scheme (Localization.Away r) N).Opens) :
    Γ((twist R N d).restrict
        (localizationProjMap R N r), V) →+
      Γ(twist (Localization.Away r) N d, V) where
  toFun s :=
    mapTwistSectionsOn
        (coefficientGradedMap R N (Localization.Away r))
        (irrelevant_le_coefficientGradedMap R N
          (Localization.Away r))
        d ((localizationProjMap R N r) ''ᵁ V) V
        (mem_localizationProjMap_image R N r V)
        (ConcreteCategory.hom ((twist R N d).restrictAppIso
          (localizationProjMap R N r) V).hom s)
  map_zero' := by
    simp only [map_zero]
  map_add' s t := by
    simp only [map_add]

set_option maxHeartbeats 1000000 in
lemma mapTwistSectionsOn_bijective_standardOpen (d : ℤ)
    (i : Fin (N + 1))
    (V : (scheme (Localization.Away r) N).Opens)
    (hV : V ≤ standardOpen
      (Localization.Away r) N i) :
    Function.Bijective (mapTwistSectionsOn
      (coefficientGradedMap R N (Localization.Away r))
      (irrelevant_le_coefficientGradedMap R N
        (Localization.Away r)) d
      (localizationProjMap R N r ''ᵁ V) V
      (mem_localizationProjMap_image R N r V)) := by
  let A := Localization.Away r
  let j := localizationProjMap R N r
  let f := coefficientGradedMap R N A
  let hf := irrelevant_le_coefficientGradedMap R N A
  let U := j ''ᵁ V
  let hUV := mem_localizationProjMap_image R N r V
  let q := coordinate R N i
  have hq := coordinate_mem R N i
  have hU : U ≤ Proj.basicOpen
      (homogeneousPieces R N) q :=
    localizationProjMap_image_le_standardOpen R N r i V hV
  have hV' : V ≤ Proj.basicOpen
      (homogeneousPieces A N) (f q) := by
    rw [show f q = coordinate A N i from
      coefficientGradedMap_coordinate R N r i]
    exact hV
  let sourceTriv := Submission.ProjectiveTwist.trivializeLinearEquiv
    (homogeneousPieces R N) d q hq hU
  let targetTriv := Submission.ProjectiveTwist.trivializeLinearEquiv
    (homogeneousPieces A N) d (f q) (f.map_mem hq) hV'
  let sourceZero := Submission.ProjectiveTwist.zeroSectionsLinearEquiv
    (homogeneousPieces R N) (.op U)
  let targetZero := Submission.ProjectiveTwist.zeroSectionsLinearEquiv
    (homogeneousPieces A N) (.op V)
  let mapD := mapTwistSectionsOn f hf d U V hUV
  let mapZero := mapTwistSectionsOn f hf 0 U V hUV
  have happ : Proj.comapStructureSheaf f hf U V hUV = (j.appIso V).hom.hom :=
    localizationProjMap_appIso_hom R N r V
  constructor
  · intro s t hst
    have htrivImage := congrArg targetTriv hst
    have htriv : mapZero (sourceTriv s) = mapZero (sourceTriv t) :=
      (mapTwistSectionsOn_trivialize f hf d q hq U V hUV hU hV' s).symm.trans
        (htrivImage.trans
          (mapTwistSectionsOn_trivialize f hf d q hq U V hUV hU hV' t))
    have hzeroImage := congrArg targetZero htriv
    have hzero : Proj.comapStructureSheaf f hf U V hUV
        (sourceZero (sourceTriv s)) =
      Proj.comapStructureSheaf f hf U V hUV
        (sourceZero (sourceTriv t)) :=
      (mapTwistSectionsOn_zero f hf U V hUV (sourceTriv s)).symm.trans
        (hzeroImage.trans
          (mapTwistSectionsOn_zero f hf U V hUV (sourceTriv t)))
    have happS := congrArg (fun g => g (sourceZero (sourceTriv s))) happ
    have happT := congrArg (fun g => g (sourceZero (sourceTriv t))) happ
    have hsourceImage : (j.appIso V).hom.hom (sourceZero (sourceTriv s)) =
        (j.appIso V).hom.hom (sourceZero (sourceTriv t)) :=
      happS.symm.trans (hzero.trans happT)
    have hsource := (ConcreteCategory.bijective_of_isIso (j.appIso V).hom).1
      hsourceImage
    exact sourceTriv.injective (sourceZero.injective hsource)
  · intro y
    let b := targetZero (targetTriv y)
    let a := (j.appIso V).inv b
    let s0 := sourceZero.symm a
    let s := sourceTriv.symm s0
    refine ⟨s, ?_⟩
    apply targetTriv.injective
    calc
      targetTriv (mapD s) = mapZero (sourceTriv s) :=
        mapTwistSectionsOn_trivialize f hf d q hq U V hUV hU hV' s
      _ = targetTriv y := by
        apply targetZero.injective
        have hzeroS := mapTwistSectionsOn_zero f hf U V hUV (sourceTriv s)
        have happS := congrArg (fun g => g (sourceZero (sourceTriv s))) happ
        have hlast : (j.appIso V).hom.hom (sourceZero (sourceTriv s)) =
            targetZero (targetTriv y) := by
          simp [s, s0, a, b]
        exact hzeroS.trans (happS.trans hlast)

set_option maxHeartbeats 1000000 in
lemma localizationTwistSections_bijective_standardOpen (d : ℤ)
    (i : Fin (N + 1))
    (V : (scheme (Localization.Away r) N).Opens)
    (hV : V ≤ standardOpen
      (Localization.Away r) N i) :
    Function.Bijective (localizationTwistSections R N r d V) := by
  have hmap := mapTwistSectionsOn_bijective_standardOpen R N r d i V hV
  have hres := ConcreteCategory.bijective_of_isIso
    ((twist R N d).restrictAppIso
      (localizationProjMap R N r) V).hom
  exact hmap.comp hres

set_option maxHeartbeats 1000000 in
lemma localizationTwistSections_map_smul (d : ℤ)
    (V : (scheme (Localization.Away r) N).Opens)
    (a : Γ(scheme (Localization.Away r) N, V))
    (s : Γ((twist R N d).restrict
      (localizationProjMap R N r), V)) :
    localizationTwistSections R N r d V
        (a • s : Γ((twist R N d).restrict
          (localizationProjMap R N r), V)) =
      (a • localizationTwistSections R N r d V s :
        Γ(twist (Localization.Away r) N d, V)) := by
  let j := localizationProjMap R N r
  let f := coefficientGradedMap R N (Localization.Away r)
  let hf := irrelevant_le_coefficientGradedMap R N
    (Localization.Away r)
  let hUV := mem_localizationProjMap_image R N r V
  have hs := Scheme.Modules.smul_restrictAppIso_hom_apply j
    (twist R N d) V a s
  have ha : Proj.comapStructureSheaf f hf (j ''ᵁ V) V hUV
      ((j.appIso V).inv a) = a := by
    have ha' := (j.appIso V).inv_hom_id_apply a
    rw [Scheme.Hom.appIso_hom'] at ha'
    exact ha'
  have hmap := mapTwistSectionsOn_smul f hf d (j ''ᵁ V) V hUV
    ((j.appIso V).inv a)
    (ConcreteCategory.hom
      ((twist R N d).restrictAppIso j V).hom s)
  rw [twistSectionsSmul_eq_smul, twistSectionsSmul_eq_smul] at hmap
  have hscalar := congrArg (fun b =>
    (Submission.ProjectiveTwist.sectionsSMul
      (homogeneousPieces (Localization.Away r) N)
      d (.op V)).smul b (mapTwistSectionsOn f hf d
        (j ''ᵁ V) V hUV (ConcreteCategory.hom
          ((twist R N d).restrictAppIso j V).hom s))) ha
  have hmap' := hmap.trans hscalar
  have hsmap := congrArg (mapTwistSectionsOn f hf d (j ''ᵁ V) V hUV) hs
  exact hsmap.trans hmap'

noncomputable def localizationTwistSectionsLinearMap (d : ℤ)
    (V : (scheme (Localization.Away r) N).Opens) :
    Γ((twist R N d).restrict
        (localizationProjMap R N r), V) →ₗ[
      Γ(scheme (Localization.Away r) N, V)]
      Γ(twist (Localization.Away r) N d, V) where
  __ := localizationTwistSections R N r d V
  map_smul' := localizationTwistSections_map_smul R N r d V

noncomputable def localizationTwistHom (d : ℤ) :
    (twist R N d).restrict
        (localizationProjMap R N r) ⟶
      twist (Localization.Away r) N d where
  val :=
    { app := fun U => ModuleCat.homMk
        (AddCommGrpCat.ofHom (localizationTwistSections R N r d U.unop))
        (fun a => by
          ext s
          exact (localizationTwistSections_map_smul R N r d U.unop a s).symm)
      naturality := by
        intro U V k
        ext s
        apply Subtype.ext
        funext p
        rfl }

set_option maxHeartbeats 2000000 in
noncomputable instance localizationTwistHom_isIso (d : ℤ) :
    IsIso (localizationTwistHom R N r d) := by
  let X := scheme (Localization.Away r) N
  let B := { V : X.Opens // ∃ i, V ≤
    standardOpen (Localization.Away r) N i }
  have hB : Opens.IsBasis (Set.range (fun V : B => V.1)) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U x hxU
    have hxcover : x ∈ ⨆ i, standardOpen
        (Localization.Away r) N i := by
      rw [iSup_standardOpen]
      trivial
    rw [Opens.mem_iSup] at hxcover
    obtain ⟨i, hxi⟩ := hxcover
    let V := U ⊓ standardOpen
      (Localization.Away r) N i
    refine ⟨V, ?_, ⟨hxU, hxi⟩, inf_le_left⟩
    exact ⟨⟨V, i, inf_le_right⟩, rfl⟩
  let α := (SheafOfModules.toSheaf X.ringCatSheaf).map
    (localizationTwistHom R N r d)
  haveI hα : IsIso α := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hB
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    obtain ⟨i, hi⟩ := V.2
    exact localizationTwistSections_bijective_standardOpen
      R N r d i V.1 hi
  letI : (SheafOfModules.toSheaf X.ringCatSheaf).ReflectsIsomorphisms :=
    inferInstance
  exact Functor.ReflectsIsomorphisms.reflects
    (self :=
      inferInstance)
    (SheafOfModules.toSheaf X.ringCatSheaf) (localizationTwistHom R N r d)

noncomputable def localizationTwistIso (d : ℤ) :
    (twist R N d).restrict
        (localizationProjMap R N r) ≅
      twist (Localization.Away r) N d :=
  asIso (localizationTwistHom R N r d)

noncomputable def localizationTwistRestrictIso (d : ℤ) :
    (twist R N d).restrict (localizationProjMap R N r) ≅
      ((twist R N d).restrict
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).ι).restrict
          (localizationProjIsoPrincipalOpen R N r).hom :=
  ((Scheme.Modules.restrictFunctorCongr
      (localizationProjIsoPrincipalOpen_hom_ι R N r).symm).app
        (twist R N d)) ≪≫
    ((Scheme.Modules.restrictFunctorComp
      (localizationProjIsoPrincipalOpen R N r).hom
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).ι).app (twist R N d))

noncomputable def localizationTwistOverCohomologyAddEquiv
    (d : ℤ) (degree : ℕ) :
    (twist (Localization.Away r) N d).sheaf.H degree ≃+
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let M := twist R N d
  let MU := M.restrict U.ι
  let eTwist : (twist (Localization.Away r) N d).sheaf ≅
      (MU.restrict e.hom).sheaf :=
    (SheafOfModules.toSheaf (scheme (Localization.Away r) N).ringCatSheaf).mapIso
      ((localizationTwistIso R N r d).symm ≪≫
        localizationTwistRestrictIso R N r d)
  let eRestrict : (MU.restrict e.hom).sheaf ≅
      (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso e.symm)).functor.obj MU.sheaf :=
    Submission.AffineAcyclicity.restrictIsoTopSheafEquiv e.symm MU
  let eOver : U.sheafEquivOver.functor.obj (M.sheaf.over U) ≅ MU.sheaf :=
    Submission.AffineAcyclicity.overSheafEquivRestrict U M
  exact (Submission.AffineAcyclicity.sheafHCongr
      (eTwist ≪≫ eRestrict) degree).trans
    ((Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
      (Scheme.forgetToTop.mapIso e.symm) MU.sheaf degree).symm.trans
    ((Submission.AffineAcyclicity.sheafHCongr eOver degree).symm.trans
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        U (M.sheaf.over U) degree).symm))

noncomputable def twistCohomologyLocalizationPrincipalAddEquiv
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    (Localization.Away r ⊗[R] (twist R N d).sheaf.H degree) ≃+
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree := by
  let A := Localization.Away r
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  exact (twistCohomologyLocalization R N (Submonoid.powers r) A d degree).toAddEquiv.trans
    (localizationTwistOverCohomologyAddEquiv R N r d degree)


lemma twistBaseScalarHom_app (d : ℤ) (r : R)
    (U : (Opens (scheme R N))ᵒᵖ)
    (s : (twist R N d).presheaf.obj U) :
    ((twistBaseScalarHom R N d r).val.app U).hom s =
      twistSectionsBaseSmul R N d U r s :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistBaseScalarHom_toSheaf_eq_global (d : ℤ) (r : R) :
    (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
        (twistBaseScalarHom R N d r) =
      (Submission.sheafCohomologyGlobalScalarRingHom (twist R N d)
        (twistGlobalBaseSection R N r)).asHom := by
  apply Sheaf.hom_ext
  ext U s
  apply Subtype.ext
  funext x
  change r • s.1 x =
    (((scheme R N).presheaf.map
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op
        (twistGlobalBaseSection R N r)).1 x).val * s.1 x
  rw [Algebra.smul_def]
  congr 1
  exact (twistGlobalBaseSection_val R N r
    ((homOfLE (show U.unop ≤ ⊤ from le_top)) x)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma cechCochainEquiv_complexMap
    {P Q : (Opens (scheme R N))ᵒᵖ ⥤ AddCommGrpCat.{0}}
    (g : P ⟶ Q) (p : ℕ)
    (b : ((CategoryTheory.cechComplexFunctor (standardOpen R N)).obj P).X p)
    (x : Fin (p + 1) → Fin (N + 1)) :
    Submission.Cech.cechCochainEquiv (standardOpen R N) Q p
        (((CategoryTheory.cechComplexFunctor (standardOpen R N)).map g).f p b) x =
      g.app (op (Submission.Cech.cechIntersection (standardOpen R N) x))
        (Submission.Cech.cechCochainEquiv (standardOpen R N) P p b x) := by
  have h :
      ((CategoryTheory.cechComplexFunctor (standardOpen R N)).map g).f p ≫
          (Submission.Cech.cechXDegreeIso (standardOpen R N) Q p).hom ≫
          Limits.Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
            Q.obj (op (Submission.Cech.cechIntersection (standardOpen R N) y))) x =
        (Submission.Cech.cechXDegreeIso (standardOpen R N) P p).hom ≫
          Limits.Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
            P.obj (op (Submission.Cech.cechIntersection (standardOpen R N) y))) x ≫
          g.app (op (Submission.Cech.cechIntersection (standardOpen R N) x)) := by
    rw [← Category.assoc,
      Submission.Cech.cechXDegreeIso_naturality]
    have hpi := Limits.Pi.map_π
      (fun y : Fin (p + 1) → Fin (N + 1) =>
        g.app (op (Submission.Cech.cechIntersection (standardOpen R N) y))) x
    simpa only [Category.assoc] using congrArg
      (fun k => (Submission.Cech.cechXDegreeIso
        (standardOpen R N) P p).hom ≫ k) hpi
  have hb := ConcreteCategory.congr_hom h b
  rw [Submission.Cech.cechCochainEquiv_apply,
    Submission.Cech.cechCochainEquiv_apply]
  convert hb using 1 <;> simp only [CategoryTheory.comp_apply] <;> rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardCechLaurentDegreeAddEquiv_baseScalar (d : ℤ) (r : R)
    (p : ℕ) (b : (standardCechComplex R N (twist R N d)).X p) :
    standardCechLaurentDegreeAddEquiv R N d p
        ((Submission.Cech.complexMap (standardOpen R N)
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r))).f p b) =
      r • standardCechLaurentDegreeAddEquiv R N d p b := by
  ext x e
  let g := ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
    (twistBaseScalarHom R N d r)).hom
  change standardIntersectionSectionsAddEquiv R N d p x
      (Submission.Cech.cechCochainEquiv (standardOpen R N)
        ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).obj
          (twist R N d)).obj p
        (((CategoryTheory.cechComplexFunctor (standardOpen R N)).map g).f p b) x) e = _
  have hcech := cechCochainEquiv_complexMap R N g p b x
  rw [hcech]
  change standardIntersectionSectionsAddEquiv R N d p x
      (twistSectionsBaseSmul R N d _ r
        (Submission.Cech.cechCochainEquiv (standardOpen R N)
          (twist R N d).sheaf.obj p b x)) e = _
  rw [standardIntersectionSectionsAddEquiv_baseSmul]
  rfl

lemma twistCechLaurentDegreeAddEquiv_smul (d : ℤ) (r : R)
    (p : ℕ) (b : (twistCechComplex R N d).X p) :
    twistCechLaurentDegreeAddEquiv R N d p (r • b) =
      r • twistCechLaurentDegreeAddEquiv R N d p b := by
  change (twistCechXDegreeIso R N d p).hom.hom (r • b) = _
  exact (twistCechXDegreeIso R N d p).hom.hom.map_smul r b

noncomputable def twistCechScalarHom (d : ℤ) (r : R) :
    twistCechComplexAddCommGrp R N d ⟶
      twistCechComplexAddCommGrp R N d :=
  ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (r • 𝟙 (twistCechComplex R N d))

lemma twistCechScalarHom_f_laurent (d : ℤ) (r : R) (p : ℕ)
    (b : (twistCechComplexAddCommGrp R N d).X p) :
    twistCechLaurentDegreeAddEquiv R N d p
        ((twistCechScalarHom R N d r).f p b) =
      r • twistCechLaurentDegreeAddEquiv R N d p b := by
  let b' : (twistCechComplex R N d).X p := b
  have hb : (twistCechScalarHom R N d r).f p b =
      (r • b' : (twistCechComplex R N d).X p) := rfl
  rw [hb]
  exact twistCechLaurentDegreeAddEquiv_smul R N d r p b'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardTwistCechComplexIso_baseScalar (d : ℤ) (r : R) :
    Submission.Cech.complexMap (standardOpen R N)
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r)) ≫
        (standardTwistCechComplexIso R N d).hom =
      (standardTwistCechComplexIso R N d).hom ≫
        twistCechScalarHom R N d r := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro b
  apply (twistCechLaurentDegreeAddEquiv R N d p).injective
  change twistCechLaurentDegreeAddEquiv R N d p
      ((standardTwistCechComplexIso R N d).hom.f p
        ((Submission.Cech.complexMap (standardOpen R N)
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r))).f p b)) =
    twistCechLaurentDegreeAddEquiv R N d p
      ((twistCechScalarHom R N d r).f p
        ((standardTwistCechComplexIso R N d).hom.f p b))
  rw [show twistCechLaurentDegreeAddEquiv R N d p
      ((standardTwistCechComplexIso R N d).hom.f p
        ((Submission.Cech.complexMap (standardOpen R N)
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r))).f p b)) =
      standardCechLaurentDegreeAddEquiv R N d p
        ((Submission.Cech.complexMap (standardOpen R N)
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r))).f p b) by
        exact standardTwistCechXIso_hom_apply R N d p _]
  rw [standardCechLaurentDegreeAddEquiv_baseScalar]
  rw [show twistCechLaurentDegreeAddEquiv R N d p
      ((twistCechScalarHom R N d r).f p
        ((standardTwistCechComplexIso R N d).hom.f p b)) =
      r • twistCechLaurentDegreeAddEquiv R N d p
        ((standardTwistCechComplexIso R N d).hom.f p b) by
        rw [twistCechScalarHom_f_laurent]]
  have hb : twistCechLaurentDegreeAddEquiv R N d p
      ((standardTwistCechComplexIso R N d).hom.f p b) =
    standardCechLaurentDegreeAddEquiv R N d p b := by
    exact standardTwistCechXIso_hom_apply R N d p b
  rw [hb]

set_option backward.isDefEq.respectTransparency false in
lemma twistCech_homologyMap_smul (d : ℤ) (r : R) (degree : ℕ) :
    HomologicalComplex.homologyMap
        (r • 𝟙 (twistCechComplex R N d)) degree =
      r • 𝟙 ((twistCechComplex R N d).homology degree) := by
  change ShortComplex.homologyMap
      (((HomologicalComplex.shortComplexFunctor (ModuleCat R)
        (ComplexShape.up ℕ) degree).map) (r • 𝟙 (twistCechComplex R N d))) =
    r • 𝟙 ((twistCechComplex R N d).sc degree).homology
  have hsc :
      ((HomologicalComplex.shortComplexFunctor (ModuleCat R)
        (ComplexShape.up ℕ) degree).map) (r • 𝟙 (twistCechComplex R N d)) =
      r • ((HomologicalComplex.shortComplexFunctor (ModuleCat R)
        (ComplexShape.up ℕ) degree).map) (𝟙 (twistCechComplex R N d)) := by
    ext <;> rfl
  rw [hsc, ShortComplex.homologyMap_smul]
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechMapHomologyIso_inv_smul (d : ℤ) (r : R) (degree : ℕ)
    (x : (twistCechComplex R N d).homology degree) :
    HomologicalComplex.homologyMap (twistCechScalarHom R N d r) degree
        (ConcreteCategory.hom (((twistCechComplex R N d).sc degree).mapHomologyIso
          (forget₂ (ModuleCat R) AddCommGrpCat)).inv x) =
      ConcreteCategory.hom (((twistCechComplex R N d).sc degree).mapHomologyIso
          (forget₂ (ModuleCat R) AddCommGrpCat)).inv (r • x) := by
  let K := twistCechComplex R N d
  let F := forget₂ (ModuleCat R) AddCommGrpCat
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat R)
    (ComplexShape.up ℕ) degree).map (r • 𝟙 K)
  have hnat := ShortComplex.mapHomologyIso_inv_naturality φ F
  have hx := ConcreteCategory.congr_hom hnat x
  have hhom := twistCech_homologyMap_smul R N d r degree
  have hleft : F.map (ShortComplex.homologyMap φ) =
      F.map (r • 𝟙 (K.homology degree)) := by
    change F.map (HomologicalComplex.homologyMap (r • 𝟙 K) degree) = _
    rw [hhom]
  have hright :
      ShortComplex.homologyMap (F.mapShortComplex.map φ) =
        HomologicalComplex.homologyMap (twistCechScalarHom R N d r) degree := by
    rfl
  rw [hleft, hright] at hx
  exact hx.symm

lemma standardTwistCechComplexIso_inv_baseScalar (d : ℤ) (r : R) :
    twistCechScalarHom R N d r ≫
        (standardTwistCechComplexIso R N d).inv =
      (standardTwistCechComplexIso R N d).inv ≫
        Submission.Cech.complexMap (standardOpen R N)
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r)) := by
  let E := standardTwistCechComplexIso R N d
  let b := Submission.Cech.complexMap (standardOpen R N)
    ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
      (twistBaseScalarHom R N d r))
  let s := twistCechScalarHom R N d r
  have h : b ≫ E.hom = E.hom ≫ s :=
    standardTwistCechComplexIso_baseScalar R N d r
  change s ≫ E.inv = E.inv ≫ b
  rw [← cancel_mono E.hom]
  calc
    (s ≫ E.inv) ≫ E.hom = s := by simp
    _ = (E.inv ≫ E.hom) ≫ s := by simp
    _ = E.inv ≫ (E.hom ≫ s) := by rw [Category.assoc]
    _ = E.inv ≫ (b ≫ E.hom) := by rw [← h]
    _ = (E.inv ≫ b) ≫ E.hom := by rw [Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma standardTwistCechHomologyIso_inv_baseScalar (d : ℤ) (r : R)
    (degree : ℕ) (x : (twistCechComplexAddCommGrp R N d).homology degree) :
    ConcreteCategory.hom
        (HomologicalComplex.homologyMapIso
          (standardTwistCechComplexIso R N d) degree).inv
        (HomologicalComplex.homologyMap (twistCechScalarHom R N d r) degree x) =
      HomologicalComplex.homologyMap
        (Submission.Cech.complexMap (standardOpen R N)
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r))) degree
        (ConcreteCategory.hom
          (HomologicalComplex.homologyMapIso
            (standardTwistCechComplexIso R N d) degree).inv x) := by
  have h := congrArg (fun k => HomologicalComplex.homologyMap k degree)
    (standardTwistCechComplexIso_inv_baseScalar R N d r)
  rw [HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at h
  have hx := ConcreteCategory.congr_hom h x
  exact hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistCohomologyAddEquiv_baseScalar
    [IsLocallyNoetherian (scheme R N)] (d : ℤ) (degree : ℕ) (r : R)
    (x : (twistCechComplex R N d).homology degree) :
    twistCohomologyAddEquiv R N d degree (r • x) =
      Sheaf.H.map
        ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
          (twistBaseScalarHom R N d r)) degree
        (twistCohomologyAddEquiv R N d degree x) := by
  let F := forget₂ (ModuleCat R) AddCommGrpCat
  let E₁ := ((((twistCechComplex R N d).sc degree).mapHomologyIso F).symm
    ).addCommGroupIsoToAddEquiv
  let E₂ := ((HomologicalComplex.homologyMapIso
    (standardTwistCechComplexIso R N d) degree).symm.addCommGroupIsoToAddEquiv)
  let E₃ := standardCechAddEquivSheafH R N (twist R N d) degree
  have h₁ : HomologicalComplex.homologyMap
      (twistCechScalarHom R N d r) degree (E₁ x) = E₁ (r • x) := by
    exact twistCechMapHomologyIso_inv_smul R N d r degree x
  have h₂ (y : (twistCechComplexAddCommGrp R N d).homology degree) :
      E₂ (HomologicalComplex.homologyMap
        (twistCechScalarHom R N d r) degree y) =
        HomologicalComplex.homologyMap
          (Submission.Cech.complexMap (standardOpen R N)
            ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
              (twistBaseScalarHom R N d r))) degree (E₂ y) := by
    exact standardTwistCechHomologyIso_inv_baseScalar R N d r degree y
  change E₃ (E₂ (E₁ (r • x))) = _
  calc
    E₃ (E₂ (E₁ (r • x))) =
        E₃ (E₂ (HomologicalComplex.homologyMap
          (twistCechScalarHom R N d r) degree (E₁ x))) := by
      rw [h₁]
    _ = E₃ (HomologicalComplex.homologyMap
        (Submission.Cech.complexMap (standardOpen R N)
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r))) degree (E₂ (E₁ x))) := by
      rw [h₂]
    _ = Sheaf.H.map
        ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
          (twistBaseScalarHom R N d r)) degree (E₃ (E₂ (E₁ x))) := by
      exact Submission.Cech.addEquivSheafH_naturality
        (twistBaseScalarHom R N d r) (standardOpen R N)
        (iSup_standardOpen R N) (standardIntersectionsAffine R N)
        degree (E₂ (E₁ x))

theorem twistCohomology_smul_eq_globalMap
    [IsLocallyNoetherian (scheme R N)] (d : ℤ) (degree : ℕ)
    (r : R) (x : (twist R N d).sheaf.H degree) :
    letI := twistCohomologyModule R N d degree
    r • x = Sheaf.H.map
      ((Submission.sheafCohomologyGlobalScalarRingHom (twist R N d)
        (twistGlobalBaseSection R N r)).asHom) degree x := by
  letI := twistCohomologyModule R N d degree
  let E := twistCohomologyAddEquiv R N d degree
  change E (r • E.symm x) = _
  rw [twistCohomologyAddEquiv_baseScalar]
  rw [twistBaseScalarHom_toSheaf_eq_global]
  rw [E.apply_symm_apply]

noncomputable def twistTopCohomologyAddEquiv (d : ℤ) (degree : ℕ) :
    (twist R N d).sheaf.H degree ≃+
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))).H degree :=
  let hTop : toSpec R N ⁻¹ᵁ
      (⊤ : (Spec (CommRingCat.of R)).Opens) = (⊤ : (scheme R N).Opens) := by
    simp
  let P := Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (scheme R N)) degree
  (Submission.SheafCohomology.hPrimeTopAddEquivH
      (twist R N d).sheaf degree isTerminalTop).symm |>.trans
    (((P.obj (twist R N d).sheaf).mapIso (eqToIso hTop).op
      ).addCommGroupIsoToAddEquiv) |>.trans
    (Submission.SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology (scheme R N))
      (twist R N d).sheaf degree
      (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistLocalScalarRingHom_top (d : ℤ) (r : R) :
    (Submission.HigherDirectImage.localScalarRingHom
        (toSpec R N) (twist R N d) ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).asHom =
      ((Opens.grothendieckTopology (scheme R N)).overPullback
        AddCommGrpCat (toSpec R N ⁻¹ᵁ
          (⊤ : (Spec (CommRingCat.of R)).Opens))).map
        ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
          (twistBaseScalarHom R N d r)) := by
  have hf : (toSpec R N).appLE ⊤
      (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) le_rfl
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      twistGlobalBaseSection R N r := by
    rw [(toSpec R N).appLE_eq_app]
    exact toSpec_appTop R N r
  apply Sheaf.hom_ext
  ext W s
  apply Subtype.ext
  funext x
  change (((scheme R N).presheaf.map W.unop.hom.op
      ((toSpec R N).appLE ⊤
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) le_rfl
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))).1 x).val * s.1 x =
    r • s.1 x
  rw [hf, Algebra.smul_def]
  congr 1
  exact twistGlobalBaseSection_val R N r (W.unop.hom x)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
lemma twistTopCohomologyAddEquiv_baseScalar (d : ℤ) (degree : ℕ)
    (r : R) (x : (twist R N d).sheaf.H degree) :
    twistTopCohomologyAddEquiv R N d degree
        (Sheaf.H.map
          ((SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
            (twistBaseScalarHom R N d r)) degree x) =
      Sheaf.H.map
        ((Submission.HigherDirectImage.localScalarRingHom
          (toSpec R N) (twist R N d) ⊤
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).asHom) degree
        (twistTopCohomologyAddEquiv R N d degree x) := by
  let hTop : toSpec R N ⁻¹ᵁ
      (⊤ : (Spec (CommRingCat.of R)).Opens) = (⊤ : (scheme R N).Opens) := by
    simp
  let P := Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology (scheme R N)) degree
  let g := (SheafOfModules.toSheaf (scheme R N).ringCatSheaf).map
    (twistBaseScalarHom R N d r)
  let Etop := Submission.SheafCohomology.hPrimeTopAddEquivH
    (twist R N d).sheaf degree isTerminalTop
  let Eres := ((P.obj (twist R N d).sheaf).mapIso
    (eqToIso hTop).op).addCommGroupIsoToAddEquiv
  let Eover := Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N))
    (twist R N d).sheaf degree
    (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))
  change Eover (Eres (Etop.symm (Sheaf.H.map g degree x))) =
    Sheaf.H.map
      ((Submission.HigherDirectImage.localScalarRingHom
        (toSpec R N) (twist R N d) ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).asHom) degree
      (Eover (Eres (Etop.symm x)))
  have htop := Submission.SheafCohomology.hPrimeTopAddEquivH_naturality
    g degree isTerminalTop (Etop.symm x)
  change Etop (((P.map g).app (.op ⊤)) (Etop.symm x)) =
    Sheaf.H.map g degree (Etop (Etop.symm x)) at htop
  rw [Etop.apply_symm_apply] at htop
  have htop' : Etop.symm (Sheaf.H.map g degree x) =
      ((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology (scheme R N)) degree).map g).app (.op ⊤)
        (Etop.symm x) := by
    apply Etop.injective
    rw [Etop.apply_symm_apply]
    exact htop.symm
  have hres : Eres
      (((P.map g).app (.op ⊤)) (Etop.symm x)) =
      ((P.map g).app (.op (toSpec R N ⁻¹ᵁ
        (⊤ : (Spec (CommRingCat.of R)).Opens))))
        (Eres (Etop.symm x)) := by
    have hn := (P.map g).naturality (eqToIso hTop).op.hom
    exact (ConcreteCategory.congr_hom hn (Etop.symm x)).symm
  rw [htop', hres]
  rw [Submission.SheafCohomology.hPrimeAddEquivOver_naturality]
  rw [twistLocalScalarRingHom_top]

noncomputable abbrev twistTopLocalCohomologyModule
    (d : ℤ) (degree : ℕ) :
    Module R (((twist R N d).sheaf.over
      (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))).H degree) := by
  letI := Submission.HigherDirectImage.localCohomologyModule
    (toSpec R N) (twist R N d) degree ⊤
  exact Module.compHom _ (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

set_option maxHeartbeats 5000000 in
theorem twistTopCohomologyAddEquiv_smul
    [IsLocallyNoetherian (scheme R N)] (d : ℤ) (degree : ℕ)
    (r : R) (x : (twist R N d).sheaf.H degree) :
    letI := twistCohomologyModule R N d degree
    letI := twistTopLocalCohomologyModule R N d degree
    twistTopCohomologyAddEquiv R N d degree (r • x) =
      r • twistTopCohomologyAddEquiv R N d degree x := by
  letI := twistCohomologyModule R N d degree
  letI := twistTopLocalCohomologyModule R N d degree
  rw [twistCohomology_smul_eq_globalMap]
  rw [← twistBaseScalarHom_toSheaf_eq_global]
  rw [twistTopCohomologyAddEquiv_baseScalar]
  exact (Submission.HigherDirectImage.localCohomology_smul_eq_map
    (toSpec R N) (twist R N d) degree ⊤
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
    (twistTopCohomologyAddEquiv R N d degree x)).symm

noncomputable def twistTopCohomologyLinearEquiv
    [IsLocallyNoetherian (scheme R N)] (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    letI := twistTopLocalCohomologyModule R N d degree
    (twist R N d).sheaf.H degree ≃ₗ[R]
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))).H degree := by
  letI := twistCohomologyModule R N d degree
  letI := twistTopLocalCohomologyModule R N d degree
  exact (twistTopCohomologyAddEquiv R N d degree).toLinearEquiv
    (twistTopCohomologyAddEquiv_smul R N d degree)

noncomputable def twistCohomologyLocalizationTop [IsNoetherianRing R]
    (S : Submonoid R) (A : Type) [CommRing A] [Algebra R A]
    [IsLocalization S A] (d : ℤ) (degree : ℕ) :
    letI : IsNoetherianRing A :=
      IsLocalization.isNoetherianRing S A (by infer_instance)
    letI := twistCohomologyModule R N d degree
    letI := twistCohomologyModule A N d degree
    letI := twistTopLocalCohomologyModule A N d degree
    (A ⊗[R] (twist R N d).sheaf.H degree) ≃ₗ[A]
      ((twist A N d).sheaf.over
        (toSpec A N ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens))).H degree := by
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing S A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  letI := twistTopLocalCohomologyModule A N d degree
  exact (twistCohomologyLocalization R N S A d degree).trans
    (twistTopCohomologyLinearEquiv A N d degree)

theorem twistCohomologyLocalizationTop_smul_eq_localScalar
    [IsNoetherianRing R]
    (S : Submonoid R) (A : Type) [CommRing A] [Algebra R A]
    [IsLocalization S A] (d : ℤ) (degree : ℕ) :
    letI : IsNoetherianRing A :=
      IsLocalization.isNoetherianRing S A (by infer_instance)
    letI := twistCohomologyModule R N d degree
    letI := twistCohomologyModule A N d degree
    letI := twistTopLocalCohomologyModule A N d degree
    ∀ (a : A) (x : A ⊗[R] (twist R N d).sheaf.H degree),
      twistCohomologyLocalizationTop R N S A d degree (a • x) =
      Sheaf.H.map
        ((Submission.HigherDirectImage.localScalarRingHom
          (toSpec A N) (twist A N d) ⊤
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)).asHom) degree
        (twistCohomologyLocalizationTop R N S A d degree x) := by
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing S A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  letI := Submission.HigherDirectImage.localCohomologyModule
    (toSpec A N) (twist A N d) degree ⊤
  letI := twistTopLocalCohomologyModule A N d degree
  intro a x
  rw [(twistCohomologyLocalizationTop R N S A d degree).map_smul]
  exact Submission.HigherDirectImage.localCohomology_smul_eq_map
    (toSpec A N) (twist A N d) degree ⊤
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
    (twistCohomologyLocalizationTop R N S A d degree x)

noncomputable abbrev twistLocalCohomologyModule
    (d : ℤ) (degree : ℕ) (U : (Spec (CommRingCat.of R)).Opens) :
    Module Γ(Spec (CommRingCat.of R), U)
      (((twist R N d).sheaf.over (toSpec R N ⁻¹ᵁ U)).H degree) :=
  Submission.HigherDirectImage.localCohomologyModule
    (toSpec R N) (twist R N d) degree U

noncomputable abbrev twistPrincipalOpenCohomologyModule
    (r : R) (d : ℤ) (degree : ℕ) :
    Module (Localization.Away r)
      (((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree) := by
  letI := twistLocalCohomologyModule R N d degree (basePrincipalOpen R r)
  exact Module.compHom
    (((twist R N d).sheaf.over
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree)
        (basePrincipalOpenSectionsRingHom R r)

theorem twistPrincipalOpenCohomology_smul_eq_map
    (r : R) (d : ℤ) (degree : ℕ) (a : Localization.Away r)
    (x : ((twist R N d).sheaf.over
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree) :
    letI := twistPrincipalOpenCohomologyModule R N r d degree
    a • x = Sheaf.H.map
      ((Submission.HigherDirectImage.localScalarRingHom
        (toSpec R N) (twist R N d) (basePrincipalOpen R r)
          (basePrincipalOpenSectionsRingHom R r a)).asHom) degree x := by
  letI := twistLocalCohomologyModule R N d degree (basePrincipalOpen R r)
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  exact Submission.HigherDirectImage.localCohomology_smul_eq_map
    (toSpec R N) (twist R N d) degree (basePrincipalOpen R r)
      (basePrincipalOpenSectionsRingHom R r a) x

theorem twistLocalCohomology_smul_eq_map
    (d : ℤ) (degree : ℕ) (U : (Spec (CommRingCat.of R)).Opens)
    (r : Γ(Spec (CommRingCat.of R), U))
    (x : ((twist R N d).sheaf.over (toSpec R N ⁻¹ᵁ U)).H degree) :
    letI := twistLocalCohomologyModule R N d degree U
    r • x = Sheaf.H.map
      ((Submission.HigherDirectImage.localScalarRingHom
        (toSpec R N) (twist R N d) U r).asHom) degree x :=
  Submission.HigherDirectImage.localCohomology_smul_eq_map
    (toSpec R N) (twist R N d) degree U r x

noncomputable def moduleGlobalScalarHom {X : Scheme.{0}} (M : X.Modules)
    (t : Γ(X, ⊤)) : M ⟶ M where
  val :=
    { app := fun U => by
        letI : Module (X.presheaf.obj U) (M.presheaf.obj U) :=
          (M.val.obj U).isModule
        exact ModuleCat.ofHom
          ((LinearMap.lsmul (X.presheaf.obj U) (M.presheaf.obj U))
            (X.presheaf.map
              (homOfLE (show U.unop ≤ ⊤ from le_top)).op t))
      naturality := by
        intro U V f
        ext x
        change ((M.smul (X.presheaf.map
            (homOfLE (show V.unop ≤ ⊤ from le_top)).op t)).asHom).hom
              (M.presheaf.map f x) =
          M.presheaf.map f
            (((M.smul (X.presheaf.map
              (homOfLE (show U.unop ≤ ⊤ from le_top)).op t)).asHom).hom x)
        have hb : X.presheaf.map f
            (X.presheaf.map
              (homOfLE (show U.unop ≤ ⊤ from le_top)).op t) =
            X.presheaf.map
              (homOfLE (show V.unop ≤ ⊤ from le_top)).op t := by
          rw [← X.presheaf.map_comp_apply]
          congr 2
        rw [← hb]
        have h := ConcreteCategory.congr_hom
          (M.map_comp_smul f.unop
            (X.presheaf.map
              (homOfLE (show U.unop ≤ ⊤ from le_top)).op t)) x
        simpa only [CategoryTheory.comp_apply, Opposite.unop_op, Opposite.op_unop, Quiver.Hom.unop_op, Quiver.Hom.op_unop] using h.symm
    }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma moduleGlobalScalarHom_toSheaf {X : Scheme.{0}} (M : X.Modules)
    (t : Γ(X, ⊤)) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map
        (moduleGlobalScalarHom M t) =
      (Submission.sheafCohomologyGlobalScalarRingHom M t).asHom := by
  change (SheafOfModules.toSheaf X.ringCatSheaf).map
      (moduleGlobalScalarHom M t) =
    (SheafOfModules.toSheaf X.ringCatSheaf).map
      (moduleGlobalScalarHom M t)
  rfl


lemma moduleGlobalScalarHom_naturality {X : Scheme.{0}} {M N : X.Modules}
    (g : M ⟶ N) (t : Γ(X, ⊤)) :
    moduleGlobalScalarHom M t ≫ g = g ≫ moduleGlobalScalarHom N t := by
  ext V x
  change (g.val.app (.op V)).hom
      ((X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op t) • x) =
    (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op t) •
      (g.val.app (.op V)).hom x
  exact (g.val.app (.op V)).hom.map_smul _ x

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma moduleGlobalScalarHom_restrictIso {S T : Scheme.{0}} (H : S ≅ T)
    (M : S.Modules) (t : Γ(S, ⊤)) :
    moduleGlobalScalarHom (M.restrict H.inv) (H.inv.appTop t) =
      (Scheme.Modules.restrictFunctor H.inv).map
        (moduleGlobalScalarHom M t) := by
  ext V x
  change (T.presheaf.map
      (homOfLE (show V ≤ (⊤ : T.Opens) from le_top)).op
      (H.inv.appTop t)) • x =
    (((Scheme.Modules.restrictFunctor H.inv).map
      (moduleGlobalScalarHom M t)).val.app (.op V)).hom x
  apply (ConcreteCategory.bijective_of_isIso
    (M.restrictAppIso H.inv V).hom).1
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
  dsimp [moduleGlobalScalarHom]
  change (H.inv.appIso V).inv
      (T.presheaf.map
        (homOfLE (show V ≤ (⊤ : T.Opens) from le_top)).op
        (H.inv.appTop t)) •
        (M.restrictAppIso H.inv V).hom x =
    (S.presheaf.map
      (homOfLE (show H.inv ''ᵁ V ≤ (⊤ : S.Opens) from le_top)).op t) •
        (M.restrictAppIso H.inv V).hom x
  congr 1
  have hres := Scheme.Hom.appLE_map H.inv
    (e := le_rfl)
    (i := (homOfLE (show V ≤ H.inv ⁻¹ᵁ (⊤ : S.Opens) by simp)).op)
  have hres' : H.inv.appLE ⊤ V le_top t =
      T.presheaf.map
        (homOfLE (show V ≤ (⊤ : T.Opens) from le_top)).op
        (H.inv.appTop t) := by
    change H.inv.appLE ⊤ V le_top t =
      T.presheaf.map
        (homOfLE (show V ≤ (⊤ : T.Opens) from le_top)).op
        (H.inv.app ⊤ t)
    have h := ConcreteCategory.congr_hom hres t
    rw [H.inv.appLE_eq_app] at h
    change T.presheaf.map
        (homOfLE (show V ≤ (⊤ : T.Opens) from le_top)).op
        (H.inv.app ⊤ t) = H.inv.appLE ⊤ V le_top t at h
    exact h.symm
  rw [← hres']
  exact ConcreteCategory.congr_hom
    (H.inv.appLE_appIso_inv (U := (⊤ : S.Opens)) (V := V) le_top) t

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma restrictIsoTopSheafEquiv_naturality {S T : Scheme.{0}} (H : S ≅ T)
    {M N : S.Modules} (g : M ⟶ N) :
    (SheafOfModules.toSheaf T.ringCatSheaf).map
        ((Scheme.Modules.restrictFunctor H.inv).map g) ≫
      (Submission.AffineAcyclicity.restrictIsoTopSheafEquiv H N).hom =
    (Submission.AffineAcyclicity.restrictIsoTopSheafEquiv H M).hom ≫
      (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso H)).functor.map
          ((SheafOfModules.toSheaf S.ringCatSheaf).map g) := by
  let eM := Submission.AffineAcyclicity.restrictIsoTopSheafEquiv H M
  let eN := Submission.AffineAcyclicity.restrictIsoTopSheafEquiv H N
  let gr := (SheafOfModules.toSheaf T.ringCatSheaf).map
    ((Scheme.Modules.restrictFunctor H.inv).map g)
  let gt := (Submission.AffineAcyclicity.topSheafEquiv
    (Scheme.forgetToTop.mapIso H)).functor.map
      ((SheafOfModules.toSheaf S.ringCatSheaf).map g)
  apply Sheaf.hom_ext
  ext V x
  change (eN.hom.hom.app V).hom ((gr.hom.app V).hom x) =
    (gt.hom.app V).hom ((eM.hom.hom.app V).hom x)
  dsimp [eM, eN, gr, gt, Submission.AffineAcyclicity.restrictIsoTopSheafEquiv]
  rw [Submission.AffineAcyclicity.topSheafEquiv_map_app]
  let k := (eqToHom (Scheme.Hom.inv_image H V.unop).symm).op
  have hn := g.val.naturality k
  exact ConcreteCategory.congr_hom hn.symm x
set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma overSheafEquivRestrict_scalar {X : Scheme.{0}} (U : X.Opens)
    (M : X.Modules) (t : Γ(X,U)) :
    let MU := M.restrict U.ι
    let eOver : U.sheafEquivOver.functor.obj (M.sheaf.over U) ≅ MU.sheaf :=
      Submission.AffineAcyclicity.overSheafEquivRestrict U M
    U.sheafEquivOver.functor.map
        ((Submission.HigherDirectImage.overGlobalScalarRingHom M U t).asHom) ≫ eOver.hom =
      eOver.hom ≫ (Submission.sheafCohomologyGlobalScalarRingHom MU (U.topIso.inv t)).asHom := by
  dsimp only
  rw [← moduleGlobalScalarHom_toSheaf]
  let eM := (Scheme.Modules.overFunctorEquiv U).app M
  let eOver := Submission.AffineAcyclicity.overSheafEquivRestrict U M
  let gOver := U.sheafEquivOver.functor.map
    ((Submission.HigherDirectImage.overGlobalScalarRingHom M U t).asHom)
  let gRestrict := (SheafOfModules.toSheaf (U : Scheme).ringCatSheaf).map
    (moduleGlobalScalarHom (M.restrict U.ι) (U.topIso.inv t))
  apply Sheaf.hom_ext
  ext V x
  let MO := ((SheafOfModules.overFunctor X.ringCatSheaf U ⋙
    (Scheme.Modules.overEquiv U).functor).obj M)
  letI : Module Γ((U : Scheme), V.unop)
      (((U.sheafEquivOver.functor.obj (M.sheaf.over U)).obj.obj V)) :=
    (MO.val.obj V).isModule
  letI : Module Γ((U : Scheme), V.unop)
      (((SheafOfModules.toSheaf (U : Scheme).ringCatSheaf).obj
        (M.restrict U.ι)).obj.obj V) :=
    ((M.restrict U.ι).val.obj V).isModule
  let b : Γ((U : Scheme), V.unop) := (U : Scheme).presheaf.map
    (homOfLE (show V.unop ≤ ⊤ from le_top)).op (U.topIso.inv t)
  have h := (eM.hom.val.app V).hom.map_smul b x
  change (eOver.hom.hom.app V).hom ((gOver.hom.app V).hom x) =
    (gRestrict.hom.app V).hom ((eOver.hom.hom.app V).hom x)
  have he (y) : (eOver.hom.hom.app V).hom y =
      (eM.hom.val.app V).hom y := by
    rfl
  have hl : (gOver.hom.app V).hom x = b • x := by
    dsimp [gOver, Submission.HigherDirectImage.overGlobalScalarRingHom]
    let W := (Opens.overEquivalence U).inverse.obj V.unop
    have hb : X.presheaf.map W.hom.op t = b := by
      dsimp [W, b, Scheme.Opens.topIso]
      rw [← CategoryTheory.comp_apply]
      rw [← X.presheaf.map_comp]
      congr 2
    rw [hb]
    rfl
  have hr (y) : (gRestrict.hom.app V).hom y = b • y := by
    dsimp [gRestrict, moduleGlobalScalarHom]
    rfl
  rw [he, hl, hr, he]
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma moduleIsoSheaf_scalar {X : Scheme.{0}} {M N : X.Modules}
    (e : M ≅ N) (t : Γ(X, ⊤)) :
    (Submission.sheafCohomologyGlobalScalarRingHom M t).asHom ≫
        (SheafOfModules.toSheaf X.ringCatSheaf).map e.hom =
      (SheafOfModules.toSheaf X.ringCatSheaf).map e.hom ≫
        (Submission.sheafCohomologyGlobalScalarRingHom N t).asHom := by
  rw [← moduleGlobalScalarHom_toSheaf, ← moduleGlobalScalarHom_toSheaf]
  rw [← (SheafOfModules.toSheaf X.ringCatSheaf).map_comp]
  rw [moduleGlobalScalarHom_naturality]
  rw [(SheafOfModules.toSheaf X.ringCatSheaf).map_comp]

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma restrictIsoTopSheafEquiv_scalar {S T : Scheme.{0}} (H : S ≅ T)
    (M : S.Modules) (t : Γ(S, ⊤)) :
    let e := Submission.AffineAcyclicity.restrictIsoTopSheafEquiv H M
    let gSource := (Submission.sheafCohomologyGlobalScalarRingHom
      (M.restrict H.inv) (H.inv.appTop t)).asHom
    let gTarget := (Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso H)).functor.map
        ((Submission.sheafCohomologyGlobalScalarRingHom M t).asHom)
    gSource ≫ e.hom = e.hom ≫ gTarget := by
  dsimp only
  rw [← moduleGlobalScalarHom_toSheaf]
  rw [moduleGlobalScalarHom_restrictIso]
  rw [restrictIsoTopSheafEquiv_naturality]
  rw [← moduleGlobalScalarHom_toSheaf]

variable (R : Type) [CommRing R] (N : ℕ)

lemma basePrincipalOpenSectionsRingHom_algebraMap (r a : R) :
    basePrincipalOpenSectionsRingHom R r
        (algebraMap R (Localization.Away r) a) =
      (Spec (CommRingCat.of R)).presheaf.map
        (homOfLE ((Spec (CommRingCat.of R)).basicOpen_le
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))).op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) := by
  let X := Spec (CommRingCat.of R)
  let s := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r
  let g : R →+* Γ(X, X.basicOpen s) :=
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
  have hg : IsUnit (g r) := by
    change IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s)
    exact X.toRingedSpace.isUnit_res_basicOpen s
  exact IsLocalization.Away.lift_eq r hg a

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationProjIsoPrincipalOpen_appTop_restrict (r : R) (s : Γ(scheme R N, ⊤)) :
    let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
    let e := localizationProjIsoPrincipalOpen R N r
    let j := localizationProjMap R N r
    e.hom.appTop
        (U.topIso.inv ((scheme R N).presheaf.map
          (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op s)) =
      j.appTop s := by
  dsimp only
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let j := localizationProjMap R N r
  have hι : U.topIso.inv ((scheme R N).presheaf.map
      (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op s) =
      U.ι.appTop s := by
    rfl
  rw [hι]
  rw [← CategoryTheory.comp_apply]
  rw [← Scheme.Hom.comp_appTop]
  have hfac : e.hom ≫ U.ι = j := localizationProjIsoPrincipalOpen_hom_ι R N r
  have happ := Scheme.Hom.congr_app hfac (⊤ : (scheme R N).Opens)
  have ha := ConcreteCategory.congr_hom happ s
  simpa using ha

noncomputable def localizationPrincipalScalarPullbackRingHom (r : R) :
    Localization.Away r →+* Γ(scheme (Localization.Away r) N, ⊤) := by
  let D := basePrincipalOpen R r
  let U := toSpec R N ⁻¹ᵁ D
  let e := localizationProjIsoPrincipalOpen R N r
  exact (e.hom.appTop).hom.comp U.topIso.inv.hom |>.comp
    ((toSpec R N).appLE D U le_rfl).hom |>.comp
      (basePrincipalOpenSectionsRingHom R r)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationPrincipalScalarPullbackRingHom_algebraMap (r a : R) :
    localizationPrincipalScalarPullbackRingHom R N r (algebraMap R (Localization.Away r) a) =
      twistGlobalBaseSection (Localization.Away r) N
        (algebraMap R (Localization.Away r) a) := by
  rw [localizationPrincipalScalarPullbackRingHom]
  change (localizationProjIsoPrincipalOpen R N r).hom.appTop
      ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).topIso.inv
        ((toSpec R N).appLE (basePrincipalOpen R r)
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) le_rfl
          (basePrincipalOpenSectionsRingHom R r
            (algebraMap R (Localization.Away r) a)))) = _
  rw [basePrincipalOpenSectionsRingHom_algebraMap]
  let D := basePrincipalOpen R r
  let U := toSpec R N ⁻¹ᵁ D
  let s := (Scheme.ΓSpecIso (CommRingCat.of R)).inv a
  have hbase := Scheme.Hom.map_appLE (toSpec R N)
    (e := le_rfl)
    (i := (homOfLE ((Spec (CommRingCat.of R)).basicOpen_le
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))).op)
  have hbase' :
      (toSpec R N).appLE D U le_rfl
          ((Spec (CommRingCat.of R)).presheaf.map
            (homOfLE ((Spec (CommRingCat.of R)).basicOpen_le
              ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))).op s) =
        (toSpec R N).appLE ⊤ U le_top s := by
    simpa only [CategoryTheory.comp_apply] using
      ConcreteCategory.congr_hom hbase s
  have hrestrict := Scheme.Hom.appLE_map (toSpec R N)
    (e := le_rfl)
    (i := (homOfLE (show U ≤ toSpec R N ⁻¹ᵁ
      (⊤ : (Spec (CommRingCat.of R)).Opens) by simp)).op)
  have hrestrict' :
      (toSpec R N).appLE ⊤ U le_top s =
        (scheme R N).presheaf.map
          (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op
          ((toSpec R N).appTop s) := by
    change (toSpec R N).appLE ⊤ U le_top s =
      (scheme R N).presheaf.map
        (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op
        ((toSpec R N).app ⊤ s)
    have h := ConcreteCategory.congr_hom hrestrict s
    rw [(toSpec R N).appLE_eq_app] at h
    change (scheme R N).presheaf.map
        (homOfLE (show U ≤ (⊤ : (scheme R N).Opens) from le_top)).op
        ((toSpec R N).app ⊤ s) =
      (toSpec R N).appLE ⊤ U le_top s at h
    exact h.symm
  rw [hbase', hrestrict']
  rw [localizationProjIsoPrincipalOpen_appTop_restrict]
  rw [toSpec_appTop]
  exact localizationProjMap_appTop_base R N r a

lemma localizationPrincipalScalarPullbackRingHom_eq_twistGlobalBaseRingHom (r : R) :
    localizationPrincipalScalarPullbackRingHom R N r = twistGlobalBaseRingHom (Localization.Away r) N := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  ext a
  exact localizationPrincipalScalarPullbackRingHom_algebraMap R N r a


set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationTwistOverCohomologyAddEquiv_scalar
    (r : R) (d : ℤ) (degree : ℕ) (a : Localization.Away r)
    (x : (twist (Localization.Away r) N d).sheaf.H degree) :
    localizationTwistOverCohomologyAddEquiv R N r d degree
        (Sheaf.H.map
          ((Submission.sheafCohomologyGlobalScalarRingHom
            (twist (Localization.Away r) N d)
            (twistGlobalBaseSection (Localization.Away r) N a)).asHom) degree x) =
      Sheaf.H.map
        ((Submission.HigherDirectImage.localScalarRingHom
          (toSpec R N) (twist R N d) (basePrincipalOpen R r)
          (basePrincipalOpenSectionsRingHom R r a)).asHom) degree
        (localizationTwistOverCohomologyAddEquiv R N r d degree x) := by
  let A := Localization.Away r
  let D := basePrincipalOpen R r
  let U := toSpec R N ⁻¹ᵁ D
  let e := localizationProjIsoPrincipalOpen R N r
  let M := twist R N d
  let MU := M.restrict U.ι
  let t : Γ(scheme R N, U) := (toSpec R N).appLE D U le_rfl
    (basePrincipalOpenSectionsRingHom R r a)
  let tU : Γ((U : Scheme), ⊤) := U.topIso.inv t
  let sA : Γ(scheme A N, ⊤) := e.hom.appTop tU
  let eModule : twist A N d ≅ MU.restrict e.hom :=
    (localizationTwistIso R N r d).symm ≪≫
      localizationTwistRestrictIso R N r d
  let eTwist : (twist A N d).sheaf ≅ (MU.restrict e.hom).sheaf :=
    (SheafOfModules.toSheaf (scheme A N).ringCatSheaf).mapIso eModule
  let H := Scheme.forgetToTop.mapIso e.symm
  let eRestrict : (MU.restrict e.hom).sheaf ≅
      (Submission.AffineAcyclicity.topSheafEquiv H).functor.obj MU.sheaf :=
    Submission.AffineAcyclicity.restrictIsoTopSheafEquiv e.symm MU
  let eOver : U.sheafEquivOver.functor.obj (M.sheaf.over U) ≅ MU.sheaf :=
    Submission.AffineAcyclicity.overSheafEquivRestrict U M
  let g0 := (Submission.sheafCohomologyGlobalScalarRingHom (twist A N d)
    (twistGlobalBaseSection A N a)).asHom
  let g1 := (Submission.sheafCohomologyGlobalScalarRingHom
    (MU.restrict e.hom) sA).asHom
  let g3 := (Submission.sheafCohomologyGlobalScalarRingHom MU tU).asHom
  let g2 := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map g3
  let g5 := (Submission.HigherDirectImage.localScalarRingHom
    (toSpec R N) M D (basePrincipalOpenSectionsRingHom R r a)).asHom
  let g4 := U.sheafEquivOver.functor.map g5
  let E01 := Submission.AffineAcyclicity.sheafHCongr
    (eTwist ≪≫ eRestrict) degree
  let Etop := Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    H MU.sheaf degree
  let Eover := Submission.AffineAcyclicity.sheafHCongr eOver degree
  let Eopen := Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
    U (M.sheaf.over U) degree
  have hs : sA = twistGlobalBaseSection A N a := by
    have h := DFunLike.congr_fun (localizationPrincipalScalarPullbackRingHom_eq_twistGlobalBaseRingHom R N r) a
    exact h
  have hTwist : g0 ≫ eTwist.hom = eTwist.hom ≫ g1 := by
    dsimp [g0, g1, eTwist]
    rw [← hs]
    exact moduleIsoSheaf_scalar eModule sA
  have hRestrict : g1 ≫ eRestrict.hom = eRestrict.hom ≫ g2 := by
    exact restrictIsoTopSheafEquiv_scalar e.symm MU tU
  have h01 : g0 ≫ (eTwist ≪≫ eRestrict).hom =
      (eTwist ≪≫ eRestrict).hom ≫ g2 := by
    change g0 ≫ eTwist.hom ≫ eRestrict.hom =
      eTwist.hom ≫ eRestrict.hom ≫ g2
    rw [← Category.assoc, hTwist, Category.assoc, hRestrict, ← Category.assoc]
  have hE01 (y : (twist A N d).sheaf.H degree) :
      E01 (Sheaf.H.map g0 degree y) = Sheaf.H.map g2 degree (E01 y) := by
    exact Submission.AffineAcyclicity.sheafHCongr_naturality
      (eTwist ≪≫ eRestrict) (eTwist ≪≫ eRestrict) g0 g2 h01 degree y
  have hEtop (y : ((Submission.AffineAcyclicity.topSheafEquiv H).functor.obj
      MU.sheaf).H degree) :
      Etop.symm (Sheaf.H.map g2 degree y) =
        Sheaf.H.map g3 degree (Etop.symm y) := by
    apply Etop.injective
    rw [Etop.apply_symm_apply]
    rw [Submission.AffineAcyclicity.topSheafCohomologyAddEquiv_naturality]
    rw [Etop.apply_symm_apply]
  have hOver : g4 ≫ eOver.hom = eOver.hom ≫ g3 := by
    change U.sheafEquivOver.functor.map
        ((Submission.HigherDirectImage.overGlobalScalarRingHom M U t).asHom) ≫
          eOver.hom = eOver.hom ≫ g3
    exact overSheafEquivRestrict_scalar U M t
  have hEover (y : MU.sheaf.H degree) :
      Eover.symm (Sheaf.H.map g3 degree y) =
        Sheaf.H.map g4 degree (Eover.symm y) := by
    apply Eover.injective
    rw [Eover.apply_symm_apply]
    rw [Submission.AffineAcyclicity.sheafHCongr_naturality
      eOver eOver g4 g3 hOver degree]
    rw [Eover.apply_symm_apply]
    rfl
  have hEopen (y : (U.sheafEquivOver.functor.obj
      (M.sheaf.over U)).H degree) :
      Eopen.symm (Sheaf.H.map g4 degree y) =
        Sheaf.H.map g5 degree (Eopen.symm y) := by
    apply Eopen.injective
    rw [Eopen.apply_symm_apply]
    rw [Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_naturality]
    rw [Eopen.apply_symm_apply]
  change Eopen.symm (Eover.symm (Etop.symm (E01
      (Sheaf.H.map g0 degree x)))) =
    Sheaf.H.map g5 degree
      (Eopen.symm (Eover.symm (Etop.symm (E01 x))))
  rw [hE01, hEtop, hEover, hEopen]


set_option maxHeartbeats 5000000 in
theorem localizationTwistOverCohomologyAddEquiv_smul
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (a : Localization.Away r)
    (x : (twist (Localization.Away r) N d).sheaf.H degree) :
    letI : IsNoetherianRing (Localization.Away r) :=
      IsLocalization.isNoetherianRing (Submonoid.powers r)
        (Localization.Away r) (by infer_instance)
    letI := twistCohomologyModule (Localization.Away r) N d degree
    letI := twistPrincipalOpenCohomologyModule R N r d degree
    localizationTwistOverCohomologyAddEquiv R N r d degree (a • x) =
      a • localizationTwistOverCohomologyAddEquiv R N r d degree x := by
  letI : IsNoetherianRing (Localization.Away r) :=
    IsLocalization.isNoetherianRing (Submonoid.powers r)
      (Localization.Away r) (by infer_instance)
  letI := twistCohomologyModule (Localization.Away r) N d degree
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  rw [twistCohomology_smul_eq_globalMap]
  rw [localizationTwistOverCohomologyAddEquiv_scalar]
  rw [twistPrincipalOpenCohomology_smul_eq_map]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem twistCohomologyLocalizationPrincipalAddEquiv_smul
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (a : Localization.Away r) :
    letI := twistCohomologyModule R N d degree
    letI := twistPrincipalOpenCohomologyModule R N r d degree
    ∀ x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree,
      twistCohomologyLocalizationPrincipalAddEquiv R N r d degree (a • x) =
        a • twistCohomologyLocalizationPrincipalAddEquiv R N r d degree x := by
  let A := Localization.Away r
  letI : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) A (by infer_instance)
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  intro x
  change localizationTwistOverCohomologyAddEquiv R N r d degree
      (twistCohomologyLocalization R N (Submonoid.powers r) A d degree
        (a • x)) = _
  rw [(twistCohomologyLocalization R N (Submonoid.powers r) A d degree).map_smul]
  exact localizationTwistOverCohomologyAddEquiv_smul R N r d degree a _

noncomputable def twistCohomologyLocalizationPrincipalLinearEquiv
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    letI := twistPrincipalOpenCohomologyModule R N r d degree
    (Localization.Away r ⊗[R] (twist R N d).sheaf.H degree) ≃ₗ[Localization.Away r]
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree := by
  letI := twistCohomologyModule R N d degree
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  exact (twistCohomologyLocalizationPrincipalAddEquiv R N r d degree).toLinearEquiv
    (twistCohomologyLocalizationPrincipalAddEquiv_smul R N r d degree)

noncomputable def awayToAwayRightAlgHom (r s : R) :
    Localization.Away r →ₐ[R] Localization.Away (r * s) where
  __ := IsLocalization.Away.awayToAwayRight
    (S := Localization.Away r) (P := Localization.Away (r * s)) r s
  commutes' := IsLocalization.Away.awayToAwayRight_eq r s

noncomputable def twistCohomologyLocalizationTensorRestrictionLinearMap
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    (Localization.Away r ⊗[R] (twist R N d).sheaf.H degree) →ₗ[R]
      (Localization.Away (r * s) ⊗[R]
        (twist R N d).sheaf.H degree) := by
  letI := twistCohomologyModule R N d degree
  exact TensorProduct.map
    (awayToAwayRightAlgHom R r s).toLinearMap LinearMap.id

lemma twistCohomologyLocalizationTensorRestrictionLinearMap_tmul
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ)
    (a : Localization.Away r) (x : (twist R N d).sheaf.H degree) :
    letI := twistCohomologyModule R N d degree
    twistCohomologyLocalizationTensorRestrictionLinearMap
        R N r s d degree (a ⊗ₜ[R] x) =
      awayToAwayRightAlgHom R r s a ⊗ₜ[R] x := by
  rfl

lemma twistCohomologyLocalizationTensorRestrictionLinearMap_smul
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    ∀ (a : Localization.Away r)
      (x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree),
      twistCohomologyLocalizationTensorRestrictionLinearMap
          R N r s d degree (a • x) =
        awayToAwayRightAlgHom R r s a •
          twistCohomologyLocalizationTensorRestrictionLinearMap
            R N r s d degree x := by
  letI := twistCohomologyModule R N d degree
  intro a x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b y =>
      change awayToAwayRightAlgHom R r s (a * b) ⊗ₜ[R] y =
        (awayToAwayRightAlgHom R r s a *
          awayToAwayRightAlgHom R r s b) ⊗ₜ[R] y
      rw [map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

noncomputable def twistCohomologyLocalizationTensorRestrictionLinearMapₛₗ
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    Localization.Away r ⊗[R] (twist R N d).sheaf.H degree →ₛₗ[
      (awayToAwayRightAlgHom R r s).toRingHom]
      Localization.Away (r * s) ⊗[R]
        (twist R N d).sheaf.H degree := by
  letI := twistCohomologyModule R N d degree
  exact
    { twistCohomologyLocalizationTensorRestrictionLinearMap
        R N r s d degree with
      map_smul' :=
        twistCohomologyLocalizationTensorRestrictionLinearMap_smul
          R N r s d degree }

lemma basePrincipalOpen_mul_le_left (r s : R) :
    basePrincipalOpen R (r * s) ≤ basePrincipalOpen R r := by
  change (Spec (CommRingCat.of R)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (r * s)) ≤
    (Spec (CommRingCat.of R)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
  rw [map_mul, Scheme.basicOpen_mul]
  exact inf_le_left

lemma basePrincipalOpenSectionsRingHom_restrict (r s : R)
    (a : Localization.Away r) :
    (Spec (CommRingCat.of R)).presheaf.map
        (homOfLE (basePrincipalOpen_mul_le_left R r s)).op
        (basePrincipalOpenSectionsRingHom R r a) =
      basePrincipalOpenSectionsRingHom R (r * s)
        (IsLocalization.Away.awayToAwayRight
          (S := Localization.Away r) (P := Localization.Away (r * s)) r s a) := by
  let Y := Spec (CommRingCat.of R)
  let h := basePrincipalOpen_mul_le_left R r s
  let left : Localization.Away r →+* Γ(Y, basePrincipalOpen R (r * s)) :=
    (Y.presheaf.map (homOfLE h).op).hom.comp
      (basePrincipalOpenSectionsRingHom R r)
  let right : Localization.Away r →+* Γ(Y, basePrincipalOpen R (r * s)) :=
    (basePrincipalOpenSectionsRingHom R (r * s)).comp
      (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away r) (P := Localization.Away (r * s)) r s)
  have hhom : left = right := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers r)
    ext b
    dsimp [left, right]
    rw [basePrincipalOpenSectionsRingHom_algebraMap]
    change _ = basePrincipalOpenSectionsRingHom R (r * s)
      (IsLocalization.Away.awayToAwayRight r s
        (algebraMap R (Localization.Away r) b))
    rw [IsLocalization.Away.awayToAwayRight_eq r s b
      (S := Localization.Away r)]
    rw [basePrincipalOpenSectionsRingHom_algebraMap]
    change Y.presheaf.map (homOfLE h).op
        (Y.presheaf.map
          (homOfLE (Y.basicOpen_le
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))).op
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv b)) = _
    rw [← Y.presheaf.map_comp_apply]
    rfl
  exact DFunLike.congr_fun hhom a

set_option maxHeartbeats 5000000 in
theorem twistPrincipalOpenCohomologyRestriction_smul
    (r s : R) (d : ℤ) (degree : ℕ) (a : Localization.Away r)
    (x : ((twist R N d).sheaf.over
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree) :
    letI := twistPrincipalOpenCohomologyModule R N r d degree
    letI := twistPrincipalOpenCohomologyModule R N (r * s) d degree
    Submission.CohomologyRestriction.restrictionAddHom
        ((Opens.map (toSpec R N).base).map
          (homOfLE (basePrincipalOpen_mul_le_left R r s)))
        (twist R N d).sheaf degree (a • x) =
      IsLocalization.Away.awayToAwayRight
          (S := Localization.Away r) (P := Localization.Away (r * s)) r s a •
        Submission.CohomologyRestriction.restrictionAddHom
          ((Opens.map (toSpec R N).base).map
            (homOfLE (basePrincipalOpen_mul_le_left R r s)))
          (twist R N d).sheaf degree x := by
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  letI := twistPrincipalOpenCohomologyModule R N (r * s) d degree
  let h := basePrincipalOpen_mul_le_left R r s
  let k := (Opens.map (toSpec R N).base).map (homOfLE h)
  let a' := IsLocalization.Away.awayToAwayRight
    (S := Localization.Away r) (P := Localization.Away (r * s)) r s a
  have ha : (Spec (CommRingCat.of R)).presheaf.map
      (homOfLE h).op (basePrincipalOpenSectionsRingHom R r a) =
      basePrincipalOpenSectionsRingHom R (r * s) a' :=
    basePrincipalOpenSectionsRingHom_restrict R r s a
  have hg := Submission.HigherDirectImage.localScalarRingHom_restrict
    (toSpec R N) (twist R N d) h
      (basePrincipalOpenSectionsRingHom R r a)
  rw [ha] at hg
  rw [twistPrincipalOpenCohomology_smul_eq_map]
  rw [Submission.CohomologyRestriction.restrictionAddHom_comp
    k (twist R N d).sheaf degree _ _ hg]
  rw [← twistPrincipalOpenCohomology_smul_eq_map]

noncomputable def twistCohomologyLocalizationPrincipalRestrictionAddHom
    [IsNoetherianRing R]
    (r q : R) (h : basePrincipalOpen R q ≤ basePrincipalOpen R r)
    (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    (Localization.Away r ⊗[R] (twist R N d).sheaf.H degree) →+
      (Localization.Away q ⊗[R] (twist R N d).sheaf.H degree) := by
  letI := twistCohomologyModule R N d degree
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  letI := twistPrincipalOpenCohomologyModule R N q d degree
  let k := (Opens.map (toSpec R N).base).map (homOfLE h)
  exact (twistCohomologyLocalizationPrincipalAddEquiv
      R N q d degree).symm.toAddMonoidHom.comp
    ((Submission.CohomologyRestriction.restrictionAddHom
      k (twist R N d).sheaf degree).comp
        (twistCohomologyLocalizationPrincipalAddEquiv
          R N r d degree).toAddMonoidHom)

set_option maxHeartbeats 5000000 in
lemma twistCohomologyLocalizationPrincipalRestrictionAddHom_commutes
    [IsNoetherianRing R]
    (r q : R) (h : basePrincipalOpen R q ≤ basePrincipalOpen R r)
    (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    letI := twistPrincipalOpenCohomologyModule R N r d degree
    letI := twistPrincipalOpenCohomologyModule R N q d degree
    ∀ x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree,
    twistCohomologyLocalizationPrincipalAddEquiv R N q d degree
        (twistCohomologyLocalizationPrincipalRestrictionAddHom
          R N r q h d degree x) =
      Submission.CohomologyRestriction.restrictionAddHom
        ((Opens.map (toSpec R N).base).map (homOfLE h))
        (twist R N d).sheaf degree
        (twistCohomologyLocalizationPrincipalAddEquiv
          R N r d degree x) := by
  letI := twistCohomologyModule R N d degree
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  letI := twistPrincipalOpenCohomologyModule R N q d degree
  intro x
  simp [twistCohomologyLocalizationPrincipalRestrictionAddHom]

noncomputable def twistCohomologyLocalizationPrincipalPresheafAddEquiv
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    (Localization.Away r ⊗[R] (twist R N d).sheaf.H degree) ≃+
      (twist R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := twistCohomologyModule R N d degree
  exact (twistCohomologyLocalizationPrincipalAddEquiv
      R N r d degree).trans
    (Submission.SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology (scheme R N))
      (twist R N d).sheaf degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem twistCohomologyLocalizationPrincipalPresheafAddEquiv_restrict
    [IsNoetherianRing R]
    (r q : R) (h : basePrincipalOpen R q ≤ basePrincipalOpen R r)
    (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    ∀ x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree,
    twistCohomologyLocalizationPrincipalPresheafAddEquiv R N q d degree
        (twistCohomologyLocalizationPrincipalRestrictionAddHom
          R N r q h d degree x) =
      ((twist R N d).sheaf.cohomologyPresheaf degree).map
        (((Opens.map (toSpec R N).base).map (homOfLE h)).op)
        (twistCohomologyLocalizationPrincipalPresheafAddEquiv
          R N r d degree x) := by
  letI := twistCohomologyModule R N d degree
  intro x
  apply (Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N))
    (twist R N d).sheaf degree
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R q)).injective
  simp only [twistCohomologyLocalizationPrincipalPresheafAddEquiv,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rw [Submission.CohomologyRestriction.hPrimeAddEquivOver_restrict]
  simp only [AddEquiv.apply_symm_apply]
  exact twistCohomologyLocalizationPrincipalRestrictionAddHom_commutes
    R N r q h d degree x

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem twistCohomologyLocalizationPrincipal_cohomologyPresheaf_restrict
    [IsNoetherianRing R]
    (r q : R) (h : basePrincipalOpen R q ≤ basePrincipalOpen R r)
    (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    ∀ x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree,
    let e := Submission.HigherDirectImage.cohomologyPresheafIso
      (toSpec R N) (twist R N d) degree
    e.hom.app (op (basePrincipalOpen R q))
        (((PresheafOfModules.toPresheaf
            (Spec (CommRingCat.of R)).ringCatSheaf.obj).obj
          (Submission.HigherDirectImage.cohomologyPresheaf
            (toSpec R N) (twist R N d) degree)).map (homOfLE h).op
              (e.inv.app (op (basePrincipalOpen R r))
                (twistCohomologyLocalizationPrincipalPresheafAddEquiv
                  R N r d degree x))) =
      twistCohomologyLocalizationPrincipalPresheafAddEquiv R N q d degree
        (twistCohomologyLocalizationPrincipalRestrictionAddHom
          R N r q h d degree x) := by
  letI := twistCohomologyModule R N d degree
  intro x
  dsimp only
  let e := Submission.HigherDirectImage.cohomologyPresheafIso
    (toSpec R N) (twist R N d) degree
  have hnat := ConcreteCategory.congr_hom
    (e.hom.naturality (homOfLE h).op)
      (e.inv.app (op (basePrincipalOpen R r))
        (twistCohomologyLocalizationPrincipalPresheafAddEquiv
          R N r d degree x))
  calc
    _ = (((Opens.map (toSpec R N).base).op ⋙
          (twist R N d).sheaf.cohomologyPresheaf degree).map
            (homOfLE h).op)
        (e.hom.app (op (basePrincipalOpen R r))
          (e.inv.app (op (basePrincipalOpen R r))
            (twistCohomologyLocalizationPrincipalPresheafAddEquiv
              R N r d degree x))) := by
          simpa only [CategoryTheory.comp_apply] using hnat
    _ = ((twist R N d).sheaf.cohomologyPresheaf degree).map
          (((Opens.map (toSpec R N).base).map (homOfLE h)).op)
          (twistCohomologyLocalizationPrincipalPresheafAddEquiv
            R N r d degree x) := by
        change ((twist R N d).sheaf.cohomologyPresheaf degree).map
            (((Opens.map (toSpec R N).base).map (homOfLE h)).op)
              (e.hom.app (op (basePrincipalOpen R r))
                (e.inv.app (op (basePrincipalOpen R r))
                  (twistCohomologyLocalizationPrincipalPresheafAddEquiv
                    R N r d degree x))) = _
        congr 1
    _ = _ :=
      (twistCohomologyLocalizationPrincipalPresheafAddEquiv_restrict
        R N r q h d degree x).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem twistCohomologyLocalizationPrincipalRestrictionAddHom_cocycle
    [IsNoetherianRing R]
    (r q t : R)
    (hqr : basePrincipalOpen R q ≤ basePrincipalOpen R r)
    (htq : basePrincipalOpen R t ≤ basePrincipalOpen R q)
    (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    twistCohomologyLocalizationPrincipalRestrictionAddHom
        R N r t (htq.trans hqr) d degree =
      (twistCohomologyLocalizationPrincipalRestrictionAddHom
        R N q t htq d degree).comp
        (twistCohomologyLocalizationPrincipalRestrictionAddHom
          R N r q hqr d degree) := by
  letI := twistCohomologyModule R N d degree
  apply AddMonoidHom.ext
  intro x
  apply (twistCohomologyLocalizationPrincipalPresheafAddEquiv
    R N t d degree).injective
  rw [twistCohomologyLocalizationPrincipalPresheafAddEquiv_restrict]
  rw [AddMonoidHom.comp_apply]
  rw [twistCohomologyLocalizationPrincipalPresheafAddEquiv_restrict]
  rw [twistCohomologyLocalizationPrincipalPresheafAddEquiv_restrict]
  rw [← Functor.map_comp_apply]
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem twistCohomologyLocalizationPrincipalRestrictionAddHom_smul
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    ∀ (a : Localization.Away r)
      (x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree),
      twistCohomologyLocalizationPrincipalRestrictionAddHom
          R N r (r * s) (basePrincipalOpen_mul_le_left R r s)
            d degree (a • x) =
        IsLocalization.Away.awayToAwayRight
            (S := Localization.Away r) (P := Localization.Away (r * s)) r s a •
          twistCohomologyLocalizationPrincipalRestrictionAddHom
            R N r (r * s) (basePrincipalOpen_mul_le_left R r s)
              d degree x := by
  letI := twistCohomologyModule R N d degree
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  letI := twistPrincipalOpenCohomologyModule R N (r * s) d degree
  intro a x
  apply (twistCohomologyLocalizationPrincipalAddEquiv
    R N (r * s) d degree).injective
  rw [twistCohomologyLocalizationPrincipalRestrictionAddHom_commutes]
  rw [twistCohomologyLocalizationPrincipalAddEquiv_smul]
  rw [twistPrincipalOpenCohomologyRestriction_smul]
  rw [twistCohomologyLocalizationPrincipalAddEquiv_smul]
  rw [twistCohomologyLocalizationPrincipalRestrictionAddHom_commutes]

noncomputable def twistCohomologyLocalizationPrincipalRestrictionLinearMap
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    Localization.Away r ⊗[R] (twist R N d).sheaf.H degree →ₛₗ[
      IsLocalization.Away.awayToAwayRight
        (S := Localization.Away r) (P := Localization.Away (r * s)) r s]
      Localization.Away (r * s) ⊗[R]
        (twist R N d).sheaf.H degree := by
  letI := twistCohomologyModule R N d degree
  exact
    { twistCohomologyLocalizationPrincipalRestrictionAddHom
        R N r (r * s) (basePrincipalOpen_mul_le_left R r s) d degree with
      map_smul' :=
        twistCohomologyLocalizationPrincipalRestrictionAddHom_smul
          R N r s d degree }

noncomputable def multidegreeContractingHomotopy (d : ℤ)
    (e₀ : degreeIndex N d) (he₀ : IsMixed N e₀.1) :
    Homotopy (𝟙 (multidegreeSubcomplex R N d e₀)) 0 :=
  (Homotopy.ofEq (multidegreeNullHomotopicMap_eq_id R N d e₀ he₀).symm).trans
    (Homotopy.nullHomotopy' (multidegreeContractingFamily R N d e₀))

end

end Submission.ProjectiveSpace
