import Submission.External.CFT.CyclicCohomology.Herbrand.HerbrandLowDegree.Basic
import Submission.External.CFT.KummerTheory.Concrete.GaloisCohomology
import Submission.External.CFT.LocalClassFieldTheory.ClassFormation.Valuation
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
Scratch development for the cyclic invariant power-class obstruction.
-/

namespace Submission.Tower.Cohomology

open CyclicCohomology.ProfiniteCohomology.Herbrand
open scoped BigOperators

noncomputable section

universe uG uA

variable {G : Type uG} {A : Type uA}
variable [Group G] [Fintype G] [CommGroup A] [MulDistribMulAction G A]

/-- Representatives whose class modulo `n`-th powers is fixed by a chosen
cyclic generator. -/
def invariantPowerRepresentativeSubgroup (n : ℕ) (sigma : G) : Subgroup A where
  carrier := {a | sigmaMinusOne G A sigma a ∈
    (powMonoidHom n : A →* A).range}
  one_mem' := by
    refine ⟨1, ?_⟩
    simp [sigmaMinusOne]
  mul_mem' := by
    intro a b ha hb
    change sigmaMinusOne G A sigma (a * b) ∈
      (powMonoidHom n : A →* A).range
    rw [sigmaMinusOne_mul]
    exact (powMonoidHom n : A →* A).range.mul_mem ha hb
  inv_mem' := by
    intro a ha
    have h := (powMonoidHom n : A →* A).range.inv_mem ha
    simpa [sigmaMinusOne, mul_comm] using h

theorem powerSubgroup_le_invariantPowerRepresentativeSubgroup
    (n : ℕ) (sigma : G) :
    (powMonoidHom n : A →* A).range ≤
      invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma := by
  rintro _ ⟨a, rfl⟩
  refine ⟨sigma • a * a⁻¹, ?_⟩
  simp [sigmaMinusOne, mul_pow]

theorem fixedSubgroup_le_invariantPowerRepresentativeSubgroup
    (n : ℕ) (sigma : G) :
    fixedSubgroup G A ≤
      invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma := by
  intro a ha
  refine ⟨1, ?_⟩
  simp [sigmaMinusOne, ha sigma]

private noncomputable def chosenInvariantPowerRoot
    (n : ℕ) (sigma : G)
    (a : invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma) : A :=
  Classical.choose a.property

private theorem chosenInvariantPowerRoot_spec
    (n : ℕ) (sigma : G)
    (a : invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma) :
    chosenInvariantPowerRoot n sigma a ^ n =
      sigmaMinusOne G A sigma (a : A) :=
  Classical.choose_spec a.property

theorem tateNorm_eq_one_of_pow_eq_one
    (n : ℕ) (hcard : n ∣ Fintype.card G)
    (hfixed : ∀ x : A, x ^ n = 1 → ∀ g : G, g • x = x)
    {x : A} (hx : x ^ n = 1) :
    tateNorm G A x = 1 := by
  rw [tateNorm]
  simp_rw [hfixed x hx]
  rw [Finset.prod_const, Finset.card_univ]
  obtain ⟨m, hm⟩ := hcard
  rw [hm, pow_mul, hx, one_pow]

theorem tateNorm_eq_of_pow_eq_pow
    (n : ℕ) (hcard : n ∣ Fintype.card G)
    (hfixed : ∀ x : A, x ^ n = 1 → ∀ g : G, g • x = x)
    {x y : A} (hxy : x ^ n = y ^ n) :
    tateNorm G A x = tateNorm G A y := by
  have hdiv : (x / y) ^ n = 1 := by
    rw [div_pow, hxy]
    simp
  have hnorm : tateNorm G A (x / y) = 1 :=
    tateNorm_eq_one_of_pow_eq_one n hcard hfixed hdiv
  calc
    tateNorm G A x = tateNorm G A ((x / y) * y) := by simp
    _ = tateNorm G A (x / y) * tateNorm G A y :=
      tateNorm_mul (G := G) (A := A) _ _
    _ = tateNorm G A y := by rw [hnorm, one_mul]

private theorem chosenInvariantPowerRoot_norm_pow
    (n : ℕ) (sigma : G)
    (a : invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma) :
    tateNorm G A (chosenInvariantPowerRoot n sigma a) ^ n = 1 := by
  change (tateNormHom (G := G) (A := A)
    (chosenInvariantPowerRoot n sigma a)) ^ n = 1
  rw [← map_pow, chosenInvariantPowerRoot_spec]
  exact tateNorm_sigmaMinusOne_eq_one (G := G) (A := A) sigma (a : A)

/-- The norm of a chosen power root of the generator coboundary.  Its value
is an `n`-th root of unity. -/
noncomputable def cyclicPowerObstructionHom
    (n : ℕ) (sigma : G)
    (hcard : n ∣ Fintype.card G)
    (hfixed : ∀ x : A, x ^ n = 1 → ∀ g : G, g • x = x) :
    invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma →*
      (powMonoidHom n : A →* A).ker where
  toFun a := ⟨tateNorm G A (chosenInvariantPowerRoot n sigma a),
    chosenInvariantPowerRoot_norm_pow n sigma a⟩
  map_one' := by
    apply Subtype.ext
    change tateNorm G A (chosenInvariantPowerRoot n sigma 1) = 1
    rw [← tateNorm_one (G := G) (A := A)]
    apply tateNorm_eq_of_pow_eq_pow n hcard hfixed
    rw [chosenInvariantPowerRoot_spec]
    simp [sigmaMinusOne]
  map_mul' := by
    intro a b
    apply Subtype.ext
    change tateNorm G A (chosenInvariantPowerRoot n sigma (a * b)) =
      tateNorm G A (chosenInvariantPowerRoot n sigma a) *
        tateNorm G A (chosenInvariantPowerRoot n sigma b)
    rw [← tateNorm_mul]
    apply tateNorm_eq_of_pow_eq_pow n hcard hfixed
    rw [chosenInvariantPowerRoot_spec, mul_pow,
      chosenInvariantPowerRoot_spec, chosenInvariantPowerRoot_spec]
    change sigmaMinusOne G A sigma ((a : A) * (b : A)) =
      sigmaMinusOne G A sigma (a : A) * sigmaMinusOne G A sigma (b : A)
    exact sigmaMinusOne_mul (G := G) (A := A) sigma (a : A) (b : A)

theorem cyclicPowerObstructionHom_ker
    (n : ℕ) (sigma : G)
    (hgen : ∀ g : G, g ∈ Subgroup.zpowers sigma)
    (hcard : n ∣ Fintype.card G)
    (hfixed : ∀ x : A, x ^ n = 1 → ∀ g : G, g • x = x)
    (hnorm : ∀ x : A, tateNorm G A x = 1 →
      ∃ y : A, sigmaMinusOne G A sigma y = x) :
    (cyclicPowerObstructionHom n sigma hcard hfixed).ker =
      ((powMonoidHom n : A →* A).range ⊔ fixedSubgroup G A).subgroupOf
        (invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma) := by
  ext a
  change cyclicPowerObstructionHom n sigma hcard hfixed a = 1 ↔
    (a : A) ∈ (powMonoidHom n : A →* A).range ⊔ fixedSubgroup G A
  constructor
  · intro ha
    have hbNorm : tateNorm G A (chosenInvariantPowerRoot n sigma a) = 1 :=
      congrArg Subtype.val ha
    obtain ⟨y, hy⟩ := hnorm _ hbNorm
    let z : A := (a : A) / y ^ n
    have hzSigma : sigmaMinusOne G A sigma z = 1 := by
      dsimp only [z]
      have hpow : sigmaMinusOne G A sigma (y ^ n) =
          (sigmaMinusOne G A sigma y) ^ n := by
        simp [sigmaMinusOne, mul_pow]
      have hinv : sigmaMinusOne G A sigma (y ^ n)⁻¹ =
          (sigmaMinusOne G A sigma (y ^ n))⁻¹ := by
        simp [sigmaMinusOne, mul_comm]
      rw [div_eq_mul_inv, sigmaMinusOne_mul, hinv, hpow,
        ← chosenInvariantPowerRoot_spec n sigma a, hy]
      simp
    have hzFixed : z ∈ fixedSubgroup G A :=
      fixed_of_forall_mem_zpowers_of_sigmaMinusOne_eq_one hgen hzSigma
    apply (Subgroup.mem_sup (s := (powMonoidHom n : A →* A).range)
      (t := fixedSubgroup G A)).2
    refine ⟨y ^ n, ⟨y, rfl⟩, z, hzFixed, ?_⟩
    dsimp only [z]
    simp
  · intro ha
    rcases (Subgroup.mem_sup (s := (powMonoidHom n : A →* A).range)
      (t := fixedSubgroup G A)).1 ha with ⟨p, hp, f, hf, hpf⟩
    rcases hp with ⟨y, rfl⟩
    have hfSigma : sigmaMinusOne G A sigma f = 1 := by
      simp [sigmaMinusOne, hf sigma]
    have hrootPower :
        chosenInvariantPowerRoot n sigma a ^ n =
          (sigmaMinusOne G A sigma y) ^ n := by
      rw [chosenInvariantPowerRoot_spec]
      rw [← hpf, sigmaMinusOne_mul, hfSigma, mul_one]
      simp [sigmaMinusOne, mul_pow]
    have hnormEq :
        tateNorm G A (chosenInvariantPowerRoot n sigma a) =
          tateNorm G A (sigmaMinusOne G A sigma y) :=
      tateNorm_eq_of_pow_eq_pow n hcard hfixed hrootPower
    apply Subtype.ext
    change tateNorm G A (chosenInvariantPowerRoot n sigma a) = 1
    rw [hnormEq]
    exact tateNorm_sigmaMinusOne_eq_one (G := G) (A := A) sigma y

/-- The quotient between fixed power classes and the classes represented by
generator-invariant elements injects into the `n`-torsion of `A`. -/
theorem powerFixed_relIndex_invariantPower_le
    (n : ℕ) (sigma : G)
    (hgen : ∀ g : G, g ∈ Subgroup.zpowers sigma)
    (hcard : n ∣ Fintype.card G)
    (hfixed : ∀ x : A, x ^ n = 1 → ∀ g : G, g • x = x)
    (hnorm : ∀ x : A, tateNorm G A x = 1 →
      ∃ y : A, sigmaMinusOne G A sigma y = x)
    [Finite (powMonoidHom n : A →* A).ker] :
    ((powMonoidHom n : A →* A).range ⊔ fixedSubgroup G A).relIndex
        (invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma) ≤
      Nat.card (powMonoidHom n : A →* A).ker := by
  let I := invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma
  let B := (powMonoidHom n : A →* A).range ⊔ fixedSubgroup G A
  let obstruction := cyclicPowerObstructionHom n sigma hcard hfixed
  have hker : obstruction.ker = B.subgroupOf I := by
    exact cyclicPowerObstructionHom_ker n sigma hgen hcard hfixed hnorm
  change (B.subgroupOf I).index ≤
    Nat.card (powMonoidHom n : A →* A).ker
  rw [← hker, Subgroup.index_ker]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- The full invariant power-class quotient is bounded by the quotient of
fixed elements and one root-of-unity obstruction. -/
theorem power_relIndex_invariantPower_le
    (n : ℕ) (sigma : G)
    (hgen : ∀ g : G, g ∈ Subgroup.zpowers sigma)
    (hcard : n ∣ Fintype.card G)
    (hfixed : ∀ x : A, x ^ n = 1 → ∀ g : G, g • x = x)
    (hnorm : ∀ x : A, tateNorm G A x = 1 →
      ∃ y : A, sigmaMinusOne G A sigma y = x)
    [Finite (powMonoidHom n : A →* A).ker] :
    (powMonoidHom n : A →* A).range.relIndex
        (invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma) ≤
      (powMonoidHom n : A →* A).range.relIndex (fixedSubgroup G A) *
        Nat.card (powMonoidHom n : A →* A).ker := by
  let P := (powMonoidHom n : A →* A).range
  let B := P ⊔ fixedSubgroup G A
  let I := invariantPowerRepresentativeSubgroup (G := G) (A := A) n sigma
  have hPB : P ≤ B := le_sup_left
  have hBI : B ≤ I := sup_le
    (powerSubgroup_le_invariantPowerRepresentativeSubgroup n sigma)
    (fixedSubgroup_le_invariantPowerRepresentativeSubgroup n sigma)
  calc
    P.relIndex I = P.relIndex B * B.relIndex I :=
      (Subgroup.relIndex_mul_relIndex P B I hPB hBI).symm
    _ = P.relIndex (fixedSubgroup G A) * B.relIndex I := by
      rw [show B = P ⊔ fixedSubgroup G A from rfl,
        Subgroup.relIndex_sup_left]
    _ ≤ P.relIndex (fixedSubgroup G A) *
        Nat.card (powMonoidHom n : A →* A).ker :=
      Nat.mul_le_mul_left _
        (powerFixed_relIndex_invariantPower_le
          n sigma hgen hcard hfixed hnorm)

section GaloisFields

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

local instance fieldUnitsAction : MulDistribMulAction (Gal(L / K)) Lˣ :=
  LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L

/-- Base-field units, embedded into the subgroup of Galois-fixed extension
units. -/
noncomputable def baseUnitsToFixedSubgroup :
    Kˣ →* fixedSubgroup (Gal(L / K)) Lˣ where
  toFun x := ⟨Units.map (algebraMap K L).toMonoidHom x, by
    intro sigma
    change Units.mapEquiv sigma.toMulEquiv
        (Units.map (algebraMap K L).toMonoidHom x) =
      Units.map (algebraMap K L).toMonoidHom x
    ext
    simp⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map (algebraMap K L).toMonoidHom)
  map_mul' := by
    intro x y
    apply Subtype.ext
    exact map_mul (Units.map (algebraMap K L).toMonoidHom) x y

theorem baseUnitsToFixedSubgroup_injective :
    Function.Injective (baseUnitsToFixedSubgroup K L) := by
  intro x y hxy
  apply Units.ext
  apply (algebraMap K L).injective
  exact congrArg (fun z : fixedSubgroup (Gal(L / K)) Lˣ ↦ ((z : Lˣ) : L)) hxy

theorem baseUnitsToFixedSubgroup_surjective :
    Function.Surjective (baseUnitsToFixedSubgroup K L) := by
  intro x
  have hfixed : ∀ sigma : Gal(L / K), sigma ((x : Lˣ) : L) = (x : Lˣ) := by
    intro sigma
    have h := congrArg Units.val (x.property sigma)
    simpa using h
  have hmem : ((x : Lˣ) : L) ∈ Set.range (algebraMap K L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) _).2 hfixed
  obtain ⟨a, ha⟩ := hmem
  have ha0 : a ≠ 0 := by
    intro haZero
    apply Units.ne_zero (x : Lˣ)
    rw [← ha, haZero, map_zero]
  refine ⟨Units.mk0 a ha0, ?_⟩
  apply Subtype.ext
  apply Units.ext
  exact ha

/-- The canonical multiplicative equivalence between base units and fixed
extension units. -/
noncomputable def baseUnitsMulEquivFixedSubgroup :
    Kˣ ≃* fixedSubgroup (Gal(L / K)) Lˣ :=
  MulEquiv.ofBijective (baseUnitsToFixedSubgroup K L)
    ⟨baseUnitsToFixedSubgroup_injective K L,
      baseUnitsToFixedSubgroup_surjective K L⟩

/-- Fixed extension-field power classes are no more numerous than base-field
power classes.  An extension-field power can create additional relations,
which is why this is an inequality rather than an equality. -/
theorem power_relIndex_fixedSubgroup_le
    (n : ℕ)
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)] :
    (powMonoidHom n : Lˣ →* Lˣ).range.relIndex
        (fixedSubgroup (Gal(L / K)) Lˣ) ≤
      Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  let Pbase := (powMonoidHom n : Kˣ →* Kˣ).range
  let Pext := (powMonoidHom n : Lˣ →* Lˣ).range
  let F := fixedSubgroup (Gal(L / K)) Lˣ
  let H := Pext.subgroupOf F
  let e := baseUnitsMulEquivFixedSubgroup K L
  let Hbase := H.comap e.toMonoidHom
  have hpower : Pbase ≤ Hbase := by
    rintro _ ⟨y, rfl⟩
    change ((e (y ^ n) : F) : Lˣ) ∈ Pext
    refine ⟨Units.map (algebraMap K L).toMonoidHom y, ?_⟩
    change (Units.map (algebraMap K L).toMonoidHom y) ^ n =
      ((e (y ^ n) : F) : Lˣ)
    rw [← map_pow]
    rfl
  letI : Pbase.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  change H.index ≤ Nat.card (Kˣ ⧸ Pbase)
  calc
    H.index = Hbase.index :=
      (Subgroup.index_comap_of_surjective H e.surjective).symm
    _ ≤ Pbase.index := Subgroup.index_antitone hpower
    _ = Nat.card (Kˣ ⧸ Pbase) := rfl

/-- If the base contains all cube roots of unity, the Galois group fixes every
cube-torsion extension-field unit. -/
theorem galois_smul_eq_of_cube_eq_one
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 3)
    (x : Lˣ) (hx : x ^ 3 = 1) (sigma : Gal(L / K)) :
    sigma • x = x := by
  have hzetaL : IsPrimitiveRoot (algebraMap K L zeta) 3 :=
    hzeta.map_of_injective (algebraMap K L).injective
  have hxVal : (x : L) ^ 3 = 1 := by
    simpa using congrArg Units.val hx
  obtain ⟨i, _hi, hxi⟩ := hzetaL.eq_pow_of_pow_eq_one hxVal
  apply Units.ext
  change sigma (x : L) = (x : L)
  rw [← hxi]
  simp

/-- A primitive cube root gives exactly three cube-torsion field units. -/
theorem cubeTorsionUnits_natCard_eq_three
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 3) :
    Nat.card (powMonoidHom 3 : Lˣ →* Lˣ).ker = 3 := by
  rw [← rootsOfUnity_eq_ker]
  exact (hzeta.map_of_injective
    (algebraMap K L).injective).card_rootsOfUnity

/-- Cyclic Hilbert 90 in the multiplicative Tate-norm conventions used by
the obstruction homomorphism. -/
theorem cyclicHilbert90_sigmaMinusOne_of_tateNorm_eq_one
    (sigma : Gal(L / K))
    (hgen : ∀ g : Gal(L / K), g ∈ Subgroup.zpowers sigma)
    (x : Lˣ) (hx : tateNorm (Gal(L / K)) Lˣ x = 1) :
    ∃ y : Lˣ, sigmaMinusOne (Gal(L / K)) Lˣ sigma y = x := by
  have hxNorm : Algebra.norm K (x : L) = 1 := by
    apply (algebraMap K L).injective
    rw [map_one, Algebra.norm_eq_prod_automorphisms]
    have hxVal := congrArg Units.val hx
    simpa [tateNorm] using hxVal
  obtain ⟨y, hy⟩ :=
    KummerTheory.cyclicHilbert90_exists_gal_div_of_norm_eq_one
      (K := K) (L := L) hgen hxNorm
  refine ⟨y, ?_⟩
  apply Units.ext
  simpa [sigmaMinusOne, div_eq_mul_inv] using hy

/-- In a nontrivial cyclic Galois extension of degree divisible by three,
the invariant extension-field cube classes have cardinality at most three
times the base-field cube-class cardinality. -/
theorem galois_invariantCubeClass_relIndex_le
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 3)
    (sigma : Gal(L / K))
    (hgen : ∀ g : Gal(L / K), g ∈ Subgroup.zpowers sigma)
    (hcard : 3 ∣ Fintype.card (Gal(L / K)))
    [Finite (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range)] :
    (powMonoidHom 3 : Lˣ →* Lˣ).range.relIndex
        (invariantPowerRepresentativeSubgroup
          (G := Gal(L / K)) (A := Lˣ) 3 sigma) ≤
      Nat.card (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) * 3 := by
  letI := AlgEquiv.fintype K L
  letI : Finite (powMonoidHom 3 : Lˣ →* Lˣ).ker := by
    rw [← rootsOfUnity_eq_ker]
    infer_instance
  calc
    (powMonoidHom 3 : Lˣ →* Lˣ).range.relIndex
          (invariantPowerRepresentativeSubgroup
            (G := Gal(L / K)) (A := Lˣ) 3 sigma) ≤
        (powMonoidHom 3 : Lˣ →* Lˣ).range.relIndex
            (fixedSubgroup (Gal(L / K)) Lˣ) *
          Nat.card (powMonoidHom 3 : Lˣ →* Lˣ).ker :=
      power_relIndex_invariantPower_le 3 sigma hgen hcard
        (fun x hx g ↦ galois_smul_eq_of_cube_eq_one K L zeta hzeta x hx g)
        (cyclicHilbert90_sigmaMinusOne_of_tateNorm_eq_one K L sigma hgen)
    _ = (powMonoidHom 3 : Lˣ →* Lˣ).range.relIndex
          (fixedSubgroup (Gal(L / K)) Lˣ) * 3 := by
      rw [cubeTorsionUnits_natCard_eq_three K L zeta hzeta]
    _ ≤ Nat.card (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) * 3 :=
      Nat.mul_le_mul_right 3 (power_relIndex_fixedSubgroup_le K L 3)

/-- Version including the trivial extension.  For a finite three-group, its
cardinality is either one or divisible by three, exactly the disjunction used
here. -/
theorem galois_invariantCubeClass_relIndex_le_of_card
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 3)
    (sigma : Gal(L / K))
    (hgen : ∀ g : Gal(L / K), g ∈ Subgroup.zpowers sigma)
    (hcard : Fintype.card (Gal(L / K)) = 1 ∨
      3 ∣ Fintype.card (Gal(L / K)))
    [Finite (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range)] :
    (powMonoidHom 3 : Lˣ →* Lˣ).range.relIndex
        (invariantPowerRepresentativeSubgroup
          (G := Gal(L / K)) (A := Lˣ) 3 sigma) ≤
      Nat.card (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) * 3 := by
  rcases hcard with htrivial | hdiv
  · letI := AlgEquiv.fintype K L
    have hcardNat : Nat.card (Gal(L / K)) = 1 := by
      simpa using htrivial
    have hsub : Subsingleton (Gal(L / K)) :=
      (Nat.card_eq_one_iff_unique.mp hcardNat).1
    have hsigma : sigma = 1 := hsub.elim _ _
    let P := (powMonoidHom 3 : Lˣ →* Lˣ).range
    let I := invariantPowerRepresentativeSubgroup
      (G := Gal(L / K)) (A := Lˣ) 3 sigma
    let F := fixedSubgroup (Gal(L / K)) Lˣ
    have hI : I = ⊤ := by
      apply top_unique
      intro a _ha
      change sigmaMinusOne (Gal(L / K)) Lˣ sigma a ∈ P
      refine ⟨1, ?_⟩
      rw [hsigma]
      simp [sigmaMinusOne]
    have hF : F = ⊤ := by
      apply top_unique
      intro a _ha g
      have hg : g = 1 := hsub.elim _ _
      rw [hg]
      exact one_smul _ a
    calc
      P.relIndex I = P.relIndex F := by rw [hI, hF]
      _ ≤ Nat.card (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) :=
        power_relIndex_fixedSubgroup_le K L 3
      _ ≤ Nat.card (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) * 3 := by
        omega
  · exact galois_invariantCubeClass_relIndex_le
      K L zeta hzeta sigma hgen hdiv

end GaloisFields

end

end Submission.Tower.Cohomology
