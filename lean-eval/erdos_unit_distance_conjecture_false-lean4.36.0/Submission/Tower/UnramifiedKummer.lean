/-
This file proves the elementary ideal-theoretic exact sequence for the
unramified Kummer group.  Pinned Mathlib's `SelmerGroup.lean` supplies the
unit-kernel lemma but explicitly leaves the class-group map and its exactness
as TODOs; those missing constructions and proofs are given here.
-/

import Submission.Tower.ShafarevichUnits
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.ZMod
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.Finiteness

open scoped nonZeroDivisors
open scoped NumberField

namespace Submission.Tower.UnramifiedKummer

universe u v

variable {R : Type u} [CommRing R] [IsDedekindDomain R]
  {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

abbrev FIU (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :=
  (FractionalIdeal R⁰ K)ˣ

def delta (n : ℕ) : Subgroup Kˣ where
  carrier := {x | ∃ I : FIU R K, I ^ n = toPrincipalIdeal R K x}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro x y ⟨I, hI⟩ ⟨J, hJ⟩
    refine ⟨I * J, ?_⟩
    rw [mul_pow, hI, hJ, map_mul]
  inv_mem' := by
    rintro x ⟨I, hI⟩
    refine ⟨I⁻¹, ?_⟩
    rw [inv_pow, hI, map_inv]

theorem fiu_pow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun I : FIU R K => I ^ n) := by
  intro I J h
  apply Units.ext
  have hpow :
      (I : FractionalIdeal R⁰ K) ^ n =
        (J : FractionalIdeal R⁰ K) ^ n := by
    simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val h
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization'
      (K := K) I.ne_zero,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization'
      (K := K) J.ne_zero]
  apply finprod_congr
  intro v
  congr 1
  have hc := congrArg (FractionalIdeal.count K v) hpow
  rw [FractionalIdeal.count_pow, FractionalIdeal.count_pow] at hc
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  exact mul_left_cancel₀ hnz hc

noncomputable def idealRoot {n : ℕ} (x : delta (R := R) (K := K) n) :
    FIU R K :=
  Classical.choose x.property

theorem idealRoot_spec {n : ℕ} (x : delta (R := R) (K := K) n) :
    idealRoot x ^ n = toPrincipalIdeal R K (x : Kˣ) :=
  Classical.choose_spec x.property

noncomputable def idealRootHom {n : ℕ} (hn : n ≠ 0) :
    delta (R := R) (K := K) n →* FIU R K where
  toFun := idealRoot
  map_one' := by
    apply fiu_pow_injective (R := R) (K := K) hn
    change idealRoot 1 ^ n = (1 : FIU R K) ^ n
    rw [idealRoot_spec]
    simp
  map_mul' x y := by
    apply fiu_pow_injective (R := R) (K := K) hn
    change idealRoot (x * y) ^ n =
      (idealRoot x * idealRoot y) ^ n
    rw [idealRoot_spec, mul_pow, idealRoot_spec, idealRoot_spec]
    exact (toPrincipalIdeal R K).map_mul _ _

noncomputable def classMap {n : ℕ} (hn : n ≠ 0) :
    delta (R := R) (K := K) n →* ClassGroup R :=
  (ClassGroup.mk K).comp (idealRootHom hn)

noncomputable def classNTorsion (n : ℕ) : Subgroup (ClassGroup R) :=
  (powMonoidHom n : ClassGroup R →* ClassGroup R).ker

theorem class_mk_principal_eq_one (x : Kˣ) :
    ClassGroup.mk K (toPrincipalIdeal R K x) = 1 := by
  apply (ClassGroup.equiv K).injective
  rw [map_one, ClassGroup.equiv_mk]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨x, by simp⟩

theorem classMap_pow_eq_one {n : ℕ} (hn : n ≠ 0)
    (x : delta (R := R) (K := K) n) :
    classMap hn x ^ n = 1 := by
  change ClassGroup.mk K (idealRoot x) ^ n = 1
  rw [← map_pow, idealRoot_spec]
  exact class_mk_principal_eq_one (R := R) (K := K) (x : Kˣ)

noncomputable def classMapToTorsion {n : ℕ} (hn : n ≠ 0) :
    delta (R := R) (K := K) n →* classNTorsion (R := R) n where
  toFun x := ⟨classMap hn x, classMap_pow_eq_one hn x⟩
  map_one' := Subtype.ext (map_one (classMap hn))
  map_mul' x y := Subtype.ext (map_mul (classMap hn) x y)

def nthPowerIntoDelta (n : ℕ) :
    Kˣ →* delta (R := R) (K := K) n where
  toFun x :=
    ⟨x ^ n, ⟨toPrincipalIdeal R K x, by simp⟩⟩
  map_one' := Subtype.ext (one_pow n)
  map_mul' x y := Subtype.ext (mul_pow x y n)

def deltaPowers (n : ℕ) :
    Subgroup (delta (R := R) (K := K) n) :=
  (nthPowerIntoDelta (R := R) (K := K) n).range

abbrev kummerQuotient (n : ℕ) :=
  delta (R := R) (K := K) n ⧸ deltaPowers (R := R) (K := K) n

def unitIntoDelta (n : ℕ) :
    Rˣ →* delta (R := R) (K := K) n where
  toFun u := ⟨Units.map (algebraMap R K) u, ⟨1, by
    simp only [one_pow]
    apply Units.ext
    simp only [Units.val_one, coe_toPrincipalIdeal, Units.coe_map]
    rw [← FractionalIdeal.spanSingleton_one]
    change FractionalIdeal.spanSingleton R⁰ (1 : K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K (u : R))
    rw [FractionalIdeal.spanSingleton_eq_spanSingleton]
    exact ⟨u, by rw [Units.smul_def, Algebra.smul_def, mul_one]⟩⟩⟩
  map_one' := by
    apply Subtype.ext
    change Units.map (algebraMap R K).toMonoidHom (1 : Rˣ) = 1
    exact map_one _
  map_mul' x y := by
    apply Subtype.ext
    change Units.map (algebraMap R K).toMonoidHom (x * y) =
      Units.map (algebraMap R K).toMonoidHom x *
        Units.map (algebraMap R K).toMonoidHom y
    exact map_mul _ x y

theorem deltaPowers_le_classMapToTorsion_ker
    {n : ℕ} (hn : n ≠ 0) :
    deltaPowers (R := R) (K := K) n ≤
      (classMapToTorsion
        (R := R) (K := K) hn).ker := by
  rintro _ ⟨x, rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  change ClassGroup.mk K
      (idealRoot
        ((nthPowerIntoDelta (R := R) (K := K) n) x)) = 1
  have hroot :
      idealRoot
          ((nthPowerIntoDelta (R := R) (K := K) n) x) =
        toPrincipalIdeal R K x := by
    apply fiu_pow_injective (R := R) (K := K) hn
    change
      idealRoot
            ((nthPowerIntoDelta (R := R) (K := K) n) x) ^ n =
        toPrincipalIdeal R K x ^ n
    rw [idealRoot_spec]
    exact (toPrincipalIdeal R K).map_pow x n
  rw [hroot]
  exact class_mk_principal_eq_one (R := R) (K := K) x

noncomputable def kummerClassMap {n : ℕ} (hn : n ≠ 0) :
    kummerQuotient (R := R) (K := K) n →*
      classNTorsion (R := R) n :=
  QuotientGroup.lift
    (deltaPowers (R := R) (K := K) n)
    (classMapToTorsion (R := R) (K := K) hn)
    (deltaPowers_le_classMapToTorsion_ker
      (R := R) (K := K) hn)

def unitToKummerQuotient (n : ℕ) :
    Rˣ →* kummerQuotient (R := R) (K := K) n :=
  (QuotientGroup.mk'
    (deltaPowers (R := R) (K := K) n)).comp
      (unitIntoDelta (R := R) (K := K) n)

theorem unitToKummerQuotient_ker
    {n : ℕ} [hnpos : Fact (0 < n)] :
    (unitToKummerQuotient
      (R := R) (K := K) n).ker =
      (powMonoidHom n : Rˣ →* Rˣ).range := by
  ext u
  constructor
  · intro hu
    have hmem :
        unitIntoDelta (R := R) (K := K) n u ∈
          deltaPowers (R := R) (K := K) n :=
      (QuotientGroup.eq_one_iff _).mp hu
    rcases hmem with ⟨x, hx⟩
    have hval :
        x ^ n = Units.map (algebraMap R K).toMonoidHom u := by
      exact congrArg Subtype.val hx
    have hfrom :
        (@IsDedekindDomain.selmerGroup.fromUnit
            R _ _ K _ _ _ n) u = 1 := by
      apply Subtype.ext
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨x, hval⟩
    have hu' :
        u ∈
          (@IsDedekindDomain.selmerGroup.fromUnit
            R _ _ K _ _ _ n).ker :=
      hfrom
    rw [IsDedekindDomain.selmerGroup.fromUnit_ker] at hu'
    exact hu'
  · rintro ⟨u, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply (QuotientGroup.eq_one_iff _).mpr
    refine
      ⟨Units.map (algebraMap R K).toMonoidHom u, ?_⟩
    apply Subtype.ext
    simp [nthPowerIntoDelta, unitIntoDelta]

abbrev unitPowerQuotient (n : ℕ) :=
  Rˣ ⧸ (powMonoidHom n : Rˣ →* Rˣ).range

noncomputable def unitPowerQuotientToKummer
    (n : ℕ) [Fact (0 < n)] :
    unitPowerQuotient (R := R) n →*
      kummerQuotient (R := R) (K := K) n :=
  (QuotientGroup.kerLift
      (unitToKummerQuotient (R := R) (K := K) n)).comp
    (QuotientGroup.quotientMulEquivOfEq
      (unitToKummerQuotient_ker
        (R := R) (K := K) (n := n))).symm.toMonoidHom

theorem unitPowerQuotientToKummer_injective
    (n : ℕ) [Fact (0 < n)] :
    Function.Injective
      (unitPowerQuotientToKummer
        (R := R) (K := K) n) := by
  dsimp only [unitPowerQuotientToKummer,
    MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact Function.Injective.comp
    (QuotientGroup.kerLift_injective _)
    (MulEquiv.injective _)

theorem toPrincipalIdeal_map_unit_eq_one (u : Rˣ) :
    toPrincipalIdeal R K
      (Units.map (algebraMap R K).toMonoidHom u) = 1 := by
  apply Units.ext
  simp only [coe_toPrincipalIdeal, Units.coe_map, Units.val_one]
  rw [← FractionalIdeal.spanSingleton_one]
  rw [FractionalIdeal.spanSingleton_eq_spanSingleton]
  exact
    ⟨u⁻¹, by
      rw [Units.smul_def, Algebra.smul_def]
      simp⟩

theorem classMapToTorsion_unit_eq_one
    {n : ℕ} (hn : n ≠ 0) (u : Rˣ) :
    classMapToTorsion (R := R) (K := K) hn
        (unitIntoDelta (R := R) (K := K) n u) = 1 := by
  apply Subtype.ext
  change
    ClassGroup.mk K
        (idealRoot
          (unitIntoDelta (R := R) (K := K) n u)) = 1
  have hroot :
      idealRoot
          (unitIntoDelta (R := R) (K := K) n u) = 1 := by
    apply fiu_pow_injective (R := R) (K := K) hn
    change
      idealRoot
            (unitIntoDelta (R := R) (K := K) n u) ^ n =
        (1 : FIU R K) ^ n
    rw [idealRoot_spec]
    change
      toPrincipalIdeal R K
          (Units.map (algebraMap R K).toMonoidHom u) =
        (1 : FIU R K) ^ n
    rw [toPrincipalIdeal_map_unit_eq_one (R := R) (K := K)]
    simp
  rw [hroot, map_one]

theorem kummerClassMap_unitToKummer_eq_one
    {n : ℕ} (hn : n ≠ 0) (u : Rˣ) :
    kummerClassMap (R := R) (K := K) hn
        (unitToKummerQuotient (R := R) (K := K) n u) = 1 := by
  exact classMapToTorsion_unit_eq_one
    (R := R) (K := K) hn u

theorem exists_unit_of_classMapToTorsion_eq_one
    {n : ℕ} (hn : n ≠ 0)
    (x : delta (R := R) (K := K) n)
    (hx :
      classMapToTorsion (R := R) (K := K) hn x = 1) :
    ∃ u : Rˣ,
      QuotientGroup.mk'
          (deltaPowers (R := R) (K := K) n) x =
        unitToKummerQuotient (R := R) (K := K) n u := by
  have hxclass :
      ClassGroup.mk K (idealRoot x) = 1 :=
    congrArg Subtype.val hx
  have hprincipal :
      ((idealRoot x : FIU R K) : Submodule R K).IsPrincipal :=
    ClassGroup.mk_eq_one_iff.mp hxclass
  obtain ⟨b, hb⟩ :=
    @Submodule.IsPrincipal.principal
      R K _ _ _ _ hprincipal
  have hI :
      (idealRoot x : FractionalIdeal R⁰ K) =
        FractionalIdeal.spanSingleton R⁰ b := by
    apply FractionalIdeal.coeToSubmodule_injective
    simpa only [FractionalIdeal.coe_spanSingleton] using hb
  have hb0 : b ≠ 0 := by
    intro hb0
    have hz :
        (idealRoot x : FractionalIdeal R⁰ K) = 0 := by
      rw [hI, hb0, FractionalIdeal.spanSingleton_zero]
    exact (idealRoot x).ne_zero hz
  let bU : Kˣ := Units.mk0 b hb0
  have hbU :
      toPrincipalIdeal R K bU = idealRoot x := by
    apply Units.ext
    simpa [bU, coe_toPrincipalIdeal] using hI.symm
  have hprincipalPow :
      toPrincipalIdeal R K (bU ^ n) =
        toPrincipalIdeal R K (x : Kˣ) := by
    rw [map_pow, hbU, idealRoot_spec]
  have hspan :
      FractionalIdeal.spanSingleton R⁰ ((bU ^ n : Kˣ) : K) =
        FractionalIdeal.spanSingleton R⁰ ((x : Kˣ) : K) := by
    simpa only [coe_toPrincipalIdeal] using
      congrArg Units.val hprincipalPow
  rcases
      FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan with
    ⟨u, hu⟩
  have hxunit :
      (x : Kˣ) =
        Units.map (algebraMap R K).toMonoidHom u * bU ^ n := by
    apply Units.ext
    have hu' :
        algebraMap R K (u : R) * ((bU ^ n : Kˣ) : K) =
          ((x : Kˣ) : K) := by
      simpa only [Units.smul_def, Algebra.smul_def] using hu
    change
      ((x : Kˣ) : K) =
        algebraMap R K (u : R) * ((bU : K) ^ n)
    exact hu'.symm
  have hxdelta :
      x =
        unitIntoDelta (R := R) (K := K) n u *
          nthPowerIntoDelta (R := R) (K := K) n bU := by
    apply Subtype.ext
    exact hxunit
  refine ⟨u, ?_⟩
  rw [hxdelta, map_mul]
  have hpow :
      QuotientGroup.mk'
          (deltaPowers (R := R) (K := K) n)
          (nthPowerIntoDelta (R := R) (K := K) n bU) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨bU, rfl⟩
  rw [hpow]
  exact mul_one
    (QuotientGroup.mk'
      (deltaPowers (R := R) (K := K) n)
      (unitIntoDelta (R := R) (K := K) n u))

theorem unitPowerQuotientToKummer_mk
    (n : ℕ) [Fact (0 < n)] (u : Rˣ) :
    unitPowerQuotientToKummer (R := R) (K := K) n
        (QuotientGroup.mk'
          (powMonoidHom n : Rˣ →* Rˣ).range u) =
      unitToKummerQuotient (R := R) (K := K) n u := by
  rfl

theorem kummer_exact
    {n : ℕ} [Fact (0 < n)] :
    Function.MulExact
      (unitPowerQuotientToKummer
        (R := R) (K := K) n)
      (kummerClassMap
        (R := R) (K := K) (Nat.ne_of_gt (Fact.out : 0 < n))) := by
  intro z
  constructor
  · refine QuotientGroup.induction_on z ?_
    intro x hx
    change
      classMapToTorsion
          (R := R) (K := K)
          (Nat.ne_of_gt (Fact.out : 0 < n)) x = 1 at hx
    obtain ⟨u, hu⟩ :=
      exists_unit_of_classMapToTorsion_eq_one
        (R := R) (K := K)
        (Nat.ne_of_gt (Fact.out : 0 < n)) x hx
    refine
      ⟨QuotientGroup.mk'
        (powMonoidHom n : Rˣ →* Rˣ).range u, ?_⟩
    rw [unitPowerQuotientToKummer_mk]
    exact hu.symm
  · rintro ⟨q, rfl⟩
    refine QuotientGroup.induction_on q ?_
    intro u
    change
      kummerClassMap
          (R := R) (K := K)
          (Nat.ne_of_gt (Fact.out : 0 < n))
          (unitToKummerQuotient (R := R) (K := K) n u) = 1
    exact
      kummerClassMap_unitToKummer_eq_one
        (R := R) (K := K)
        (Nat.ne_of_gt (Fact.out : 0 < n)) u

theorem classMapToTorsion_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective
      (classMapToTorsion (R := R) (K := K) hn) := by
  rintro ⟨c, hc⟩
  revert hc
  refine ClassGroup.induction (R := R) K ?_ c
  intro I hc
  have hprin : ClassGroup.mk K (I ^ n) = 1 := by
    rw [map_pow]
    exact hc
  have hq :
      QuotientGroup.mk'
          (toPrincipalIdeal R K).range (I ^ n) = 1 := by
    have := congrArg (ClassGroup.equiv K) hprin
    rw [ClassGroup.equiv_mk] at this
    have hmap :
        Units.mapEquiv
            (MulEquiv.refl (FractionalIdeal R⁰ K)) I = I := by
      apply Units.ext
      rfl
    simpa [hmap] using this
  rcases (QuotientGroup.eq_one_iff _).mp hq with ⟨x, hx⟩
  let y : delta (R := R) (K := K) n :=
    ⟨x, ⟨I, hx.symm⟩⟩
  refine ⟨y, Subtype.ext ?_⟩
  change ClassGroup.mk K (idealRoot y) = ClassGroup.mk K I
  have hroot : idealRoot y = I := by
    apply fiu_pow_injective (R := R) (K := K) hn
    change idealRoot y ^ n = I ^ n
    rw [idealRoot_spec]
    exact hx
  rw [hroot]

theorem kummerClassMap_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective
      (kummerClassMap (R := R) (K := K) hn) := by
  intro c
  obtain ⟨x, hx⟩ :=
    classMapToTorsion_surjective (R := R) (K := K) hn c
  refine
    ⟨QuotientGroup.mk'
      (deltaPowers (R := R) (K := K) n) x, ?_⟩
  exact hx

theorem natCard_kummerQuotient
    {n : ℕ} [Fact (0 < n)] :
    Nat.card (kummerQuotient (R := R) (K := K) n) =
      Nat.card (unitPowerQuotient (R := R) n) *
        Nat.card (classNTorsion (R := R) n) := by
  let f := unitPowerQuotientToKummer (R := R) (K := K) n
  let g := kummerClassMap
    (R := R) (K := K) (Nat.ne_of_gt (Fact.out : 0 < n))
  have hker : g.ker = f.range :=
    MonoidHom.mulExact_iff.mp
      (kummer_exact (R := R) (K := K) (n := n))
  calc
    Nat.card (kummerQuotient (R := R) (K := K) n) =
        Nat.card g.ker * g.ker.index :=
      g.ker.card_mul_index.symm
    _ = Nat.card f.range * Nat.card g.range := by
      rw [Subgroup.index_ker, hker]
    _ = Nat.card (unitPowerQuotient (R := R) n) *
        Nat.card (classNTorsion (R := R) n) := by
      congr 1
      · exact Nat.card_congr
          (Equiv.ofInjective f
            (unitPowerQuotientToKummer_injective
              (R := R) (K := K) n)).symm
      · rw [MonoidHom.range_eq_top.mpr
          (kummerClassMap_surjective
            (R := R) (K := K)
            (Nat.ne_of_gt (Fact.out : 0 < n)))]
        simp

/-- In the totally-real cubic case, the elementary unit factor in the
unramified Kummer exact sequence has exactly nine elements. -/
theorem cubicTotallyReal_natCard_kummerQuotient
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    Nat.card (kummerQuotient (R := 𝓞 F) (K := F) 3) =
      9 * Nat.card (classNTorsion (R := 𝓞 F) 3) := by
  let _ : Fact (0 < (3 : ℕ)) := ⟨by decide⟩
  rw [natCard_kummerQuotient]
  exact congrArg
    (fun m : ℕ ↦ m * Nat.card (classNTorsion (R := 𝓞 F) 3))
    (ShafarevichUnits.cubicTotallyReal_unitCubeQuotient_natCard_eq_nine
      F hcubic)

/-- The additive form of the `3`-torsion in the ideal class group. -/
abbrev classThreeTorsionAdd (R : Type*) [CommRing R]
    [IsDedekindDomain R] :=
  Additive (classNTorsion (R := R) 3)

noncomputable instance classThreeTorsionAdd.instModule
    (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Module (ZMod 3) (classThreeTorsionAdd R) :=
  AddCommGroup.zmodModule fun x ↦ by
    apply Additive.ext
    rw [toMul_nsmul, toMul_zero]
    have hx := x.toMul.property
    change (powMonoidHom 3 : ClassGroup R →* ClassGroup R)
      (x.toMul : classNTorsion (R := R) 3) = 1 at hx
    apply Subtype.ext
    exact hx

/-- Over a number field, the cardinality of the class-group `3`-torsion is
`3` to its dimension as an elementary abelian `3`-group. -/
theorem classThreeTorsion_natCard_eq_pow_finrank
    (F : Type*) [Field F] [NumberField F] :
    Nat.card (classNTorsion (R := 𝓞 F) 3) =
      3 ^ Module.finrank (ZMod 3) (classThreeTorsionAdd (𝓞 F)) := by
  calc
    Nat.card (classNTorsion (R := 𝓞 F) 3) =
        Nat.card (classThreeTorsionAdd (𝓞 F)) :=
      Nat.card_congr Additive.ofMul
    _ = Nat.card (ZMod 3) ^
        Module.finrank (ZMod 3) (classThreeTorsionAdd (𝓞 F)) :=
      Module.natCard_eq_pow_finrank
    _ = 3 ^ Module.finrank (ZMod 3)
        (classThreeTorsionAdd (𝓞 F)) := by rw [Nat.card_zmod]

abbrev classCubeQuotient (R : Type*) [CommRing R]
    [IsDedekindDomain R] :=
  ClassGroup R ⧸ (powMonoidHom 3 : ClassGroup R →* ClassGroup R).range

abbrev classCubeQuotientAdd (R : Type*) [CommRing R]
    [IsDedekindDomain R] :=
  Additive (classCubeQuotient R)

@[instance_reducible]
noncomputable def classCubeQuotientAdd.module
    (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Module (ZMod 3) (classCubeQuotientAdd R) :=
  AddCommGroup.zmodModule (n := 3) (G := classCubeQuotientAdd R) fun q ↦ by
    apply Additive.ext
    rw [toMul_nsmul, toMul_zero]
    refine QuotientGroup.induction_on q.toMul ?_
    intro c
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨c, rfl⟩

theorem natCard_powKernel_eq_quotient
    (A : Type*) [CommGroup A] [Finite A] (n : ℕ) :
    Nat.card (powMonoidHom n : A →* A).ker =
      Nat.card (A ⧸ (powMonoidHom n : A →* A).range) := by
  let f := (powMonoidHom n : A →* A)
  have hker : Nat.card f.ker * Nat.card f.range = Nat.card A := by
    simpa [Subgroup.index_ker] using f.ker.card_mul_index
  have hrange : Nat.card f.range * f.range.index = Nat.card A :=
    f.range.card_mul_index
  rw [← f.range.index_eq_card]
  apply mul_left_cancel₀ (Nat.card_pos.ne' : Nat.card f.range ≠ 0)
  calc
    Nat.card f.range * Nat.card f.ker = Nat.card A := by
      rw [mul_comm]
      exact hker
    _ = Nat.card f.range * f.range.index := hrange.symm

noncomputable section ClassCubeModule

local instance (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Module (ZMod 3) (classCubeQuotientAdd R) :=
  classCubeQuotientAdd.module R

/-- The class group modulo cubes and its `3`-torsion have the same dimension. -/
theorem classCubeQuotient_finrank_eq_classThreeTorsion
    (F : Type*) [Field F] [NumberField F] :
    Module.finrank (ZMod 3) (classCubeQuotientAdd (𝓞 F)) =
      Module.finrank (ZMod 3) (classThreeTorsionAdd (𝓞 F)) := by
  have hcard : Nat.card (classCubeQuotientAdd (𝓞 F)) =
      Nat.card (classThreeTorsionAdd (𝓞 F)) := by
    change Nat.card (ClassGroup (𝓞 F) ⧸
        (powMonoidHom 3 : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F)).range) =
      Nat.card (powMonoidHom 3 :
        ClassGroup (𝓞 F) →* ClassGroup (𝓞 F)).ker
    exact (natCard_powKernel_eq_quotient (ClassGroup (𝓞 F)) 3).symm
  have hleft := Module.natCard_eq_pow_finrank
    (K := ZMod 3) (V := classCubeQuotientAdd (𝓞 F))
  have hright := Module.natCard_eq_pow_finrank
    (K := ZMod 3) (V := classThreeTorsionAdd (𝓞 F))
  rw [Nat.card_zmod] at hleft hright
  apply Nat.pow_right_injective (by decide : 2 ≤ 3)
  exact hleft.symm.trans (hcard.trans hright)

end ClassCubeModule

/-- Cardinal form of the complete elementary Kummer calculation in the
totally-real cubic case. -/
theorem cubicTotallyReal_kummer_natCard_eq_pow
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    Nat.card (kummerQuotient (R := 𝓞 F) (K := F) 3) =
      3 ^ (2 + Module.finrank (ZMod 3)
        (classThreeTorsionAdd (𝓞 F))) := by
  rw [cubicTotallyReal_natCard_kummerQuotient F hcubic,
    classThreeTorsion_natCard_eq_pow_finrank F, pow_add]
  norm_num

/-- Additive form of the unramified cubic Kummer quotient. -/
abbrev kummerThreeAdd (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :=
  Additive (kummerQuotient (R := R) (K := K) 3)

@[instance_reducible]
noncomputable def kummerThreeAdd.module
    (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Module (ZMod 3) (kummerThreeAdd R K) :=
  AddCommGroup.zmodModule (n := 3) (G := kummerThreeAdd R K) fun q ↦ by
    apply Additive.ext
    rw [toMul_nsmul, toMul_zero]
    refine QuotientGroup.induction_on q.toMul ?_
    intro x
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨(x : Kˣ), ?_⟩
    apply Subtype.ext
    rfl

noncomputable section KummerModule

local instance (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Module (ZMod 3) (kummerThreeAdd R K) :=
  kummerThreeAdd.module R K

/-- The checked Kummer group has dimension two plus the class `3`-rank in
the totally-real cubic case. -/
theorem cubicTotallyReal_kummer_finrank
    (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    Module.finrank (ZMod 3) (kummerThreeAdd (𝓞 F) F) =
      2 + Module.finrank (ZMod 3)
        (classThreeTorsionAdd (𝓞 F)) := by
  have hcard : Nat.card (kummerThreeAdd (𝓞 F) F) =
      3 ^ (2 + Module.finrank (ZMod 3)
        (classThreeTorsionAdd (𝓞 F))) := by
    calc
      Nat.card (kummerThreeAdd (𝓞 F) F) =
          Nat.card (kummerQuotient (R := 𝓞 F) (K := F) 3) :=
        Nat.card_congr Additive.toMul
      _ = 3 ^ (2 + Module.finrank (ZMod 3)
          (classThreeTorsionAdd (𝓞 F))) :=
        cubicTotallyReal_kummer_natCard_eq_pow F hcubic
  let _ : Finite (kummerThreeAdd (𝓞 F) F) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hmoduleCard :=
    Module.natCard_eq_pow_finrank
      (K := ZMod 3) (V := kummerThreeAdd (𝓞 F) F)
  rw [Nat.card_zmod] at hmoduleCard
  exact Nat.pow_right_injective (by decide : 2 ≤ 3)
    (hmoduleCard.symm.trans hcard)

end KummerModule

end Submission.Tower.UnramifiedKummer
