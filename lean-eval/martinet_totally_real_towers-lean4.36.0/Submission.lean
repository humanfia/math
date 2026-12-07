import Mathlib
import Lake.Toml
import Lake.Util.Message
import Lean
import Submission.Helpers
import Submission.FiniteGS.H1Cotangent
import Submission.FiniteGS.GolodShafarevich
import Submission.ShafarevichKoch.FiniteFrontEnd
import Submission.ShafarevichKoch.Assembly
import Submission.ShafarevichKoch.UnramifiedPlaces
import Submission.ShafarevichKoch.ClassGroupTate
import Submission.ShafarevichKoch.UnitNormTateHZero
import Submission.ShafarevichKoch.PrincipalIdealSequence
import Submission.ShafarevichKoch.FieldUnitComparison
import Submission.ShafarevichKoch.FiniteTerminalBound
import Submission.Vendor.SawinTotallyRealTowers.UnramifiedProPRelationRank.Global.MaximalEverywhereUnramifiedProPFiniteSupport
import Submission.Vendor.SawinTotallyRealTowers.UnramifiedProPRelationRank.Global.MaximalEverywhereUnramifiedProPGalois
import Submission.Vendor.SawinTotallyRealTowers.GaloisPCompositum
import Submission.Vendor.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldUnramifiedMaximality

open NumberField
open scoped NumberField IsMulCommutative

namespace Submission

set_option linter.style.haveILetI false in
theorem finite_terminal_shafarevich_koch_bound :
    ∀ (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L]
      [NumberField.IsTotallyReal F] [Algebra F L] [IsGalois F L],
      Module.finrank ℚ F = 3 →
      IsPGroup 3 (L ≃ₐ[F] L) →
      (∀ 𝔭 : Ideal (NumberField.RingOfIntegers F),
        𝔭.IsPrime → 𝔭 ≠ ⊥ →
          Algebra.IsUnramifiedIn (NumberField.RingOfIntegers L) 𝔭) →
      ¬ 3 ∣ NumberField.classNumber L →
      Module.finrank (ZMod 3)
          (groupCohomology.H2
            (Rep.trivial (ZMod 3) (L ≃ₐ[F] L) (ZMod 3))) ≤
        Module.finrank (ZMod 3)
            (groupCohomology.H1
              (Rep.trivial (ZMod 3) (L ≃ₐ[F] L) (ZMod 3))) + 2 := by
  intro F L _ _ _ _ _ _ _ hcubic hP hunramified hclass
  classical
  exact ShafarevichKoch.cohomology_bound_of_unitNorm_injection
    F L hcubic
    (ShafarevichKoch.schurToUnitNormCharacters
      F L hP hunramified hclass)
    (ShafarevichKoch.schurToUnitNormCharacters_injective
      F L hP hunramified hclass)

theorem exists_totallyReal_discr_le_of_discriminant_tower :
    ∀ e A : ℕ, 0 < e → 0 < A →
      (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K)
          (_ : NumberField.IsTotallyReal K),
          Module.finrank ℚ K = e * m ∧
          (NumberField.discr K).natAbs = A ^ m) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K)
          (_ : NumberField.IsTotallyReal K),
          Module.finrank ℚ K = d ∧
          |(NumberField.discr K : ℝ)| ≤ C ^ d := by
  intro e A he hA hTower
  refine ⟨(A : ℝ), ?_, ?_⟩
  · exact_mod_cast hA
  · intro N
    obtain ⟨m, hNm, K, fieldK, numberFieldK, totallyRealK, hdegree, hdiscr⟩ := hTower N
    have hm_degree : m ≤ e * m := by
      calc
        m = 1 * m := by simp
        _ ≤ e * m := Nat.mul_le_mul_right m he
    have hpow : A ^ m ≤ A ^ (e * m) := Nat.pow_le_pow_right hA hm_degree
    refine ⟨e * m, hNm.trans hm_degree, K, fieldK, numberFieldK, totallyRealK, hdegree, ?_⟩
    calc
      |(NumberField.discr K : ℝ)| = ((NumberField.discr K).natAbs : ℝ) := by
        symm
        calc
          ((NumberField.discr K).natAbs : ℝ) =
              ((|(NumberField.discr K)| : ℤ) : ℝ) :=
            Nat.cast_natAbs (NumberField.discr K)
          _ = |(NumberField.discr K : ℝ)| := Int.cast_abs
      _ = (A : ℝ) ^ m := by norm_cast
      _ ≤ (A : ℝ) ^ (e * m) := by exact_mod_cast hpow

/-
The cyclic-cubic construction below is adapted from the unconditional Proposition 3.2 block in
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0), as preserved in
`mathlib-internal` snapshot `7235be24afd6c227b2eb49d07d6e3007c6db1863`, file
`lean-eval-v4.33.0/.../Submission/Tower/CyclicCubicBase.lean`.  The snapshot and this workspace
use the same Lean 4.33.0 and Mathlib revision.  Only the Mathlib-based prime cyclotomic fixed-field
construction needed for `exists_cyclic_cubic_field_of_prime` is retained here.
-/

noncomputable def cube_subgroup_fixedField (r : ℕ) (hr : r.Prime) :
    IntermediateField ℚ (CyclotomicField r ℚ) := by
  classical
  let E := CyclotomicField r ℚ
  letI : Fact r.Prime := ⟨hr⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  letI : IsCyclotomicExtension {r} ℚ E :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := r) (K := ℚ)
  letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois (S := {r}) (K := ℚ) (L := E)
  let hirr : Irreducible (Polynomial.cyclotomic r ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hr.pos
  let e : (E ≃ₐ[ℚ] E) ≃* (ZMod r)ˣ :=
    IsCyclotomicExtension.autEquivPow (L := E) hirr
  let H : Subgroup (E ≃ₐ[ℚ] E) :=
    ((powMonoidHom 3 : (ZMod r)ˣ →* (ZMod r)ˣ).range).map e.symm.toMonoidHom
  exact IntermediateField.fixedField H

set_option linter.style.haveILetI false in
theorem cube_subgroup_fixedField_rel_finrank (r : ℕ) (hr : r.Prime) (hr3 : r % 3 = 1) :
    Module.finrank (cube_subgroup_fixedField r hr) (CyclotomicField r ℚ) = (r - 1) / 3 := by
  classical
  let E := CyclotomicField r ℚ
  letI : Fact r.Prime := ⟨hr⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  letI : IsCyclotomicExtension {r} ℚ E :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := r) (K := ℚ)
  letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois (S := {r}) (K := ℚ) (L := E)
  let hirr : Irreducible (Polynomial.cyclotomic r ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hr.pos
  let e : (E ≃ₐ[ℚ] E) ≃* (ZMod r)ˣ :=
    IsCyclotomicExtension.autEquivPow (L := E) hirr
  let H0 : Subgroup (ZMod r)ˣ :=
    (powMonoidHom 3 : (ZMod r)ˣ →* (ZMod r)ˣ).range
  let H : Subgroup (E ≃ₐ[ℚ] E) := H0.map e.symm.toMonoidHom
  change Module.finrank (IntermediateField.fixedField H) E = (r - 1) / 3
  rw [IntermediateField.finrank_fixedField_eq_card]
  have hcardH : Nat.card H = Nat.card H0 := by
    simpa [H] using
      (Nat.card_congr
        (Subgroup.equivMapOfInjective H0 e.symm.toMonoidHom e.symm.injective).toEquiv).symm
  rw [hcardH]
  rw [IsCyclic.card_powMonoidHom_range (G := (ZMod r)ˣ) (d := 3)]
  have hmod : (r - 1) % 3 = 0 := by
    omega
  have hgcd : (Nat.card (ZMod r)ˣ).gcd 3 = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    exact Nat.gcd_eq_right_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hmod)
  rw [hgcd]
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

set_option linter.style.haveILetI false in
theorem cube_subgroup_fixedField_abs_finrank (r : ℕ) (hr : r.Prime) (hr3 : r % 3 = 1) :
    Module.finrank ℚ (cube_subgroup_fixedField r hr) = 3 := by
  let L := cube_subgroup_fixedField r hr
  let E := CyclotomicField r ℚ
  letI : Algebra ℚ L := L.algebra'
  have hrel : Module.finrank L E = (r - 1) / 3 := by
    simpa [L, E] using cube_subgroup_fixedField_rel_finrank r hr hr3
  letI : Fact r.Prime := ⟨hr⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  letI : IsCyclotomicExtension {r} ℚ E :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := r) (K := ℚ)
  let hirr : Irreducible (Polynomial.cyclotomic r ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hr.pos
  have hE : Module.finrank ℚ E = r - 1 := by
    simpa [Nat.totient_prime hr, E] using
      (IsCyclotomicExtension.finrank (K := ℚ) (L := E) hirr)
  have hmul := Module.finrank_mul_finrank ℚ L E
  rw [hrel, hE] at hmul
  have hrewrite : r - 1 = 3 * ((r - 1) / 3) := by
    omega
  have hmul' : Module.finrank ℚ L * ((r - 1) / 3) = 3 * ((r - 1) / 3) := by
    exact hmul.trans hrewrite
  have htwo : 2 ≤ r := hr.two_le
  have hq : (r - 1) / 3 ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hmul
    omega
  exact (mul_eq_mul_right_iff.mp hmul').resolve_right hq

set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem cyclotomicField_natAbs_discr_prime (r : ℕ) (hr : r.Prime) (_hr3 : r % 3 = 1) :
    (NumberField.discr (CyclotomicField r ℚ)).natAbs = r ^ (r - 2) := by
  classical
  letI : Fact r.Prime := ⟨hr⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  letI : IsCyclotomicExtension {r} ℚ (CyclotomicField r ℚ) :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := r) (K := ℚ)
  rw [IsCyclotomicExtension.Rat.discr_prime r (CyclotomicField r ℚ)]
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul]
  simpa using (Int.natAbs_pow (r : ℤ) (r - 2))

set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem cube_subgroup_fixedField_discr_lower_bound
    (r : ℕ) (hr : r.Prime) (hr3 : r % 3 = 1) :
    r ^ 2 ∣ (NumberField.discr (cube_subgroup_fixedField r hr)).natAbs := by
  let L := cube_subgroup_fixedField r hr
  let E := CyclotomicField r ℚ
  letI : Fact r.Prime := ⟨hr⟩
  have hdeg : Module.finrank ℚ L = 3 := cube_subgroup_fixedField_abs_finrank r hr hr3
  have hgal : IsGalois ℚ L := by
    change IsGalois ℚ (cube_subgroup_fixedField r hr)
    unfold cube_subgroup_fixedField
    classical
    let E := CyclotomicField r ℚ
    letI : Fact r.Prime := ⟨hr⟩
    letI : NeZero r := ⟨hr.ne_zero⟩
    letI : IsCyclotomicExtension {r} ℚ E :=
      CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := r) (K := ℚ)
    letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois (S := {r}) (K := ℚ) (L := E)
    let hirr : Irreducible (Polynomial.cyclotomic r ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hr.pos
    let e : (E ≃ₐ[ℚ] E) ≃* (ZMod r)ˣ :=
      IsCyclotomicExtension.autEquivPow (L := E) hirr
    let H : Subgroup (E ≃ₐ[ℚ] E) :=
      ((powMonoidHom 3 : (ZMod r)ˣ →* (ZMod r)ˣ).range).map e.symm.toMonoidHom
    letI : H.Normal := by
      refine (Subgroup.normal_of_isMulCommutative
        ((powMonoidHom 3 : (ZMod r)ˣ →* (ZMod r)ˣ).range)).map
          e.symm.toMonoidHom ?_
      exact e.symm.surjective
    exact IsGalois.of_fixedField_normal_subgroup (K := ℚ) (L := E) H
  letI : IsGalois ℚ L := hgal
  let pI : Ideal ℤ := Ideal.span ({(r : ℤ)} : Set ℤ)
  letI : pI.IsMaximal := by
    dsimp [pI]
    exact Int.ideal_span_isMaximal_of_prime r
  letI : pI.IsPrime := Ideal.IsMaximal.isPrime (show pI.IsMaximal from inferInstance)
  have hp0 : pI ≠ ⊥ := by
    dsimp [pI]
    simp [hr.ne_zero]
  let D : Ideal (𝓞 L) := differentIdeal ℤ (𝓞 L)
  have hdiscr_dvd : (NumberField.discr L).natAbs ∣ r ^ (r - 2) := by
    have hdiv : NumberField.discr L ∣ NumberField.discr E :=
      NumberField.discr_dvd_discr (K := L) (L := E)
    have hdiv' : ((NumberField.discr L).natAbs : ℤ) ∣ NumberField.discr E := by
      rw [Int.natCast_natAbs, abs_dvd]
      simpa [E] using hdiv
    have hnat : (NumberField.discr L).natAbs ∣ (NumberField.discr E).natAbs :=
      Int.natCast_dvd.mp hdiv'
    simpa [E, cyclotomicField_natAbs_discr_prime r hr hr3] using hnat
  rcases (Nat.dvd_prime_pow hr).mp hdiscr_dvd with ⟨k, hk_le, hk_eq⟩
  have hdiscr_nat_gt_two : 2 < (NumberField.discr L).natAbs := by
    have h := NumberField.abs_discr_gt_two (K := L) (by omega)
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hD_ne_top : D ≠ ⊤ := by
    intro hD
    have : Ideal.absNorm D = 1 := by simpa [hD]
    rw [NumberField.absNorm_differentIdeal (K := L) (𝒪 := 𝓞 L)] at this
    omega
  obtain ⟨P, hPmax, hDP⟩ := Ideal.exists_le_maximal D hD_ne_top
  letI : P.IsMaximal := hPmax
  letI : P.IsPrime := hPmax.isPrime
  have hP_under_max : (P.under ℤ).IsMaximal := Ideal.IsMaximal.under (A := ℤ) P
  have hrpow_mem_P : (algebraMap ℤ (𝓞 L) (r : ℤ)) ^ k ∈ P := by
    have hmemD : ((Ideal.absNorm D : ℕ) : 𝓞 L) ∈ D := Ideal.absNorm_mem D
    have hmemP : ((Ideal.absNorm D : ℕ) : 𝓞 L) ∈ P := hDP hmemD
    rw [NumberField.absNorm_differentIdeal (K := L) (𝒪 := 𝓞 L), hk_eq] at hmemP
    simpa using hmemP
  have hr_mem_P : algebraMap ℤ (𝓞 L) (r : ℤ) ∈ P := by
    exact hPmax.isPrime.mem_of_pow_mem k hrpow_mem_P
  have hp_le_under : pI ≤ P.under ℤ := by
    dsimp [pI]
    rw [Ideal.span_singleton_le_iff_mem]
    simpa [Ideal.under_def] using hr_mem_P
  have hunder_eq : P.under ℤ = pI := by
    rcases (Ideal.isMaximal_def.mp (show pI.IsMaximal from inferInstance)) with ⟨_, hpI_coatom⟩
    by_contra hne
    have hlt : pI < P.under ℤ := lt_of_le_of_ne hp_le_under (by simpa [eq_comm] using hne)
    exact hP_under_max.ne_top (hpI_coatom _ hlt)
  letI : P.LiesOver pI := by
    simpa [hunder_eq] using (Ideal.over_under (A := ℤ) (P := P))
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
  have hP_dvd_D : P ∣ D := Ideal.dvd_iff_le.mpr hDP
  have hnot_unram : ¬ Algebra.IsUnramifiedAt ℤ P := by
    exact (dvd_differentIdeal_iff (A := ℤ) (B := 𝓞 L) (P := P)).mp hP_dvd_D
  have hramP_ne_one : P.ramificationIdx ℤ ≠ 1 := by
    intro hram
    have hunram : Algebra.IsUnramifiedAt ℤ P := by
      exact (Ideal.ramificationIdx_eq_one_iff (q := P) (R := ℤ)).mp hram
    exact hnot_unram hunram
  have hfund0 :
      (pI.primesOver (𝓞 L)).ncard *
        (pI.ramificationIdxIn (𝓞 L) * pI.inertiaDegIn (𝓞 L)) = 3 := by
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (p := pI) (B := 𝓞 L) (G := Gal(L/ℚ))
    rw [IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), hdeg] at h
    simpa using h
  set g : ℕ := (pI.primesOver (𝓞 L)).ncard
  set eIn : ℕ := pI.ramificationIdxIn (𝓞 L)
  set fIn : ℕ := pI.inertiaDegIn (𝓞 L)
  have hfund : g * (eIn * fIn) = 3 := by
    simpa [g, eIn, fIn] using hfund0
  have hramIn_ne_one0 : pI.ramificationIdxIn (𝓞 L) ≠ 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx
      (p := pI) (P := P) (B := 𝓞 L) (G := Gal(L/ℚ))]
    exact hramP_ne_one
  have hramIn_ne_one : eIn ≠ 1 := by
    simpa [eIn] using hramIn_ne_one0
  have he_dvd_three : eIn ∣ 3 := by
    refine ⟨g * fIn, ?_⟩
    calc
      3 = g * (eIn * fIn) := hfund.symm
      _ = eIn * (g * fIn) := by ring
  have he_three : eIn = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp he_dvd_three with h1 | h3
    · exact (hramIn_ne_one h1).elim
    · exact h3
  have hmul : 3 * (g * fIn) = 3 := by
    calc
      3 * (g * fIn) = g * (eIn * fIn) := by rw [he_three]; ring
      _ = 3 := hfund
  have hgf_one : g * fIn = 1 := by
    exact (mul_eq_left₀ (a := 3) (b := g * fIn) (ha := by decide)).mp hmul
  have hg_one : g = 1 := (mul_eq_one.mp hgf_one).1
  have hf_one0 : fIn = 1 := (mul_eq_one.mp hgf_one).2
  have hramIn_three : pI.ramificationIdxIn (𝓞 L) = 3 := by
    simpa [eIn] using he_three
  have hramP_three : P.ramificationIdx ℤ = 3 := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx
      (p := pI) (P := P) (B := 𝓞 L) (G := Gal(L/ℚ))]
    exact hramIn_three
  have hP3 : P ^ 3 ∣ Ideal.map (algebraMap ℤ (𝓞 L)) pI := by
    refine Ideal.dvd_iff_le.mpr ?_
    have hle' : Ideal.map (algebraMap ℤ (𝓞 L)) pI ≤
        P ^ pI.ramificationIdx' P :=
      Ideal.le_pow_ramificationIdx'
    have hcompat : pI.ramificationIdx' P = P.ramificationIdx ℤ :=
      Ideal.ramificationIdx'_eq_ramificationIdx pI P hp0
    have hle : Ideal.map (algebraMap ℤ (𝓞 L)) pI ≤
        P ^ P.ramificationIdx ℤ := by simpa [hcompat] using hle'
    simpa [hramP_three] using hle
  have hP2dvdD : P ^ 2 ∣ D := by
    simpa [D] using
      (pow_sub_one_dvd_differentIdeal (A := ℤ) (B := 𝓞 L) (P := P) (e := 3) hp0 hP3)
  have hinertiaIn_one : pI.inertiaDegIn (𝓞 L) = 1 := by
    simpa [fIn] using hf_one0
  have hinertiaP_one : P.inertiaDeg ℤ = 1 := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg
      (p := pI) (P := P) (B := 𝓞 L) (G := Gal(L/ℚ))]
    exact hinertiaIn_one
  have hnormP' : Ideal.absNorm P = r ^ P.inertiaDeg ℤ := by
    have h := Ideal.absNorm_eq_pow_inertiaDeg' (R := 𝓞 L)
      (P := P) (p := r) hr
    rw [Ideal.inertiaDeg'_eq_inertiaDeg pI P] at h
    simpa [pI] using h
  have hnormP : Ideal.absNorm P = r := by
    rw [hnormP', hinertiaP_one]
    simp
  have hnormP2 : Ideal.absNorm (P ^ 2) = r ^ 2 := by
    rw [map_pow, hnormP]
  have hnorm_dvd : Ideal.absNorm (P ^ 2) ∣ Ideal.absNorm D :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hP2dvdD)
  rw [hnormP2, NumberField.absNorm_differentIdeal (K := L) (𝒪 := 𝓞 L)] at hnorm_dvd
  simpa [D] using hnorm_dvd

theorem cube_subgroup_fixedField_discr_upper_bound
    (r : ℕ) (hr : r.Prime) (hr3 : r % 3 = 1) :
    (NumberField.discr (cube_subgroup_fixedField r hr)).natAbs ∣ r ^ 2 := by
  let L := cube_subgroup_fixedField r hr
  let E := CyclotomicField r ℚ
  let m := (r - 1) / 3
  have hrel : Module.finrank ↥L E = m := by
    simpa [L, E, m] using cube_subgroup_fixedField_rel_finrank r hr hr3
  have hdiscrE : (NumberField.discr E).natAbs = r ^ (r - 2) := by
    simpa [E] using cyclotomicField_natAbs_discr_prime r hr hr3
  have htower : (NumberField.discr E).natAbs =
      Ideal.absNorm (differentIdeal (𝓞 ↥L) (𝓞 E)) * (NumberField.discr ↥L).natAbs ^ m := by
    simpa [hrel] using
      (NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        (K := ↥L) (𝒪 := 𝓞 ↥L) (L := E) (𝒪' := 𝓞 E))
  have hdvd_int : NumberField.discr ↥L ∣ (r ^ (r - 2) : ℤ) := by
    apply dvd_trans (NumberField.discr_dvd_discr (K := ↥L) (L := E))
    have habsE' : ((NumberField.discr E).natAbs : ℤ) = (r ^ (r - 2) : ℤ) := by
      exact_mod_cast hdiscrE
    have habsE : |NumberField.discr E| = (r ^ (r - 2) : ℤ) := by
      simpa [Int.natCast_natAbs] using habsE'
    rw [← habsE]
    exact (dvd_abs _ _).2 dvd_rfl
  have hdvd_nat : (NumberField.discr ↥L).natAbs ∣ r ^ (r - 2) := by
    exact Int.dvd_natCast.mp hdvd_int
  obtain ⟨k, hk_top, hkpow⟩ := (Nat.dvd_prime_pow hr).mp hdvd_nat
  have hdvdpow : (NumberField.discr ↥L).natAbs ^ m ∣ r ^ (r - 2) := by
    refine ⟨Ideal.absNorm (differentIdeal (𝓞 ↥L) (𝓞 E)), ?_⟩
    calc
      r ^ (r - 2) = (NumberField.discr E).natAbs := hdiscrE.symm
      _ = Ideal.absNorm (differentIdeal (𝓞 ↥L) (𝓞 E)) *
          (NumberField.discr ↥L).natAbs ^ m := htower
      _ = (NumberField.discr ↥L).natAbs ^ m *
          Ideal.absNorm (differentIdeal (𝓞 ↥L) (𝓞 E)) := by
        rw [Nat.mul_comm]
  have hkm_le : k * m ≤ r - 2 := by
    have hdvdpow' : r ^ (k * m) ∣ r ^ (r - 2) := by
      simpa [hkpow, Nat.pow_mul] using hdvdpow
    rcases (Nat.dvd_prime_pow hr).mp hdvdpow' with ⟨t, htle, ht⟩
    have hkt : k * m = t := by
      exact (Nat.pow_right_injective hr.two_le) ht
    omega
  have hmod : (r - 1) % 3 = 0 := by
    omega
  have hm_three : 3 * m = r - 1 := by
    dsimp [m]
    omega
  have hk_le_two : k ≤ 2 := by
    by_contra hk_gt
    have hk3 : 3 ≤ k := by omega
    have hmul : 3 * m ≤ k * m := Nat.mul_le_mul_right m hk3
    omega
  rw [hkpow]
  refine ⟨r ^ (2 - k), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le hk_le_two]

theorem cube_subgroup_fixedField_discr (r : ℕ) (hr : r.Prime) (hr3 : r % 3 = 1) :
    (NumberField.discr (cube_subgroup_fixedField r hr)).natAbs = r ^ 2 := by
  exact Nat.dvd_antisymm
    (cube_subgroup_fixedField_discr_upper_bound r hr hr3)
    (cube_subgroup_fixedField_discr_lower_bound r hr hr3)

set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem cyclic_cubic_subfield_exists_local (r : ℕ) (hr : r.Prime) (hr3 : r % 3 = 1) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : NumberField L)
      (_ : IsTotallyReal L) (_ : IsGalois ℚ L)
      (_ : Algebra L (CyclotomicField r ℚ)),
      Module.finrank ℚ L = 3 ∧
      (NumberField.discr L).natAbs = r ^ 2 := by
  classical
  let E := CyclotomicField r ℚ
  let L : IntermediateField ℚ E := cube_subgroup_fixedField r hr
  letI : Fact r.Prime := ⟨hr⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  letI : IsCyclotomicExtension {r} ℚ E :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := r) (K := ℚ)
  letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois (S := {r}) (K := ℚ) (L := E)
  let hirr : Irreducible (Polynomial.cyclotomic r ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hr.pos
  let e : (E ≃ₐ[ℚ] E) ≃* (ZMod r)ˣ :=
    IsCyclotomicExtension.autEquivPow (L := E) hirr
  let H0 : Subgroup (ZMod r)ˣ := (powMonoidHom 3 : (ZMod r)ˣ →* (ZMod r)ˣ).range
  let H : Subgroup (E ≃ₐ[ℚ] E) := H0.map e.symm.toMonoidHom
  have hL : L = IntermediateField.fixedField H := by
    unfold L cube_subgroup_fixedField
    simp [E, e, H0, H]
  have hH0_normal : H0.Normal := by
    infer_instance
  have hH_normal : H.Normal := by
    simpa [H, H0] using hH0_normal.map e.symm.toMonoidHom e.symm.surjective
  letI : H.Normal := hH_normal
  have hGalL : IsGalois ℚ (IntermediateField.fixedField H) :=
    IsGalois.of_fixedField_normal_subgroup (K := ℚ) (L := E) H
  have hGalL' : IsGalois ℚ L := by
    rw [hL]
    infer_instance
  have hfinrank : Module.finrank ℚ L = 3 := by
    calc
      Module.finrank ℚ L = L.fixingSubgroup.index := by
        simpa using IntermediateField.finrank_eq_fixingSubgroup_index (L := L)
      _ = H.index := by rw [hL, IntermediateField.fixingSubgroup_fixedField]
      _ = H0.index := by
        simpa [H0, H] using (Subgroup.index_map_equiv (e := e.symm) (H := H0))
      _ = (Nat.card ((ZMod r)ˣ)).gcd 3 := by
        simpa [H0] using (IsCyclic.index_powMonoidHom_range (G := (ZMod r)ˣ) (d := 3))
      _ = (r - 1).gcd 3 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
      _ = 3 := by
        have hmod : (r - 1) % 3 = 0 := by
          omega
        have hdiv : 3 ∣ r - 1 :=
          (Nat.modEq_zero_iff_dvd).mp
            (show r - 1 ≡ 0 [MOD 3] by simpa [Nat.ModEq] using hmod)
        exact (gcd_eq_right_iff (r - 1) 3 rfl).2 hdiv
  let gaut : E ≃ₐ[ℚ] E := e.symm (-1)
  have hg_mem : gaut ∈ H := by
    have hneg : (-1 : (ZMod r)ˣ) ∈ H0 := by
      refine ⟨(-1 : (ZMod r)ˣ), ?_⟩
      exact Odd.neg_one_pow (show Odd 3 by decide)
    simpa [gaut, H] using hneg
  have hg_zeta :
      gaut (IsCyclotomicExtension.zeta r ℚ E) =
        (IsCyclotomicExtension.zeta r ℚ E) ^ (r - 1) := by
    let hζ := IsCyclotomicExtension.zeta_spec r ℚ E
    have hpow := hζ.autToPow_spec (R := ℚ) gaut
    have heq : hζ.autToPow ℚ gaut = (-1 : (ZMod r)ˣ) := by
      change e gaut = (-1 : (ZMod r)ˣ)
      simp [gaut]
    rw [heq] at hpow
    have hval : (((-1 : (ZMod r)ˣ) : ZMod r).val) = r - 1 := by
      change (- (1 : ZMod r)).val = r - 1
      have h1 : (1 : ZMod r) ≠ 0 := by
        exact zero_ne_one.symm
      letI : NeZero (1 : ZMod r) := ⟨h1⟩
      rw [ZMod.val_neg_of_ne_zero (a := (1 : ZMod r))]
      rw [ZMod.val_one'' hr.ne_one]
    rw [hval] at hpow
    simpa using hpow.symm
  have hle : L.toSubfield ≤ NumberField.maximalRealSubfield E := by
    intro x hx
    rw [NumberField.mem_maximalRealSubfield_iff (K := E)]
    intro φ
    let ψ : E →+* ℂ := NumberField.ComplexEmbedding.conjugate φ
    have hbase : φ.comp (algebraMap ℚ E) = ψ.comp (algebraMap ℚ E) := by
      ext q
      simp [ψ, NumberField.ComplexEmbedding.conjugate]
    obtain ⟨σ, hσ⟩ :=
      NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) (K := E) φ ψ hbase
    have hσ' : NumberField.ComplexEmbedding.IsConj φ σ.symm := by
      dsimp [NumberField.ComplexEmbedding.IsConj, ψ] at *
      simpa using hσ.symm
    have hσeq : σ.symm = gaut := by
      apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq
        (S := ({r} : Set ℕ)) (A := ℚ) (B := E)
      intro m hm hm0
      have hm' : m = r := by simpa using hm
      subst m
      refine ⟨IsCyclotomicExtension.zeta r ℚ E, IsCyclotomicExtension.zeta_spec r ℚ E, ?_⟩
      apply φ.injective
      let ζ := IsCyclotomicExtension.zeta r ℚ E
      have hζ : IsPrimitiveRoot ζ r := IsCyclotomicExtension.zeta_spec r ℚ E
      have hφζ : IsPrimitiveRoot (φ ζ) r := hζ.map_of_injective φ.injective
      have hconjζ : star (φ ζ) = (φ ζ)⁻¹ := by
        simpa [ζ] using Complex.conj_rootsOfUnity (hζ := (hφζ.toRootsOfUnity).2)
      have hneζ : ζ ≠ 0 := hζ.ne_zero hr.ne_zero
      have hne : φ ζ ≠ 0 := by
        intro hz
        apply hneζ
        have hz' : φ ζ = φ 0 := by simpa using hz
        exact φ.injective hz'
      have hpowinv : (φ ζ) ^ (r - 1) = (φ ζ)⁻¹ := by
        calc
          (φ ζ) ^ (r - 1) = (φ ζ) ^ r * ((φ ζ) ^ 1)⁻¹ := by
            rw [pow_sub₀ _ hne (show 1 ≤ r by omega)]
          _ = 1 * ((φ ζ) ^ 1)⁻¹ := by rw [hφζ.pow_eq_one]
          _ = (φ ζ)⁻¹ := by simp
      calc
        φ (σ.symm ζ) = star (φ ζ) := hσ'.eq _
        _ = (φ ζ)⁻¹ := hconjζ
        _ = (φ ζ) ^ (r - 1) := hpowinv.symm
        _ = φ (gaut ζ) := by rw [hg_zeta, map_pow]
    have hxfix : gaut x = x := by
      have hx' : x ∈ IntermediateField.fixedField H := by simpa [hL] using hx
      exact (IntermediateField.mem_fixedField_iff (H := H) x).1 hx' gaut hg_mem
    have hxconj : φ (gaut x) = star (φ x) := hσeq ▸ hσ'.eq x
    rw [hxfix] at hxconj
    simpa using hxconj.symm
  have htotallyReal : IsTotallyReal L := by
    have htotSub : IsTotallyReal L.toSubfield :=
      (NumberField.isTotallyReal_iff_le_maximalRealSubfield
        (K := E) (E := L.toSubfield)).2 hle
    simpa using htotSub
  refine ⟨L, inferInstance, inferInstance, inferInstance, htotallyReal,
    hGalL', inferInstance, ?_⟩
  exact ⟨hfinrank, by simpa [L] using cube_subgroup_fixedField_discr r hr hr3⟩

set_option linter.style.haveILetI false in
theorem exists_cyclic_cubic_field_of_prime (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (_ : NumberField.IsTotallyReal L) (_ : IsGalois ℚ L),
      Module.finrank ℚ L = 3 ∧
      (NumberField.discr L).natAbs = q ^ 2 ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* Multiplicative (ZMod 3)) := by
  classical
  rcases cyclic_cubic_subfield_exists_local q hq hq3 with
    ⟨L, _instField, _instCharZero, _instNumberField, _instTotallyReal,
      _instGalois, _instAlgebra, hdegree, hdiscr⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    hdegree, hdiscr, ?_⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcardL : Nat.card (L ≃ₐ[ℚ] L) = 3 := by
    simpa [hdegree] using (IsGalois.card_aut_eq_finrank ℚ L)
  have hcardZ : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact ⟨mulEquivOfPrimeCardEq hcardL hcardZ⟩

/-
The inertia argument below is adapted from TauCeti, commit
`6efdf55ff8a3cf3a99c5726c7fae5144180b1986` (Apache-2.0), especially
`TauCeti/NumberTheory/NumberField/Inertia.lean`. The snapshot uses a newer Mathlib revision, so
the small compatibility lemmas needed here are included explicitly against this project's pinned
Mathlib.
-/

theorem inertia_card_eq_ramificationIdx
    (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain R] [IsDomain S]
    [Module.Finite R S] [Module.Flat R S] (G : Type*) [Group G] [Finite G]
    [MulSemiringAction G S] [IsGaloisGroup G R S] (P : Ideal S) [P.IsPrime]
    [PerfectField (P.under R).ResidueField] :
    Nat.card (P.inertia G) = P.ramificationIdx R :=
  (Ideal.card_inertia_eq_ramificationIdxIn (G := G) (P.under R) P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx (P.under R) P G)

theorem inertia_subgroup_index_eq_fixedField_finrank
    {G : Type*} [Group G] (H : Subgroup G) (E F K : Type*) [Field E] [Field F] [Field K]
    [Algebra E F] [Algebra F K] [Algebra E K] [IsScalarTower E F K]
    [FiniteDimensional F K] [MulSemiringAction G K] [IsGaloisGroup G E K]
    [IsGaloisGroup H F K] :
    H.index = Module.finrank E F := by
  have h : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_card H
  rw [IsGaloisGroup.card_eq_finrank H F K, IsGaloisGroup.card_eq_finrank G E K,
    ← Module.finrank_mul_finrank E F K] at h
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h

theorem number_field_finrank_eq_one_of_all_ramificationIdx_eq_one
    {F : Type*} [Field F] [NumberField F]
    (h : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → q.ramificationIdx ℤ = 1) :
    Module.finrank ℚ F = 1 := by
  by_contra hne
  obtain ⟨p, hp, hnu⟩ :=
    NumberField.exists_not_isUnramifiedIn (K := F) (𝒪 := 𝓞 F) hne
  refine hnu (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr fun q _ hqp => ?_)
  have : q.LiesOver (Ideal.span {(p : ℤ)}) := hqp
  refine h q inferInstance (Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(p : ℤ)}) ?_ q)
  simpa using hp.ne_zero

/-
The compositum construction below is adapted from the unconditional Proposition 3.2 block in
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0), as preserved in the
`mathlib-internal` snapshot `7235be24afd6c227b2eb49d07d6e3007c6db1863`, file
`lean-eval-v4.33.0/.../Submission/Tower/CyclicCubicBase.lean`.  The snapshot and this workspace
use Lean 4.33.0 and Mathlib revision `6f1ef4e5dd604a435bddba4747b13970cd65d2a1`.
Only the common-closure compositum, elementary-abelian classification, discriminant recurrence,
and discriminant-forced ramification argument needed for
`exists_elementary_abelian_cubic_compositum` are retained and reduced to the selected node's
exact interface.
-/

set_option linter.style.haveILetI false in
theorem elementary_abelian_three_mulEquiv (n : ℕ) (G : Type) [Group G] [Fintype G]
    (hpow : ∀ g : G, g ^ 3 = 1)
    (hcomm : ∀ g h : G, g * h = h * g)
    (hcard : Nat.card G = 3 ^ n) :
    Nonempty (G ≃* Multiplicative (Fin n → ZMod 3)) := by
  letI : CommGroup G := { ‹Group G› with
    mul_comm := hcomm }
  let A := Additive G
  have h3smul : ∀ x : A, (3 : ℕ) • x = 0 := by
    intro x
    change x.toMul ^ 3 = 1
    simpa using hpow x.toMul
  letI : Module (ZMod 3) A := AddCommGroup.zmodModule (n := 3) h3smul
  have hpow_card : 3 ^ Module.finrank (ZMod 3) A = Fintype.card A := by
    simpa using (FiniteField.pow_finrank_eq_card 3 A)
  have hfinrank : Module.finrank (ZMod 3) A = n := by
    have hcardA : Fintype.card A = 3 ^ n := by
      simpa [A] using hcard
    rw [hcardA] at hpow_card
    exact Nat.pow_right_injective (by decide : 1 < 3) hpow_card
  let e : A ≃ₗ[ZMod 3] (Fin n → ZMod 3) :=
    LinearEquiv.ofFinrankEq (R := ZMod 3) A (Fin n → ZMod 3) (by
      rw [hfinrank, Module.finrank_fin_fun])
  exact ⟨e.toAddEquiv.toMultiplicativeRight⟩

theorem fun_zmod3_equiv_pow_three_and_comm (n : ℕ) (G : Type) [Group G]
    (e : G ≃* Multiplicative (Fin n → ZMod 3)) :
    (∀ g : G, g ^ 3 = 1) ∧
    (∀ g h : G, g * h = h * g) := by
  constructor
  · intro g
    apply e.injective
    rw [map_pow, map_one]
    ext i
    simp [pow_succ]
    ring_nf
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [h3]
  · intro g h
    apply e.injective
    rw [map_mul, map_mul]
    exact mul_comm (e g) (e h)

theorem nonempty_mulEquiv_transport_autCongr
    (F K L G : Type) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Group G] (e : K ≃ₐ[F] L) :
    Nonempty ((K ≃ₐ[F] K) ≃* G) → Nonempty ((L ≃ₐ[F] L) ≃* G) := by
  rintro ⟨η⟩
  exact ⟨(AlgEquiv.autCongr e).symm.trans η⟩

structure ElementaryCubicCompositumData (n disc : ℕ) where
  M : Type
  field_M : Field M
  numberField_M : NumberField M
  totallyReal_M : IsTotallyReal M
  galoisQM : IsGalois ℚ M
  finrankQM : Module.finrank ℚ M = 3 ^ n
  absGalM : Nonempty ((M ≃ₐ[ℚ] M) ≃* Multiplicative (Fin n → ZMod 3))
  discrM_eq : (NumberField.discr M).natAbs = disc

set_option linter.style.haveILetI false in
theorem elementary_cubic_compositum_base (r : Fin 1 → ℕ)
    (hr_prime : ∀ i, (r i).Prime)
    (_hr_inj : Function.Injective r)
    (hr_mod3 : ∀ i, r i % 3 = 1) :
    Nonempty (ElementaryCubicCompositumData 1
      ((∏ i, r i) ^ (2 * 3 ^ (1 - 1)))) := by
  classical
  rcases exists_cyclic_cubic_field_of_prime (r 0) (hr_prime 0) (hr_mod3 0) with
    ⟨L, _instFieldL, _instNumberFieldL, _instTotallyRealL, _instGaloisQL,
      hfinrankL, hdiscrL, habsGalL⟩
  let eFin : Multiplicative (ZMod 3) ≃* Multiplicative (Fin 1 → ZMod 3) :=
    { toFun := fun z => Multiplicative.ofAdd (fun _ => Multiplicative.toAdd z)
      invFun := fun f => Multiplicative.ofAdd (Multiplicative.toAdd f 0)
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro f
        change (fun _ => Multiplicative.toAdd f 0) = Multiplicative.toAdd f
        funext i
        fin_cases i
        rfl
      map_mul' := by
        intro a b
        rfl }
  have habsGal1 : Nonempty ((L ≃ₐ[ℚ] L) ≃* Multiplicative (Fin 1 → ZMod 3)) :=
    ⟨(Classical.choice habsGalL).trans eFin⟩
  exact ⟨{
    M := L
    field_M := inferInstance
    numberField_M := inferInstance
    totallyReal_M := inferInstance
    galoisQM := inferInstance
    finrankQM := by simpa using hfinrankL
    absGalM := habsGal1
    discrM_eq := by simpa using hdiscrL
  }⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem elementary_cubic_compositum_step
    (k : ℕ) (r : Fin (k + 1) → ℕ)
    (hr_prime : ∀ i, (r i).Prime)
    (_hr_inj : Function.Injective r)
    (_hr_mod3 : ∀ i, r i % 3 = 1)
    (d : ElementaryCubicCompositumData (k + 1)
      ((∏ i, r i) ^ (2 * 3 ^ k)))
    (s : ℕ) (hs_prime : s.Prime) (hs_ne : ∀ i, r i ≠ s)
    (hs_mod3 : s % 3 = 1) :
    Nonempty (ElementaryCubicCompositumData (k + 2)
      (((∏ i, r i) * s) ^ (2 * 3 ^ (k + 1)))) := by
  classical
  letI : Field d.M := d.field_M
  letI : NumberField d.M := d.numberField_M
  letI : IsTotallyReal d.M := d.totallyReal_M
  letI : IsGalois ℚ d.M := d.galoisQM
  rcases exists_cyclic_cubic_field_of_prime s hs_prime hs_mod3 with
    ⟨L, hFieldL, hNumberFieldL, hTRL, hGQL, hfinQL, hdiscrL, habsGalL⟩
  letI : Field L := hFieldL
  letI : NumberField L := hNumberFieldL
  letI : IsTotallyReal L := hTRL
  letI : IsGalois ℚ L := hGQL
  let iM : d.M →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let iL : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let K1 : IntermediateField ℚ (AlgebraicClosure ℚ) := iM.fieldRange
  let K2 : IntermediateField ℚ (AlgebraicClosure ℚ) := iL.fieldRange
  let eM : d.M ≃ₐ[ℚ] K1 :=
    IntermediateField.topEquiv.symm.trans
      ((IntermediateField.equivMap (⊤ : IntermediateField ℚ d.M) iM).trans
        (IntermediateField.equivOfEq
          (by simpa [K1] using (AlgHom.fieldRange_eq_map iM).symm)))
  let eL : L ≃ₐ[ℚ] K2 :=
    IntermediateField.topEquiv.symm.trans
      ((IntermediateField.equivMap (⊤ : IntermediateField ℚ L) iL).trans
        (IntermediateField.equivOfEq
          (by simpa [K2] using (AlgHom.fieldRange_eq_map iL).symm)))
  letI : FiniteDimensional ℚ K1 :=
    FiniteDimensional.of_injective eM.symm.toLinearMap eM.symm.injective
  letI : FiniteDimensional ℚ K2 :=
    FiniteDimensional.of_injective eL.symm.toLinearMap eL.symm.injective
  letI : NumberField K1 := NumberField.of_module_finite ℚ K1
  letI : NumberField K2 := NumberField.of_module_finite ℚ K2
  letI : IsTotallyReal K1 := IsTotallyReal.ofRingEquiv eM.toRingEquiv
  letI : IsTotallyReal K2 := IsTotallyReal.ofRingEquiv eL.toRingEquiv
  letI : IsGalois ℚ K1 := IsGalois.of_algEquiv eM
  letI : IsGalois ℚ K2 := IsGalois.of_algEquiv eL
  have hK1_subfield_tot :
      IsTotallyReal (K1.toSubfield : Subfield (AlgebraicClosure ℚ)) := by
    simpa using (show IsTotallyReal K1 from inferInstance)
  have hK2_subfield_tot :
      IsTotallyReal (K2.toSubfield : Subfield (AlgebraicClosure ℚ)) := by
    simpa using (show IsTotallyReal K2 from inferInstance)
  have hM0_subfield_tot :
      IsTotallyReal (K1.toSubfield ⊔ K2.toSubfield : Subfield (AlgebraicClosure ℚ)) := by
    letI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) :=
      AlgebraicClosure.isAlgebraic (k := ℚ)
    letI : IsTotallyReal (K1.toSubfield : Subfield (AlgebraicClosure ℚ)) :=
      hK1_subfield_tot
    letI : IsTotallyReal (K2.toSubfield : Subfield (AlgebraicClosure ℚ)) :=
      hK2_subfield_tot
    exact NumberField.isTotallyReal_sup
      (K := AlgebraicClosure ℚ) (E := K1.toSubfield) (F := K2.toSubfield)
  have hSubEq :
      (K1.toSubfield ⊔ K2.toSubfield : Subfield (AlgebraicClosure ℚ)) =
        ((K1 ⊔ K2 : IntermediateField ℚ (AlgebraicClosure ℚ)).toSubfield) := by
    simpa [IntermediateField.sup_toSubfield]
  have hM0_subfield2 :
      IsTotallyReal ↥(((K1 ⊔ K2 : IntermediateField ℚ (AlgebraicClosure ℚ)).toSubfield) :
        Subfield (AlgebraicClosure ℚ)) := by
    exact cast
      (by
        simpa using congrArg
          (fun U : Subfield (AlgebraicClosure ℚ) => IsTotallyReal ↥U) hSubEq)
      hM0_subfield_tot
  have hN1 : Normal ℚ ↥K1 := by infer_instance
  have hN2 : Normal ℚ ↥K2 := by infer_instance
  let M0 : IntermediateField ℚ (AlgebraicClosure ℚ) := K1 ⊔ K2
  letI : FiniteDimensional ℚ M0 := by infer_instance
  letI : NumberField M0 := NumberField.of_module_finite ℚ M0
  letI : IsTotallyReal M0 := by
    simpa [M0] using hM0_subfield2
  letI : Normal ℚ ↥M0 := by
    let h' : Normal ℚ ↥(K1 ⊔ K2 : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
      @IntermediateField.normal_sup ℚ (AlgebraicClosure ℚ) _ _ _ K1 K2 hN1 hN2
    simpa [M0] using h'
  letI : Algebra.IsSeparable ℚ ↥M0 := by infer_instance
  letI : IsGalois ℚ ↥M0 := {}
  let J1 : IntermediateField ℚ M0 :=
    IntermediateField.restrict (show K1 ≤ M0 by dsimp [M0]; exact le_sup_left)
  let J2 : IntermediateField ℚ M0 :=
    IntermediateField.restrict (show K2 ≤ M0 by dsimp [M0]; exact le_sup_right)
  have eJ1 : K1 ≃ₐ[ℚ] J1 :=
    IntermediateField.restrictAlgEquiv
      (show K1 ≤ M0 by dsimp [M0]; exact le_sup_left)
  have eJ2 : K2 ≃ₐ[ℚ] J2 :=
    IntermediateField.restrictAlgEquiv
      (show K2 ≤ M0 by dsimp [M0]; exact le_sup_right)
  letI : IsGalois ℚ ↥J1 := IsGalois.of_algEquiv eJ1
  letI : IsGalois ℚ ↥J2 := IsGalois.of_algEquiv eJ2
  have hNJ1 : Normal ℚ ↥J1 := Normal.of_algEquiv eJ1
  have hNJ2 : Normal ℚ ↥J2 := Normal.of_algEquiv eJ2
  letI : Normal ℚ ↥J1 := hNJ1
  letI : Normal ℚ ↥J2 := hNJ2
  have hJsup : J1 ⊔ J2 = ⊤ := by
    apply (IntermediateField.lift_injective M0)
    calc
      IntermediateField.lift (F := M0) (J1 ⊔ J2) =
          IntermediateField.lift (F := M0) J1 ⊔ IntermediateField.lift (F := M0) J2 := by
        simpa using
          (IntermediateField.lift_sup
            (F := ℚ) (E := AlgebraicClosure ℚ) M0 J1 J2)
      _ = K1 ⊔ K2 := by
        rw [IntermediateField.lift_restrict, IntermediateField.lift_restrict]
      _ = IntermediateField.lift (F := M0) (⊤ : IntermediateField ℚ M0) := by
        exact (IntermediateField.lift_top
          (F := ℚ) (E := AlgebraicClosure ℚ) M0).symm
  let ρ1 : (M0 ≃ₐ[ℚ] M0) →* (J1 ≃ₐ[ℚ] J1) :=
    AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := M0) J1
  let ρ2 : (M0 ≃ₐ[ℚ] M0) →* (J2 ≃ₐ[ℚ] J2) :=
    AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := M0) J2
  have hpair_injective :
      Function.Injective (fun τ : M0 ≃ₐ[ℚ] M0 => (ρ1 τ, ρ2 τ)) := by
    intro τ υ hτυ
    have h1 : ρ1 τ = ρ1 υ := congrArg Prod.fst hτυ
    have h2 : ρ2 τ = ρ2 υ := congrArg Prod.snd hτυ
    have h1one : ρ1 (τ * υ⁻¹) = 1 := by
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    have h2one : ρ2 (τ * υ⁻¹) = 1 := by
      rw [map_mul, map_inv, h2, mul_inv_cancel]
    have hfix1 : τ * υ⁻¹ ∈ J1.fixingSubgroup := by
      rw [← @IntermediateField.restrictNormalHom_ker ℚ M0 _ _ _ J1 hNJ1]
      change AlgEquiv.restrictNormalHom J1 (τ * υ⁻¹) = 1
      simpa only [ρ1] using h1one
    have hfix2 : τ * υ⁻¹ ∈ J2.fixingSubgroup := by
      rw [← @IntermediateField.restrictNormalHom_ker ℚ M0 _ _ _ J2 hNJ2]
      change AlgEquiv.restrictNormalHom J2 (τ * υ⁻¹) = 1
      simpa only [ρ2] using h2one
    have hfix : τ * υ⁻¹ ∈ (J1 ⊔ J2).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
      exact ⟨hfix1, hfix2⟩
    rw [hJsup, IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hfix
    apply (mul_right_injective υ)
    simpa [mul_assoc] using
      congrArg (fun g : M0 ≃ₐ[ℚ] M0 => g * υ) hfix
  obtain ⟨galJ1⟩ :=
    nonempty_mulEquiv_transport_autCongr ℚ d.M J1
      (Multiplicative (Fin (k + 1) → ZMod 3)) (eM.trans eJ1) d.absGalM
  obtain ⟨galJ2⟩ :=
    nonempty_mulEquiv_transport_autCongr ℚ L J2
      (Multiplicative (ZMod 3)) (eL.trans eJ2) habsGalL
  have hfinQJ1 : Module.finrank ℚ J1 = 3 ^ (k + 1) := by
    rw [← (eM.trans eJ1).toLinearEquiv.finrank_eq]
    exact d.finrankQM
  have hfinQJ2 : Module.finrank ℚ J2 = 3 := by
    rw [← (eL.trans eJ2).toLinearEquiv.finrank_eq]
    exact hfinQL
  have hdiscrJ1 :
      (NumberField.discr J1).natAbs = (∏ i, r i) ^ (2 * 3 ^ k) := by
    have hEq : NumberField.discr d.M = NumberField.discr J1 :=
      NumberField.discr_eq_discr_of_algEquiv (K := d.M) (L := J1) (eM.trans eJ1)
    calc
      (NumberField.discr J1).natAbs = (NumberField.discr d.M).natAbs := by
        simpa using congrArg Int.natAbs hEq.symm
      _ = (∏ i, r i) ^ (2 * 3 ^ k) := d.discrM_eq
  have hdiscrJ2 : (NumberField.discr J2).natAbs = s ^ 2 := by
    have hEq : NumberField.discr L = NumberField.discr J2 :=
      NumberField.discr_eq_discr_of_algEquiv (K := L) (L := J2) (eL.trans eJ2)
    calc
      (NumberField.discr J2).natAbs = (NumberField.discr L).natAbs := by
        simpa using congrArg Int.natAbs hEq.symm
      _ = s ^ 2 := hdiscrL
  have hcopJ_nat :
      Nat.Coprime (NumberField.discr J1).natAbs (NumberField.discr J2).natAbs := by
    have hcop_prod : Nat.Coprime (∏ i, r i) s := by
      rw [Nat.coprime_fintype_prod_left_iff]
      intro i
      exact (Nat.coprime_primes (hr_prime i) hs_prime).2 (hs_ne i)
    have hpos : 0 < 2 * 3 ^ k := by positivity
    have hcop_pow_left : Nat.Coprime ((∏ i, r i) ^ (2 * 3 ^ k)) s :=
      (Nat.coprime_pow_left_iff hpos _ _).2 hcop_prod
    have hcop_pow : Nat.Coprime ((∏ i, r i) ^ (2 * 3 ^ k)) (s ^ 2) :=
      (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).2 hcop_pow_left
    simpa [hdiscrJ1, hdiscrJ2] using hcop_pow
  have hcopJ : IsCoprime (NumberField.discr J1) (NumberField.discr J2) :=
    (Int.isCoprime_iff_nat_coprime).2 hcopJ_nat
  have hJ1lin : J1.LinearDisjoint J2 :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr (L := M0) J1 J2 hcopJ
  have hfinSup :
      Module.finrank ℚ (J1 ⊔ J2 : IntermediateField ℚ M0) =
        Module.finrank ℚ J1 * Module.finrank ℚ J2 :=
    IntermediateField.LinearDisjoint.finrank_sup hJ1lin
  have hfinM0_mul :
      Module.finrank ℚ M0 = Module.finrank ℚ J1 * Module.finrank ℚ J2 := by
    calc
      Module.finrank ℚ M0 = Module.finrank ℚ (⊤ : IntermediateField ℚ M0) := by simp
      _ = Module.finrank ℚ (J1 ⊔ J2 : IntermediateField ℚ M0) := by rw [← hJsup]
      _ = Module.finrank ℚ J1 * Module.finrank ℚ J2 := hfinSup
  have hfinM0 : Module.finrank ℚ M0 = 3 ^ (k + 2) := by
    calc
      Module.finrank ℚ M0 = Module.finrank ℚ J1 * Module.finrank ℚ J2 := hfinM0_mul
      _ = 3 ^ (k + 1) * 3 := by rw [hfinQJ1, hfinQJ2]
      _ = 3 ^ (k + 2) := by
        simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hpowcommJ1 :
      (∀ σ : J1 ≃ₐ[ℚ] J1, σ ^ 3 = 1) ∧
      (∀ σ τ : J1 ≃ₐ[ℚ] J1, σ * τ = τ * σ) :=
    fun_zmod3_equiv_pow_three_and_comm (k + 1) (J1 ≃ₐ[ℚ] J1) galJ1
  rcases hpowcommJ1 with ⟨hpowJ1, hcommJ1⟩
  let eZ3 : Multiplicative (ZMod 3) ≃* Multiplicative (Fin 1 → ZMod 3) :=
    ((MulEquiv.funMultiplicative (ι := Fin 1) (G := ZMod 3)).trans
      (MulEquiv.funUnique (α := Fin 1) (M := Multiplicative (ZMod 3)))).symm
  have hpowcommJ2 :
      (∀ σ : J2 ≃ₐ[ℚ] J2, σ ^ 3 = 1) ∧
      (∀ σ τ : J2 ≃ₐ[ℚ] J2, σ * τ = τ * σ) :=
    fun_zmod3_equiv_pow_three_and_comm 1 (J2 ≃ₐ[ℚ] J2) (galJ2.trans eZ3)
  rcases hpowcommJ2 with ⟨hpowJ2, hcommJ2⟩
  have hpowM0 : ∀ τ : M0 ≃ₐ[ℚ] M0, τ ^ 3 = 1 := by
    intro τ
    apply hpair_injective
    refine Prod.ext ?_ ?_
    · calc
        ρ1 (τ ^ 3) = (ρ1 τ) ^ 3 := by rw [MonoidHom.map_pow]
        _ = 1 := hpowJ1 _
        _ = ρ1 1 := by simp [ρ1]
    · calc
        ρ2 (τ ^ 3) = (ρ2 τ) ^ 3 := by rw [MonoidHom.map_pow]
        _ = 1 := hpowJ2 _
        _ = ρ2 1 := by simp [ρ2]
  have hcommM0 : ∀ τ υ : M0 ≃ₐ[ℚ] M0, τ * υ = υ * τ := by
    intro τ υ
    apply hpair_injective
    refine Prod.ext ?_ ?_
    · calc
        ρ1 (τ * υ) = ρ1 τ * ρ1 υ := by rw [MonoidHom.map_mul]
        _ = ρ1 υ * ρ1 τ := hcommJ1 _ _
        _ = ρ1 (υ * τ) := by rw [MonoidHom.map_mul]
    · calc
        ρ2 (τ * υ) = ρ2 τ * ρ2 υ := by rw [MonoidHom.map_mul]
        _ = ρ2 υ * ρ2 τ := hcommJ2 _ _
        _ = ρ2 (υ * τ) := by rw [MonoidHom.map_mul]
  have hcardM0 : Nat.card (M0 ≃ₐ[ℚ] M0) = 3 ^ (k + 2) := by
    rw [IsGalois.card_aut_eq_finrank (F := ℚ) (E := M0), hfinM0]
  have hAbsGalM0 :
      Nonempty ((M0 ≃ₐ[ℚ] M0) ≃* Multiplicative (Fin (k + 2) → ZMod 3)) :=
    elementary_abelian_three_mulEquiv
      (k + 2) (M0 ≃ₐ[ℚ] M0) hpowM0 hcommM0 hcardM0
  have hcopDiff :=
    NumberField.isCoprime_differentIdeal_of_isCoprime_discr (L := M0) hcopJ
  have hdiscrM0_mul :=
    @NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow
      M0 _ _ J1 J2 hJ1lin hJsup hcopDiff
  have hdiscrM0 :
      (NumberField.discr M0).natAbs =
        ((∏ i, r i) * s) ^ (2 * 3 ^ (k + 1)) := by
    rw [hdiscrM0_mul]
    rw [hdiscrJ1, hdiscrJ2, hfinQJ1, hfinQJ2]
    rw [← pow_mul, ← pow_mul]
    simp [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_pow]
  exact ⟨{
    M := M0
    field_M := inferInstance
    numberField_M := inferInstance
    totallyReal_M := inferInstance
    galoisQM := inferInstance
    finrankQM := hfinM0
    absGalM := hAbsGalM0
    discrM_eq := hdiscrM0
  }⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem elementary_cubic_compositum_exists
    (n : ℕ) (q : Fin n → ℕ) (hn : 0 < n)
    (hq_prime : ∀ i, (q i).Prime)
    (hq_inj : Function.Injective q)
    (hq_mod3 : ∀ i, q i % 3 = 1) :
    Nonempty (ElementaryCubicCompositumData n
      ((∏ i, q i) ^ (2 * 3 ^ (n - 1)))) := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  induction m with
  | zero =>
      exact elementary_cubic_compositum_base q hq_prime hq_inj hq_mod3
  | succ k ih =>
      let r : Fin (k + 1) → ℕ := fun i => q (Fin.castSucc i)
      let s : ℕ := q (Fin.last (k + 1))
      have hr_prime : ∀ i, (r i).Prime := by
        intro i
        exact hq_prime (Fin.castSucc i)
      have hr_inj : Function.Injective r := by
        intro i j hij
        apply Fin.castSucc_injective
        exact hq_inj hij
      have hr_mod3 : ∀ i, r i % 3 = 1 := by
        intro i
        exact hq_mod3 (Fin.castSucc i)
      have hs_prime : s.Prime := hq_prime (Fin.last (k + 1))
      have hs_ne : ∀ i, r i ≠ s := by
        intro i his
        exact Fin.castSucc_ne_last i (hq_inj his)
      have hs_mod3 : s % 3 = 1 := hq_mod3 (Fin.last (k + 1))
      rcases ih r (Nat.succ_pos k) hr_prime hr_inj hr_mod3 with ⟨d⟩
      let d0 : ElementaryCubicCompositumData (k + 1)
          ((∏ i, r i) ^ (2 * 3 ^ k)) :=
        { M := d.M
          field_M := d.field_M
          numberField_M := d.numberField_M
          totallyReal_M := d.totallyReal_M
          galoisQM := d.galoisQM
          finrankQM := d.finrankQM
          absGalM := d.absGalM
          discrM_eq := by simpa using d.discrM_eq }
      rcases elementary_cubic_compositum_step
          k r hr_prime hr_inj hr_mod3 d0 s hs_prime hs_ne hs_mod3 with ⟨d1⟩
      have hprod : (∏ i, r i) * s = ∏ i, q i := by
        simpa [r, s] using (Fin.prod_univ_castSucc (f := q)).symm
      have hd1 : Nonempty (ElementaryCubicCompositumData (k + 2)
          (((∏ i, r i) * s) ^ (2 * 3 ^ (k + 1)))) := ⟨d1⟩
      simpa [hprod] using hd1

theorem ramificationIdx_under_eq_one_iff_inertia_le
    {K : Type*} [Field K] [NumberField K] {G : Type*} [Group G] [Finite G]
    [MulSemiringAction G K] [IsGaloisGroup G ℚ K]
    {F : Type*} [Field F] [NumberField F] [Algebra F K]
    (H : Subgroup G) [IsGaloisGroup H F K] (P : Ideal (𝓞 K)) (hP : P.IsPrime) :
    (P.under (𝓞 F)).ramificationIdx ℤ = 1 ↔ P.inertia G ≤ H := by
  have : P.IsPrime := hP
  have : IsGaloisGroup H (𝓞 F) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 K) F K
  have htower :
      P.ramificationIdx ℤ =
        (P.under (𝓞 F)).ramificationIdx ℤ * P.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 F)) P
  have hinf : Nat.card ((P.inertia G ⊓ H : Subgroup G)) = P.ramificationIdx (𝓞 F) := by
    rw [← inertia_card_eq_ramificationIdx (𝓞 F) H P,
      ← AddSubgroup.inertia_map_subtype (I := P.toAddSubgroup) H]
    exact (Nat.card_congr
      (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).toEquiv).symm
  rw [← inertia_card_eq_ramificationIdx ℤ G P] at htower
  constructor
  · intro hq
    rw [hq, one_mul, ← hinf] at htower
    have hle : (P.inertia G ⊓ H : Subgroup G) ≤ P.inertia G := inf_le_left
    have htop : (P.inertia G ⊓ H).subgroupOf (P.inertia G) = ⊤ :=
      Subgroup.eq_top_of_card_eq _
        (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
          exact htower.symm)
    exact le_trans (Subgroup.subgroupOf_eq_top.mp htop) inf_le_right
  · intro hle
    rw [inf_of_le_left hle] at hinf
    rw [← hinf] at htower
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P.inertia G))
      (by
        rw [one_mul]
        exact htower.symm)

theorem eq_top_of_forall_number_field_inertia_le
    {K : Type*} [Field K] [NumberField K] {G : Type*} [Group G] [Finite G]
    [MulSemiringAction G K] [IsGaloisGroup G ℚ K] {H : Subgroup G}
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.inertia G ≤ H) :
    H = ⊤ := by
  classical
  set F : IntermediateField ℚ K := FixedPoints.intermediateField H
  let _ : NumberField F := NumberField.of_intermediateField F
  have hq : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → q.ramificationIdx ℤ = 1 := by
    intro q hqp hq0
    have : q.IsPrime := hqp
    obtain ⟨P, hPp, hPq⟩ := (inferInstance : Nonempty (Ideal.primesOver q (𝓞 K))).some
    have : P.IsPrime := hPp
    have : P.LiesOver q := hPq
    have hPmax : P.IsMaximal := hPp.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hq0 P)
    have hunr :=
      (ramificationIdx_under_eq_one_iff_inertia_le (F := F) H P hPp).mpr (h P hPmax)
    rwa [← Ideal.over_def (A := 𝓞 F) P q] at hunr
  exact Subgroup.index_eq_one.mp
    ((inertia_subgroup_index_eq_fixedField_finrank H ℚ F K).trans
      (number_field_finrank_eq_one_of_all_ramificationIdx_eq_one hq))

theorem number_field_inertia_subgroups_generate :
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      ⨆ 𝔓 : MaximalSpectrum (NumberField.RingOfIntegers K),
        𝔓.asIdeal.inertia (K ≃ₐ[ℚ] K) = ⊤ := by
  intro K _ _ _
  exact eq_top_of_forall_number_field_inertia_le fun P hP =>
    le_iSup
      (fun Q : MaximalSpectrum (NumberField.RingOfIntegers K) =>
        Q.asIdeal.inertia (K ≃ₐ[ℚ] K))
      ⟨P, hP⟩

set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem cubic_ramificationIdxIn_dvd_pow_three_of_finrank
    (n : ℕ) (q : Fin n → ℕ) (hq_prime : ∀ i, (q i).Prime)
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (hfin : Module.finrank ℚ M = 3 ^ n) (i : Fin n) :
    ((Ideal.span {(q i : ℤ)} : Ideal ℤ).ramificationIdxIn (𝓞 M)) ∣ 3 ^ n := by
  let p : Ideal ℤ := Ideal.span {(q i : ℤ)}
  have hqi_ne_zero : (q i : ℤ) ≠ 0 := by
    exact_mod_cast (hq_prime i).ne_zero
  have hp_ne_bot : p ≠ ⊥ := by
    simpa [p, Ideal.span_singleton_eq_bot] using hqi_ne_zero
  letI : p.IsPrime := by
    dsimp [p]
    exact (Ideal.span_singleton_prime (α := ℤ) (p := (q i : ℤ)) hqi_ne_zero).2
      ((Nat.prime_iff_prime_int).1 (hq_prime i))
  letI : p.IsMaximal := IsPrime.to_maximal_ideal (S := p) hp_ne_bot
  have hcard :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (p := p) (B := 𝓞 M) (G := M ≃ₐ[ℚ] M)
  rw [IsGalois.card_aut_eq_finrank ℚ M, hfin] at hcard
  refine ⟨(p.primesOver (𝓞 M)).ncard * p.inertiaDegIn (𝓞 M), ?_⟩
  calc
    3 ^ n = (p.primesOver (𝓞 M)).ncard *
        (p.ramificationIdxIn (𝓞 M) * p.inertiaDegIn (𝓞 M)) := by
      simpa using hcard.symm
    _ = p.ramificationIdxIn (𝓞 M) *
        ((p.primesOver (𝓞 M)).ncard * p.inertiaDegIn (𝓞 M)) := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem cubic_ramificationIdxIn_le_three_of_discr
    (n : ℕ) (q : Fin n → ℕ)
    (hq_prime : ∀ i, (q i).Prime)
    (hq_inj : Function.Injective q)
    (_hq_mod3 : ∀ i, q i % 3 = 1)
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (e : (M ≃ₐ[ℚ] M) ≃* Multiplicative (Fin n → ZMod 3))
    (_hfin : Module.finrank ℚ M = 3 ^ n)
    (hdisc : (NumberField.discr M).natAbs =
      (∏ i, q i) ^ (2 * 3 ^ (n - 1)))
    (i : Fin n) :
    ((Ideal.span {(q i : ℤ)} : Ideal ℤ).ramificationIdxIn (𝓞 M)) ≤ 3 := by
  classical
  let p : Ideal ℤ := Ideal.span {(q i : ℤ)}
  let D : Ideal (𝓞 M) := differentIdeal ℤ (𝓞 M)
  let eIn : ℕ := p.ramificationIdxIn (𝓞 M)
  let fIn : ℕ := p.inertiaDegIn (𝓞 M)
  let g : ℕ := (p.primesOver (𝓞 M)).ncard
  have hqi_prime : (q i).Prime := hq_prime i
  have hqi_ne_zero : (q i : ℤ) ≠ 0 := by
    exact_mod_cast hqi_prime.ne_zero
  have hp_ne_bot : p ≠ ⊥ := by
    dsimp [p]
    rw [Ideal.span_singleton_eq_bot]
    exact hqi_ne_zero
  letI : Fact (Nat.Prime (q i)) := ⟨hqi_prime⟩
  haveI : p.IsMaximal := by
    dsimp [p]
    simpa using (Int.ideal_span_isMaximal_of_prime (q i))
  have he_ne_zero : eIn ≠ 0 := by
    simpa [p, eIn] using
      (Ideal.ramificationIdxIn_ne_zero
        (G := M ≃ₐ[ℚ] M) (p := p) (B := 𝓞 M))
  have hcard_aut : Nat.card (M ≃ₐ[ℚ] M) = 3 ^ n := by
    calc
      Nat.card (M ≃ₐ[ℚ] M) = Nat.card (Multiplicative (Fin n → ZMod 3)) :=
        Nat.card_congr e.toEquiv
      _ = Nat.card (Fin n → ZMod 3) := rfl
      _ = 3 ^ n := by simp
  have hfund : g * (eIn * fIn) = 3 ^ n := by
    calc
      g * (eIn * fIn) = Nat.card (M ≃ₐ[ℚ] M) := by
        simpa [g, eIn, fIn] using
          (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
            (p := p) (B := 𝓞 M) (G := M ≃ₐ[ℚ] M))
      _ = 3 ^ n := hcard_aut
  have hfactor_dvd (Q : p.primesOver (𝓞 M)) :
      (Q : Ideal (𝓞 M)) ^ (eIn - 1) ∣ D := by
    have hram : (Q : Ideal (𝓞 M)).ramificationIdx ℤ = eIn := by
      simpa [eIn] using
        (Ideal.ramificationIdxIn_eq_ramificationIdx
          (p := p) (P := (Q : Ideal (𝓞 M))) (B := 𝓞 M)
          (G := M ≃ₐ[ℚ] M)).symm
    have hpow_map :
        (Q : Ideal (𝓞 M)) ^ eIn ∣ Ideal.map (algebraMap ℤ (𝓞 M)) p := by
      rw [Ideal.dvd_iff_le, ← hram]
      have hle : Ideal.map (algebraMap ℤ (𝓞 M)) p ≤
          (Q : Ideal (𝓞 M)) ^ p.ramificationIdx' (Q : Ideal (𝓞 M)) :=
        Ideal.le_pow_ramificationIdx'
      rw [Ideal.ramificationIdx'_eq_ramificationIdx
        p (Q : Ideal (𝓞 M)) hp_ne_bot] at hle
      exact hle
    simpa [D] using
      (pow_sub_one_dvd_differentIdeal (A := ℤ) (B := 𝓞 M)
        (P := (Q : Ideal (𝓞 M))) eIn hp_ne_bot hpow_map)
  have hpair : Pairwise fun Q R : p.primesOver (𝓞 M) =>
      IsCoprime ((Q : Ideal (𝓞 M)) ^ (eIn - 1))
        ((R : Ideal (𝓞 M)) ^ (eIn - 1)) := by
    intro Q R hQR
    have hQ_ne_bot : (Q : Ideal (𝓞 M)) ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver hp_ne_bot Q.2
    have hR_ne_bot : (R : Ideal (𝓞 M)) ≠ ⊥ :=
      Ideal.ne_bot_of_mem_primesOver hp_ne_bot R.2
    have hQ_max : (Q : Ideal (𝓞 M)).IsMaximal := Q.2.1.isMaximal hQ_ne_bot
    have hR_max : (R : Ideal (𝓞 M)).IsMaximal := R.2.1.isMaximal hR_ne_bot
    have hcop : IsCoprime (Q : Ideal (𝓞 M)) (R : Ideal (𝓞 M)) :=
      Ideal.isCoprime_of_isMaximal
        (I := (Q : Ideal (𝓞 M))) (J := (R : Ideal (𝓞 M)))
        (Subtype.coe_injective.ne hQR)
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.pow_sup_pow_eq_top (m := eIn - 1) (n := eIn - 1) hcop.sup_eq)
  have hprod_dvd :
      (∏ Q : p.primesOver (𝓞 M),
        (Q : Ideal (𝓞 M)) ^ (eIn - 1)) ∣ D := by
    exact Fintype.prod_dvd_of_coprime
      (s := fun Q : p.primesOver (𝓞 M) =>
        (Q : Ideal (𝓞 M)) ^ (eIn - 1)) hpair hfactor_dvd
  have hnorm_factor (Q : p.primesOver (𝓞 M)) :
      Ideal.absNorm ((Q : Ideal (𝓞 M)) ^ (eIn - 1)) =
        (q i) ^ (fIn * (eIn - 1)) := by
    letI : (Q : Ideal (𝓞 M)).IsPrime := Q.2.1
    letI : (Q : Ideal (𝓞 M)).LiesOver p := Q.2.2
    letI : (Q : Ideal (𝓞 M)).IsMaximal :=
      Q.2.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hp_ne_bot Q.2)
    rw [map_pow, Ideal.absNorm_eq_pow_inertiaDeg'
      (P := (Q : Ideal (𝓞 M))) hqi_prime]
    rw [Ideal.inertiaDeg'_eq_inertiaDeg p (Q : Ideal (𝓞 M))]
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg
      (p := p) (P := (Q : Ideal (𝓞 M))) (B := 𝓞 M) (G := M ≃ₐ[ℚ] M)]
    simpa [fIn, pow_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hnorm_prod :
      Ideal.absNorm (∏ Q : p.primesOver (𝓞 M),
        (Q : Ideal (𝓞 M)) ^ (eIn - 1)) =
        (q i) ^ (g * (fIn * (eIn - 1))) := by
    rw [map_prod]
    simp_rw [hnorm_factor]
    calc
      (∏ Q : p.primesOver (𝓞 M), (q i) ^ (fIn * (eIn - 1))) =
          ((q i) ^ (fIn * (eIn - 1))) ^
            Fintype.card (p.primesOver (𝓞 M)) := by
        simp [Finset.prod_const]
      _ = ((q i) ^ (fIn * (eIn - 1))) ^ Nat.card (p.primesOver (𝓞 M)) := by
        rw [Nat.card_eq_fintype_card]
      _ = ((q i) ^ (fIn * (eIn - 1))) ^ g := by
        rw [Nat.card_coe_set_eq]
      _ = (q i) ^ (g * (fIn * (eIn - 1))) := by
        simp [pow_mul, Nat.mul_assoc, Nat.mul_comm]
  have hnorm_dvd :
      (q i) ^ (g * (fIn * (eIn - 1))) ∣ Ideal.absNorm D := by
    rw [← hnorm_prod]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hprod_dvd)
  have hprod_ne_zero : ∏ j, q j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (hq_prime j).ne_zero
  have hfactor_prod : (∏ j, q j).factorization (q i) = 1 := by
    rw [Nat.factorization_prod_apply (p := q i) (S := Finset.univ) (g := q)]
    · rw [Finset.sum_eq_single i]
      · simpa using Nat.Prime.factorization_self hqi_prime
      · intro j _ hji
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdiv
        have hEq : q i = q j :=
          (Nat.prime_dvd_prime_iff_eq hqi_prime (hq_prime j)).mp hdiv
        exact hji (hq_inj hEq).symm
      · intro hi
        simp at hi
    · intro j _
      exact (hq_prime j).ne_zero
  have hnorm_dvd_discr :
      (q i) ^ (g * (fIn * (eIn - 1))) ∣ (NumberField.discr M).natAbs := by
    simpa [D, NumberField.absNorm_differentIdeal M (𝓞 M)] using hnorm_dvd
  have hbound_exp : g * (fIn * (eIn - 1)) ≤ 2 * 3 ^ (n - 1) := by
    have hpow_dvd :
        (q i) ^ (g * (fIn * (eIn - 1))) ∣
          ((∏ j, q j) ^ (2 * 3 ^ (n - 1))) := by
      simpa [hdisc] using hnorm_dvd_discr
    have hfac_le :=
      (Nat.Prime.pow_dvd_iff_le_factorization
        hqi_prime (pow_ne_zero _ hprod_ne_zero)).mp hpow_dvd
    rw [Nat.factorization_pow] at hfac_le
    change g * (fIn * (eIn - 1)) ≤
      (2 * 3 ^ (n - 1)) * ((∏ j, q j).factorization (q i)) at hfac_le
    simpa [hfactor_prod] using hfac_le
  have hgf_mul_e : (g * fIn) * eIn = 3 ^ n := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hfund
  have hgf_mul_sub :
      (g * fIn) * (eIn - 1) ≤ 2 * 3 ^ (n - 1) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hbound_exp
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.is_lt
  have hpow_succ : 3 ^ n = 3 ^ (n - 1) * 3 := by
    nth_rw 1 [show n = Nat.succ (n - 1) by omega]
    rw [pow_succ]
  have ht_eq : 3 ^ n = (g * fIn) * (eIn - 1) + (g * fIn) := by
    calc
      3 ^ n = (g * fIn) * eIn := hgf_mul_e.symm
      _ = (g * fIn) * ((eIn - 1) + 1) := by
        congr 1
        omega
      _ = (g * fIn) * (eIn - 1) + (g * fIn) := by
        rw [Nat.mul_add, Nat.mul_one]
  have hgf_ge : 3 ^ (n - 1) ≤ g * fIn := by
    have htmp : 3 ^ n ≤ 2 * 3 ^ (n - 1) + (g * fIn) := by
      rw [ht_eq]
      exact Nat.add_le_add_right hgf_mul_sub (g * fIn)
    rw [hpow_succ] at htmp
    omega
  have hmul_le : 3 ^ (n - 1) * eIn ≤ 3 ^ (n - 1) * 3 := by
    calc
      3 ^ (n - 1) * eIn ≤ (g * fIn) * eIn :=
        Nat.mul_le_mul_right eIn hgf_ge
      _ = 3 ^ n := hgf_mul_e
      _ = 3 ^ (n - 1) * 3 := hpow_succ
  exact le_of_mul_le_mul_left hmul_le (pow_pos (by decide : 0 < 3) _)

set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem cubic_ramificationIdx_eq_three_of_discr
    (n : ℕ) (q : Fin n → ℕ) (_hn : 0 < n)
    (hq_prime : ∀ i, (q i).Prime)
    (hq_inj : Function.Injective q)
    (hq_mod3 : ∀ i, q i % 3 = 1)
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (e : (M ≃ₐ[ℚ] M) ≃* Multiplicative (Fin n → ZMod 3))
    (hfin : Module.finrank ℚ M = 3 ^ n)
    (hdisc : (NumberField.discr M).natAbs =
      (∏ i, q i) ^ (2 * 3 ^ (n - 1)))
    (i : Fin n) (P : Ideal (𝓞 M))
    (hPmem : P ∈ (Ideal.span ({(q i : ℤ)} : Set ℤ)).primesOver (𝓞 M)) :
    P.ramificationIdx ℤ = 3 := by
  classical
  let p : Ideal ℤ := Ideal.span {(q i : ℤ)}
  let eIn : ℕ := p.ramificationIdxIn (𝓞 M)
  have hqi_prime : (q i).Prime := hq_prime i
  have hqi_ne_zero : (q i : ℤ) ≠ 0 := by
    exact_mod_cast hqi_prime.ne_zero
  have hp_ne_bot : p ≠ ⊥ := by
    simpa [p, Ideal.span_singleton_eq_bot] using hqi_ne_zero
  letI : Fact (Nat.Prime (q i)) := ⟨hqi_prime⟩
  haveI : p.IsMaximal := by
    dsimp [p]
    simpa using (Int.ideal_span_isMaximal_of_prime (q i))
  have hedvd : eIn ∣ 3 ^ n := by
    simpa [p, eIn] using
      cubic_ramificationIdxIn_dvd_pow_three_of_finrank
        n q hq_prime M hfin i
  have hle : eIn ≤ 3 := by
    simpa [p, eIn] using
      cubic_ramificationIdxIn_le_three_of_discr
        n q hq_prime hq_inj hq_mod3 M e hfin hdisc i
  have hne_zero : eIn ≠ 0 := by
    simpa [eIn] using
      (Ideal.ramificationIdxIn_ne_zero
        (G := M ≃ₐ[ℚ] M) (p := p) (B := 𝓞 M))
  have hne_two : eIn ≠ 2 := by
    intro heq
    have hnot_two_dvd : ¬ 2 ∣ 3 ^ n :=
      Odd.not_two_dvd_nat (Odd.pow (by decide : Odd 3))
    apply hnot_two_dvd
    simpa [heq] using hedvd
  have hqi_dvd_disc_nat : q i ∣ (NumberField.discr M).natAbs := by
    rw [hdisc]
    refine dvd_pow ?_ (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide)))
    exact Finset.dvd_prod_of_mem (fun j => q j) (by simp)
  have hqi_dvd_disc : (q i : ℤ) ∣ NumberField.discr M :=
    (Int.natCast_dvd).2 hqi_dvd_disc_nat
  have hne_one : eIn ≠ 1 := by
    intro heq
    have hpInt : Prime (q i : ℤ) := (Nat.prime_iff_prime_int).1 hqi_prime
    have hnot_dvd : ¬ (q i : ℤ) ∣ NumberField.discr M :=
      (NumberField.not_dvd_discr_iff_forall_liesOver
        (K := M) (𝒪 := 𝓞 M) hpInt).2 (by
          intro Q hQmax hQover
          letI : Q.IsMaximal := hQmax
          letI : Q.IsPrime := hQmax.isPrime
          letI : Q.LiesOver p := hQover
          have hramQ : Q.ramificationIdx ℤ = 1 :=
            (Ideal.ramificationIdxIn_eq_ramificationIdx
              (p := p) (P := Q) (B := 𝓞 M) (G := M ≃ₐ[ℚ] M)).symm.trans heq
          exact (Ideal.ramificationIdx_eq_one_iff (q := Q) (R := ℤ)).mp hramQ)
    exact hnot_dvd hqi_dvd_disc
  have heq_three : eIn = 3 := by omega
  have hPmem' : P ∈ p.primesOver (𝓞 M) := by
    simpa [p] using hPmem
  let P' : p.primesOver (𝓞 M) := ⟨P, hPmem'⟩
  letI : P.IsPrime := P'.2.1
  letI : P.LiesOver p := P'.2.2
  letI : P.IsMaximal :=
    P'.2.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hp_ne_bot P'.2)
  calc
    P.ramificationIdx ℤ = p.ramificationIdxIn (𝓞 M) :=
      (Ideal.ramificationIdxIn_eq_ramificationIdx
        (p := p) (P := P) (B := 𝓞 M) (G := M ≃ₐ[ℚ] M)).symm
    _ = 3 := by simpa [eIn] using heq_three

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option linter.style.haveILetI false in
theorem exists_elementary_abelian_cubic_compositum :
    ∀ (n : ℕ) (q : Fin n → ℕ), 0 < n →
      (∀ i, (q i).Prime) →
      Function.Injective q →
      (∀ i, q i % 3 = 1) →
      ∃ (M : Type) (_ : Field M) (_ : NumberField M)
        (_ : NumberField.IsTotallyReal M) (_ : IsGalois ℚ M),
        Module.finrank ℚ M = 3 ^ n ∧
        Nonempty ((M ≃ₐ[ℚ] M) ≃* Multiplicative (Fin n → ZMod 3)) ∧
        (NumberField.discr M).natAbs =
          (∏ i, q i) ^ (2 * 3 ^ (n - 1)) ∧
        ∀ (i : Fin n) (P : Ideal (NumberField.RingOfIntegers M)),
          P ∈ (Ideal.span ({(q i : ℤ)} : Set ℤ)).primesOver
            (NumberField.RingOfIntegers M) →
          P.ramificationIdx ℤ = 3 := by
  classical
  intro n q hn hq_prime hq_inj hq_mod3
  rcases elementary_cubic_compositum_exists
      n q hn hq_prime hq_inj hq_mod3 with ⟨d⟩
  letI : Field d.M := d.field_M
  letI : NumberField d.M := d.numberField_M
  letI : NumberField.IsTotallyReal d.M := d.totallyReal_M
  letI : IsGalois ℚ d.M := d.galoisQM
  refine ⟨d.M, inferInstance, inferInstance, inferInstance, inferInstance,
    d.finrankQM, d.absGalM, d.discrM_eq, ?_⟩
  intro i P hPmem
  exact cubic_ramificationIdx_eq_three_of_discr
    n q hn hq_prime hq_inj hq_mod3 d.M (Classical.choice d.absGalM)
      d.finrankQM d.discrM_eq i P hPmem

noncomputable def diagonalLinearMapToCharacter (n : ℕ)
    (f : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3) :
    Multiplicative (Fin n → ZMod 3) →* Multiplicative (ZMod 3) where
  toFun x := Multiplicative.ofAdd (f (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by simp

set_option linter.unnecessarySimpa false in
theorem exists_allOnes_linearMap (n : ℕ) (hn : 0 < n)
    (v : Fin n → (Fin n → ZMod 3))
    (hspan : Submodule.span (ZMod 3) (Set.range v) = ⊤) :
    ∃ f : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3,
      f ≠ 0 ∧ ∀ i, f (v i) = 1 := by
  let T : (Fin n → ZMod 3) →ₗ[ZMod 3] (Fin n → ZMod 3) :=
    (Module.piEquiv (Fin n) (ZMod 3) (Fin n → ZMod 3)) v
  have hTsurj : Function.Surjective T :=
    (Module.surjective_piEquiv_apply_iff
      (ι := Fin n) (R := ZMod 3) (M := Fin n → ZMod 3) v).2 hspan
  have hTinj : Function.Injective T := by
    simpa using
      ((LinearMap.injective_iff_surjective :
        Function.Injective T ↔ Function.Surjective T).2 hTsurj)
  let eT : (Fin n → ZMod 3) ≃ₗ[ZMod 3] (Fin n → ZMod 3) :=
    T.linearEquivOfInjective hTinj rfl
  let f : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    (Pi.basisFun (ZMod 3) (Fin n)).sumCoords.comp eT.symm.toLinearMap
  have hf (i : Fin n) : f (v i) = 1 := by
    have hbasis : eT.symm (v i) = Pi.basisFun (ZMod 3) (Fin n) i := by
      apply eT.injective
      rw [eT.apply_symm_apply]
      simpa [eT, T, Module.piEquiv] using
        (Module.Basis.constr_basis
          (b := Pi.basisFun (ZMod 3) (Fin n))
          (S := ZMod 3) (M' := Fin n → ZMod 3) (f := v) i)
    change (Pi.basisFun (ZMod 3) (Fin n)).sumCoords (eT.symm (v i)) = 1
    rw [hbasis]
    simpa using
      (Module.Basis.sumCoords_self_apply
        (b := Pi.basisFun (ZMod 3) (Fin n)) i)
  refine ⟨f, ?_, hf⟩
  intro hfzero
  let i : Fin n := ⟨0, hn⟩
  have : (1 : ZMod 3) = 0 := by
    rw [← hf i]
    simp [hfzero]
  exact one_ne_zero this

theorem diagonalLinearMapToCharacter_surjective (n : ℕ)
    (f : (Fin n → ZMod 3) →ₗ[ZMod 3] ZMod 3) (hf : f ≠ 0) :
    Function.Surjective (diagonalLinearMapToCharacter n f) := by
  classical
  have hx : ∃ x : Fin n → ZMod 3, f x ≠ 0 := by
    by_contra h
    apply hf
    apply LinearMap.ext
    intro x
    by_contra hfx
    exact h ⟨x, hfx⟩
  obtain ⟨x, hx⟩ := hx
  intro y
  refine ⟨Multiplicative.ofAdd
    (((Multiplicative.toAdd y) * (f x)⁻¹) • x), ?_⟩
  change f (((Multiplicative.toAdd y) * (f x)⁻¹) • x) =
    Multiplicative.toAdd y
  rw [LinearMap.map_smulₛₗ]
  change ((Multiplicative.toAdd y) * (f x)⁻¹) * f x =
    Multiplicative.toAdd y
  rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]

set_option linter.style.haveILetI false in
theorem numberField_inertia_card_eq_ramificationIdx
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (P : Ideal (𝓞 M)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    Nat.card (P.inertia (M ≃ₐ[ℚ] M)) = P.ramificationIdx ℤ := by
  letI : P.IsPrime := hP
  have hp0 : P.under ℤ ≠ ⊥ := Ideal.under_ne_bot ℤ hP0
  letI : (P.under ℤ).IsPrime := Ideal.IsPrime.under ℤ P
  letI : (P.under ℤ).IsMaximal :=
    (show (P.under ℤ).IsPrime from inferInstance).isMaximal hp0
  letI : Finite (ℤ ⧸ P.under ℤ) :=
    Ideal.finiteQuotientOfFreeOfNeBot (P.under ℤ) hp0
  letI : Finite ((P.under ℤ).ResidueField) := inferInstance
  letI : PerfectField ((P.under ℤ).ResidueField) := PerfectField.ofFinite
  exact inertia_card_eq_ramificationIdx ℤ (M ≃ₐ[ℚ] M) P

set_option linter.style.haveILetI false in
theorem mem_inertia_of_mem_inertia_of_same_prime
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (hcomm : ∀ a b : M ≃ₐ[ℚ] M, a * b = b * a)
    (p : Ideal ℤ) (_hp0 : p ≠ ⊥) (P Q : Ideal (𝓞 M))
    (hP : P ∈ p.primesOver (𝓞 M)) (hQ : Q ∈ p.primesOver (𝓞 M))
    (σ : M ≃ₐ[ℚ] M) (hσ : σ ∈ P.inertia (M ≃ₐ[ℚ] M)) :
    σ ∈ Q.inertia (M ≃ₐ[ℚ] M) := by
  letI : P.IsPrime := hP.1
  letI : Q.IsPrime := hQ.1
  letI : P.LiesOver p := hP.2
  letI : Q.LiesOver p := hQ.2
  have hpprime : p.IsPrime := by
    exact show p.IsPrime from P.over_def p ▸ inferInstance
  letI : p.IsPrime := hpprime
  letI : p.IsMaximal := hpprime.isMaximal _hp0
  letI : P.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP
  letI : Q.IsMaximal := Ideal.isMaximal_of_mem_primesOver hQ
  letI : MulSemiringAction (M ≃ₐ[ℚ] M) (Ideal (𝓞 M)) :=
    Ideal.pointwiseMulSemiringAction
  obtain ⟨τ, hτ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup p P Q (M ≃ₐ[ℚ] M)
  have hconj : τ * σ * τ⁻¹ ∈ Q.inertia (M ≃ₐ[ℚ] M) := by
    rw [AddSubgroup.mem_inertia]
    intro x
    have hx : σ • (τ⁻¹ • x) - τ⁻¹ • x ∈ P :=
      (AddSubgroup.mem_inertia.mp hσ) (τ⁻¹ • x)
    have hτx : τ • (σ • (τ⁻¹ • x) - τ⁻¹ • x) ∈ τ • P :=
      Ideal.smul_mem_pointwise_smul τ _ _ hx
    simpa [hτ, smul_sub, mul_smul, inv_mul_cancel_left] using hτx
  have hconj_eq : τ * σ * τ⁻¹ = σ := by
    calc
      τ * σ * τ⁻¹ = σ * τ * τ⁻¹ := by rw [hcomm τ σ]
      _ = σ := by simp
  rwa [hconj_eq] at hconj

set_option linter.style.haveILetI false in
theorem natAbs_discr_eq_pow_of_all_primes_unramified
    (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [FiniteDimensional F M]
    (h : ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime → 𝔭 ≠ ⊥ →
      Algebra.IsUnramifiedIn (𝓞 M) 𝔭) :
    (NumberField.discr M).natAbs =
      (NumberField.discr F).natAbs ^ Module.finrank F M := by
  have hram : ∀ (𝔭 : Ideal (𝓞 F)) (𝔓 : Ideal (𝓞 M)),
      𝔭.IsPrime → 𝔭 ≠ ⊥ →
      𝔓 ∈ 𝔭.primesOver (𝓞 M) → 𝔓.ramificationIdx (𝓞 F) = 1 := by
    intro 𝔭 𝔓 h𝔭 h𝔭0 h𝔓
    letI : 𝔓.IsPrime := h𝔓.1
    exact (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp
      (h 𝔭 h𝔭 h𝔭0)) 𝔓 h𝔓.2
  have hdiff : differentIdeal (𝓞 F) (𝓞 M) = ⊤ := by
    by_contra hne
    obtain ⟨𝔓, h𝔓max, hle⟩ :=
      Ideal.exists_le_maximal (differentIdeal (𝓞 F) (𝓞 M)) hne
    have h𝔓prime : 𝔓.IsPrime := h𝔓max.isPrime
    have h𝔓0 : 𝔓 ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField h𝔓max
        (RingOfIntegers.not_isField M)
    have h𝔭prime : (𝔓.under (𝓞 F)).IsPrime :=
      Ideal.IsPrime.under (𝓞 F) 𝔓
    have h𝔭0 : 𝔓.under (𝓞 F) ≠ ⊥ :=
      Ideal.under_ne_bot (𝓞 F) h𝔓0
    have h𝔓mem : 𝔓 ∈ (𝔓.under (𝓞 F)).primesOver (𝓞 M) :=
      ⟨h𝔓prime, Ideal.over_under _⟩
    have hram_one : 𝔓.ramificationIdx (𝓞 F) = 1 :=
      hram (𝔓.under (𝓞 F)) 𝔓 h𝔭prime h𝔭0 h𝔓mem
    letI : 𝔓.IsPrime := h𝔓prime
    have hunram : Algebra.IsUnramifiedAt (𝓞 F) 𝔓 :=
      Ideal.ramificationIdx_eq_one_iff.mp hram_one
    have hnot : ¬ 𝔓 ∣ differentIdeal (𝓞 F) (𝓞 M) := by
      rw [not_dvd_differentIdeal_iff]
      exact hunram
    exact hnot (Ideal.dvd_iff_le.mpr hle)
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    F (𝓞 F) M (𝓞 M)]
  simp [hdiff]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
theorem exists_unramified_diagonal_cubic_subfield :
    ∀ (q : Fin 7 → ℕ), (∀ i, (q i).Prime) → Function.Injective q →
      ∀ (M : Type) [Field M] [NumberField M]
        [NumberField.IsTotallyReal M] [IsGalois ℚ M],
      Module.finrank ℚ M = 3 ^ 7 →
      Nonempty ((M ≃ₐ[ℚ] M) ≃* Multiplicative (Fin 7 → ZMod 3)) →
      (NumberField.discr M).natAbs = (∏ i, q i) ^ (2 * 3 ^ 6) →
      (∀ (i : Fin 7) (𝔓 : Ideal (NumberField.RingOfIntegers M)),
        𝔓 ∈ (Ideal.span ({(q i : ℤ)} : Set ℤ)).primesOver
          (NumberField.RingOfIntegers M) →
        𝔓.ramificationIdx ℤ = 3) →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F)
        (_ : NumberField.IsTotallyReal F) (_ : IsGalois ℚ F)
        (_ : Algebra F M) (_ : IsGalois F M),
        Module.finrank ℚ F = 3 ∧
        Module.finrank F M = 3 ^ 6 ∧
        Nonempty ((M ≃ₐ[F] M) ≃* Multiplicative (Fin 6 → ZMod 3)) ∧
        (NumberField.discr F).natAbs = (∏ i, q i) ^ 2 ∧
        ∀ 𝔭 : Ideal (NumberField.RingOfIntegers F),
          𝔭.IsPrime → 𝔭 ≠ ⊥ →
          Algebra.IsUnramifiedIn (NumberField.RingOfIntegers M) 𝔭 := by
  classical
  intro q hq_prime hq_inj M _ _ _ _ hfin hMgal hdisc hram
  obtain ⟨e⟩ := hMgal
  obtain ⟨hpow_abs, hcomm_abs⟩ :=
    fun_zmod3_equiv_pow_three_and_comm 7 (M ≃ₐ[ℚ] M) e

  have hchoose : ∀ i : Fin 7,
      ∃ σi : M ≃ₐ[ℚ] M, ∃ P : Ideal (𝓞 M),
        P ∈ (Ideal.span ({(q i : ℤ)} : Set ℤ)).primesOver (𝓞 M) ∧
        Nat.card (P.inertia (M ≃ₐ[ℚ] M)) = 3 ∧
        σi ∈ P.inertia (M ≃ₐ[ℚ] M) ∧ σi ≠ 1 := by
    intro i
    let p : Ideal ℤ := Ideal.span {(q i : ℤ)}
    have hp0 : p ≠ ⊥ := by
      simpa [p, Ideal.span_singleton_eq_bot] using
        (show (q i : ℤ) ≠ 0 by exact_mod_cast (hq_prime i).ne_zero)
    letI : Fact (Nat.Prime (q i)) := ⟨hq_prime i⟩
    letI : p.IsMaximal := by
      simpa [p] using Int.ideal_span_isMaximal_of_prime (q i)
    obtain ⟨P⟩ := Ideal.nonempty_primesOver (R := ℤ) (S := 𝓞 M) p
    have hP0 : P.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp0 P.2
    have hcard : Nat.card (P.1.inertia (M ≃ₐ[ℚ] M)) = 3 := by
      rw [numberField_inertia_card_eq_ramificationIdx M P.1 P.2.1 hP0]
      exact hram i P.1 (by simpa [p] using P.2)
    have hI0 : P.1.inertia (M ≃ₐ[ℚ] M) ≠ ⊥ := by
      intro hbot
      have hone : Nat.card (P.1.inertia (M ≃ₐ[ℚ] M)) = 1 := by
        simpa [hbot] using
          (Subgroup.card_bot (G := M ≃ₐ[ℚ] M))
      omega
    obtain ⟨σi, hσi_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hI0
    refine ⟨σi.1, P.1, by simpa [p] using P.2, hcard, σi.2, ?_⟩
    simpa using hσi_ne
  choose σ hσ using hchoose

  have hclassify (P : Ideal (𝓞 M)) (hPmax : P.IsMaximal) :
      (∃ i : Fin 7,
        Nat.card (P.inertia (M ≃ₐ[ℚ] M)) = 3 ∧
        σ i ∈ P.inertia (M ≃ₐ[ℚ] M) ∧ σ i ≠ 1) ∨
      P.inertia (M ≃ₐ[ℚ] M) = ⊥ := by
    have hPprime : P.IsPrime := hPmax.isPrime
    have hP0 : P ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hPmax
        (RingOfIntegers.not_isField M)
    letI : P.IsPrime := hPprime
    letI : NeZero P := ⟨hP0⟩
    let p : ℕ := Ideal.absNorm (P.under ℤ)
    have hp_prime : p.Prime := by
      simpa [p] using Nat.absNorm_under_prime P
    by_cases hp_mem : ∃ i : Fin 7, q i = p
    · obtain ⟨i, hqi⟩ := hp_mem
      let pI : Ideal ℤ := Ideal.span {(q i : ℤ)}
      have hpI0 : pI ≠ ⊥ := by
        simpa [pI, Ideal.span_singleton_eq_bot] using
          (show (q i : ℤ) ≠ 0 by exact_mod_cast (hq_prime i).ne_zero)
      have hPmem : P ∈ pI.primesOver (𝓞 M) := by
        refine ⟨hPprime, ?_⟩
        simpa [pI, p, hqi] using (Int.liesOver_span_absNorm P)
      obtain ⟨P0, hP0mem, hcard0, hσP0, hσne⟩ := hσ i
      have hP0mem' : P0 ∈ pI.primesOver (𝓞 M) := by
        simpa [pI] using hP0mem
      have hσP : σ i ∈ P.inertia (M ≃ₐ[ℚ] M) :=
        mem_inertia_of_mem_inertia_of_same_prime M hcomm_abs pI hpI0
          P0 P hP0mem' hPmem (σ i) hσP0
      have hcardP : Nat.card (P.inertia (M ≃ₐ[ℚ] M)) = 3 := by
        rw [numberField_inertia_card_eq_ramificationIdx M P hPprime hP0]
        exact hram i P (by simpa [pI] using hPmem)
      exact Or.inl ⟨i, hcardP, hσP, hσne⟩
    · have hp_not_dvd_prod : ¬ p ∣ ∏ i, q i := by
        intro hpdiv
        have hp' : Prime p := (Nat.prime_iff).1 hp_prime
        obtain ⟨i, -, hpqi⟩ :=
          Prime.exists_mem_finset_dvd hp' (s := Finset.univ) (f := q) hpdiv
        have heq : p = q i :=
          (Nat.prime_dvd_prime_iff_eq hp_prime (hq_prime i)).mp hpqi
        exact hp_mem ⟨i, heq.symm⟩
      have hp_not_dvd_disc_nat : ¬ p ∣ (NumberField.discr M).natAbs := by
        rw [hdisc]
        intro hpdiv
        exact hp_not_dvd_prod (hp_prime.dvd_of_dvd_pow hpdiv)
      have hp_not_dvd_disc : ¬ (p : ℤ) ∣ NumberField.discr M := by
        intro hpdiv
        exact hp_not_dvd_disc_nat (Int.natCast_dvd.mp hpdiv)
      have hp_int_prime : Prime (p : ℤ) :=
        (Nat.prime_iff_prime_int).mp hp_prime
      have hPover : P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
        simpa [p] using (Int.liesOver_span_absNorm P)
      have hunram : Algebra.IsUnramifiedAt ℤ P :=
        (NumberField.not_dvd_discr_iff_forall_liesOver
          (K := M) (𝒪 := 𝓞 M) hp_int_prime).mp hp_not_dvd_disc
          P hPmax hPover
      have hram_one : P.ramificationIdx ℤ = 1 :=
        Ideal.ramificationIdx_eq_one_iff.mpr hunram
      have hcard_one : Nat.card (P.inertia (M ≃ₐ[ℚ] M)) = 1 :=
        (numberField_inertia_card_eq_ramificationIdx M P hPprime hP0).trans
          hram_one
      exact Or.inr (Subgroup.eq_bot_of_card_eq _ hcard_one)

  let v : Fin 7 → (Fin 7 → ZMod 3) :=
    fun i => Multiplicative.toAdd (e (σ i))
  have hspan : Submodule.span (ZMod 3) (Set.range v) = ⊤ := by
    let W : Submodule (ZMod 3) (Fin 7 → ZMod 3) :=
      Submodule.span (ZMod 3) (Set.range v)
    by_contra hW
    have hWlt : W < ⊤ := lt_of_le_of_ne le_top hW
    obtain ⟨f, hf0, hWker⟩ := Submodule.exists_le_ker_of_lt_top W hWlt
    let ψ : Multiplicative (Fin 7 → ZMod 3) →* Multiplicative (ZMod 3) :=
      diagonalLinearMapToCharacter 7 f
    let φ : (M ≃ₐ[ℚ] M) →* Multiplicative (ZMod 3) := ψ.comp e
    let H : Subgroup (M ≃ₐ[ℚ] M) := φ.ker
    have hσH : ∀ i, σ i ∈ H := by
      intro i
      change φ (σ i) = 1
      dsimp [φ, ψ, diagonalLinearMapToCharacter]
      apply congrArg Multiplicative.ofAdd
      change f (v i) = 0
      exact hWker (Submodule.subset_span ⟨i, rfl⟩)
    have hIH : ∀ P : Ideal (𝓞 M), P.IsMaximal →
        P.inertia (M ≃ₐ[ℚ] M) ≤ H := by
      intro P hPmax τ hτ
      rcases hclassify P hPmax with ⟨i, hcard, hσP, hσne⟩ | hbot
      · have hσne' :
            (⟨σ i, hσP⟩ : P.inertia (M ≃ₐ[ℚ] M)) ≠ 1 := by
          simpa using hσne
        have hτpow :
            (⟨τ, hτ⟩ : P.inertia (M ≃ₐ[ℚ] M)) ∈
              Subgroup.zpowers
                (⟨σ i, hσP⟩ : P.inertia (M ≃ₐ[ℚ] M)) :=
          mem_zpowers_of_prime_card (p := 3) hcard hσne'
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hτpow
        have hτeq : τ = (σ i) ^ k := by
          simpa using congrArg Subtype.val hk.symm
        rw [hτeq]
        exact H.zpow_mem (hσH i) k
      · have hτeq : τ = 1 := by
          rw [hbot] at hτ
          simpa using hτ
        simp [hτeq]
    have hHtop : H = ⊤ :=
      eq_top_of_forall_number_field_inertia_le hIH
    have hψsurj : Function.Surjective ψ :=
      diagonalLinearMapToCharacter_surjective 7 f hf0
    have hφsurj : Function.Surjective φ := by
      intro y
      obtain ⟨x, hx⟩ := hψsurj y
      obtain ⟨g, rfl⟩ := e.surjective x
      exact ⟨g, hx⟩
    obtain ⟨g, hg⟩ := hφsurj (Multiplicative.ofAdd (1 : ZMod 3))
    have hgH : g ∈ H := by
      rw [hHtop]
      exact Subgroup.mem_top g
    have hφg : φ g = 1 := by simpa [H] using hgH
    have hone : Multiplicative.ofAdd (1 : ZMod 3) = 1 := hg.symm.trans hφg
    have hone' := congrArg Multiplicative.toAdd hone
    norm_num at hone'

  obtain ⟨lin, hlin0, hlin_one⟩ :=
    exists_allOnes_linearMap 7 (by decide) v hspan
  let ψ : Multiplicative (Fin 7 → ZMod 3) →* Multiplicative (ZMod 3) :=
    diagonalLinearMapToCharacter 7 lin
  let φ : (M ≃ₐ[ℚ] M) →* Multiplicative (ZMod 3) := ψ.comp e
  have hψsurj : Function.Surjective ψ :=
    diagonalLinearMapToCharacter_surjective 7 lin hlin0
  have hφsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := hψsurj y
    refine ⟨e.symm x, ?_⟩
    simpa [φ] using hx
  let H : Subgroup (M ≃ₐ[ℚ] M) := φ.ker
  let F : IntermediateField ℚ M := IntermediateField.fixedField H
  haveI : H.Normal := by
    simpa [H] using MonoidHom.normal_ker φ
  letI : NumberField F := NumberField.of_intermediateField F
  let fixedAlgebra : Algebra ℚ F := F.algebra'
  have hGaloisFixed : @IsGalois ℚ _ F _ fixedAlgebra := by
    simpa [fixedAlgebra, F] using IsGalois.of_fixedField_normal_subgroup H
  have hFixedAlgebra : fixedAlgebra = (inferInstance : Algebra ℚ F) :=
    Subsingleton.elim _ _
  have hGaloisQF : IsGalois ℚ F := by
    cases hFixedAlgebra
    exact hGaloisFixed
  letI : IsGalois ℚ F := hGaloisQF
  letI : NumberField.IsTotallyReal F :=
    NumberField.instIsTotallyRealSubtypeMemIntermediateFieldRatOfIsAlgebraic F
  letI : IsGalois F M := IsGalois.tower_top_intermediateField F
  letI : FiniteDimensional F M := by infer_instance
  letI : IsScalarTower ℚ F M := by infer_instance
  letI : IsGaloisGroup H F M := by
    dsimp [F]
    exact IsGaloisGroup.subgroup (G := M ≃ₐ[ℚ] M) (K := ℚ) (L := M) H

  let eF : (F ≃ₐ[ℚ] F) ≃* Multiplicative (ZMod 3) :=
    (IsGalois.normalAutEquivQuotient H).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφsurj)
  have hfinQF : Module.finrank ℚ F = 3 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ F]
    calc
      Nat.card (F ≃ₐ[ℚ] F) = Nat.card (Multiplicative (ZMod 3)) :=
        Nat.card_congr eF.toEquiv
      _ = Nat.card (ZMod 3) := Nat.card_congr Multiplicative.toAdd
      _ = 3 := Nat.card_zmod 3
  have hfinFM : Module.finrank F M = 3 ^ 6 := by
    have hmul : Module.finrank ℚ F * Module.finrank F M =
        Module.finrank ℚ M := Module.finrank_mul_finrank ℚ F M
    rw [hfinQF, hfin] at hmul
    norm_num at hmul ⊢
    omega

  have hpow_rel : ∀ τ : M ≃ₐ[F] M, τ ^ 3 = 1 := by
    intro τ
    let τ' : F.fixingSubgroup :=
      (IntermediateField.fixingSubgroupEquiv F).symm τ
    have hτ' : τ' ^ 3 = 1 := by
      apply Subtype.ext
      exact hpow_abs τ'
    simpa [τ'] using
      congrArg (IntermediateField.fixingSubgroupEquiv F) hτ'
  have hcomm_rel : ∀ τ υ : M ≃ₐ[F] M, τ * υ = υ * τ := by
    intro τ υ
    let τ' : F.fixingSubgroup :=
      (IntermediateField.fixingSubgroupEquiv F).symm τ
    let υ' : F.fixingSubgroup :=
      (IntermediateField.fixingSubgroupEquiv F).symm υ
    have hτυ : τ' * υ' = υ' * τ' := by
      apply Subtype.ext
      exact hcomm_abs τ' υ'
    simpa [τ', υ'] using
      congrArg (IntermediateField.fixingSubgroupEquiv F) hτυ
  have hcard_rel : Nat.card (M ≃ₐ[F] M) = 3 ^ 6 := by
    rw [IsGalois.card_aut_eq_finrank F M, hfinFM]
  have hrel_equiv :
      Nonempty ((M ≃ₐ[F] M) ≃* Multiplicative (Fin 6 → ZMod 3)) :=
    elementary_abelian_three_mulEquiv 6 (M ≃ₐ[F] M)
      hpow_rel hcomm_rel hcard_rel

  have hσnotH : ∀ i, σ i ∉ H := by
    intro i
    have hlinv : lin (v i) ≠ 0 := by
      rw [hlin_one i]
      exact one_ne_zero
    change φ (σ i) ≠ 1
    simpa [φ, ψ, diagonalLinearMapToCharacter, v] using hlinv

  have hram_rel (P : Ideal (𝓞 M)) (hPprime : P.IsPrime) (hP0 : P ≠ ⊥) :
      P.ramificationIdx (𝓞 F) = 1 := by
    letI : P.IsPrime := hPprime
    have hPmax : P.IsMaximal := hPprime.isMaximal hP0
    have hrelbot : P.inertia H = ⊥ := by
      rcases Subgroup.bot_or_exists_ne_one (P.inertia H) with hbot | ⟨τ, hτP, hτne⟩
      · exact hbot
      · have hτabs : (τ : M ≃ₐ[ℚ] M) ∈
            P.inertia (M ≃ₐ[ℚ] M) := by
          rw [AddSubgroup.mem_inertia] at hτP ⊢
          intro x
          simpa only [Subgroup.smul_def] using hτP x
        have hτne_abs : (τ : M ≃ₐ[ℚ] M) ≠ 1 := by
          simpa using hτne
        rcases hclassify P hPmax with ⟨i, hcard, hσP, hσne⟩ | hbot_abs
        · have hσpow :
              (⟨σ i, hσP⟩ : P.inertia (M ≃ₐ[ℚ] M)) ∈
                Subgroup.zpowers
                  (⟨(τ : M ≃ₐ[ℚ] M), hτabs⟩ :
                    P.inertia (M ≃ₐ[ℚ] M)) :=
            mem_zpowers_of_prime_card (p := 3) hcard (by
              simpa using hτne_abs)
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hσpow
          have hpowH : ((τ : M ≃ₐ[ℚ] M) ^ k) ∈ H :=
            H.zpow_mem τ.2 k
          have hk' : ((τ : M ≃ₐ[ℚ] M) ^ k) = σ i :=
            congrArg Subtype.val hk
          rw [hk'] at hpowH
          exact (hσnotH i hpowH).elim
        · have hτeq : (τ : M ≃ₐ[ℚ] M) = 1 := by
            rw [hbot_abs] at hτabs
            simpa using hτabs
          have : τ = 1 := by
            apply Subtype.ext
            exact hτeq
          exact (hτne this).elim
    letI : IsGaloisGroup H (𝓞 F) (𝓞 M) :=
      instIsGaloisGroupRingOfIntegersOfNumberField F M H
    have hp0 : P.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP0
    letI : (P.under (𝓞 F)).IsPrime := Ideal.IsPrime.under (𝓞 F) P
    letI : (P.under (𝓞 F)).IsMaximal :=
      (show (P.under (𝓞 F)).IsPrime from inferInstance).isMaximal hp0
    letI : Finite (𝓞 F ⧸ P.under (𝓞 F)) :=
      Ideal.finiteQuotientOfFreeOfNeBot (P.under (𝓞 F)) hp0
    letI : Finite ((P.under (𝓞 F)).ResidueField) := inferInstance
    letI : PerfectField ((P.under (𝓞 F)).ResidueField) := PerfectField.ofFinite
    calc
      P.ramificationIdx (𝓞 F) = Nat.card (P.inertia H) :=
        (inertia_card_eq_ramificationIdx (𝓞 F) H P).symm
      _ = 1 := by simp [hrelbot]

  have hunram : ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime → 𝔭 ≠ ⊥ →
      Algebra.IsUnramifiedIn (𝓞 M) 𝔭 := by
    intro 𝔭 h𝔭prime h𝔭0
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro P hPprime hPover
    exact hram_rel P hPprime
      (Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭0 P)

  have hdisc_tower : (NumberField.discr M).natAbs =
      (NumberField.discr F).natAbs ^ Module.finrank F M :=
    natAbs_discr_eq_pow_of_all_primes_unramified F M hunram
  have hdiscF : (NumberField.discr F).natAbs = (∏ i, q i) ^ 2 := by
    have hpow : (NumberField.discr F).natAbs ^ (3 ^ 6) =
        ((∏ i, q i) ^ 2) ^ (3 ^ 6) := by
      calc
        (NumberField.discr F).natAbs ^ (3 ^ 6) =
            (NumberField.discr M).natAbs := by
          simpa [hfinFM] using hdisc_tower.symm
        _ = (∏ i, q i) ^ (2 * 3 ^ 6) := hdisc
        _ = ((∏ i, q i) ^ 2) ^ (3 ^ 6) := by rw [Nat.pow_mul]
    exact Nat.pow_left_injective (pow_ne_zero _ (by decide)) hpow

  exact ⟨F, inferInstance, inferInstance, inferInstance, hGaloisQF,
    inferInstance, inferInstance, hfinQF, hfinFM, hrel_equiv, hdiscF, hunram⟩

set_option linter.style.haveILetI false in
theorem exists_explicit_cubic_genus_extension :
    ∃ (F M : Type) (_ : Field F) (_ : Field M)
      (_ : NumberField F) (_ : NumberField M)
      (_ : NumberField.IsTotallyReal F) (_ : NumberField.IsTotallyReal M)
      (_ : IsGalois ℚ F) (_ : IsGalois ℚ M)
      (_ : Algebra F M) (_ : IsGalois F M),
      Module.finrank ℚ F = 3 ∧
      Module.finrank F M = 3 ^ 6 ∧
      Nonempty ((M ≃ₐ[F] M) ≃* Multiplicative (Fin 6 → ZMod 3)) ∧
      (NumberField.discr F).natAbs =
        (7 * 13 * 19 * 31 * 37 * 43 * 61) ^ 2 ∧
      (NumberField.discr M).natAbs =
        (7 * 13 * 19 * 31 * 37 * 43 * 61) ^ (2 * 3 ^ 6) ∧
      ∀ 𝔭 : Ideal (NumberField.RingOfIntegers F),
        𝔭.IsPrime → 𝔭 ≠ ⊥ →
        Algebra.IsUnramifiedIn (NumberField.RingOfIntegers M) 𝔭 := by
  classical
  let q : Fin 7 → ℕ := ![7, 13, 19, 31, 37, 43, 61]
  have hq_prime : ∀ i, (q i).Prime := by
    intro i
    fin_cases i <;> norm_num [q]
  have hq_injective : Function.Injective q := by
    decide
  have hq_mod_three : ∀ i, q i % 3 = 1 := by
    intro i
    fin_cases i <;> norm_num [q]
  have hq_product : (∏ i, q i) = 7 * 13 * 19 * 31 * 37 * 43 * 61 := by
    norm_num [q, Fin.prod_univ_succ]
  rcases exists_elementary_abelian_cubic_compositum
      7 q (by norm_num) hq_prime hq_injective hq_mod_three with
    ⟨M, fieldM, numberFieldM, totallyRealM, galoisQM,
      hfinrankM, hgalM, hdiscrM, hramM⟩
  letI : Field M := fieldM
  letI : NumberField M := numberFieldM
  letI : NumberField.IsTotallyReal M := totallyRealM
  letI : IsGalois ℚ M := galoisQM
  have hdiscrM' : (NumberField.discr M).natAbs =
      (∏ i, q i) ^ (2 * 3 ^ 6) := by
    simpa using hdiscrM
  rcases exists_unramified_diagonal_cubic_subfield
      q hq_prime hq_injective M hfinrankM hgalM hdiscrM' hramM with
    ⟨F, fieldF, numberFieldF, totallyRealF, galoisQF, algebraFM, galoisFM,
      hfinrankF, hfinrankFM, hgalFM, hdiscrF, hunramified⟩
  refine ⟨F, M, fieldF, fieldM, numberFieldF, numberFieldM,
    totallyRealF, totallyRealM, galoisQF, galoisQM, algebraFM, galoisFM,
    hfinrankF, hfinrankFM, hgalFM, ?_, ?_, hunramified⟩
  · simpa only [hq_product] using hdiscrF
  · simpa only [hq_product] using hdiscrM'

theorem exists_strict_open_normal_refinement :
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
      [CompactSpace Q] [TotallyDisconnectedSpace Q] [Infinite Q]
      (H : OpenNormalSubgroup Q), ∃ H' : OpenNormalSubgroup Q, H' < H := by
  intro Q _ _ _ _ _ _ _ H
  have hH_ne_bot : H.toSubgroup ≠ ⊥ := by
    intro hH
    let _ : Finite (Q ⧸ H.toSubgroup) := inferInstance
    let _ : Finite H.toSubgroup := by
      rw [hH]
      infer_instance
    let _ : Finite Q := Finite.of_subgroup_quotient H.toSubgroup
    exact not_finite Q
  obtain ⟨x, hxH, hx1⟩ :=
    (Subgroup.bot_or_exists_ne_one H.toSubgroup).resolve_left hH_ne_bot
  have hOpen : IsOpen (({x} : Set Q)ᶜ) := isClosed_singleton.isOpen_compl
  have hOne : (1 : Q) ∈ ({x} : Set Q)ᶜ := by
    simpa using hx1.symm
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hOpen hOne
  refine ⟨H ⊓ N, inf_lt_left.mpr ?_⟩
  intro hHN
  have hxN : x ∈ N := hHN hxH
  exact (hN hxN) (by simp)

theorem exists_strict_open_normal_chain :
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
      [CompactSpace Q] [TotallyDisconnectedSpace Q] [Infinite Q],
      ∃ U : ℕ → OpenNormalSubgroup Q,
        (U 0 : Subgroup Q) = ⊤ ∧ ∀ j : ℕ, U (j + 1) < U j := by
  intro Q _ _ _ _ _ _ _
  classical
  let topON : OpenNormalSubgroup Q :=
    { toOpenSubgroup := ⊤
      isNormal' := Subgroup.normal_top }
  let next : OpenNormalSubgroup Q → OpenNormalSubgroup Q := fun H =>
    Classical.choose (exists_strict_open_normal_refinement Q H)
  have next_lt : ∀ H : OpenNormalSubgroup Q, next H < H := by
    intro H
    exact Classical.choose_spec (exists_strict_open_normal_refinement Q H)
  let U : ℕ → OpenNormalSubgroup Q :=
    Nat.rec topON (fun _ H => next H)
  refine ⟨U, ?_, ?_⟩
  · change (topON : Subgroup Q) = ⊤
    rfl
  · intro j
    change next (U j) < U j
    exact next_lt (U j)

theorem quotient_card_strict_anti :
    ∀ (G : Type) [Group G] (K H : Subgroup G) [K.Normal] [H.Normal],
      K < H → Finite (G ⧸ K) →
        Finite (G ⧸ H) ∧ Nat.card (G ⧸ H) < Nat.card (G ⧸ K) := by
  intro G _ K H _ _ hKH hfiniteK
  let _ : K.FiniteIndex :=
    @Subgroup.finiteIndex_of_finite_quotient G _ K hfiniteK
  let _ : H.FiniteIndex := Subgroup.finiteIndex_of_le hKH.le
  refine ⟨inferInstance, ?_⟩
  rw [← H.index_eq_card, ← K.index_eq_card]
  exact Subgroup.index_strictAnti hKH

theorem exists_large_finite_quotient_chain :
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
      [CompactSpace Q] [TotallyDisconnectedSpace Q] [Infinite Q],
      ∃ U : ℕ → OpenNormalSubgroup Q,
        (U 0 : Subgroup Q) = ⊤ ∧
        (∀ j : ℕ, U (j + 1) ≤ U j) ∧
        ∀ j : ℕ, j ≤ Nat.card (Q ⧸ (U j).toSubgroup) := by
  intro Q _ _ _ _ _ _ _
  obtain ⟨U, hU_zero, hU_strict⟩ := exists_strict_open_normal_chain Q
  refine ⟨U, hU_zero, fun j => (hU_strict j).le, ?_⟩
  have hcard_strict : ∀ j : ℕ,
      Nat.card (Q ⧸ (U j).toSubgroup) <
        Nat.card (Q ⧸ (U (j + 1)).toSubgroup) := by
    intro j
    exact (quotient_card_strict_anti Q (U (j + 1)).toSubgroup (U j).toSubgroup
      (hU_strict j) inferInstance).2
  intro j
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (hcard_strict j))

set_option linter.style.haveILetI false in
theorem exists_unbounded_discriminant_tower_of_infinite_unramified_extension :
    ∀ (F L : Type) [Field F] [Field L] [NumberField F]
      [NumberField.IsTotallyReal F] [Algebra F L] [IsGalois F L]
      [Infinite (L ≃ₐ[F] L)],
      Module.finrank ℚ F = 3 →
      (∀ (E : IntermediateField F L) [FiniteDimensional F E],
        ∃ (_ : NumberField E) (_ : NumberField.IsTotallyReal E),
          ∀ 𝔭 : Ideal (NumberField.RingOfIntegers F),
            𝔭.IsPrime → 𝔭 ≠ ⊥ →
              Algebra.IsUnramifiedIn (NumberField.RingOfIntegers E) 𝔭) →
      ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K)
          (_ : NumberField.IsTotallyReal K),
          Module.finrank ℚ K = 3 * m ∧
          (NumberField.discr K).natAbs =
            (NumberField.discr F).natAbs ^ m := by
  intro F L _ _ _ _ _ _ _ hF hstages N
  classical
  obtain ⟨U, _, _, hlarge⟩ :=
    exists_large_finite_quotient_chain (L ≃ₐ[F] L)
  let m := Nat.card ((L ≃ₐ[F] L) ⧸ (U N).toSubgroup)
  let H : ClosedSubgroup (L ≃ₐ[F] L) :=
    { toSubgroup := (U N).toSubgroup
      isClosed' := by
        change IsClosed ((U N).toOpenSubgroup : Set (L ≃ₐ[F] L))
        exact (U N).toOpenSubgroup.isClosed }
  let K : IntermediateField F L :=
    IntermediateField.fixedField H.toSubgroup
  have hfix : K.fixingSubgroup = (U N).toSubgroup := by
    simpa [K, H] using
      (InfiniteGalois.fixingSubgroup_fixedField (k := F) (K := L) H)
  have hopen : IsOpen (K.fixingSubgroup : Set (L ≃ₐ[F] L)) := by
    rw [hfix]
    exact (U N).toOpenSubgroup.isOpen
  have hfinite : FiniteDimensional F K :=
    (InfiniteGalois.isOpen_iff_finite (k := F) (K := L) K).mp hopen
  letI : FiniteDimensional F K := hfinite
  obtain ⟨numberFieldK, totallyRealK, hunramified⟩ := hstages K
  letI : NumberField K := numberFieldK
  letI : NumberField.IsTotallyReal K := totallyRealK
  letI : IsScalarTower ℚ F K := by infer_instance
  have hrelative : Module.finrank F K = m := by
    calc
      Module.finrank F K = K.fixingSubgroup.index := by
        simpa using
          IntermediateField.finrank_eq_fixingSubgroup_index (L := K)
      _ = (U N).toSubgroup.index := by rw [hfix]
      _ = Nat.card ((L ≃ₐ[F] L) ⧸ (U N).toSubgroup) :=
        (U N).toSubgroup.index_eq_card
      _ = m := rfl
  have hdegree : Module.finrank ℚ K = 3 * m := by
    calc
      Module.finrank ℚ K = Module.finrank ℚ F * Module.finrank F K :=
        (Module.finrank_mul_finrank ℚ F K).symm
      _ = 3 * m := by rw [hF, hrelative]
  refine ⟨m, by simpa [m] using hlarge N, K, inferInstance,
    inferInstance, inferInstance, hdegree, ?_⟩
  simpa only [hrelative] using
    (natAbs_discr_eq_pow_of_all_primes_unramified F K hunramified)

open Submission.FiniteGS.Defs
open Submission.FiniteGS.GroupAlgebra
open Submission.FiniteGS.Helpers
open Submission.FiniteGS.GeneratorRank
open Submission.FiniteGS.Presentation
open Submission.FiniteGS.RelationCocycle
open Submission.FiniteGS.GolodShafarevich
open Submission.FiniteGS.H1Cotangent

set_option linter.style.haveILetI false

/-- The finite Golod--Shafarevich inequality in ordinary cohomological dimensions. -/
theorem finite_golod_shafarevich_cohomology_inequality
    (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Fintype P] :
    IsPGroup p P → Nontrivial P →
      (Module.finrank (ZMod p)
        (groupCohomology.H1 (Rep.trivial (ZMod p) P (ZMod p))) : ℝ) ^ 2 <
      4 * (Module.finrank (ZMod p)
        (groupCohomology.H2 (Rep.trivial (ZMod p) P (ZMod p))) : ℝ) := by
  intro hP hnontrivial
  letI : Nontrivial P := hnontrivial
  have hnil : IsNilpotent (augmentationIdeal (ZMod p) P) :=
    augmentationIdeal_isNilpotent p P hP
  have hH1 : Module.finrank (ZMod p)
      (groupCohomology.H1 (Rep.trivial (ZMod p) P (ZMod p))) =
      Module.finrank (ZMod p) (AugmentationCotangent (ZMod p) P) :=
    h1_finrank_eq_augmentationCotangent (ZMod p) P
  letI : TopologicalSpace P := ⊥
  letI : DiscreteTopology P := ⟨rfl⟩
  letI : IsTopologicalGroup P := inferInstance
  have hgenerator : generatorRank P =
      Module.finrank (ZMod p) (AugmentationCotangent (ZMod p) P) :=
    generatorRank_eq_finrank_augmentationCotangent (ZMod p) P hnil
  obtain ⟨g, hlin, hspan⟩ :=
    exists_groupElements_cotangent_basis (ZMod p) P
  have hd : 0 < Module.finrank (ZMod p)
      (AugmentationCotangent (ZMod p) P) := by
    rw [← hgenerator]
    exact generatorRank_pos P
  have hminimal := minimalPresentation_inequality (ZMod p) P
    g hlin hspan hnil hd
  have hrelation := relationSpace_finrank_le_groupH2 (ZMod p) P
    g hlin hspan hnil
  have hrelationReal :
      (Module.finrank (ZMod p) (RelationSpace (ZMod p) P g) : ℝ) ≤
        (Module.finrank (ZMod p)
          (groupCohomology.H2 (Rep.trivial (ZMod p) P (ZMod p))) : ℝ) := by
    exact_mod_cast hrelation
  calc
    (Module.finrank (ZMod p)
        (groupCohomology.H1 (Rep.trivial (ZMod p) P (ZMod p))) : ℝ) ^ 2 =
        (Module.finrank (ZMod p) (AugmentationCotangent (ZMod p) P) : ℝ) ^ 2 := by
      rw [hH1]
    _ < 4 * (Module.finrank (ZMod p) (RelationSpace (ZMod p) P g) : ℝ) := hminimal
    _ ≤ 4 * (Module.finrank (ZMod p)
        (groupCohomology.H2 (Rep.trivial (ZMod p) P (ZMod p))) : ℝ) := by
      exact mul_le_mul_of_nonneg_left hrelationReal (by norm_num)

set_option linter.style.haveILetI false

private theorem exists_bundled_extension_above_finite_subfield
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (hpOdd : Odd p)
    (X : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F X]
    (hX : X ≤ ClassFieldTower.Martinet.maximalEverywhereUnramifiedProP F p) :
    ∃ E : ClassFieldTower.Martinet.FiniteEverywhereUnramifiedProPExtension F p,
      X ≤ E.field := by
  classical
  obtain ⟨s, hs⟩ :=
    ClassFieldTower.Martinet.finiteDimensional_le_maximalEverywhereUnramifiedProP_exists_finset
      F p X hX
  have hfold : ∀ s : Finset
      (ClassFieldTower.Martinet.FiniteEverywhereUnramifiedProPExtension F p),
      ∃ E : ClassFieldTower.Martinet.FiniteEverywhereUnramifiedProPExtension F p,
        ∀ A ∈ s, A.field ≤ E.field := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        refine ⟨ClassFieldTower.Martinet.FiniteEverywhereUnramifiedProPExtension.bot, ?_⟩
        simp
    | @insert A t hAt ih =>
        obtain ⟨E, hE⟩ := ih
        let S := ClassFieldTower.Martinet.FiniteEverywhereUnramifiedProPExtension.sup
          hpOdd A E
        refine ⟨S, ?_⟩
        intro B hB
        rw [Finset.mem_insert] at hB
        rcases hB with rfl | hBt
        · exact le_sup_left
        · exact (hE B hBt).trans le_sup_right
  obtain ⟨E, hE⟩ := hfold s
  refine ⟨E, hs.trans ?_⟩
  apply iSup_le
  intro A
  apply iSup_le
  intro hAs
  exact hE A hAs

private noncomputable def coordinateCharacterPullback
    {G : Type} [Group G] (n : ℕ)
    (q : G →* Multiplicative (Fin n → ZMod 3)) :
    (Fin n → ZMod 3) →ₗ[ZMod 3] (Additive G →+ ZMod 3) where
  toFun c :=
    { toFun := fun g ↦
        ∑ i, c i * (Multiplicative.toAdd (q (Additive.toMul g))) i
      map_zero' := by simp
      map_add' := by
        intro g h
        rw [show Additive.toMul (g + h) =
          Additive.toMul g * Additive.toMul h from rfl, map_mul]
        change
          (∑ i, c i *
            ((Multiplicative.toAdd (q (Additive.toMul g))) i +
              (Multiplicative.toAdd (q (Additive.toMul h))) i)) =
            (∑ i, c i * (Multiplicative.toAdd (q (Additive.toMul g))) i) +
              ∑ i, c i * (Multiplicative.toAdd (q (Additive.toMul h))) i
        simp only [mul_add, Finset.sum_add_distrib] }
  map_add' c d := by
    apply AddMonoidHom.ext
    intro g
    change
      (∑ i, (c i + d i) * (Multiplicative.toAdd (q (Additive.toMul g))) i) =
        (∑ i, c i * (Multiplicative.toAdd (q (Additive.toMul g))) i) +
          ∑ i, d i * (Multiplicative.toAdd (q (Additive.toMul g))) i
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    apply AddMonoidHom.ext
    intro g
    change
      (∑ i, (a * c i) * (Multiplicative.toAdd (q (Additive.toMul g))) i) =
        a * ∑ i, c i * (Multiplicative.toAdd (q (Additive.toMul g))) i
    simp only [mul_assoc, Finset.mul_sum]

private theorem coordinateCharacterPullback_injective
    {G : Type} [Group G] (n : ℕ)
    (q : G →* Multiplicative (Fin n → ZMod 3))
    (hq : Function.Surjective q) :
    Function.Injective (coordinateCharacterPullback n q) := by
  intro c d hcd
  funext i
  obtain ⟨g, hg⟩ := hq
    (Multiplicative.ofAdd (Pi.single i (1 : ZMod 3)))
  have hv := congrArg
    (fun χ : Additive G →+ ZMod 3 ↦ χ (Additive.ofMul g)) hcd
  simpa [coordinateCharacterPullback, hg, Pi.single_apply] using hv

private theorem h1_finrank_ge_of_elementary_quotient
    {G : Type} [Group G] [Finite G] (n : ℕ)
    (q : G →* Multiplicative (Fin n → ZMod 3))
    (hq : Function.Surjective q) :
    n ≤ Module.finrank (ZMod 3)
      (groupCohomology.H1 (Rep.trivial (ZMod 3) G (ZMod 3))) := by
  let e :=
    (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial (ZMod 3) G (ZMod 3))).toLinearEquiv
  let j : (Fin n → ZMod 3) →ₗ[ZMod 3]
      groupCohomology.H1 (Rep.trivial (ZMod 3) G (ZMod 3)) :=
    e.symm.toLinearMap.comp (coordinateCharacterPullback n q)
  have hj : Function.Injective j :=
    e.symm.injective.comp (coordinateCharacterPullback_injective n q hq)
  letI : Finite (Additive G →+ ZMod 3) :=
    Finite.of_injective
      (fun χ : Additive G →+ ZMod 3 ↦ (χ : Additive G → ZMod 3))
      (by
        intro χ ψ h
        ext g
        exact congrFun h g)
  letI : Module.Finite (ZMod 3) (Additive G →+ ZMod 3) :=
    Module.Finite.of_finite
  letI : Module.Finite (ZMod 3)
      (groupCohomology.H1 (Rep.trivial (ZMod 3) G (ZMod 3))) :=
    Module.Finite.equiv e.symm
  have hle := LinearMap.finrank_le_finrank_of_injective hj
  simpa using hle

private theorem isPGroup_multiplicative_pi_zmod_three (n : ℕ) :
    IsPGroup 3 (Multiplicative (Fin n → ZMod 3)) := by
  intro x
  refine ⟨1, ?_⟩
  change (3 : ℕ) • Multiplicative.toAdd x = 0
  ext i
  rw [Pi.smul_apply]
  change (3 : ℕ) • Multiplicative.toAdd x i = (0 : ZMod 3)
  exact ZModModule.char_nsmul_eq_zero 3 _

private theorem powerSubgroup_ne_top_of_prime_dvd_card
    {G : Type} [CommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] (hdiv : p ∣ Nat.card G) :
    (powMonoidHom p : G →* G).range ≠ ⊤ := by
  intro htop
  have hsurj : Function.Surjective (powMonoidHom p : G →* G) :=
    MonoidHom.range_eq_top.mp htop
  have hinj : Function.Injective (powMonoidHom p : G →* G) :=
    Finite.injective_iff_surjective.mpr hsurj
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdiv
  have hgp : g ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hg.symm ▸ dvd_rfl)
  have hg1 : g = 1 := by
    apply hinj
    simpa using hgp
  have : 1 = p := by simpa [hg1] using hg
  exact (Fact.out : p.Prime).ne_one this.symm

private theorem quotient_powerSubgroup_isPGroup
    {G : Type} [CommGroup G] (p : ℕ) :
    IsPGroup p
      (G ⧸ (powMonoidHom p : G →* G).range) := by
  intro x
  refine ⟨1, ?_⟩
  obtain ⟨g, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (powMonoidHom p : G →* G).range x
  rw [pow_one, ← map_pow]
  change ((g ^ p : G) : G ⧸ (powMonoidHom p : G →* G).range) = 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨g, rfl⟩

private structure LocalUnramifiedProPStage
    (T Ω : Type) [Field T] [NumberField T] [Field Ω] [Algebra T Ω]
    (p : ℕ) where
  field : IntermediateField T Ω
  [finiteDimensional : FiniteDimensional T field]
  [isGalois : IsGalois T field]
  [numberField : NumberField field]
  isPGroup : IsPGroup p (field ≃ₐ[T] field)
  everywhereUnramified : IsEverywhereUnramified T field

namespace LocalUnramifiedProPStage

attribute [instance] finiteDimensional isGalois numberField

private def bot
    (T Ω : Type) [Field T] [NumberField T] [Field Ω] [Algebra T Ω]
    (p : ℕ) : LocalUnramifiedProPStage T Ω p where
  field := ⊥
  finiteDimensional := inferInstance
  isGalois := inferInstance
  numberField := NumberField.of_module_finite T
    (⊥ : IntermediateField T Ω)
  isPGroup := by
    apply IsPGroup.of_card (n := 0)
    rw [IsGalois.card_aut_eq_finrank T
      (⊥ : IntermediateField T Ω), IntermediateField.finrank_bot, pow_zero]
  everywhereUnramified := by
    letI : NumberField (⊥ : IntermediateField T Ω) :=
      NumberField.of_module_finite T (⊥ : IntermediateField T Ω)
    exact ClassFieldTower.Martinet.everywhereUnramified_congrTop
      (IntermediateField.botEquiv T Ω).symm
      (IsEverywhereUnramified.refl T)

private def sup
    {T Ω : Type} [Field T] [NumberField T] [Field Ω] [Algebra T Ω]
    {p : ℕ} [Fact p.Prime] (hpOdd : Odd p)
    (A B : LocalUnramifiedProPStage T Ω p) :
    LocalUnramifiedProPStage T Ω p := by
  let S := A.field ⊔ B.field
  letI : FiniteDimensional T S :=
    IntermediateField.finiteDimensional_sup A.field B.field
  letI : IsGalois T S := inferInstance
  letI : NumberField S := NumberField.of_module_finite T S
  have hP : IsPGroup p (S ≃ₐ[T] S) :=
    ClassFieldTower.Sawin.isPGroup_galois_sup A.field B.field
      A.isPGroup B.isPGroup
  have hOdd : Odd (Module.finrank T S) := by
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    rw [← IsGalois.card_aut_eq_finrank T S, hn]
    exact hpOdd.pow
  exact
    { field := S
      finiteDimensional := inferInstance
      isGalois := inferInstance
      numberField := inferInstance
      isPGroup := hP
      everywhereUnramified :=
        ClassFieldTower.Martinet.everywhereUnramified_sup_of_odd_finrank
          A.field B.field A.everywhereUnramified B.everywhereUnramified hOdd }

private theorem exists_stage_above_finset
    {T Ω : Type} [Field T] [NumberField T] [Field Ω] [Algebra T Ω]
    {p : ℕ} [Fact p.Prime] (hpOdd : Odd p)
    (s : Finset (LocalUnramifiedProPStage T Ω p)) :
    ∃ E : LocalUnramifiedProPStage T Ω p, ∀ A ∈ s, A.field ≤ E.field := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨bot T Ω p, ?_⟩
      simp
  | @insert A s hAs ih =>
      obtain ⟨E, hE⟩ := ih
      refine ⟨sup hpOdd A E, ?_⟩
      intro B hB
      rw [Finset.mem_insert] at hB
      rcases hB with rfl | hBs
      · exact le_sup_left
      · exact (hE B hBs).trans le_sup_right

private theorem exists_stage_above_finset_below
    {T Ω : Type} [Field T] [NumberField T] [Field Ω] [Algebra T Ω]
    {p : ℕ} [Fact p.Prime] (hpOdd : Odd p)
    (s : Finset (LocalUnramifiedProPStage T Ω p))
    (U : IntermediateField T Ω)
    (hsU : ∀ A ∈ s, A.field ≤ U) :
    ∃ E : LocalUnramifiedProPStage T Ω p,
      (∀ A ∈ s, A.field ≤ E.field) ∧ E.field ≤ U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨bot T Ω p, ?_, bot_le⟩
      simp
  | @insert A s hAs ih =>
      have hAU : A.field ≤ U := hsU A (Finset.mem_insert_self A s)
      have hsU' : ∀ B ∈ s, B.field ≤ U := by
        intro B hBs
        exact hsU B (Finset.mem_insert_of_mem hBs)
      obtain ⟨E, hAbove, hEU⟩ := ih hsU'
      refine ⟨sup hpOdd A E, ?_, sup_le hAU hEU⟩
      intro B hB
      rw [Finset.mem_insert] at hB
      rcases hB with rfl | hBs
      · exact le_sup_left
      · exact (hAbove B hBs).trans le_sup_right

end LocalUnramifiedProPStage

private theorem isPGroup_galois_tower
    {p : ℕ} {F T S : Type}
    [Field F] [Field T] [Field S]
    [Algebra F T] [Algebra F S] [Algebra T S]
    [IsScalarTower F T S] [Normal F T]
    (hFT : IsPGroup p (T ≃ₐ[F] T))
    (hTS : IsPGroup p (S ≃ₐ[T] S)) :
    IsPGroup p (S ≃ₐ[F] S) := by
  intro g
  let r : (S ≃ₐ[F] S) →* (T ≃ₐ[F] T) :=
    AlgEquiv.restrictNormalHom T
  obtain ⟨a, ha⟩ := hFT (r g)
  have hrg : r (g ^ (p ^ a)) = 1 := by
    rw [map_pow, ha]
  let k : S ≃ₐ[T] S :=
    AlgEquiv.ofRingEquiv (f := (g ^ (p ^ a)).toRingEquiv) (fun x ↦ by
      have hx := AlgEquiv.restrictNormal_commutes (g ^ (p ^ a)) T x
      change (g ^ (p ^ a)).restrictNormal T = 1 at hrg
      rw [hrg] at hx
      exact hx.symm)
  obtain ⟨b, hb⟩ := hTS k
  have hk : k.restrictScalars F = g ^ (p ^ a) := by
    apply AlgEquiv.ext
    intro x
    rfl
  refine ⟨a + b, ?_⟩
  rw [pow_add, pow_mul]
  rw [← hk]
  apply AlgEquiv.ext
  intro x
  have hx := congrArg (fun e : S ≃ₐ[T] S ↦ e x) hb
  simpa using hx

private theorem conjugate_unramified_stage
    {F Ω : Type} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [Normal F Ω]
    (T : IntermediateField F Ω)
    [FiniteDimensional F T] [IsGalois F T] [NumberField T]
    (hTF : IsEverywhereUnramified F T)
    (AF : IntermediateField F Ω) (hTAF : T ≤ AF)
    [FiniteDimensional F AF] [NumberField AF]
    [FiniteDimensional T (IntermediateField.extendScalars hTAF)]
    [IsGalois T (IntermediateField.extendScalars hTAF)]
    [NumberField (IntermediateField.extendScalars hTAF)]
    (hP : IsPGroup 3
      (IntermediateField.extendScalars hTAF ≃ₐ[T]
        IntermediateField.extendScalars hTAF))
    (hTA : IsEverywhereUnramified T
      (IntermediateField.extendScalars hTAF))
    (f : AF →ₐ[F] Ω) :
    ∃ hT : T ≤ f.fieldRange,
      ∃ S : LocalUnramifiedProPStage T Ω 3,
        S.field = IntermediateField.extendScalars hT := by
  let A : IntermediateField T Ω := IntermediateField.extendScalars hTAF
  let σ : Ω →ₐ[F] Ω := f.liftNormal Ω
  have hcomp : σ.comp AF.val = f := by
    ext x
    exact AlgHom.liftNormal_commutes f Ω x
  have hmap : AF.map σ = f.fieldRange := by
    calc
      AF.map σ = AF.val.fieldRange.map σ :=
        congrArg (fun E : IntermediateField F Ω ↦ E.map σ)
          (IntermediateField.fieldRange_val AF).symm
      _ = (σ.comp AF.val).fieldRange := AlgHom.map_fieldRange AF.val σ
      _ = f.fieldRange := congrArg AlgHom.fieldRange hcomp
  have hTmap : T.map σ = T :=
    IntermediateField.normal_iff_forall_map_eq.mp inferInstance σ
  have hT : T ≤ f.fieldRange := by
    rw [← hmap, ← hTmap]
    exact IntermediateField.map_mono σ hTAF
  let B : IntermediateField T Ω := IntermediateField.extendScalars hT
  let τ : T ≃ₐ[F] T := σ.restrictNormal' T
  let g : A ≃+* B := f.equivFieldRange.toRingEquiv
  have hcompat :
      (algebraMap T B).comp τ.toRingEquiv.toRingHom =
        g.toRingHom.comp (algebraMap T A) := by
    ext x
    calc
      ↑(((algebraMap T B).comp τ.toRingEquiv.toRingHom) x) =
          (τ x : Ω) := rfl
      _ = σ x := AlgHom.restrictNormal_commutes σ T x
      _ = f (algebraMap T A x) := by
        rw [← hcomp]
        rfl
      _ = ↑((g.toRingHom.comp (algebraMap T A)) x) := rfl
  letI : IsGalois T B := IsGalois.of_equiv_equiv
    (f := τ.toRingEquiv) (g := g) hcompat
  letI : FiniteDimensional T B :=
    Module.Finite.of_equiv_equiv τ.toRingEquiv g hcompat
  letI : NumberField B := NumberField.of_module_finite T B
  have hPB : IsPGroup 3 (B ≃ₐ[T] B) := by
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    apply IsPGroup.of_card (n := n)
    rw [IsGalois.card_aut_eq_finrank T B,
      ← Algebra.finrank_eq_of_equiv_equiv τ.toRingEquiv g hcompat,
      ← IsGalois.card_aut_eq_finrank T A, hn]
  letI : Algebra T AF :=
    (IntermediateField.inclusion hTAF).toRingHom.toAlgebra
  letI : IsScalarTower F T AF := IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)
  let eAAF : A ≃ₐ[T] AF :=
    AlgEquiv.ofRingEquiv
      (f :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun x ↦ by cases x; rfl
          right_inv := fun x ↦ by cases x; rfl
          map_mul' := fun _ _ ↦ by apply Subtype.ext; rfl
          map_add' := fun _ _ ↦ by apply Subtype.ext; rfl })
      (fun x ↦ by apply Subtype.ext; rfl)
  letI : FiniteDimensional F f.fieldRange :=
    Module.Finite.equiv f.equivFieldRange.toLinearEquiv
  letI : NumberField f.fieldRange :=
    NumberField.of_module_finite F f.fieldRange
  have hTA' : IsEverywhereUnramified T AF :=
    ClassFieldTower.Martinet.everywhereUnramified_congrTop eAAF hTA
  have hFA : IsEverywhereUnramified F AF := hTF.trans hTA'
  have hFRange : IsEverywhereUnramified F f.fieldRange :=
    ClassFieldTower.Martinet.everywhereUnramified_congrTop
      f.equivFieldRange hFA
  letI : Algebra T f.fieldRange :=
    (IntermediateField.inclusion hT).toRingHom.toAlgebra
  letI : IsScalarTower F T f.fieldRange := IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)
  have hFB : IsEverywhereUnramified F B := hFRange
  have hTB : IsEverywhereUnramified T B :=
    IsEverywhereUnramified.top hFB
  refine ⟨hT,
    { field := B
      finiteDimensional := inferInstance
      isGalois := inferInstance
      numberField := inferInstance
      isPGroup := hPB
      everywhereUnramified := hTB }, rfl⟩

set_option synthInstance.maxHeartbeats 200000 in
private theorem exists_nontrivial_unramified_three_stage
    (T Ω : Type) [Field T] [NumberField T]
    [Field Ω] [IsAlgClosed Ω] [Algebra T Ω]
    (hclass : 3 ∣ NumberField.classNumber T) :
    ∃ S : LocalUnramifiedProPStage T Ω 3, S.field ≠ ⊥ := by
  classical
  let H := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField T
  let G := H ≃ₐ[T] H
  letI : CommGroup G := inferInstance
  have hcard : Nat.card G = NumberField.classNumber T := by
    calc
      Nat.card G = Module.finrank T H :=
        IsGalois.card_aut_eq_finrank T H
      _ = NumberField.classNumber T :=
        GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField_finrank_over_original_eq_classNumber T
  let C : Subgroup G := (powMonoidHom 3 : G →* G).range
  letI : C.Normal := inferInstance
  have hC : C ≠ ⊤ :=
    powerSubgroup_ne_top_of_prime_dvd_card 3 (hcard ▸ hclass)
  let U : IntermediateField T H := IntermediateField.fixedField C
  letI : IsGalois T U := inferInstance
  letI : NumberField U := NumberField.of_module_finite T U
  have hPU : IsPGroup 3 (U ≃ₐ[T] U) :=
    (quotient_powerSubgroup_isPGroup (G := G) 3).of_equiv
      (IsGalois.normalAutEquivQuotient C)
  have hUnramU : IsEverywhereUnramified T U :=
    IsEverywhereUnramified.bot
      (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField_isEverywhereUnramified T)
  have hUne : U ≠ ⊥ := by
    intro hU
    apply hC
    calc
      C = U.fixingSubgroup :=
        (IntermediateField.fixingSubgroup_fixedField C).symm
      _ = ⊤ := by rw [hU, IntermediateField.fixingSubgroup_bot]
  let j : U →ₐ[T] Ω := IsAlgClosed.lift
  let A : IntermediateField T Ω := j.fieldRange
  let e : U ≃ₐ[T] A := j.equivFieldRange
  letI : FiniteDimensional T A := Module.Finite.equiv e.toLinearEquiv
  letI : IsGalois T A := IsGalois.of_algEquiv e
  letI : NumberField A := NumberField.of_module_finite T A
  have hPA : IsPGroup 3 (A ≃ₐ[T] A) :=
    hPU.of_equiv (AlgEquiv.autCongr e)
  have hUnramA : IsEverywhereUnramified T A :=
    ClassFieldTower.Martinet.everywhereUnramified_congrTop e hUnramU
  have hAne : A ≠ ⊥ := by
    intro hA
    apply hUne
    apply IntermediateField.finrank_eq_one_iff.mp
    calc
      Module.finrank T U = Module.finrank T A := e.toLinearEquiv.finrank_eq
      _ = 1 := by rw [hA, IntermediateField.finrank_bot]
  exact
    ⟨{ field := A
       finiteDimensional := inferInstance
       isGalois := inferInstance
       numberField := inferInstance
       isPGroup := hPA
       everywhereUnramified := hUnramA }, hAne⟩

private theorem exists_strict_unramified_pro_three_extension_of_class_dvd
    (F : Type) [Field F] [NumberField F]
    (T : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F T] [IsGalois F T] [NumberField T]
    (hPFT : IsPGroup 3 (T ≃ₐ[F] T))
    (hTF : IsEverywhereUnramified F T)
    (hclass : 3 ∣ NumberField.classNumber T) :
    ∃ N : ClassFieldTower.Martinet.FiniteEverywhereUnramifiedProPExtension F 3,
      T < N.field := by
  classical
  obtain ⟨A, hAne⟩ :=
    exists_nontrivial_unramified_three_stage T (AlgebraicClosure F) hclass
  let AF : IntermediateField F (AlgebraicClosure F) :=
    A.field.restrictScalars F
  have hTAF : T ≤ AF := by
    intro x hx
    change x ∈ A.field
    exact A.field.algebraMap_mem ⟨x, hx⟩
  let eAAF : A.field ≃+* AF :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun x ↦ by cases x; rfl
      map_mul' := fun _ _ ↦ by apply Subtype.ext; rfl
      map_add' := fun _ _ ↦ by apply Subtype.ext; rfl }
  letI : NumberField AF := NumberField.of_ringEquiv A.field AF eAAF
  letI : FiniteDimensional F AF := FiniteDimensional.right ℚ F AF
  let AT : IntermediateField T (AlgebraicClosure F) :=
    IntermediateField.extendScalars hTAF
  let eAAT : A.field ≃ₐ[T] AT :=
    AlgEquiv.ofRingEquiv
      (f :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun x ↦ by cases x; rfl
          right_inv := fun x ↦ by cases x; rfl
          map_mul' := fun _ _ ↦ by apply Subtype.ext; rfl
          map_add' := fun _ _ ↦ by apply Subtype.ext; rfl })
      (fun x ↦ by apply Subtype.ext; rfl)
  letI : FiniteDimensional T AT := Module.Finite.equiv eAAT.toLinearEquiv
  letI : IsGalois T AT := IsGalois.of_algEquiv eAAT
  letI : NumberField AT := NumberField.of_ringEquiv A.field AT eAAT.toRingEquiv
  have hPAT : IsPGroup 3 (AT ≃ₐ[T] AT) :=
    A.isPGroup.of_equiv (AlgEquiv.autCongr eAAT)
  have hUnramAT : IsEverywhereUnramified T AT :=
    ClassFieldTower.Martinet.everywhereUnramified_congrTop
      eAAT A.everywhereUnramified
  let N₀ : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F AF (AlgebraicClosure F)
  letI : FiniteDimensional F N₀ := inferInstance
  letI : IsGalois F N₀ := IsGalois.normalClosure F AF (AlgebraicClosure F)
  letI : NumberField N₀ := NumberField.of_module_finite F N₀
  have hTN₀ : T ≤ N₀ :=
    hTAF.trans (IntermediateField.le_normalClosure AF)
  let U : IntermediateField T (AlgebraicClosure F) :=
    IntermediateField.extendScalars hTN₀
  let hTRange : ∀ f : AF →ₐ[F] AlgebraicClosure F, T ≤ f.fieldRange :=
    fun f ↦ Classical.choose
      (conjugate_unramified_stage T hTF AF hTAF hPAT hUnramAT f)
  let stage : (AF →ₐ[F] AlgebraicClosure F) →
      LocalUnramifiedProPStage T (AlgebraicClosure F) 3 :=
    fun f ↦ Classical.choose (Classical.choose_spec
      (conjugate_unramified_stage T hTF AF hTAF hPAT hUnramAT f))
  have hstage : ∀ f : AF →ₐ[F] AlgebraicClosure F,
      (stage f).field = IntermediateField.extendScalars (hTRange f) := by
    intro f
    exact Classical.choose_spec (Classical.choose_spec
      (conjugate_unramified_stage T hTF AF hTAF hPAT hUnramAT f))
  let stages : Finset (LocalUnramifiedProPStage T (AlgebraicClosure F) 3) :=
    Finset.univ.image stage
  have hStagesU : ∀ S ∈ stages, S.field ≤ U := by
    intro S hS
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hS
    rw [hstage]
    exact (IntermediateField.extendScalars_le_extendScalars_iff
      (hTRange f) hTN₀).mpr
      f.fieldRange_le_normalClosure
  obtain ⟨B, hAbove, hBU⟩ :=
    LocalUnramifiedProPStage.exists_stage_above_finset_below
      (by norm_num : Odd 3) stages U hStagesU
  let BF : IntermediateField F (AlgebraicClosure F) :=
    B.field.restrictScalars F
  have hRanges : ∀ f : AF →ₐ[F] AlgebraicClosure F,
      f.fieldRange ≤ BF := by
    intro f x hx
    change x ∈ B.field
    apply hAbove (stage f)
    · exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
    · rw [hstage]
      exact hx
  have hN₀BF : N₀ ≤ BF := by
    change IntermediateField.normalClosure F AF (AlgebraicClosure F) ≤ BF
    rw [normalClosure_def]
    exact iSup_le hRanges
  have hBFN₀ : BF ≤ N₀ := by
    intro x hx
    exact hBU hx
  have hBF : BF = N₀ := le_antisymm hBFN₀ hN₀BF
  have hTBF : T ≤ BF := by
    rw [hBF]
    exact hTN₀
  letI : Algebra T BF :=
    (IntermediateField.inclusion hTBF).toRingHom.toAlgebra
  letI : IsScalarTower F T BF := IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)
  let eBBF : B.field ≃ₐ[T] BF :=
    AlgEquiv.ofRingEquiv
      (f :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun x ↦ by cases x; rfl
          right_inv := fun x ↦ by cases x; rfl
          map_mul' := fun _ _ ↦ by apply Subtype.ext; rfl
          map_add' := fun _ _ ↦ by apply Subtype.ext; rfl })
      (fun x ↦ by apply Subtype.ext; rfl)
  letI : FiniteDimensional T BF := Module.Finite.equiv eBBF.toLinearEquiv
  letI : IsGalois T BF := IsGalois.of_algEquiv eBBF
  letI : NumberField BF := NumberField.of_module_finite T BF
  letI : FiniteDimensional F BF := FiniteDimensional.trans F T BF
  let eBFN₀ : BF ≃ₐ[F] N₀ := IntermediateField.equivOfEq hBF
  letI : IsGalois F BF := IsGalois.of_algEquiv eBFN₀.symm
  have hPBF_T : IsPGroup 3 (BF ≃ₐ[T] BF) :=
    B.isPGroup.of_equiv (AlgEquiv.autCongr eBBF)
  have hPBF : IsPGroup 3 (BF ≃ₐ[F] BF) :=
    isPGroup_galois_tower hPFT hPBF_T
  have hUnramBF_T : IsEverywhereUnramified T BF :=
    ClassFieldTower.Martinet.everywhereUnramified_congrTop
      eBBF B.everywhereUnramified
  have hUnramBF : IsEverywhereUnramified F BF :=
    hTF.trans hUnramBF_T
  have hstrict : T < BF := by
    refine lt_of_le_of_ne hTBF ?_
    intro hTBF_eq
    have hBFT : BF ≤ T := by rw [hTBF_eq]
    apply hAne
    apply le_antisymm
    · intro x hx
      rw [IntermediateField.mem_bot]
      have hxBF : x ∈ BF := by
        rw [hBF]
        exact (IntermediateField.le_normalClosure AF) hx
      have hxT : x ∈ T := hBFT hxBF
      exact ⟨⟨x, hxT⟩, rfl⟩
    · exact bot_le
  exact
    ⟨{ field := BF
       finiteDimensional := inferInstance
       isGalois := inferInstance
       numberField := inferInstance
       isPGroup := hPBF
       everywhereUnramified := hUnramBF }, hstrict⟩

private theorem finitePlaces_of_finitePrimeUnramified
    {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    (h : ∀ 𝒭 : Ideal (NumberField.RingOfIntegers F),
      𝒭.IsPrime → 𝒭 ≠ ⊥ →
        Algebra.IsUnramifiedIn (NumberField.RingOfIntegers L) 𝒭) :
    IsUnramifiedAtFinitePlaces F L := by
  intro P
  have hBase : P.asIdeal.under (NumberField.RingOfIntegers F) ≠ ⊥ := by
    simpa only [finitePlaceBelow_asIdeal] using
      (finitePlaceBelow (K := F) P).ne_bot
  exact h (P.asIdeal.under (NumberField.RingOfIntegers F))
    inferInstance hBase P.asIdeal P.isPrime ⟨rfl⟩

private theorem finitePrimeUnramified_of_finitePlaces
    {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    (h : IsUnramifiedAtFinitePlaces F L) :
    ∀ 𝒭 : Ideal (NumberField.RingOfIntegers F),
      𝒭.IsPrime → 𝒭 ≠ ⊥ →
        Algebra.IsUnramifiedIn (NumberField.RingOfIntegers L) 𝒭 := by
  intro p hp hp0 P hP hPover
  let v : IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers L) :=
    { asIdeal := P
      isPrime := hP
      ne_bot := Ideal.ne_bot_of_mem_primesOver hp0 ⟨hP, hPover⟩ }
  exact h v

theorem exists_infinite_unramified_galois_extension_of_rank_six_seed :
    ∀ (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
      [NumberField.IsTotallyReal F] [Algebra F M] [IsGalois F M],
      Module.finrank ℚ F = 3 →
      Nonempty ((M ≃ₐ[F] M) ≃* Multiplicative (Fin 6 → ZMod 3)) →
      (∀ 𝒭 : Ideal (NumberField.RingOfIntegers F),
        𝒭.IsPrime → 𝒭 ≠ ⊥ →
          Algebra.IsUnramifiedIn (NumberField.RingOfIntegers M) 𝒭) →
      ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : IsGalois F L)
        (_ : Infinite (L ≃ₐ[F] L)),
        ∀ (E : IntermediateField F L) [FiniteDimensional F E],
          ∃ (_ : NumberField E) (_ : NumberField.IsTotallyReal E),
            ∀ 𝒭 : Ideal (NumberField.RingOfIntegers F),
              𝒭.IsPrime → 𝒭 ≠ ⊥ →
                Algebra.IsUnramifiedIn
                  (NumberField.RingOfIntegers E) 𝒭 := by
  intro F M _ _ _ _ _ _ _ hF hSeed hMFinite
  classical
  letI : FiniteDimensional F M := FiniteDimensional.right ℚ F M
  let seedIso := Classical.choice hSeed
  have hPM : IsPGroup 3 (M ≃ₐ[F] M) :=
    (isPGroup_multiplicative_pi_zmod_three 6).of_equiv seedIso.symm
  have hMEverywhere : IsEverywhereUnramified F M :=
    ClassFieldTower.Martinet.everywhereUnramified_of_finitePlaces_of_infinitePlaces
      (finitePlaces_of_finitePrimeUnramified hMFinite)
      (ShafarevichKoch.infinitePlaces_unramified_of_isPGroup_three F M hPM)
  let j : M →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let M₀ : IntermediateField F (AlgebraicClosure F) := j.fieldRange
  let eM₀ : M ≃ₐ[F] M₀ := j.equivFieldRange
  letI : FiniteDimensional F M₀ := Module.Finite.equiv eM₀.toLinearEquiv
  letI : IsGalois F M₀ := IsGalois.of_algEquiv eM₀
  letI : NumberField M₀ := NumberField.of_ringEquiv M M₀ eM₀.toRingEquiv
  have hPM₀ : IsPGroup 3 (M₀ ≃ₐ[F] M₀) :=
    hPM.of_equiv (AlgEquiv.autCongr eM₀)
  have hM₀Everywhere : IsEverywhereUnramified F M₀ :=
    ClassFieldTower.Martinet.everywhereUnramified_congrTop
      eM₀ hMEverywhere
  let L : IntermediateField F (AlgebraicClosure F) :=
    ClassFieldTower.Martinet.maximalEverywhereUnramifiedProP F 3
  letI : IsGalois F L := inferInstance
  have hM₀L : M₀ ≤ L :=
    ClassFieldTower.Martinet.le_maximalEverywhereUnramifiedProP
      F 3 M₀ hPM₀ hM₀Everywhere
  letI : Algebra M₀ L :=
    (IntermediateField.inclusion hM₀L).toRingHom.toAlgebra
  letI : IsScalarTower F M₀ L := IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)
  let restriction : (L ≃ₐ[F] L) →* (M₀ ≃ₐ[F] M₀) :=
    AlgEquiv.restrictNormalHom M₀
  have hRestriction : Function.Surjective restriction :=
    by
      simpa only [restriction] using
        (AlgEquiv.restrictNormalHom_surjective
          (F := F) (K₁ := M₀) (E := L))
  let q : (L ≃ₐ[F] L) →* Multiplicative (Fin 6 → ZMod 3) :=
    seedIso.toMonoidHom.comp
      ((AlgEquiv.autCongr eM₀).symm.toMonoidHom.comp restriction)
  have hq : Function.Surjective q :=
    seedIso.surjective.comp
      ((AlgEquiv.autCongr eM₀).symm.surjective.comp hRestriction)
  have hInfiniteGal : Infinite (L ≃ₐ[F] L) := by
    apply not_finite_iff_infinite.mp
    intro hFiniteGal
    letI : Finite (L ≃ₐ[F] L) := hFiniteGal
    letI : FiniteDimensional F L :=
      IsGalois.finiteDimensional_of_finite F L
    letI : NumberField L := NumberField.of_module_finite F L
    obtain ⟨T, hLT⟩ :=
      exists_bundled_extension_above_finite_subfield
        F 3 (by norm_num : Odd 3) L le_rfl
    have hTL : T.field ≤ L :=
      ClassFieldTower.Martinet.le_maximalEverywhereUnramifiedProP
        F 3 T.field T.isPGroup T.everywhereUnramified
    have hTL_eq : T.field = L := le_antisymm hTL hLT
    let eTL : T.field ≃ₐ[F] L := IntermediateField.equivOfEq hTL_eq
    have hPL : IsPGroup 3 (L ≃ₐ[F] L) :=
      T.isPGroup.of_equiv (AlgEquiv.autCongr eTL)
    have hLEverywhere : IsEverywhereUnramified F L :=
      ClassFieldTower.Martinet.everywhereUnramified_congrTop
        eTL T.everywhereUnramified
    have hClass : ¬ 3 ∣ NumberField.classNumber L := by
      intro hClassDiv
      obtain ⟨N, hLN⟩ :=
        exists_strict_unramified_pro_three_extension_of_class_dvd
          F L hPL hLEverywhere hClassDiv
      have hNL : N.field ≤ L :=
        ClassFieldTower.Martinet.le_maximalEverywhereUnramifiedProP
          F 3 N.field N.isPGroup N.everywhereUnramified
      exact hLN.2 hNL
    have hLFinite : ∀ 𝒭 : Ideal (NumberField.RingOfIntegers F),
        𝒭.IsPrime → 𝒭 ≠ ⊥ →
          Algebra.IsUnramifiedIn (NumberField.RingOfIntegers L) 𝒭 :=
      finitePrimeUnramified_of_finitePlaces hLEverywhere.finitePlaces
    letI : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite (L ≃ₐ[F] L)
    let d := Module.finrank (ZMod 3)
      (groupCohomology.H1
        (Rep.trivial (ZMod 3) (L ≃ₐ[F] L) (ZMod 3)))
    let r := Module.finrank (ZMod 3)
      (groupCohomology.H2
        (Rep.trivial (ZMod 3) (L ≃ₐ[F] L) (ZMod 3)))
    have hd : 6 ≤ d := h1_finrank_ge_of_elementary_quotient 6 q hq
    have hr : r ≤ d + 2 :=
      finite_terminal_shafarevich_koch_bound
        F L hF hPL hLFinite hClass
    have hNontrivial : Nontrivial (L ≃ₐ[F] L) := hq.nontrivial
    have hGS : (d : ℝ) ^ 2 < 4 * (r : ℝ) :=
      finite_golod_shafarevich_cohomology_inequality
        3 (L ≃ₐ[F] L) hPL hNontrivial
    have hdReal : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hrReal : (r : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hr
    nlinarith [sq_nonneg ((d : ℝ) - 6)]
  refine ⟨L, inferInstance, inferInstance, inferInstance, hInfiniteGal, ?_⟩
  intro E hFiniteE
  letI : FiniteDimensional F E := hFiniteE
  letI : NumberField E := NumberField.of_module_finite F E
  let X : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.lift E
  let eEX : E ≃ₐ[F] X := IntermediateField.liftAlgEquiv E
  letI : FiniteDimensional F X := Module.Finite.equiv eEX.toLinearEquiv
  letI : NumberField X := NumberField.of_module_finite F X
  have hXL : X ≤ L := IntermediateField.lift_le E
  obtain ⟨K, hXK⟩ :=
    exists_bundled_extension_above_finite_subfield
      F 3 (by norm_num : Odd 3) X hXL
  let Y : IntermediateField F K.field := IntermediateField.restrict hXK
  let eXY : X ≃ₐ[F] Y := IntermediateField.restrictAlgEquiv hXK
  let eEY : E ≃ₐ[F] Y := eEX.trans eXY
  letI : FiniteDimensional F Y := inferInstance
  letI : NumberField Y := NumberField.of_module_finite F Y
  have hYEverywhere : IsEverywhereUnramified F Y :=
    IsEverywhereUnramified.bot K.everywhereUnramified
  have hEEverywhere : IsEverywhereUnramified F E :=
    ClassFieldTower.Martinet.everywhereUnramified_congrTop
      eEY.symm hYEverywhere
  let hETotallyReal : NumberField.IsTotallyReal E := by
    refine ⟨?_⟩
    intro w
    have hBase : (w.comap (algebraMap F E)).IsReal :=
      NumberField.IsTotallyReal.isReal _
    exact
      (ClassFieldTower.Martinet.isUnramifiedAtInfinitePlaces_iff_real_lifts.mp
        hEEverywhere.infinitePlaces)
        _ hBase w rfl
  exact ⟨inferInstance, hETotallyReal,
    finitePrimeUnramified_of_finitePlaces hEEverywhere.finitePlaces⟩

/-- A rank-six unramified elementary-abelian seed over a totally real cubic field produces
unbounded finite stages with constant root discriminant. -/
theorem exists_unbounded_totallyReal_discriminant_tower :
    ∀ (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
      [NumberField.IsTotallyReal F] [Algebra F M] [IsGalois F M],
      Module.finrank ℚ F = 3 →
      Nonempty ((M ≃ₐ[F] M) ≃* Multiplicative (Fin 6 → ZMod 3)) →
      (∀ 𝔭 : Ideal (NumberField.RingOfIntegers F),
        𝔭.IsPrime → 𝔭 ≠ ⊥ →
          Algebra.IsUnramifiedIn (NumberField.RingOfIntegers M) 𝔭) →
      0 < (NumberField.discr F).natAbs ∧
        ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
          ∃ (K : Type) (_ : Field K) (_ : NumberField K)
            (_ : NumberField.IsTotallyReal K),
            Module.finrank ℚ K = 3 * m ∧
            (NumberField.discr K).natAbs =
              (NumberField.discr F).natAbs ^ m := by
  intro F M _ _ _ _ _ _ _ hF hSeed hUnramified
  refine ⟨Int.natAbs_pos.mpr (NumberField.discr_ne_zero (K := F)), ?_⟩
  obtain ⟨L, fieldL, algebraFL, galoisFL, infiniteGal, hStages⟩ :=
    exists_infinite_unramified_galois_extension_of_rank_six_seed
      F M hF hSeed hUnramified
  letI : Field L := fieldL
  letI : Algebra F L := algebraFL
  letI : IsGalois F L := galoisFL
  letI : Infinite (L ≃ₐ[F] L) := infiniteGal
  exact exists_unbounded_discriminant_tower_of_infinite_unramified_extension
    F L hF hStages

theorem exists_totallyReal_discr_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (_ : NumberField.IsTotallyReal K),
        Module.finrank ℚ K = d ∧ |(NumberField.discr K : ℝ)| ≤ C ^ d := by
  obtain ⟨F, M, fieldF, fieldM, numberFieldF, numberFieldM,
      totallyRealF, _, _, _, algebraFM, galoisFM,
      hfinrankF, _, hgalFM, _, _, hunramified⟩ :=
    exists_explicit_cubic_genus_extension
  letI : Field F := fieldF
  letI : Field M := fieldM
  letI : NumberField F := numberFieldF
  letI : NumberField M := numberFieldM
  letI : NumberField.IsTotallyReal F := totallyRealF
  letI : Algebra F M := algebraFM
  letI : IsGalois F M := galoisFM
  obtain ⟨hdiscr_pos, htower⟩ :=
    exists_unbounded_totallyReal_discriminant_tower
      F M hfinrankF hgalFM hunramified
  exact exists_totallyReal_discr_le_of_discriminant_tower
    3 (NumberField.discr F).natAbs (by norm_num) hdiscr_pos htower


end Submission
