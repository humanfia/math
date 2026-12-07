import Submission.Tower.Cohomology.KummerDivisorLocalUnramified
import Submission.External.CFT.AlgebraicNumberTheory.Ramification.Splitting.FinitePlaceIdeal
import Submission.Tower.IsEverywhereUnramifiedExtras

/-!
# An everywhere-unramified criterion for cubic Kummer extensions

A simple cubic Kummer extension is everywhere unramified if the radicand's
principal-divisor exponents are divisible by three away from three and the
radicand is a local cube at every place above three.  The latter condition
actually makes those finite places split completely.  Odd relative degree
rules out ramification at real places.
-/

namespace Submission.Tower.Cohomology

open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open scoped NumberField Classical nonZeroDivisors Pointwise

set_option linter.style.haveILetI false

noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- A generated Kummer extension splits at a finite place if its radicand is
already an `n`-th power in the completion at that place. -/
theorem
    kummerGeneratedExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (b : Kˣ)
    (beta : Lˣ)
    (hbeta :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom b)
    (hgen :
      IntermediateField.adjoin K
        ({(beta : L)} : Set L) = ⊤)
    (v : HeightOneSpectrum (𝓞 K))
    (hb :
      Units.map
            (algebraMap K (v.adicCompletion K)).toMonoidHom b ∈
        (powMonoidHom (n : ℕ) :
          (v.adicCompletion K)ˣ →*
            (v.adicCompletion K)ˣ).range) :
    FinitePlaceSplitsCompletely (K := K) (L := L) v := by
  let D : Subgroup (L ≃ₐ[K] L) :=
    absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension (L := L) v).1
  have hfixed :
      (beta : L) ∈ IntermediateField.fixedField D := by
    simpa only [D] using
      (KummerTheory.finitePlaceKummerRadicand_mem_nthPowerSubgroup_iff_root_mem_decompositionFixedField
        (K := K) (L := L) v n hmu b beta hbeta).mp hb
  have hle :
      IntermediateField.adjoin K ({(beta : L)} : Set L) ≤
        IntermediateField.fixedField D := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = (beta : L) := Set.mem_singleton_iff.mp hx
    subst x
    exact hfixed
  have htop : IntermediateField.fixedField D = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact hle
  change D = ⊥
  rw [← IntermediateField.fixingSubgroup_fixedField D,
    htop, IntermediateField.fixingSubgroup_top]

/-- Complete splitting at a finite place forces ramification index one at
every finite place of the top field lying above it. -/
theorem ramificationIdx_eq_one_of_finitePlaceSplitsCompletely
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (P : HeightOneSpectrum (𝓞 L))
    (hP : finitePlaceBelow (K := K) P = v)
    (hsplit : FinitePlaceSplitsCompletely (K := K) (L := L) v) :
    P.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  letI finiteAction := finitePlaceMulAction K L
  have hstabPlace :
      MulAction.stabilizer (L ≃ₐ[K] L) P = ⊥ :=
    (finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := K) (L := L) v P hP).mp hsplit
  letI : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  letI : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  letI : P.asIdeal.LiesOver v.asIdeal :=
    ⟨by
      have h := congrArg HeightOneSpectrum.asIdeal hP
      simpa only [finitePlaceBelow_asIdeal] using h.symm⟩
  letI : Finite ((𝓞 K) ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  letI : PerfectField v.asIdeal.ResidueField := PerfectField.ofFinite
  have hstabIdeal :
      MulAction.stabilizer (L ≃ₐ[K] L) P.asIdeal = ⊥ := by
    apply le_bot_iff.mp
    intro sigma hsigma
    rw [Subgroup.mem_bot]
    have hsigmaP : sigma ∈ MulAction.stabilizer (L ≃ₐ[K] L) P := by
      simp only [MulAction.mem_stabilizer_iff] at hsigma ⊢
      change finitePlaceEquiv K L sigma P = P
      apply HeightOneSpectrum.ext
      rw [finitePlaceEquiv_asIdeal]
      exact hsigma
    exact Subgroup.mem_bot.mp (hstabPlace ▸ hsigmaP)
  have hcard :=
    Ideal.card_stabilizer_eq
      (G := L ≃ₐ[K] L) v.asIdeal P.asIdeal
  have hcardBot :
      Nat.card (⊥ : Subgroup (L ≃ₐ[K] L)) =
        v.asIdeal.ramificationIdxIn (𝓞 L) *
          v.asIdeal.inertiaDegIn (𝓞 L) := by
    rw [← hstabIdeal]
    exact hcard
  have hprod :
      1 = v.asIdeal.ramificationIdxIn (𝓞 L) *
        v.asIdeal.inertiaDegIn (𝓞 L) := by
    calc
      1 = Nat.card (⊥ : Subgroup (L ≃ₐ[K] L)) :=
        (Nat.card_unique).symm
      _ = v.asIdeal.ramificationIdxIn (𝓞 L) *
          v.asIdeal.inertiaDegIn (𝓞 L) := hcardBot
  have hdvd : v.asIdeal.ramificationIdxIn (𝓞 L) ∣ 1 := by
    refine ⟨v.asIdeal.inertiaDegIn (𝓞 L), ?_⟩
    exact hprod
  have he : v.asIdeal.ramificationIdxIn (𝓞 L) = 1 :=
    Nat.dvd_one.mp hdvd
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx
    (G := L ≃ₐ[K] L) (p := v.asIdeal) (P := P.asIdeal)] at he
  exact he

/-- The two finite-place conditions that remove all ramification in a cubic
Kummer extension: cube-divisible divisor exponents away from three, and a
local cube at every place above three. -/
def CubicKummerLocalConditions
    (Base : Type) [Field Base] [NumberField Base]
    (a : Baseˣ) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 Base),
      v.valuation Base (3 : Base) = 1 →
        (3 : ℤ) ∣
          FractionalIdeal.count Base v
            (FractionalIdeal.spanSingleton (𝓞 Base)⁰ (a : Base))) ∧
  (∀ v : HeightOneSpectrum (𝓞 Base),
      v.valuation Base (3 : Base) ≠ 1 →
        Units.map
              (algebraMap Base (v.adicCompletion Base)).toMonoidHom a ∈
          (powMonoidHom 3 :
            (v.adicCompletion Base)ˣ →*
              (v.adicCompletion Base)ˣ).range)

/-- A generated cubic Kummer extension is everywhere unramified when its
radicand has cube-divisible valuations away from three and is a local cube
at every finite place above three. -/
theorem cubicKummerGeneratedExtension_isEverywhereUnramified_of_localConditions
    {Base : Type} [Field Base] [NumberField Base]
    {L : Type}
    [Field L] [NumberField L] [Algebra Base L]
    [FiniteDimensional Base L] [IsGalois Base L]
    (hdegree : Module.finrank Base L = 3)
    (hmu : (primitiveRoots 3 Base).Nonempty)
    (a : Baseˣ)
    (beta : Lˣ)
    (hbeta :
      beta ^ 3 = Units.map (algebraMap Base L).toMonoidHom a)
    (hgen :
      IntermediateField.adjoin Base ({(beta : L)} : Set L) = ⊤)
    (haway :
      ∀ v : HeightOneSpectrum (𝓞 Base),
        v.valuation Base (3 : Base) = 1 →
          (3 : ℤ) ∣
            FractionalIdeal.count Base v
              (FractionalIdeal.spanSingleton (𝓞 Base)⁰ (a : Base)))
    (habove :
      ∀ v : HeightOneSpectrum (𝓞 Base),
        v.valuation Base (3 : Base) ≠ 1 →
          Units.map
                (algebraMap Base (v.adicCompletion Base)).toMonoidHom a ∈
            (powMonoidHom 3 :
              (v.adicCompletion Base)ˣ →*
                (v.adicCompletion Base)ˣ).range) :
    Submission.Tower.IsEverywhereUnramified Base L := by
  refine Submission.Tower.IsEverywhereUnramified.of_local Base L ?_ ?_
  · intro p P hp hp0 hP
    letI : p.IsPrime := hp
    letI : P.IsPrime := hP.1
    letI : P.LiesOver p := hP.2
    let v : HeightOneSpectrum (𝓞 Base) := ⟨p, hp, hp0⟩
    let W : HeightOneSpectrum (𝓞 L) :=
      ⟨P, hP.1, Ideal.ne_bot_of_mem_primesOver hp0 hP⟩
    have hW : finitePlaceBelow (K := Base) W = v := by
      apply HeightOneSpectrum.ext
      change P.under (𝓞 Base) = p
      exact (Ideal.over_def P p).symm
    by_cases hthree : v.valuation Base (3 : Base) = 1
    · have hunram :
          ChosenFinitePlaceIsUnramified (K := Base) (L := L) v :=
        kummerGeneratedExtension_chosenFinitePlaceIsUnramified_of_count_dvd
          (⟨3, by norm_num⟩ : ℕ+) a beta hbeta hgen v
            (haway v hthree) hthree
      have hunramAt : Algebra.IsUnramifiedAt (𝓞 Base) W.asIdeal :=
        isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified
          (K := Base) (L := L) v W hW hunram
      letI : Algebra.IsUnramifiedAt (𝓞 Base) W.asIdeal := hunramAt
      exact Ideal.ramificationIdx_eq_one W.asIdeal (𝓞 Base)
    · have hsplit : FinitePlaceSplitsCompletely (K := Base) (L := L) v :=
        kummerGeneratedExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
          (⟨3, by norm_num⟩ : ℕ+) hmu a beta hbeta hgen v
            (habove v hthree)
      exact ramificationIdx_eq_one_of_finitePlaceSplitsCompletely
        (K := Base) (L := L) v W hW hsplit
  · intro w hw w' hw'
    have hunr : w'.IsUnramified Base := by
      by_contra hram
      have heven : Even (Module.finrank Base L) :=
        w'.even_finrank_of_not_isUnramified hram
      rw [hdegree] at heven
      rcases heven with ⟨k, hk⟩
      omega
    exact (NumberField.InfinitePlace.isUnramified_iff.mp hunr).resolve_right
      (NumberField.InfinitePlace.not_isComplex_iff_isReal.mpr (hw' ▸ hw))

end

end Submission.Tower.Cohomology
