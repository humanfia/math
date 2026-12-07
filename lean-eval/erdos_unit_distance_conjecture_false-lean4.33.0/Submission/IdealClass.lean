import Submission.Minkowski
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Over
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.PGroup
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.FractionalIdeal.Inverse
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.NumberTheory.KummerDedekind
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-!
# Split-prime ideal-class construction

This file isolates the arithmetic pigeonhole that produces exponentially many
simultaneous unit translations in a quadratic totally imaginary extension.

The implementation in this file is adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e`, file
`ErdosUnitDistance/Internal/Section2.lean`, under the Apache-2.0 license.
Only the quadratic-conjugation and ideal-class block is retained; none of that
project's conditional Golod--Shafarevich or Shafarevich hypotheses is imported.
-/

open scoped Classical
open NumberField

namespace Submission.IdealClass

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

structure AdmissibleDatum where
  L : Type
  [field_L : Field L]
  [charZero_L : CharZero L]
  [numberField_L : NumberField L]
  [totally_real_L : IsTotallyReal L]
  K : Type
  [field_K : Field K]
  [charZero_K : CharZero K]
  [numberField_K : NumberField K]
  [algebra_LK : Algebra L K]
  [isQuadratic_LK : Algebra.IsQuadraticExtension L K]

  [algebra_ℚK : Algebra ℚ K]
  [isScalarTower_ℚLK : IsScalarTower ℚ L K]

  i_K : K
  i_K_sq : i_K * i_K = -1
  t : ℕ
  t_pos : 0 < t
  q : Fin t → ℕ
  q_prime : ∀ b, Nat.Prime (q b)
  q_inj : Function.Injective q
  q_mod4 : ∀ b, q b % 4 = 1

  q_splits_in_L : ∀ b,
    (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 L),
        Ideal.ramificationIdx 𝔭 ℤ = 1 ∧
        Ideal.inertiaDeg 𝔭 ℤ = 1) ∧
      ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 L)).ncard =
        Module.finrank ℚ L

attribute [instance] AdmissibleDatum.field_L AdmissibleDatum.charZero_L
  AdmissibleDatum.numberField_L AdmissibleDatum.totally_real_L
  AdmissibleDatum.field_K AdmissibleDatum.charZero_K
  AdmissibleDatum.numberField_K AdmissibleDatum.algebra_LK
  AdmissibleDatum.isQuadratic_LK
  AdmissibleDatum.algebra_ℚK AdmissibleDatum.isScalarTower_ℚLK

noncomputable def adm_σ (𝒟 : AdmissibleDatum)
    (i : Fin (Module.finrank ℚ 𝒟.L)) : 𝒟.K →+* ℂ :=
  let e : Fin (Module.finrank ℚ 𝒟.L) ≃ NumberField.InfinitePlace 𝒟.L :=
    Fintype.equivFinOfCardEq
      (by
        classical
        have hfr := (NumberField.IsTotallyReal.finrank (K := 𝒟.L)).symm

        have hreal : ∀ w : NumberField.InfinitePlace 𝒟.L,
            NumberField.InfinitePlace.IsReal w :=
          fun w => NumberField.IsTotallyReal.isReal w
        have hcard : Fintype.card (NumberField.InfinitePlace 𝒟.L) =
            NumberField.InfinitePlace.nrRealPlaces 𝒟.L :=
          Fintype.card_congr
            (Equiv.subtypeUnivEquiv hreal).symm
        rw [hcard, ← hfr]) |>.symm
  let φ_L : 𝒟.L →+* ℂ := (e i).embedding

  letI : Algebra 𝒟.L ℂ := φ_L.toAlgebra
  (IsAlgClosed.lift (R := 𝒟.L) (S := 𝒟.K) (M := ℂ)).toRingHom

namespace AdmissibleDatum

variable (𝒟 : AdmissibleDatum)

noncomputable def f : ℕ := Module.finrank ℚ 𝒟.L

theorem f_pos : 0 < 𝒟.f := Module.finrank_pos

noncomputable def Q : ℕ := ∏ b, 𝒟.q b

noncomputable def denom : ℕ := 𝒟.Q ^ 2

theorem Q_pos : 0 < 𝒟.Q := by
  unfold Q
  exact Finset.prod_pos (fun b _ => (𝒟.q_prime b).pos)

theorem denom_pos : 0 < 𝒟.denom := by
  unfold denom
  exact pow_pos 𝒟.Q_pos 2

theorem one_le_denom : 1 ≤ 𝒟.denom := 𝒟.denom_pos

noncomputable def m : ℕ := 𝒟.t * 𝒟.f

instance : FiniteDimensional 𝒟.L 𝒟.K :=
  Module.finite_of_finrank_pos
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; exact Nat.succ_pos _)

instance : Algebra.IsIntegral 𝒟.L 𝒟.K := Algebra.IsIntegral.of_finite _ _

instance : Algebra.IsSeparable 𝒟.L 𝒟.K :=
  Algebra.IsSeparable.of_integral 𝒟.L 𝒟.K

instance : IsGalois 𝒟.L 𝒟.K :=
  Algebra.IsQuadraticExtension.isGalois 𝒟.L 𝒟.K

private theorem nontrivial_aut_exists :
    ∃ σ : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K, σ ≠ 1 := by
  have hcard : Nat.card (𝒟.K ≃ₐ[𝒟.L] 𝒟.K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  by_contra h
  push Not at h
  have hsub : Subsingleton (𝒟.K ≃ₐ[𝒟.L] 𝒟.K) :=
    ⟨fun a b => by rw [h a, h b]⟩
  have hone : Nat.card (𝒟.K ≃ₐ[𝒟.L] 𝒟.K) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
  omega

noncomputable def c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K :=
  (nontrivial_aut_exists 𝒟).choose

theorem c_ne_one : 𝒟.c ≠ 1 :=
  (nontrivial_aut_exists 𝒟).choose_spec

theorem i_K_notMem_range :
    𝒟.i_K ∉ (algebraMap 𝒟.L 𝒟.K).range := by
  rintro ⟨a, ha⟩

  have ha2 : a * a = -1 := by
    have h : (algebraMap 𝒟.L 𝒟.K) (a * a) = (algebraMap 𝒟.L 𝒟.K) (-1) := by
      rw [map_mul, ha, 𝒟.i_K_sq, map_neg, map_one]
    exact FaithfulSMul.algebraMap_injective 𝒟.L 𝒟.K h

  obtain ⟨φ⟩ := (inferInstance : Nonempty (𝒟.L →+* ℂ))
  have hφ : ComplexEmbedding.IsReal φ :=
    NumberField.IsTotallyReal.complexEmbedding_isReal φ
  let ψ : 𝒟.L →+* ℝ := hφ.embedding
  have hψ : (ψ a) * (ψ a) = -1 := by
    have h := congrArg ψ ha2
    simpa [map_mul, map_neg, map_one] using h

  have hnn : 0 ≤ ψ a * ψ a := mul_self_nonneg _
  linarith

theorem adjoin_i_K_eq_top :
    Algebra.adjoin 𝒟.L ({𝒟.i_K} : Set 𝒟.K) = ⊤ := by

  have hprime : (Module.finrank 𝒟.L 𝒟.K).Prime := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]
    exact Nat.prime_two
  have hsimple : IsSimpleOrder (Subalgebra 𝒟.L 𝒟.K) :=
    Subalgebra.isSimpleOrder_of_finrank_prime 𝒟.L 𝒟.K hprime
  rcases hsimple.eq_bot_or_eq_top (Algebra.adjoin 𝒟.L ({𝒟.i_K} : Set 𝒟.K))
    with hbot | htop
  · exfalso
    apply 𝒟.i_K_notMem_range
    have hmem : 𝒟.i_K ∈ (⊥ : Subalgebra 𝒟.L 𝒟.K) := by
      rw [← hbot]
      exact Algebra.self_mem_adjoin_singleton 𝒟.L 𝒟.i_K
    exact Algebra.mem_bot.mp hmem
  · exact htop

theorem c_i_K : 𝒟.c 𝒟.i_K = -𝒟.i_K := by

  have h_sq : 𝒟.c 𝒟.i_K * 𝒟.c 𝒟.i_K = -1 := by
    have h1 : 𝒟.c (𝒟.i_K * 𝒟.i_K) = 𝒟.c (-1) := by rw [𝒟.i_K_sq]
    rw [map_mul, map_neg, map_one] at h1
    exact h1

  have hprod : (𝒟.c 𝒟.i_K - 𝒟.i_K) * (𝒟.c 𝒟.i_K + 𝒟.i_K) = 0 := by
    have : (𝒟.c 𝒟.i_K - 𝒟.i_K) * (𝒟.c 𝒟.i_K + 𝒟.i_K)
        = 𝒟.c 𝒟.i_K * 𝒟.c 𝒟.i_K - 𝒟.i_K * 𝒟.i_K := by ring
    rw [this, h_sq, 𝒟.i_K_sq, sub_self]

  rcases mul_eq_zero.mp hprod with h | h
  ·

    exfalso
    apply 𝒟.c_ne_one
    have hfix : 𝒟.c 𝒟.i_K = 𝒟.i_K := sub_eq_zero.mp h

    have hext : (𝒟.c : 𝒟.K →ₐ[𝒟.L] 𝒟.K) = AlgHom.id 𝒟.L 𝒟.K := by
      refine AlgHom.ext_of_adjoin_eq_top (𝒟.adjoin_i_K_eq_top) ?_
      intro y hy
      simp [Set.mem_singleton_iff.mp hy, hfix]

    ext x
    have hx := AlgHom.congr_fun hext x
    simpa using hx
  · exact eq_neg_of_add_eq_zero_left h

theorem c_sq_eq_id (𝒟 : AdmissibleDatum) (x : 𝒟.K) : 𝒟.c (𝒟.c x) = x := by

  have hext : (𝒟.c : 𝒟.K →ₐ[𝒟.L] 𝒟.K).comp (𝒟.c : 𝒟.K →ₐ[𝒟.L] 𝒟.K)
      = AlgHom.id 𝒟.L 𝒟.K := by
    refine AlgHom.ext_of_adjoin_eq_top (𝒟.adjoin_i_K_eq_top) ?_
    intro y hy
    have hy_eq : y = 𝒟.i_K := Set.mem_singleton_iff.mp hy
    subst hy_eq
    simp [𝒟.c_i_K, map_neg]
  have := AlgHom.congr_fun hext x
  simpa using this

noncomputable def relNorm (u : 𝒟.K) : 𝒟.K := u * 𝒟.c u

end AdmissibleDatum

theorem complex_embedding_conjugation_compat
    (𝒟 : AdmissibleDatum) (σ : 𝒟.K →+* ℂ) (x : 𝒟.K) :
    σ (𝒟.c x) = star (σ x) := by
  let ψ : 𝒟.L →+* ℂ := σ.comp (algebraMap 𝒟.L 𝒟.K)
  have hψ_real : ComplexEmbedding.IsReal ψ :=
    NumberField.IsTotallyReal.complexEmbedding_isReal ψ
  letI : Algebra 𝒟.L ℂ := ψ.toAlgebra
  let σcA : 𝒟.K →ₐ[𝒟.L] ℂ :=
    { σ.comp (𝒟.c : 𝒟.K →+* 𝒟.K) with
      commutes' := fun r => by
        change σ ((𝒟.c : 𝒟.K →+* 𝒟.K) (algebraMap 𝒟.L 𝒟.K r)) = ψ r
        rw [show (𝒟.c : 𝒟.K →+* 𝒟.K) (algebraMap 𝒟.L 𝒟.K r)
              = algebraMap 𝒟.L 𝒟.K r from AlgEquiv.commutes _ _]
        rfl }
  let σstarA : 𝒟.K →ₐ[𝒟.L] ℂ :=
    { (starRingEnd ℂ).comp σ with
      commutes' := fun r => by
        change star (ψ r) = ψ r
        exact RingHom.congr_fun hψ_real r }
  suffices h : σcA = σstarA by
    have := AlgHom.congr_fun h x
    change σ (𝒟.c x) = star (σ x)
    exact this
  refine AlgHom.ext_of_adjoin_eq_top 𝒟.adjoin_i_K_eq_top ?_
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  change σ (𝒟.c 𝒟.i_K) = star (σ 𝒟.i_K)
  rw [𝒟.c_i_K, map_neg]
  have hsq : σ 𝒟.i_K * σ 𝒟.i_K = -1 := by
    have := congrArg σ 𝒟.i_K_sq
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hre : (σ 𝒟.i_K).re = 0 := by
    have hreal : (σ 𝒟.i_K * σ 𝒟.i_K).im = 0 := by rw [hsq]; simp
    have hreal' : (σ 𝒟.i_K * σ 𝒟.i_K).re = -1 := by rw [hsq]; simp
    have him_eq : (σ 𝒟.i_K * σ 𝒟.i_K).im = 2 * (σ 𝒟.i_K).re * (σ 𝒟.i_K).im := by
      simp [Complex.mul_im]; ring
    rw [him_eq] at hreal
    have h2 : (σ 𝒟.i_K).re * (σ 𝒟.i_K).im = 0 := by linarith
    rcases mul_eq_zero.mp h2 with hre0 | him0
    · exact hre0
    · exfalso
      have hreal_re : (σ 𝒟.i_K * σ 𝒟.i_K).re =
          (σ 𝒟.i_K).re * (σ 𝒟.i_K).re - (σ 𝒟.i_K).im * (σ 𝒟.i_K).im := by
        simp [Complex.mul_re]
      rw [hreal_re, him0] at hreal'
      have : (σ 𝒟.i_K).re * (σ 𝒟.i_K).re = -1 := by linarith
      have hnn : 0 ≤ (σ 𝒟.i_K).re * (σ 𝒟.i_K).re := mul_self_nonneg _
      linarith
  apply Complex.ext
  · simp [hre]
  · simp

namespace AdmissibleDatum
variable (𝒟 : AdmissibleDatum)

theorem relNorm_mem_L (𝒟 : AdmissibleDatum) (u : 𝒟.K) :
    𝒟.relNorm u ∈ (algebraMap 𝒟.L 𝒟.K).range := by

  have hc_sq : ∀ x : 𝒟.K, 𝒟.c (𝒟.c x) = x := by
    have hext : (𝒟.c : 𝒟.K →ₐ[𝒟.L] 𝒟.K).comp (𝒟.c : 𝒟.K →ₐ[𝒟.L] 𝒟.K)
        = AlgHom.id 𝒟.L 𝒟.K := by
      refine AlgHom.ext_of_adjoin_eq_top (𝒟.adjoin_i_K_eq_top) ?_
      intro y hy
      have hy_eq : y = 𝒟.i_K := Set.mem_singleton_iff.mp hy
      subst hy_eq
      simp [𝒟.c_i_K, map_neg]
    intro x
    have hx := AlgHom.congr_fun hext x
    simpa using hx

  have hfix_c : 𝒟.c (𝒟.relNorm u) = 𝒟.relNorm u := by
    unfold AdmissibleDatum.relNorm
    rw [map_mul, hc_sq u, mul_comm]

  have hfix : ∀ σ : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K, σ (𝒟.relNorm u) = 𝒟.relNorm u := by
    intro σ
    have hσ_sq : σ 𝒟.i_K * σ 𝒟.i_K = -1 := by
      have h1 : σ (𝒟.i_K * 𝒟.i_K) = σ (-1) := by rw [𝒟.i_K_sq]
      rw [map_mul, map_neg, map_one] at h1; exact h1
    have hprod : (σ 𝒟.i_K - 𝒟.i_K) * (σ 𝒟.i_K + 𝒟.i_K) = 0 := by
      have : (σ 𝒟.i_K - 𝒟.i_K) * (σ 𝒟.i_K + 𝒟.i_K) =
          σ 𝒟.i_K * σ 𝒟.i_K - 𝒟.i_K * 𝒟.i_K := by ring
      rw [this, hσ_sq, 𝒟.i_K_sq, sub_self]
    have hσ_cases : σ 𝒟.i_K = 𝒟.i_K ∨ σ 𝒟.i_K = -𝒟.i_K := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)

    have hσ_eq : σ = 1 ∨ σ = 𝒟.c := by
      rcases hσ_cases with hid | hc
      · left
        have hext : (σ : 𝒟.K →ₐ[𝒟.L] 𝒟.K) = AlgHom.id 𝒟.L 𝒟.K := by
          refine AlgHom.ext_of_adjoin_eq_top (𝒟.adjoin_i_K_eq_top) ?_
          intro y hy
          have : y = 𝒟.i_K := Set.mem_singleton_iff.mp hy
          subst this; simpa using hid
        ext x
        have := AlgHom.congr_fun hext x
        simpa using this
      · right
        have hext : (σ : 𝒟.K →ₐ[𝒟.L] 𝒟.K) = (𝒟.c : 𝒟.K →ₐ[𝒟.L] 𝒟.K) := by
          refine AlgHom.ext_of_adjoin_eq_top (𝒟.adjoin_i_K_eq_top) ?_
          intro y hy
          have hy_eq : y = 𝒟.i_K := Set.mem_singleton_iff.mp hy
          subst hy_eq
          change σ 𝒟.i_K = 𝒟.c 𝒟.i_K
          rw [hc, 𝒟.c_i_K]
        ext x
        have := AlgHom.congr_fun hext x
        simpa using this
    rcases hσ_eq with h1 | hc
    · rw [h1]; rfl
    · rw [hc]; exact hfix_c

  rw [RingHom.mem_range]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    (F := 𝒟.L) (E := 𝒟.K) (𝒟.relNorm u)).mpr hfix
  exact ⟨a, ha⟩

theorem noRealPlaces (𝒟 : AdmissibleDatum) :
    IsEmpty {w : NumberField.InfinitePlace 𝒟.K // w.IsReal} := by
  have hall_nonreal : ∀ φ : 𝒟.K →+* ℂ,
      ¬ NumberField.ComplexEmbedding.IsReal φ := by
    intro φ hreal
    let ψ : 𝒟.K →+* ℝ := hreal.embedding
    have hψ : ψ 𝒟.i_K * ψ 𝒟.i_K = -1 := by
      have h := congrArg ψ 𝒟.i_K_sq
      simpa [map_mul, map_neg, map_one] using h
    have hnn : 0 ≤ ψ 𝒟.i_K * ψ 𝒟.i_K := mul_self_nonneg _
    linarith
  refine ⟨?_⟩
  intro w
  exact hall_nonreal w.1.embedding
    ((NumberField.InfinitePlace.isReal_iff).mp w.2)

theorem card_complexPlaces (𝒟 : AdmissibleDatum) :
    Fintype.card {w : NumberField.InfinitePlace 𝒟.K // w.IsComplex} = 𝒟.f := by
  letI : IsEmpty {w : NumberField.InfinitePlace 𝒟.K // w.IsReal} :=
    𝒟.noRealPlaces
  letI : Algebra ℚ 𝒟.K := DivisionRing.toRatAlgebra
  have hnrreal : NumberField.InfinitePlace.nrRealPlaces 𝒟.K = 0 := by
    simp [NumberField.InfinitePlace.nrRealPlaces]
  have hfinrank : Module.finrank ℚ 𝒟.K = 2 * 𝒟.f := by
    calc
      Module.finrank ℚ 𝒟.K =
          Module.finrank ℚ 𝒟.L * Module.finrank 𝒟.L 𝒟.K := by
        symm
        exact Module.finrank_mul_finrank ℚ 𝒟.L 𝒟.K
      _ = 𝒟.f * 2 := by
        rw [AdmissibleDatum.f,
          Algebra.IsQuadraticExtension.finrank_eq_two 𝒟.L 𝒟.K]
      _ = 2 * 𝒟.f := by omega
  have hsig :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := 𝒟.K)
  have hsig0 :
      2 * Fintype.card
        {w : NumberField.InfinitePlace 𝒟.K // w.IsComplex} =
          Module.finrank ℚ 𝒟.K := by
    simpa [hnrreal, NumberField.InfinitePlace.nrComplexPlaces] using hsig
  rw [hfinrank] at hsig0
  omega

noncomputable def complexPlaceEquiv (𝒟 : AdmissibleDatum) :
    Fin 𝒟.f ≃
      {w : NumberField.InfinitePlace 𝒟.K // w.IsComplex} :=
  (Fintype.equivFinOfCardEq 𝒟.card_complexPlaces).symm



end AdmissibleDatum

namespace AdmissibleDatum
variable (𝒟 : AdmissibleDatum)

def IsNormOneIntegral (u : 𝒟.K) : Prop :=
  (𝒟.relNorm u = 1) ∧
  (∀ σ : 𝒟.K →+* ℂ, ‖σ u‖ = 1) ∧
  (∃ x : 𝓞 𝒟.K, ((𝒟.Q : 𝒟.K) ^ 2) * u =
    (algebraMap (𝓞 𝒟.K) 𝒟.K) x)

end AdmissibleDatum

abbrev proposition_2_2_choice_type (𝒟 : AdmissibleDatum) : Type := (Fin 𝒟.t × Fin 𝒟.f) → Bool

theorem proposition_2_2_choice_type_natCard (𝒟 : AdmissibleDatum) : Nat.card (proposition_2_2_choice_type 𝒟) = 2 ^ (𝒟.t * 𝒟.f) := by
  classical
  unfold proposition_2_2_choice_type
  rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem proposition_2_2_classGroup_natCard (𝒟 : AdmissibleDatum) : Nat.card (ClassGroup (𝓞 𝒟.K)) = NumberField.classNumber 𝒟.K := by
  simpa [NumberField.classNumber] using Nat.card_eq_fintype_card (ClassGroup (𝓞 𝒟.K))

theorem proposition_2_2_conductor_coprime_p (𝒟 : AdmissibleDatum) (b : Fin 𝒟.t) (p : Ideal (𝓞 𝒟.L))
    (hp0 : p ≠ ⊥) (hp_prime : p.IsPrime)
    (hp_lies : p.LiesOver (Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ)))
    (θ : 𝓞 𝒟.K)
    (hθ : ((θ : 𝒟.K) = 𝒟.i_K))
    (hmin : minpoly (𝓞 𝒟.L) θ = Polynomial.X ^ 2 + Polynomial.C (1 : 𝓞 𝒟.L)) :
    (conductor (𝓞 𝒟.L) θ).comap (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) ⊔ p = ⊤ := by
  let I : Ideal (𝓞 𝒟.L) := (conductor (𝓞 𝒟.L) θ).comap (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K))
  let pZ : Ideal ℤ := Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ)
  have hgen : Algebra.adjoin 𝒟.L ({((θ : 𝒟.K))} : Set 𝒟.K) = ⊤ := by
    simpa [hθ] using 𝒟.adjoin_i_K_eq_top
  have htwoθ : (2 : 𝓞 𝒟.K) * θ ∈ conductor (𝓞 𝒟.L) θ := by
    have hdiff :=
        conductor_mul_differentIdeal (A := 𝓞 𝒟.L) (B := 𝓞 𝒟.K)
          (K := 𝒟.L) (L := 𝒟.K) (x := θ) hgen
    have hmem :
        Polynomial.aeval θ (Polynomial.derivative (minpoly (𝓞 𝒟.L) θ)) ∈
          (conductor (𝓞 𝒟.L) θ) * differentIdeal (𝓞 𝒟.L) (𝓞 𝒟.K) := by
      rw [hdiff]
      exact Ideal.subset_span (by simp)
    have hmem' :
        Polynomial.aeval θ (Polynomial.derivative (minpoly (𝓞 𝒟.L) θ)) ∈
          conductor (𝓞 𝒟.L) θ := by
      exact Ideal.mul_le_left hmem
    have hEval :
        Polynomial.aeval θ (Polynomial.derivative (minpoly (𝓞 𝒟.L) θ)) =
          (2 : 𝓞 𝒟.K) * θ := by
      rw [hmin]
      simp [two_mul, add_mul]
    rw [hEval] at hmem'
    exact hmem'
  have hθsqK : ((θ : 𝒟.K) * (θ : 𝒟.K)) = (-1 : 𝒟.K) := by
    rw [hθ]
    simpa using 𝒟.i_K_sq
  have hθinv : θ * (-θ) = (1 : 𝓞 𝒟.K) := by
    apply Subtype.coe_injective
    change ((θ : 𝒟.K) * (-θ : 𝒟.K)) = 1
    rw [mul_neg, hθsqK]
    simp
  have hθunit : IsUnit θ :=
    (isUnit_iff_exists_inv).2 ⟨-θ, hθinv⟩
  have htwo : (2 : 𝓞 𝒟.K) ∈ conductor (𝓞 𝒟.L) θ :=
    (Ideal.mul_unit_mem_iff_mem (I := conductor (𝓞 𝒟.L) θ)
      (x := (2 : 𝓞 𝒟.K)) (y := θ) hθunit).1 htwoθ
  have htwoI : (2 : 𝓞 𝒟.L) ∈ I := by
    rw [show I = _ by rfl, Ideal.mem_comap]
    have h2map : (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K) (2 : 𝓞 𝒟.L)) = (2 : 𝓞 𝒟.K) := by
      simpa using (map_natCast (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) 2)
    simpa [h2map] using htwo
  have hnot2p : (2 : 𝓞 𝒟.L) ∉ p := by
    intro h2p
    letI : p.LiesOver pZ := hp_lies
    have h2Z : (2 : ℤ) ∈ pZ := by
      exact (Ideal.mem_of_liesOver (P := p) (p := pZ) (x := (2 : ℤ))).2 (by simpa using h2p)
    rw [show pZ = Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ) by rfl] at h2Z
    rw [Ideal.mem_span_singleton] at h2Z
    have hq2 : 𝒟.q b ∣ 2 := by
      simpa using (Int.natCast_dvd (n := (2 : ℤ)) (m := 𝒟.q b)).1 h2Z
    have hqeq : 𝒟.q b = 2 :=
      (Nat.prime_dvd_prime_iff_eq (𝒟.q_prime b) Nat.prime_two).1 hq2
    have hmod : (2 : ℕ) % 4 = 1 := by
      simpa [hqeq] using 𝒟.q_mod4 b
    norm_num at hmod
  have hp_max : p.IsMaximal := hp_prime.isMaximal hp0
  change I ⊔ p = ⊤
  have hOne : (1 : 𝓞 𝒟.L) ∈ I ⊔ p := by
    exact (Ideal.isMaximal_iff.mp hp_max).2 (I ⊔ p) (2 : 𝓞 𝒟.L) le_sup_right hnot2p
      (Ideal.mem_sup_left htwoI)
  apply top_unique
  intro x hx
  exact Ideal.mem_of_one_mem hOne x

noncomputable def proposition_2_2_conjIdeal
    (𝒟 : AdmissibleDatum) (I : Ideal (𝓞 𝒟.K)) : Ideal (𝓞 𝒟.K) :=
  I.map ((NumberField.RingOfIntegers.mapAlgEquiv
    (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)) : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))

theorem proposition_2_2_conjIdeal_involutive (𝒟 : AdmissibleDatum) (I : Ideal (𝓞 𝒟.K)) :
    proposition_2_2_conjIdeal 𝒟 (proposition_2_2_conjIdeal 𝒟 I) = I := by
  let e := NumberField.RingOfIntegers.mapAlgEquiv
    (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)
  change Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))
      (Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) I) = I
  rw [show Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))
        (Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) I) =
      Ideal.map ((e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)).comp
        (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))) I by
      simpa using Ideal.map_map (I := I)
        (f := (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)))
        (g := (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)))]
  have hcomp : (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)).comp
      (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) = RingHom.id _ := by
    ext x
    change 𝒟.c (𝒟.c (x : 𝒟.K)) = (x : 𝒟.K)
    exact 𝒟.c_sq_eq_id (x : 𝒟.K)
  simp [hcomp]

theorem proposition_2_2_conj_aeval_X_sub_C (𝒟 : AdmissibleDatum) (θ : 𝓞 𝒟.K)
    (hθ : ((θ : 𝒟.K) = 𝒟.i_K)) (a : 𝓞 𝒟.L) :
    (NumberField.RingOfIntegers.mapAlgEquiv (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K))
      (((Polynomial.X - Polynomial.C a : Polynomial (𝓞 𝒟.L)).aeval θ)) =
    -(((Polynomial.X + Polynomial.C a : Polynomial (𝓞 𝒟.L)).aeval θ)) := by
  rw [← Polynomial.aeval_algHom_apply
    (NumberField.RingOfIntegers.mapAlgEquiv (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)) θ
    (Polynomial.X - Polynomial.C a)]
  have hmapθ :
      (NumberField.RingOfIntegers.mapAlgEquiv (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)) θ = -θ := by
    ext
    change 𝒟.c (θ : 𝒟.K) = -(θ : 𝒟.K)
    rw [hθ, 𝒟.c_i_K]
  rw [hmapθ]
  simp [Polynomial.aeval_X, Polynomial.aeval_C]
  ring

theorem proposition_2_2_conjIdeal_span_X_sub_C_eq_span_X_add_C (𝒟 : AdmissibleDatum) (θ : 𝓞 𝒟.K)
    (hθ : ((θ : 𝒟.K) = 𝒟.i_K)) (p : Ideal (𝓞 𝒟.L)) (a : 𝓞 𝒟.L) :
    proposition_2_2_conjIdeal 𝒟
      (Ideal.span
        (p.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) ∪
          {((Polynomial.X - Polynomial.C a : Polynomial (𝓞 𝒟.L)).aeval θ)})) =
    Ideal.span
      (p.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) ∪
        {((Polynomial.X + Polynomial.C a : Polynomial (𝓞 𝒟.L)).aeval θ)}) := by
  unfold proposition_2_2_conjIdeal
  let α : 𝓞 𝒟.L →+* 𝓞 𝒟.K := algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)
  let σ : 𝓞 𝒟.K ≃ₐ[𝓞 𝒟.L] 𝓞 𝒟.K :=
    NumberField.RingOfIntegers.mapAlgEquiv (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)
  let x : 𝓞 𝒟.K := ((Polynomial.X - Polynomial.C a : Polynomial (𝓞 𝒟.L)).aeval θ)
  let y : 𝓞 𝒟.K := ((Polynomial.X + Polynomial.C a : Polynomial (𝓞 𝒟.L)).aeval θ)
  change (Ideal.span (p.map α ∪ ({x} : Set (𝓞 𝒟.K)))).map σ =
      Ideal.span (p.map α ∪ ({y} : Set (𝓞 𝒟.K)))
  rw [Ideal.span_union, Ideal.map_sup, Ideal.span_union]
  have hbase : Ideal.map (σ : 𝓞 𝒟.K →+* 𝓞 𝒟.K)
      (Ideal.span ((p.map α : Ideal (𝓞 𝒟.K)) : Set (𝓞 𝒟.K))) = p.map α := by
    rw [Ideal.span_eq, Ideal.map_map]
    congr
    ext b
    simp [Function.comp, α, σ, AlgEquiv.commutes]
  have hsingle : Ideal.map (σ : 𝓞 𝒟.K →+* 𝓞 𝒟.K) (Ideal.span ({x} : Set (𝓞 𝒟.K))) =
      Ideal.span ({y} : Set (𝓞 𝒟.K)) := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span ({σ x} : Set (𝓞 𝒟.K)) = Ideal.span ({y} : Set (𝓞 𝒟.K))
    rw [show σ x = -y by
      simpa [x, y, σ] using proposition_2_2_conj_aeval_X_sub_C 𝒟 θ hθ a]
    simpa using (Ideal.span_singleton_neg y)
  change Ideal.map (σ : 𝓞 𝒟.K →+* 𝓞 𝒟.K)
      (Ideal.span ((p.map α : Ideal (𝓞 𝒟.K)) : Set (𝓞 𝒟.K))) ⊔
      Ideal.map (σ : 𝓞 𝒟.K →+* 𝓞 𝒟.K) (Ideal.span ({x} : Set (𝓞 𝒟.K))) =
    Ideal.span ((p.map α : Ideal (𝓞 𝒟.K)) : Set (𝓞 𝒟.K)) ⊔ Ideal.span ({y} : Set (𝓞 𝒟.K))
  rw [hbase, hsingle, Ideal.span_eq]

theorem proposition_2_2_fiber_principal_generator_injective (𝒟 : AdmissibleDatum)
    (I : proposition_2_2_choice_type 𝒟 → Ideal (𝓞 𝒟.K))
    (hI_nonzero : ∀ ε, I ε ≠ ⊥)
    (hI_cross : ∀ {ε η : proposition_2_2_choice_type 𝒟},
      I ε * proposition_2_2_conjIdeal 𝒟 (I η) =
        I η * proposition_2_2_conjIdeal 𝒟 (I ε) → ε = η)
    (C : ClassGroup (𝓞 𝒟.K))
    (ε₀ : proposition_2_2_choice_type 𝒟)
    (xgen : {ε : proposition_2_2_choice_type 𝒟 //
          ClassGroup.mk0 ⟨I ε, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε)⟩ = C} → 𝓞 𝒟.K)
    (hxgen_nonzero : ∀ ε, xgen ε ≠ 0)
    (hxgen_ideal : ∀ ε,
      I ε.1 * proposition_2_2_conjIdeal 𝒟 (I ε₀) =
        Ideal.span ({xgen ε} : Set (𝓞 𝒟.K))) :
    Function.Injective (fun ε => ((xgen ε : 𝒟.K) / 𝒟.c (xgen ε : 𝒟.K))) := by
  intro ε η hratio
  apply Subtype.ext
  apply hI_cross
  let xε : 𝓞 𝒟.K := xgen ε
  let xη : 𝓞 𝒟.K := xgen η
  let σ : (𝓞 𝒟.K) ≃ₐ[𝓞 𝒟.L] (𝓞 𝒟.K) :=
    NumberField.RingOfIntegers.mapAlgEquiv (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)
  have hxε : (xε : 𝒟.K) ≠ 0 := by
    exact_mod_cast hxgen_nonzero ε
  have hxη : (xη : 𝒟.K) ≠ 0 := by
    exact_mod_cast hxgen_nonzero η
  have hcε : 𝒟.c (xε : 𝒟.K) ≠ 0 := by
    intro h
    apply hxε
    exact 𝒟.c.injective (by simpa using h)
  have hcη : 𝒟.c (xη : 𝒟.K) ≠ 0 := by
    intro h
    apply hxη
    exact 𝒟.c.injective (by simpa using h)
  have hxy : (xε : 𝒟.K) * 𝒟.c (xη : 𝒟.K) = (xη : 𝒟.K) * 𝒟.c (xε : 𝒟.K) := by
    exact (div_eq_div_iff hcε hcη).mp hratio
  have hσσ' :
      Ideal.map ((NumberField.RingOfIntegers.mapAlgEquiv
          (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)) : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))
        (Ideal.map ((NumberField.RingOfIntegers.mapAlgEquiv
          (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)) : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))
          (I ε₀)) = I ε₀ := by
    simpa [proposition_2_2_conjIdeal] using proposition_2_2_conjIdeal_involutive 𝒟 (I ε₀)
  have hconjη :
      proposition_2_2_conjIdeal 𝒟 (I η.1) * I ε₀ =
        Ideal.span ({σ xη} : Set (𝓞 𝒟.K)) := by
    have h' := congrArg (proposition_2_2_conjIdeal 𝒟) (hxgen_ideal η)
    simp [proposition_2_2_conjIdeal, σ, Ideal.map_mul, Ideal.map_span, Set.image_singleton] at h'
    rw [hσσ'] at h'
    simpa [σ, proposition_2_2_conjIdeal] using h'
  have hconjε :
      proposition_2_2_conjIdeal 𝒟 (I ε.1) * I ε₀ =
        Ideal.span ({σ xε} : Set (𝓞 𝒟.K)) := by
    have h' := congrArg (proposition_2_2_conjIdeal 𝒟) (hxgen_ideal ε)
    simp [proposition_2_2_conjIdeal, σ, Ideal.map_mul, Ideal.map_span, Set.image_singleton] at h'
    rw [hσσ'] at h'
    simpa [σ, proposition_2_2_conjIdeal] using h'
  have hxy_int : xε * σ xη = xη * σ xε := by
    apply NumberField.RingOfIntegers.coe_injective
    change (xε : 𝒟.K) * 𝒟.c (xη : 𝒟.K) =
      (xη : 𝒟.K) * 𝒟.c (xε : 𝒟.K)
    exact hxy
  have hprod :
      (I ε.1 * proposition_2_2_conjIdeal 𝒟 (I η.1)) *
          (proposition_2_2_conjIdeal 𝒟 (I ε₀) * I ε₀) =
        (I η.1 * proposition_2_2_conjIdeal 𝒟 (I ε.1)) *
          (proposition_2_2_conjIdeal 𝒟 (I ε₀) * I ε₀) := by
    calc
      (I ε.1 * proposition_2_2_conjIdeal 𝒟 (I η.1)) *
          (proposition_2_2_conjIdeal 𝒟 (I ε₀) * I ε₀)
          = (I ε.1 * proposition_2_2_conjIdeal 𝒟 (I ε₀)) *
              (proposition_2_2_conjIdeal 𝒟 (I η.1) * I ε₀) := by
              simpa [mul_assoc, mul_left_comm, mul_comm]
      _ = Ideal.span ({xε} : Set (𝓞 𝒟.K)) * Ideal.span ({σ xη} : Set (𝓞 𝒟.K)) := by
            rw [hxgen_ideal ε, hconjη]
      _ = Ideal.span ({xη} : Set (𝓞 𝒟.K)) * Ideal.span ({σ xε} : Set (𝓞 𝒟.K)) := by
            calc
              Ideal.span ({xε} : Set (𝓞 𝒟.K)) * Ideal.span ({σ xη} : Set (𝓞 𝒟.K))
                  = Ideal.span ({xε * σ xη} : Set (𝓞 𝒟.K)) := by
                      rw [Ideal.span_singleton_mul_span_singleton]
              _ = Ideal.span ({xη * σ xε} : Set (𝓞 𝒟.K)) := by
                    rw [hxy_int]
              _ = Ideal.span ({xη} : Set (𝓞 𝒟.K)) * Ideal.span ({σ xε} : Set (𝓞 𝒟.K)) := by
                    rw [Ideal.span_singleton_mul_span_singleton]
      _ = (I η.1 * proposition_2_2_conjIdeal 𝒟 (I ε₀)) *
            (proposition_2_2_conjIdeal 𝒟 (I ε.1) * I ε₀) := by
            rw [hxgen_ideal η, hconjε]
      _ = (I η.1 * proposition_2_2_conjIdeal 𝒟 (I ε.1)) *
            (proposition_2_2_conjIdeal 𝒟 (I ε₀) * I ε₀) := by
            simpa [mul_assoc, mul_left_comm, mul_comm]
  have hconj_nonzero : proposition_2_2_conjIdeal 𝒟 (I ε₀) ≠ ⊥ := by
    intro hbot
    apply hI_nonzero ε₀
    exact (Ideal.map_eq_bot_iff_of_injective
      (I := I ε₀)
      (f := ((NumberField.RingOfIntegers.mapAlgEquiv
        (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)) : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)))
      (NumberField.RingOfIntegers.mapAlgEquiv (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)).injective).1
      (by simpa [proposition_2_2_conjIdeal] using hbot)
  have hcommon_nonzero : proposition_2_2_conjIdeal 𝒟 (I ε₀) * I ε₀ ≠ ⊥ := by
    exact mul_ne_zero hconj_nonzero (hI_nonzero ε₀)
  exact mul_right_cancel₀ (show proposition_2_2_conjIdeal 𝒟 (I ε₀) * I ε₀ ≠ 0 by simpa using hcommon_nonzero) hprod

theorem proposition_2_2_large_class_fiber (𝒟 : AdmissibleDatum) (H : ℝ) (hH : 0 < H)
    (hClass : (NumberField.classNumber 𝒟.K : ℝ) ≤ H ^ 𝒟.f)
    (I : proposition_2_2_choice_type 𝒟 → Ideal (𝓞 𝒟.K))
    (hI_nonzero : ∀ ε, I ε ≠ ⊥) :
    ∃ (C : ClassGroup (𝓞 𝒟.K)) (ε₀ : proposition_2_2_choice_type 𝒟),
      ClassGroup.mk0 ⟨I ε₀, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε₀)⟩ = C ∧
      (((Nat.card {ε : proposition_2_2_choice_type 𝒟 //
          ClassGroup.mk0 ⟨I ε, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε)⟩ = C} : ℕ) : ℝ)
        ≥ Real.exp ((𝒟.t * Real.log 2 - Real.log H) * 𝒟.f)) := by
  classical
  let g : proposition_2_2_choice_type 𝒟 → ClassGroup (𝓞 𝒟.K) :=
    fun ε => ClassGroup.mk0 ⟨I ε, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε)⟩
  have hcard_dom :
      ((Fintype.card (proposition_2_2_choice_type 𝒟) : ℕ) : ℝ) = (2 : ℝ) ^ (𝒟.t * 𝒟.f) := by
    rw [Fintype.card_eq_nat_card, proposition_2_2_choice_type_natCard, Nat.cast_pow]
    norm_num
  have hcard_codom :
      ((Fintype.card (ClassGroup (𝓞 𝒟.K)) : ℕ) : ℝ) = (NumberField.classNumber 𝒟.K : ℝ) := by
    rw [Fintype.card_eq_nat_card, proposition_2_2_classGroup_natCard]
  have hclass_pos : (0 : ℝ) < NumberField.classNumber 𝒟.K := by
    exact_mod_cast (NumberField.classNumber_pos (K := 𝒟.K))
  have hclass_ne : (NumberField.classNumber 𝒟.K : ℝ) ≠ 0 := by
    exact ne_of_gt hclass_pos
  have hb :
      Fintype.card (ClassGroup (𝓞 𝒟.K)) • ((2 : ℝ) ^ (𝒟.t * 𝒟.f) / NumberField.classNumber 𝒟.K) ≤
        (Fintype.card (proposition_2_2_choice_type 𝒟) : ℝ) := by
    rw [nsmul_eq_mul, hcard_codom, hcard_dom]
    simpa [hclass_ne] using (le_of_eq (mul_div_cancel₀ ((2 : ℝ) ^ (𝒟.t * 𝒟.f)) hclass_ne))
  obtain ⟨C, hC⟩ :=
    Fintype.exists_le_card_fiber_of_nsmul_le_card g
      (b := (2 : ℝ) ^ (𝒟.t * 𝒟.f) / NumberField.classNumber 𝒟.K) hb
  have hC_nat :
      (2 : ℝ) ^ (𝒟.t * 𝒟.f) / NumberField.classNumber 𝒟.K ≤
        (((Nat.card {ε : proposition_2_2_choice_type 𝒟 // g ε = C} : ℕ) : ℝ)) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, g] using hC
  have hquot_pos : 0 < (2 : ℝ) ^ (𝒟.t * 𝒟.f) / NumberField.classNumber 𝒟.K := by
    have hpow_pos : 0 < (2 : ℝ) ^ (𝒟.t * 𝒟.f) := by positivity
    exact div_pos hpow_pos hclass_pos
  have hfiber_pos : 0 < Nat.card {ε : proposition_2_2_choice_type 𝒟 // g ε = C} := by
    exact Nat.cast_pos.mp (lt_of_lt_of_le hquot_pos hC_nat)
  obtain ⟨ε₀⟩ := Finite.card_pos_iff.mp hfiber_pos
  refine ⟨C, ε₀.1, ε₀.2, ?_⟩
  have hExpEq :
      Real.exp ((𝒟.t * Real.log 2 - Real.log H) * 𝒟.f) = ((2 : ℝ) ^ (𝒟.t * 𝒟.f)) / H ^ 𝒟.f := by
    calc
      Real.exp ((𝒟.t * Real.log 2 - Real.log H) * 𝒟.f)
          = (Real.exp (𝒟.t * Real.log 2 - Real.log H)) ^ (𝒟.f : ℝ) := by
              rw [Real.exp_mul]
      _ = (Real.exp (𝒟.t * Real.log 2) / Real.exp (Real.log H)) ^ (𝒟.f : ℝ) := by
              rw [Real.exp_sub]
      _ = (((2 : ℝ) ^ 𝒟.t) / H) ^ (𝒟.f : ℝ) := by
              rw [show Real.exp ((𝒟.t : ℝ) * Real.log 2) = (2 : ℝ) ^ 𝒟.t by
                    rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast],
                  Real.exp_log hH]
      _ = (((2 : ℝ) ^ 𝒟.t) ^ 𝒟.f) / H ^ 𝒟.f := by
              rw [Real.div_rpow (by positivity) hH.le, Real.rpow_natCast, Real.rpow_natCast]
      _ = (2 : ℝ) ^ (𝒟.t * 𝒟.f) / H ^ 𝒟.f := by rw [← pow_mul]
  have hexp_le_quot : Real.exp ((𝒟.t * Real.log 2 - Real.log H) * 𝒟.f) ≤
      (2 : ℝ) ^ (𝒟.t * 𝒟.f) / NumberField.classNumber 𝒟.K := by
    rw [hExpEq]
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (𝒟.t * 𝒟.f) := by positivity
    exact div_le_div_of_nonneg_left hpow_nonneg hclass_pos hClass
  exact le_trans hexp_le_quot hC_nat

open scoped BigOperators in
theorem proposition_2_2_prime_family_L (𝒟 : AdmissibleDatum) (b : Fin 𝒟.t) :
    ∃ p : Fin 𝒟.f → Ideal (𝓞 𝒟.L),
      (∀ i, p i ≠ ⊥) ∧
      (∀ i, (p i).IsPrime) ∧
      (∀ {i j}, i ≠ j → p i ≠ p j) ∧
      (∀ i,
        (p i).LiesOver (Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ)) ∧
        Ideal.ramificationIdx (p i) ℤ = 1 ∧
        Ideal.inertiaDeg (p i) ℤ = 1) ∧
      ((∏ i : Fin 𝒟.f, p i) = Ideal.span ({(𝒟.q b : 𝓞 𝒟.L)} : Set (𝓞 𝒟.L))) := by
  classical
  let qid : Ideal ℤ := Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ)
  let s : Finset (Ideal (𝓞 𝒟.L)) :=
    IsDedekindDomain.primesOverFinset qid (𝓞 𝒟.L)
  have hqid0 : qid ≠ ⊥ := by
    dsimp [qid]
    simp [Nat.Prime.ne_zero (𝒟.q_prime b)]
  have hqid_prime : qid.IsPrime := by
    dsimp [qid]
    rw [Ideal.span_singleton_prime]
    · exact (Nat.prime_iff_prime_int).mp (𝒟.q_prime b)
    · exact_mod_cast (Nat.Prime.ne_zero (𝒟.q_prime b))
  letI : qid.IsMaximal := Ideal.IsPrime.isMaximal hqid_prime hqid0
  have hs_card : s.card = 𝒟.f := by
    have hs_ncard : (s : Set (Ideal (𝓞 𝒟.L))).ncard = 𝒟.f := by
      calc
        (s : Set (Ideal (𝓞 𝒟.L))).ncard = (qid.primesOver (𝓞 𝒟.L)).ncard := by
          simpa [s] using congrArg Set.ncard
            (IsDedekindDomain.coe_primesOverFinset hqid0 (𝓞 𝒟.L))
        _ = Module.finrank ℚ 𝒟.L := (𝒟.q_splits_in_L b).2
        _ = 𝒟.f := by rfl
    simpa using hs_ncard
  let e : Fin 𝒟.f ≃ s := (Finset.equivFinOfCardEq (s := s) hs_card).symm
  refine ⟨fun i => ((e i : s) : Ideal (𝓞 𝒟.L)), ?_⟩
  constructor
  · intro i
    have hmem_s : (((e i : s) : Ideal (𝓞 𝒟.L))) ∈ s := (e i).property
    have hmem : (((e i : s) : Ideal (𝓞 𝒟.L))) ∈
        qid.primesOver (𝓞 𝒟.L) :=
      (IsDedekindDomain.mem_primesOverFinset_iff hqid0
        (𝓞 𝒟.L)).mp (by simpa [s] using hmem_s)
    exact Ideal.ne_bot_of_mem_primesOver hqid0 hmem
  constructor
  · intro i
    have hmem_s : (((e i : s) : Ideal (𝓞 𝒟.L))) ∈ s := (e i).property
    have hmem : (((e i : s) : Ideal (𝓞 𝒟.L))) ∈
        qid.primesOver (𝓞 𝒟.L) :=
      (IsDedekindDomain.mem_primesOverFinset_iff hqid0
        (𝓞 𝒟.L)).mp (by simpa [s] using hmem_s)
    exact hmem.1
  constructor
  · intro i j hij hpij
    apply hij
    apply e.injective
    exact Subtype.ext hpij
  constructor
  · intro i
    have hmem_s : (((e i : s) : Ideal (𝓞 𝒟.L))) ∈ s := (e i).property
    have hmem : (((e i : s) : Ideal (𝓞 𝒟.L))) ∈ qid.primesOver (𝓞 𝒟.L) := by
      exact (IsDedekindDomain.mem_primesOverFinset_iff hqid0
        (𝓞 𝒟.L)).mp (by simpa [s] using hmem_s)
    have hsplit : Ideal.ramificationIdx
          (((e i : s) : Ideal (𝓞 𝒟.L))) ℤ = 1 ∧
        Ideal.inertiaDeg (((e i : s) : Ideal (𝓞 𝒟.L))) ℤ = 1 := by
      simpa [qid] using (𝒟.q_splits_in_L b).1 (((e i : s) : Ideal (𝓞 𝒟.L))) hmem
    exact ⟨hmem.2, hsplit.1, hsplit.2⟩
  · let I : Ideal (𝓞 𝒟.L) := Ideal.map (algebraMap ℤ (𝓞 𝒟.L)) qid
    have hI0 : I ≠ ⊥ := by
      dsimp [I]
      exact Ideal.map_ne_bot_of_ne_bot hqid0
    have hcount1 : ∀ P ∈ s, Multiset.count P (UniqueFactorizationMonoid.factors I) = 1 := by
      intro P hP
      have hmem : P ∈ qid.primesOver (𝓞 𝒟.L) := by
        exact (IsDedekindDomain.mem_primesOverFinset_iff hqid0
          (𝓞 𝒟.L)).mp (by simpa [s] using hP)
      have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hqid0 hmem
      have hPprime : P.IsPrime := hmem.1
      have hram : Ideal.ramificationIdx P ℤ = 1 := by
        simpa [qid] using ((𝒟.q_splits_in_L b).1 P hmem).1
      letI : P.LiesOver qid := hmem.2
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count
        qid P (by simpa [I] using hI0)] at hram
      simpa [I] using hram
    have hprod_enum :
        (∏ i : Fin 𝒟.f, (((e i : s) : Ideal (𝓞 𝒟.L)))) = ∏ x : s, ((x : Ideal (𝓞 𝒟.L))) := by
      exact Fintype.prod_equiv e (fun i => (((e i : s) : Ideal (𝓞 𝒟.L))))
        (fun x => ((x : Ideal (𝓞 𝒟.L)))) (fun _ => rfl)
    have hprod_subtype : (∏ x : s, ((x : Ideal (𝓞 𝒟.L)))) = ∏ P ∈ s, P := by
      simpa [Finset.univ_eq_attach] using
        (Finset.prod_attach s (fun P : Ideal (𝓞 𝒟.L) => P))
    have hprod_s : ∏ P ∈ s, P = I := by
      calc
        ∏ P ∈ s, P = ∏ P ∈ s, P ^ Multiset.count P (UniqueFactorizationMonoid.factors I) := by
          apply Finset.prod_congr rfl
          intro P hP
          rw [hcount1 P hP, pow_one]
        _ = (UniqueFactorizationMonoid.factors I).prod := by
          symm
          simpa [s, I, IsDedekindDomain.primesOverFinset] using
            (Finset.prod_multiset_count (s := UniqueFactorizationMonoid.factors I))
        _ = I := by
          rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors,
            Ideal.prod_normalizedFactors_eq_self hI0]
    calc
      (∏ i : Fin 𝒟.f, (((e i : s) : Ideal (𝓞 𝒟.L)))) = ∏ x : s, ((x : Ideal (𝓞 𝒟.L))) := hprod_enum
      _ = ∏ P ∈ s, P := hprod_subtype
      _ = I := hprod_s
      _ = Ideal.span ({(𝒟.q b : 𝓞 𝒟.L)} : Set (𝓞 𝒟.L)) := by
        dsimp [I, qid]
        simpa using (Ideal.map_span (algebraMap ℤ (𝓞 𝒟.L)) ({(𝒟.q b : ℤ)} : Set ℤ))

noncomputable def proposition_2_2_qIdeal (𝒟 : AdmissibleDatum) : Ideal (𝓞 𝒟.K) := Ideal.span ({(𝒟.Q : 𝓞 𝒟.K)} : Set (𝓞 𝒟.K))

theorem proposition_2_2_fiber_principal_generator_normOne (𝒟 : AdmissibleDatum)
    (I : proposition_2_2_choice_type 𝒟 → Ideal (𝓞 𝒟.K))
    (hI_nonzero : ∀ ε, I ε ≠ ⊥)
    (hI_mul_conj : ∀ ε, I ε * proposition_2_2_conjIdeal 𝒟 (I ε) = proposition_2_2_qIdeal 𝒟)
    (C : ClassGroup (𝓞 𝒟.K))
    (ε₀ : proposition_2_2_choice_type 𝒟)
    (ε : {ε : proposition_2_2_choice_type 𝒟 //
          ClassGroup.mk0 ⟨I ε, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε)⟩ = C})
    (x : 𝓞 𝒟.K) (hx0 : x ≠ 0)
    (hx : I ε.1 * proposition_2_2_conjIdeal 𝒟 (I ε₀) =
      Ideal.span ({x} : Set (𝓞 𝒟.K))) :
    𝒟.IsNormOneIntegral ((x : 𝒟.K) / 𝒟.c (x : 𝒟.K)) := by
  classical
  let u : 𝒟.K := (x : 𝒟.K) / 𝒟.c (x : 𝒟.K)
  have hxK0 : (x : 𝒟.K) ≠ 0 := by
    exact_mod_cast hx0
  have hcx0 : 𝒟.c (x : 𝒟.K) ≠ 0 := by
    intro h
    apply hxK0
    rw [← 𝒟.c_sq_eq_id (x : 𝒟.K), h, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · calc
      𝒟.relNorm u
          = (((x : 𝒟.K) / 𝒟.c (x : 𝒟.K)) *
              (𝒟.c (x : 𝒟.K) / 𝒟.c (𝒟.c (x : 𝒟.K)))) := by
                simp [u, AdmissibleDatum.relNorm, map_div₀]
      _ = (((x : 𝒟.K) / 𝒟.c (x : 𝒟.K)) * ((𝒟.c (x : 𝒟.K)) / (x : 𝒟.K))) := by
            rw [𝒟.c_sq_eq_id]
      _ = 1 := by
            field_simp [hxK0, hcx0]
  · intro σ
    have hσx0 : σ (x : 𝒟.K) ≠ 0 := by
      intro h
      apply hxK0
      apply σ.injective
      simpa using h
    change ‖σ (((x : 𝒟.K) / 𝒟.c (x : 𝒟.K)))‖ = 1
    rw [map_div₀, complex_embedding_conjugation_compat]
    rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hσx0)]
  · let e : (𝓞 𝒟.K) ≃ₐ[𝓞 𝒟.L] (𝓞 𝒟.K) :=
        NumberField.RingOfIntegers.mapAlgEquiv (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)
    have he2₀ : Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))
        (Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) (I ε₀)) = I ε₀ := by
      simpa [proposition_2_2_conjIdeal, e] using
        (proposition_2_2_conjIdeal_involutive 𝒟 (I ε₀))
    have hx_map' : Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) (I ε.1) *
        Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))
          (proposition_2_2_conjIdeal 𝒟 (I ε₀)) =
        Ideal.span ({e x} : Set (𝓞 𝒟.K)) := by
      have hx_map := congrArg (fun J : Ideal (𝓞 𝒟.K) =>
        Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) J) hx
      simpa [Ideal.map_mul, Ideal.map_span, Set.image_singleton] using hx_map
    have hx_conj : proposition_2_2_conjIdeal 𝒟 (I ε.1) * I ε₀ = Ideal.span ({e x} : Set (𝓞 𝒟.K)) := by
      rw [proposition_2_2_conjIdeal, he2₀] at hx_map'
      exact hx_map'
    have hspan_mul :
        Ideal.span ({x} : Set (𝓞 𝒟.K)) * Ideal.span ({e x} : Set (𝓞 𝒟.K)) =
          proposition_2_2_qIdeal 𝒟 * proposition_2_2_qIdeal 𝒟 := by
      calc
        Ideal.span ({x} : Set (𝓞 𝒟.K)) * Ideal.span ({e x} : Set (𝓞 𝒟.K))
            = (I ε.1 * proposition_2_2_conjIdeal 𝒟 (I ε₀)) *
                (proposition_2_2_conjIdeal 𝒟 (I ε.1) * I ε₀) := by
                  rw [← hx, ← hx_conj]
        _ = (I ε.1 * proposition_2_2_conjIdeal 𝒟 (I ε.1)) *
              (I ε₀ * proposition_2_2_conjIdeal 𝒟 (I ε₀)) := by
              simpa [mul_assoc, mul_left_comm, mul_comm]
        _ = proposition_2_2_qIdeal 𝒟 * proposition_2_2_qIdeal 𝒟 := by
              rw [hI_mul_conj ε.1, hI_mul_conj ε₀]
    have hsingle :
        Ideal.span ({x * e x} : Set (𝓞 𝒟.K)) =
          Ideal.span ({(𝒟.Q : 𝓞 𝒟.K) * (𝒟.Q : 𝓞 𝒟.K)} : Set (𝓞 𝒟.K)) := by
      simpa [proposition_2_2_qIdeal, Ideal.span_singleton_mul_span_singleton] using hspan_mul
    have hmem : ((𝒟.Q : 𝓞 𝒟.K) * (𝒟.Q : 𝓞 𝒟.K)) ∈ Ideal.span ({x * e x} : Set (𝓞 𝒟.K)) := by
      rw [hsingle]
      exact Ideal.subset_span (by simp)
    have hdiv : x * e x ∣ (𝒟.Q : 𝓞 𝒟.K) * (𝒟.Q : 𝓞 𝒟.K) := by
      rwa [Ideal.mem_span_singleton] at hmem
    rcases hdiv with ⟨a, ha⟩
    refine ⟨a * x * x, ?_⟩
    have he_apply : ((e x : 𝓞 𝒟.K) : 𝒟.K) = 𝒟.c (x : 𝒟.K) := by
      rfl
    have haK : ((𝒟.Q : 𝒟.K) * (𝒟.Q : 𝒟.K)) = (((x : 𝒟.K) * 𝒟.c (x : 𝒟.K)) * (a : 𝒟.K)) := by
      have ha' := congrArg (fun z : 𝓞 𝒟.K => (z : 𝒟.K)) ha
      simpa [he_apply, mul_assoc] using ha'
    have hcancel : (𝒟.c (x : 𝒟.K)) * ((x : 𝒟.K) / 𝒟.c (x : 𝒟.K)) = (x : 𝒟.K) := by
      field_simp [hcx0]
    change ((𝒟.Q : 𝒟.K) ^ 2) * (((x : 𝒟.K) / 𝒟.c (x : 𝒟.K))) = (((a * x * x : 𝓞 𝒟.K) : 𝒟.K))
    calc
      ((𝒟.Q : 𝒟.K) ^ 2) * (((x : 𝒟.K) / 𝒟.c (x : 𝒟.K)))
          = (((𝒟.Q : 𝒟.K) * (𝒟.Q : 𝒟.K)) * (((x : 𝒟.K) / 𝒟.c (x : 𝒟.K)))) := by
              simp [pow_two]
      _ = ((((x : 𝒟.K) * 𝒟.c (x : 𝒟.K)) * (a : 𝒟.K)) * (((x : 𝒟.K) / 𝒟.c (x : 𝒟.K)))) := by
            rw [haK]
      _ = (((a : 𝒟.K) * (x : 𝒟.K)) * ((𝒟.c (x : 𝒟.K)) * (((x : 𝒟.K) / 𝒟.c (x : 𝒟.K))))) := by
            ring
      _ = (((a : 𝒟.K) * (x : 𝒟.K)) * (x : 𝒟.K)) := by
            rw [hcancel]
      _ = (((a * x * x : 𝓞 𝒟.K) : 𝒟.K)) := by
            simp [mul_assoc]

theorem proposition_2_2_fiber_injective_normOneMap (𝒟 : AdmissibleDatum)
    (I : proposition_2_2_choice_type 𝒟 → Ideal (𝓞 𝒟.K))
    (hI_nonzero : ∀ ε, I ε ≠ ⊥)
    (hI_mul_conj : ∀ ε, I ε * proposition_2_2_conjIdeal 𝒟 (I ε) = proposition_2_2_qIdeal 𝒟)
    (hI_cross : ∀ {ε η : proposition_2_2_choice_type 𝒟},
      I ε * proposition_2_2_conjIdeal 𝒟 (I η) =
        I η * proposition_2_2_conjIdeal 𝒟 (I ε) → ε = η)
    (C : ClassGroup (𝓞 𝒟.K))
    (ε₀ : proposition_2_2_choice_type 𝒟)
    (hε₀ : ClassGroup.mk0 ⟨I ε₀, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε₀)⟩ = C) :
    ∃ u : {ε : proposition_2_2_choice_type 𝒟 //
          ClassGroup.mk0 ⟨I ε, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε)⟩ = C} → 𝒟.K,
      Function.Injective u ∧ ∀ ε, 𝒟.IsNormOneIntegral (u ε) := by
  classical
  let cInt : (𝓞 𝒟.K) ≃ₐ[𝓞 𝒟.L] (𝓞 𝒟.K) :=
    NumberField.RingOfIntegers.mapAlgEquiv (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)
  let conjI0 : Ideal (𝓞 𝒟.K) := proposition_2_2_conjIdeal 𝒟 (I ε₀)
  have hconjI0_nonzero : conjI0 ≠ ⊥ := by
    dsimp [conjI0, proposition_2_2_conjIdeal]
    rw [Ideal.map_eq_bot_iff_of_injective]
    · exact hI_nonzero ε₀
    · exact cInt.injective
  have hI0_inv :
      ClassGroup.mk0 ⟨I ε₀, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε₀)⟩ =
        (ClassGroup.mk0 ⟨conjI0, mem_nonZeroDivisors_iff_ne_zero.mpr hconjI0_nonzero⟩)⁻¹ := by
    rw [ClassGroup.mk0_eq_mk0_inv_iff]
    refine ⟨(𝒟.Q : 𝓞 𝒟.K), ?_, ?_⟩
    · exact_mod_cast (Nat.ne_of_gt 𝒟.Q_pos)
    · simpa [conjI0, proposition_2_2_qIdeal] using hI_mul_conj ε₀
  let F := {ε : proposition_2_2_choice_type 𝒟 //
    ClassGroup.mk0 ⟨I ε, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε)⟩ = C}
  have hprincipal : ∀ ε : F,
      ∃ x : 𝓞 𝒟.K, x ≠ 0 ∧ I ε.1 * conjI0 = Ideal.span ({x} : Set (𝓞 𝒟.K)) := by
    intro ε
    have hclass :
        ClassGroup.mk0 ⟨I ε.1, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε.1)⟩ =
          (ClassGroup.mk0 ⟨conjI0, mem_nonZeroDivisors_iff_ne_zero.mpr hconjI0_nonzero⟩)⁻¹ := by
      calc
        ClassGroup.mk0 ⟨I ε.1, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε.1)⟩ = C := ε.2
        _ = ClassGroup.mk0 ⟨I ε₀, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε₀)⟩ := hε₀.symm
        _ = (ClassGroup.mk0 ⟨conjI0, mem_nonZeroDivisors_iff_ne_zero.mpr hconjI0_nonzero⟩)⁻¹ := hI0_inv
    rw [ClassGroup.mk0_eq_mk0_inv_iff] at hclass
    simpa [conjI0] using hclass
  let xgen : F → 𝓞 𝒟.K := fun ε => Classical.choose (hprincipal ε)
  have hxgen_nonzero : ∀ ε : F, xgen ε ≠ 0 := by
    intro ε
    exact (Classical.choose_spec (hprincipal ε)).1
  have hxgen_ideal : ∀ ε : F,
      I ε.1 * proposition_2_2_conjIdeal 𝒟 (I ε₀) =
        Ideal.span ({xgen ε} : Set (𝓞 𝒟.K)) := by
    intro ε
    exact (Classical.choose_spec (hprincipal ε)).2
  let u : F → 𝒟.K := fun ε => (xgen ε : 𝒟.K) / 𝒟.c (xgen ε : 𝒟.K)
  refine ⟨u, ?_, ?_⟩
  · simpa [u] using
      proposition_2_2_fiber_principal_generator_injective 𝒟 I hI_nonzero @hI_cross C ε₀ xgen hxgen_nonzero hxgen_ideal
  · intro ε
    simpa [u] using
      proposition_2_2_fiber_principal_generator_normOne 𝒟 I hI_nonzero hI_mul_conj C ε₀ ε (xgen ε)
        (hxgen_nonzero ε) (hxgen_ideal ε)

theorem proposition_2_2_class_fiber_to_finset (𝒟 : AdmissibleDatum)
    (I : proposition_2_2_choice_type 𝒟 → Ideal (𝓞 𝒟.K))
    (hI_nonzero : ∀ ε, I ε ≠ ⊥)
    (hI_mul_conj : ∀ ε, I ε * proposition_2_2_conjIdeal 𝒟 (I ε) = proposition_2_2_qIdeal 𝒟)
    (hI_cross : ∀ {ε η : proposition_2_2_choice_type 𝒟},
      I ε * proposition_2_2_conjIdeal 𝒟 (I η) =
        I η * proposition_2_2_conjIdeal 𝒟 (I ε) → ε = η)
    (C : ClassGroup (𝓞 𝒟.K))
    (ε₀ : proposition_2_2_choice_type 𝒟)
    (hε₀ : ClassGroup.mk0 ⟨I ε₀, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε₀)⟩ = C) :
    ∃ U : Finset 𝒟.K,
      U.card =
        Nat.card {ε : proposition_2_2_choice_type 𝒟 //
          ClassGroup.mk0 ⟨I ε, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε)⟩ = C} ∧
      (∀ u ∈ U, 𝒟.IsNormOneIntegral u) := by
  classical
  let fiber : Type := {ε : proposition_2_2_choice_type 𝒟 //
    ClassGroup.mk0 ⟨I ε, mem_nonZeroDivisors_iff_ne_zero.mpr (hI_nonzero ε)⟩ = C}
  let _ : Fintype fiber := Fintype.ofFinite fiber
  obtain ⟨u, huinj, hnorm⟩ := proposition_2_2_fiber_injective_normOneMap 𝒟 I hI_nonzero hI_mul_conj hI_cross C ε₀ hε₀
  refine ⟨Finset.univ.image u, ?_, ?_⟩
  · simpa [fiber] using (Finset.card_image_of_injective (s := (Finset.univ : Finset fiber)) huinj)
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨ε, -, rfl⟩
    exact hnorm ε

open UniqueFactorizationMonoid in
theorem proposition_2_2_quadratic_split_normalizedFactors (κ : Type*) [Field κ] [DecidableEq κ] (r : κ) (hr : r ^ 2 = (-1 : κ)) :
    UniqueFactorizationMonoid.normalizedFactors
      ((Polynomial.X ^ 2 + Polynomial.C (1 : κ) : Polynomial κ)) =
      ({(Polynomial.X - Polynomial.C r : Polynomial κ)} : Multiset (Polynomial κ)) +
      ({(Polynomial.X + Polynomial.C r : Polynomial κ)} : Multiset (Polynomial κ)) := by
  let q₁ : Polynomial κ := Polynomial.X - Polynomial.C r
  let q₂ : Polynomial κ := Polynomial.X + Polynomial.C r
  have hfac : (Polynomial.X ^ 2 + Polynomial.C (1 : κ) : Polynomial κ) = q₁ * q₂ := by
    calc
      (Polynomial.X ^ 2 + Polynomial.C (1 : κ) : Polynomial κ)
          = Polynomial.X ^ 2 - Polynomial.C (r ^ 2) := by
              rw [hr]
              simp [sub_eq_add_neg]
      _ = Polynomial.X ^ 2 - (Polynomial.C r) ^ 2 := by
            rw [Polynomial.C_pow]
      _ = q₁ * q₂ := by
            simp [q₁, q₂, pow_two]
            ring
  have hq₁irr : Irreducible q₁ := by
    simpa [q₁] using Polynomial.irreducible_X_sub_C r
  have hq₂irr : Irreducible q₂ := by
    simpa [q₂, sub_eq_add_neg, Polynomial.C_neg, add_comm, add_left_comm, add_assoc] using
      (Polynomial.irreducible_X_sub_C (-r))
  have hq₁0 : q₁ ≠ 0 := hq₁irr.ne_zero
  have hq₂0 : q₂ ≠ 0 := hq₂irr.ne_zero
  calc
    UniqueFactorizationMonoid.normalizedFactors
        ((Polynomial.X ^ 2 + Polynomial.C (1 : κ) : Polynomial κ))
        = UniqueFactorizationMonoid.normalizedFactors (q₁ * q₂) := by rw [hfac]
    _ = UniqueFactorizationMonoid.normalizedFactors q₁ +
        UniqueFactorizationMonoid.normalizedFactors q₂ := by
          rw [UniqueFactorizationMonoid.normalizedFactors_mul hq₁0 hq₂0]
    _ = ({normalize q₁} : Multiset (Polynomial κ)) + ({normalize q₂} : Multiset (Polynomial κ)) := by
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hq₁irr,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hq₂irr]
    _ = ({q₁} : Multiset (Polynomial κ)) + ({q₂} : Multiset (Polynomial κ)) := by
          congr 1
          · rw [Polynomial.Monic.normalize_eq_self (Polynomial.monic_X_sub_C r)]
          · rw [Polynomial.Monic.normalize_eq_self (Polynomial.monic_X_add_C r)]
    _ = ({(Polynomial.X - Polynomial.C r : Polynomial κ)} : Multiset (Polynomial κ)) +
        ({(Polynomial.X + Polynomial.C r : Polynomial κ)} : Multiset (Polynomial κ)) := by
          simp [q₁, q₂]

theorem proposition_2_2_split_prime_over_L_residue_root (𝒟 : AdmissibleDatum) (b : Fin 𝒟.t) (p : Ideal (𝓞 𝒟.L))
    (hp0 : p ≠ ⊥) (hp_prime : p.IsPrime)
    (hp_lies : p.LiesOver (Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ)))
    (hp_inertia : Ideal.inertiaDeg p ℤ = 1) :
    ∃ r : (𝓞 𝒟.L ⧸ p), r ^ 2 = (-1 : (𝓞 𝒟.L ⧸ p)) ∧ (-r : (𝓞 𝒟.L ⧸ p)) ≠ r := by
  classical
  letI : p.IsMaximal := hp_prime.isMaximal hp0
  letI : Field (𝓞 𝒟.L ⧸ p) := Ideal.Quotient.field p
  letI : Finite (𝓞 𝒟.L ⧸ p) := by
    infer_instance
  letI : Fintype (𝓞 𝒟.L ⧸ p) := Fintype.ofFinite (𝓞 𝒟.L ⧸ p)
  letI : p.LiesOver (Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ)) := hp_lies
  letI : Fact (Nat.Prime (𝒟.q b)) := ⟨𝒟.q_prime b⟩
  have hcard_nat : Nat.card (𝓞 𝒟.L ⧸ p) = 𝒟.q b := by
    calc
      Nat.card (𝓞 𝒟.L ⧸ p) = Submodule.cardQuot p := by
        symm
        exact Submodule.cardQuot_apply p
      _ = Ideal.absNorm p := by
        symm
        exact Ideal.absNorm_apply p
      _ = 𝒟.q b ^ Ideal.inertiaDeg'
          (Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ)) p := by
        simpa using
          (Ideal.absNorm_eq_pow_inertiaDeg' (P := p) (p := 𝒟.q b) (hp := 𝒟.q_prime b))
      _ = 𝒟.q b ^ Ideal.inertiaDeg p ℤ := by
        rw [Ideal.inertiaDeg'_eq_inertiaDeg]
      _ = 𝒟.q b ^ 1 := by rw [hp_inertia]
      _ = 𝒟.q b := by simp only [pow_one]
  have hcard : Fintype.card (𝓞 𝒟.L ⧸ p) = 𝒟.q b := by
    rw [Fintype.card_eq_nat_card]
    exact hcard_nat
  let e : ZMod (𝒟.q b) ≃+* (𝓞 𝒟.L ⧸ p) :=
    ZMod.ringEquivOfPrime (R := (𝓞 𝒟.L ⧸ p)) (𝒟.q_prime b) hcard
  have hmod4_ne3 : 𝒟.q b % 4 ≠ 3 := by
    have hmod4 : 𝒟.q b % 4 = 1 := 𝒟.q_mod4 b
    omega
  have hsq : ∃ z : ZMod (𝒟.q b), z ^ 2 = (-1 : ZMod (𝒟.q b)) := by
    have hsq' : IsSquare (-1 : ZMod (𝒟.q b)) :=
      (ZMod.exists_sq_eq_neg_one_iff).2 hmod4_ne3
    rw [isSquare_iff_exists_sq] at hsq'
    rcases hsq' with ⟨z, hz⟩
    exact ⟨z, by simpa [eq_comm] using hz⟩
  rcases hsq with ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro hz0
    have hneg1_ne_zero : (-1 : ZMod (𝒟.q b)) ≠ 0 := by
      exact neg_ne_zero.mpr one_ne_zero
    apply hneg1_ne_zero
    calc
      (-1 : ZMod (𝒟.q b)) = z ^ 2 := by simpa using hz.symm
      _ = 0 := by simp [hz0]
  have hodd : Odd (𝒟.q b) := by
    rw [Nat.odd_iff]
    exact Nat.odd_of_mod_four_eq_one (𝒟.q_mod4 b)
  have hz_ne_neg : z ≠ (-z : ZMod (𝒟.q b)) :=
    ZMod.ne_neg_self hodd hz0
  refine ⟨e z, ?_, ?_⟩
  · calc
      (e z) ^ 2 = e (z ^ 2) := by
        simpa using (e.map_pow z 2).symm
      _ = e (-1) := by rw [hz]
      _ = (-1 : (𝓞 𝒟.L ⧸ p)) := by
        simpa using e.map_neg (1 : ZMod (𝒟.q b))
  · intro h
    have h' : (-z : ZMod (𝒟.q b)) = z := by
      apply e.injective
      simpa using h
    exact hz_ne_neg h'.symm

theorem proposition_2_2_theta_minpoly (𝒟 : AdmissibleDatum) :
    ∃ θ : 𝓞 𝒟.K,
      ((θ : 𝒟.K) = 𝒟.i_K) ∧
      minpoly (𝓞 𝒟.L) θ = Polynomial.X ^ 2 + Polynomial.C (1 : 𝓞 𝒟.L) := by
  classical
  let hiL : IsIntegral (𝓞 𝒟.L) 𝒟.i_K := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (1 : 𝓞 𝒟.L), ?_, ?_⟩
    · simpa using
        (Polynomial.monic_X_pow_add_C (a := (1 : 𝓞 𝒟.L)) (n := 2) (by decide))
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simpa [pow_two, 𝒟.i_K_sq]
  let θ : 𝓞 𝒟.K := IsIntegralClosure.mk' (𝓞 𝒟.K) 𝒟.i_K hiL
  have hθ : ((θ : 𝒟.K) = 𝒟.i_K) := by
    simpa [θ] using
      (IsIntegralClosure.algebraMap_mk' (A := 𝓞 𝒟.K) (R := 𝓞 𝒟.L) (B := 𝒟.K) 𝒟.i_K hiL)
  have hiField : IsIntegral 𝒟.L 𝒟.i_K := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L), ?_, ?_⟩
    · simpa using
        (Polynomial.monic_X_pow_add_C (a := (1 : 𝒟.L)) (n := 2) (by decide))
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simpa [pow_two, 𝒟.i_K_sq]
  have htwo : 2 ≤ (minpoly 𝒟.L 𝒟.i_K).natDegree :=
    (minpoly.two_le_natDegree_iff hiField).2 𝒟.i_K_notMem_range
  have hdeg :
      (Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L)).degree ≤
        (minpoly 𝒟.L 𝒟.i_K).degree := by
    have hdeg' : (2 : WithBot ℕ) ≤ (minpoly 𝒟.L 𝒟.i_K).degree := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hiField)]
      exact_mod_cast htwo
    rw [Polynomial.degree_X_pow_add_C (R := 𝒟.L) (n := 2) (by decide : 0 < 2) (1 : 𝒟.L)]
    exact hdeg'
  have hmin_field : Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L) = minpoly 𝒟.L 𝒟.i_K := by
    apply minpoly.unique_of_degree_le_degree_minpoly (A := 𝒟.L) (x := 𝒟.i_K)
    · simpa using
        (Polynomial.monic_X_pow_add_C (a := (1 : 𝒟.L)) (n := 2) (by decide))
    · change Polynomial.eval₂ (algebraMap 𝒟.L 𝒟.K) 𝒟.i_K
          (Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L)) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simpa [pow_two, 𝒟.i_K_sq]
    · exact hdeg
  have hθ_integral : IsIntegral (𝓞 𝒟.L) θ :=
    IsIntegralClosure.isIntegral (R := 𝓞 𝒟.L) (A := 𝓞 𝒟.K) (B := 𝒟.K) θ
  have hfrac :
      minpoly 𝒟.L ((θ : 𝒟.K)) =
        (minpoly (𝓞 𝒟.L) θ).map (algebraMap (𝓞 𝒟.L) 𝒟.L) := by
    simpa using
      (minpoly.isIntegrallyClosed_eq_field_fractions
        (R := 𝓞 𝒟.L) (S := 𝓞 𝒟.K) (K := 𝒟.L) (L := 𝒟.K) (s := θ)
        hθ_integral)
  refine ⟨θ, hθ, ?_⟩
  have hmap' :
      (minpoly (𝓞 𝒟.L) θ).map (algebraMap (𝓞 𝒟.L) 𝒟.L) =
        Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L) := by
    calc
      (minpoly (𝓞 𝒟.L) θ).map (algebraMap (𝓞 𝒟.L) 𝒟.L)
          = minpoly 𝒟.L ((θ : 𝒟.K)) := by
              symm
              exact hfrac
      _ = minpoly 𝒟.L 𝒟.i_K := by rw [hθ]
      _ = Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L) := hmin_field.symm
  have himg :
      (Polynomial.X ^ 2 + Polynomial.C (1 : 𝓞 𝒟.L)).map (algebraMap (𝓞 𝒟.L) 𝒟.L) =
        Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L) := by
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [map_one]
  have hmap :
      (minpoly (𝓞 𝒟.L) θ).map (algebraMap (𝓞 𝒟.L) 𝒟.L) =
        (Polynomial.X ^ 2 + Polynomial.C (1 : 𝓞 𝒟.L)).map (algebraMap (𝓞 𝒟.L) 𝒟.L) :=
    hmap'.trans himg.symm
  exact
    (Polynomial.map_injective (algebraMap (𝓞 𝒟.L) 𝒟.L)
      (FaithfulSMul.algebraMap_injective (𝓞 𝒟.L) 𝒟.L)) hmap

theorem proposition_2_2_split_prime_over_L_kd_setup (𝒟 : AdmissibleDatum) (b : Fin 𝒟.t) (p : Ideal (𝓞 𝒟.L))
    (hp0 : p ≠ ⊥) (hp_prime : p.IsPrime)
    (hp_lies : p.LiesOver (Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ))) :
    ∃ θ : 𝓞 𝒟.K,
      ((θ : 𝒟.K) = 𝒟.i_K) ∧
      minpoly (𝓞 𝒟.L) θ = Polynomial.X ^ 2 + Polynomial.C (1 : 𝓞 𝒟.L) ∧
      (conductor (𝓞 𝒟.L) θ).comap (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) ⊔ p = ⊤ := by
  obtain ⟨θ, hθ, hmin⟩ := proposition_2_2_theta_minpoly 𝒟
  refine ⟨θ, hθ, hmin, ?_⟩
  exact proposition_2_2_conductor_coprime_p 𝒟 b p hp0 hp_prime hp_lies θ hθ hmin

open UniqueFactorizationMonoid in
theorem proposition_2_2_split_prime_over_L (𝒟 : AdmissibleDatum) (b : Fin 𝒟.t) (p : Ideal (𝓞 𝒟.L))
    (hp0 : p ≠ ⊥) (hp_prime : p.IsPrime)
    (hp_lies : p.LiesOver (Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ)))
    (hp_inertia : Ideal.inertiaDeg p ℤ = 1) :
    ∃ P : Ideal (𝓞 𝒟.K),
      P ≠ ⊥ ∧ P.IsPrime ∧ P.LiesOver p ∧
      (proposition_2_2_conjIdeal 𝒟 P).LiesOver p ∧
      P ≠ proposition_2_2_conjIdeal 𝒟 P ∧
      P * proposition_2_2_conjIdeal 𝒟 P =
        p.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) := by
  classical
  have hp_max : p.IsMaximal := hp_prime.isMaximal hp0
  letI : p.IsMaximal := hp_max
  letI : Field (𝓞 𝒟.L ⧸ p) := Ideal.Quotient.field p
  letI : DecidableEq (𝓞 𝒟.L ⧸ p) := Classical.decEq _
  obtain ⟨θ, hθi, hmin, hcond⟩ :=
    proposition_2_2_split_prime_over_L_kd_setup 𝒟 b p hp0 hp_prime hp_lies
  have hθint : IsIntegral (𝓞 𝒟.L) θ := by
    exact
      (Algebra.isIntegral_def.mp
        (NumberField.RingOfIntegers.extension_algebra_isIntegral (K := 𝒟.L) (L := 𝒟.K))) θ
  obtain ⟨r, hr, hr_ne⟩ :=
    proposition_2_2_split_prime_over_L_residue_root 𝒟 b p hp0 hp_prime hp_lies hp_inertia
  obtain ⟨a, ha⟩ := (Ideal.Quotient.mk_surjective (I := p)) r
  let Q₁ : Polynomial (𝓞 𝒟.L) := Polynomial.X - Polynomial.C a
  let Q₂ : Polynomial (𝓞 𝒟.L) := Polynomial.X + Polynomial.C a
  have hQ₁map : Q₁.map (Ideal.Quotient.mk p) = Polynomial.X - Polynomial.C r := by
    dsimp [Q₁]
    simp [ha]
  have hQ₂map : Q₂.map (Ideal.Quotient.mk p) = Polynomial.X + Polynomial.C r := by
    dsimp [Q₂]
    simp [ha]
  have hminmap : (minpoly (𝓞 𝒟.L) θ).map (Ideal.Quotient.mk p) =
      (Polynomial.X ^ 2 + Polynomial.C (1 : 𝓞 𝒟.L ⧸ p)) := by
    rw [hmin]
    simp
  have hnormFactors_fbar :
      UniqueFactorizationMonoid.normalizedFactors
        ((minpoly (𝓞 𝒟.L) θ).map (Ideal.Quotient.mk p)) =
        ({(Polynomial.X - Polynomial.C r : Polynomial (𝓞 𝒟.L ⧸ p))} :
            Multiset (Polynomial (𝓞 𝒟.L ⧸ p))) +
        ({(Polynomial.X + Polynomial.C r : Polynomial (𝓞 𝒟.L ⧸ p))} :
            Multiset (Polynomial (𝓞 𝒟.L ⧸ p))) := by
    rw [hminmap]
    exact proposition_2_2_quadratic_split_normalizedFactors (κ := (𝓞 𝒟.L ⧸ p)) r hr
  have hQ₁fac : Q₁.map (Ideal.Quotient.mk p) ∈
      UniqueFactorizationMonoid.normalizedFactors ((minpoly (𝓞 𝒟.L) θ).map (Ideal.Quotient.mk p)) := by
    rw [hnormFactors_fbar, hQ₁map]
    simp
  have hQ₂fac : Q₂.map (Ideal.Quotient.mk p) ∈
      UniqueFactorizationMonoid.normalizedFactors ((minpoly (𝓞 𝒟.L) θ).map (Ideal.Quotient.mk p)) := by
    rw [hnormFactors_fbar, hQ₂map]
    simp
  let α : 𝓞 𝒟.L →+* 𝓞 𝒟.K := algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)
  let kd := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk hp_max hp0 hcond hθint
  let P₁ : Ideal (𝓞 𝒟.K) :=
    (kd.symm ⟨Q₁.map (Ideal.Quotient.mk p), hQ₁fac⟩ :
        {J : Ideal (𝓞 𝒟.K) | J ∈ UniqueFactorizationMonoid.normalizedFactors (p.map α)})
  let P₂ : Ideal (𝓞 𝒟.K) :=
    (kd.symm ⟨Q₂.map (Ideal.Quotient.mk p), hQ₂fac⟩ :
        {J : Ideal (𝓞 𝒟.K) | J ∈ UniqueFactorizationMonoid.normalizedFactors (p.map α)})
  have hP₁_mem : P₁ ∈ UniqueFactorizationMonoid.normalizedFactors (p.map α) := by
    dsimp [P₁]
    exact (kd.symm ⟨Q₁.map (Ideal.Quotient.mk p), hQ₁fac⟩).property
  have hP₂_mem : P₂ ∈ UniqueFactorizationMonoid.normalizedFactors (p.map α) := by
    dsimp [P₂]
    exact (kd.symm ⟨Q₂.map (Ideal.Quotient.mk p), hQ₂fac⟩).property
  have hP₁_over : P₁ ∈ p.primesOver (𝓞 𝒟.K) := by
    rw [Ideal.mem_primesOver_iff_mem_normalizedFactors (A := 𝓞 𝒟.K) hp0]
    simpa [α] using hP₁_mem
  have hP₂_over : P₂ ∈ p.primesOver (𝓞 𝒟.K) := by
    rw [Ideal.mem_primesOver_iff_mem_normalizedFactors (A := 𝓞 𝒟.K) hp0]
    simpa [α] using hP₂_mem
  have hP₁0 : P₁ ≠ ⊥ := by
    exact Ideal.ne_bot_of_mem_primesOver hp0 hP₁_over
  have hP₂0 : P₂ ≠ ⊥ := by
    exact Ideal.ne_bot_of_mem_primesOver hp0 hP₂_over
  have hP₁_prime : P₁.IsPrime := hP₁_over.1
  have hP₂_prime : P₂.IsPrime := hP₂_over.1
  have hP₁_lies : P₁.LiesOver p := hP₁_over.2
  have hP₂_lies : P₂.LiesOver p := hP₂_over.2
  have hP₁_span : P₁ = Ideal.span (p.map α ∪ {Q₁.aeval θ}) := by
    simpa [P₁, α, kd] using
      KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
        hp_max hQ₁fac hp0 hcond hθint
  have hP₂_span : P₂ = Ideal.span (p.map α ∪ {Q₂.aeval θ}) := by
    simpa [P₂, α, kd] using
      KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
        hp_max hQ₂fac hp0 hcond hθint
  have hconjP : proposition_2_2_conjIdeal 𝒟 P₁ = P₂ := by
    rw [hP₁_span, hP₂_span]
    exact proposition_2_2_conjIdeal_span_X_sub_C_eq_span_X_add_C 𝒟 θ hθi p a
  have hP₁_sub : (⟨P₁, hP₁_mem⟩ : {J : Ideal (𝓞 𝒟.K) | J ∈ UniqueFactorizationMonoid.normalizedFactors (p.map α)}) =
      kd.symm ⟨Q₁.map (Ideal.Quotient.mk p), hQ₁fac⟩ := by
    apply Subtype.ext
    rfl
  have hP₂_sub : (⟨P₂, hP₂_mem⟩ : {J : Ideal (𝓞 𝒟.K) | J ∈ UniqueFactorizationMonoid.normalizedFactors (p.map α)}) =
      kd.symm ⟨Q₂.map (Ideal.Quotient.mk p), hQ₂fac⟩ := by
    apply Subtype.ext
    rfl
  have hkd1 : kd ⟨P₁, hP₁_mem⟩ = ⟨Q₁.map (Ideal.Quotient.mk p), hQ₁fac⟩ := by
    rw [hP₁_sub]
    exact Equiv.apply_symm_apply kd _
  have hkd2 : kd ⟨P₂, hP₂_mem⟩ = ⟨Q₂.map (Ideal.Quotient.mk p), hQ₂fac⟩ := by
    rw [hP₂_sub]
    exact Equiv.apply_symm_apply kd _
  have hPneq : P₁ ≠ P₂ := by
    intro hEq
    have hsubEq : (⟨P₁, hP₁_mem⟩ : {J : Ideal (𝓞 𝒟.K) | J ∈ UniqueFactorizationMonoid.normalizedFactors (p.map α)}) =
        ⟨P₂, hP₂_mem⟩ := by
      apply Subtype.ext
      exact hEq
    have hpolySub :
        ((⟨Q₁.map (Ideal.Quotient.mk p), hQ₁fac⟩ :
          {f : Polynomial (𝓞 𝒟.L ⧸ p) |
            f ∈ UniqueFactorizationMonoid.normalizedFactors
              ((minpoly (𝓞 𝒟.L) θ).map (Ideal.Quotient.mk p))}) =
        (⟨Q₂.map (Ideal.Quotient.mk p), hQ₂fac⟩ :
          {f : Polynomial (𝓞 𝒟.L ⧸ p) |
            f ∈ UniqueFactorizationMonoid.normalizedFactors
              ((minpoly (𝓞 𝒟.L) θ).map (Ideal.Quotient.mk p))})) := by
      calc
        (⟨Q₁.map (Ideal.Quotient.mk p), hQ₁fac⟩ :
          {f : Polynomial (𝓞 𝒟.L ⧸ p) |
            f ∈ UniqueFactorizationMonoid.normalizedFactors
              ((minpoly (𝓞 𝒟.L) θ).map (Ideal.Quotient.mk p))}) = kd ⟨P₁, hP₁_mem⟩ := by
          symm
          exact hkd1
        _ = kd ⟨P₂, hP₂_mem⟩ := by
          rw [hsubEq]
        _ = (⟨Q₂.map (Ideal.Quotient.mk p), hQ₂fac⟩ :
          {f : Polynomial (𝓞 𝒟.L ⧸ p) |
            f ∈ UniqueFactorizationMonoid.normalizedFactors
              ((minpoly (𝓞 𝒟.L) θ).map (Ideal.Quotient.mk p))}) := by
          exact hkd2
    have hpolyEq : Q₁.map (Ideal.Quotient.mk p) = Q₂.map (Ideal.Quotient.mk p) := by
      exact congrArg Subtype.val hpolySub
    have hxeq : (Polynomial.X - Polynomial.C r : Polynomial (𝓞 𝒟.L ⧸ p)) = Polynomial.X + Polynomial.C r := by
      calc
        (Polynomial.X - Polynomial.C r : Polynomial (𝓞 𝒟.L ⧸ p)) = Q₁.map (Ideal.Quotient.mk p) := by
          symm
          exact hQ₁map
        _ = Q₂.map (Ideal.Quotient.mk p) := hpolyEq
        _ = Polynomial.X + Polynomial.C r := hQ₂map
    have hneg_eq : (-r : 𝓞 𝒟.L ⧸ p) = r := by
      have hcoeff := congrArg (fun f : Polynomial (𝓞 𝒟.L ⧸ p) => f.coeff 0) hxeq
      simpa [sub_eq_add_neg] using hcoeff
    exact hr_ne hneg_eq
  have hpmap0 : p.map α ≠ ⊥ := by
    simpa [α] using (Ideal.map_ne_bot_of_ne_bot (R := 𝓞 𝒟.L) (S := 𝓞 𝒟.K) hp0)
  have hcard :
      (UniqueFactorizationMonoid.normalizedFactors (p.map α)).card = 2 := by
    rw [KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map
      (R := 𝓞 𝒟.L) (S := 𝓞 𝒟.K) (x := θ) (I := p) hp_max hp0 hcond hθint]
    simpa [hnormFactors_fbar]
  obtain ⟨J₁, J₂, hnf⟩ := (Multiset.card_eq_two).mp hcard
  have hmem1 : P₁ = J₁ ∨ P₁ = J₂ := by
    simpa [hnf] using hP₁_mem
  have hmem2 : P₂ = J₁ ∨ P₂ = J₂ := by
    simpa [hnf] using hP₂_mem
  have hnormFactors_map :
      UniqueFactorizationMonoid.normalizedFactors (p.map α) =
        ({P₁} : Multiset (Ideal (𝓞 𝒟.K))) +
        ({P₂} : Multiset (Ideal (𝓞 𝒟.K))) := by
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exfalso
      exact hPneq (by simpa [h1, h2])
    · simpa [h1, h2] using hnf
    · simpa [h1, h2, Multiset.add_comm] using hnf
    · exfalso
      exact hPneq (by simpa [h1, h2])
  have hprod : P₁ * P₂ = p.map α := by
    calc
      P₁ * P₂ =
          (({P₁} : Multiset (Ideal (𝓞 𝒟.K))) +
            ({P₂} : Multiset (Ideal (𝓞 𝒟.K)))).prod := by
        simp
      _ = (UniqueFactorizationMonoid.normalizedFactors (p.map α)).prod := by
        rw [hnormFactors_map]
      _ = p.map α := Ideal.prod_normalizedFactors_eq_self hpmap0
  refine ⟨P₁, hP₁0, hP₁_prime, hP₁_lies, ?_, ?_, ?_⟩
  · simpa [hconjP] using hP₂_lies
  · simpa [hconjP] using hPneq
  · simpa [hconjP] using hprod

open scoped BigOperators in
theorem proposition_2_2_prime_family (𝒟 : AdmissibleDatum) :
    ∃ P : (Fin 𝒟.t × Fin 𝒟.f) → Ideal (𝓞 𝒟.K),
      (∀ j, P j ≠ ⊥) ∧
      (∀ j, (P j).IsPrime) ∧
      (∀ {j k}, j ≠ k → P j ≠ P k) ∧
      (∀ j k, P j ≠ proposition_2_2_conjIdeal 𝒟 (P k)) ∧
      ((∏ j : Fin 𝒟.t × Fin 𝒟.f, P j * proposition_2_2_conjIdeal 𝒟 (P j)) = proposition_2_2_qIdeal 𝒟) := by
  classical
  choose p hp_ne hp_prime hp_dist hp_fact hp_prod using proposition_2_2_prime_family_L 𝒟
  have hsplit :
      ∀ j : Fin 𝒟.t × Fin 𝒟.f,
        ∃ P : Ideal (𝓞 𝒟.K),
          P ≠ ⊥ ∧
          P.IsPrime ∧
          P.LiesOver (p j.1 j.2) ∧
          (proposition_2_2_conjIdeal 𝒟 P).LiesOver (p j.1 j.2) ∧
          P ≠ proposition_2_2_conjIdeal 𝒟 P ∧
          P * proposition_2_2_conjIdeal 𝒟 P =
            (p j.1 j.2).map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) := by
    intro j
    refine proposition_2_2_split_prime_over_L 𝒟 j.1 (p j.1 j.2) (hp_ne j.1 j.2) (hp_prime j.1 j.2) ?_ ?_
    · exact (hp_fact j.1 j.2).1
    · exact (hp_fact j.1 j.2).2.2
  choose P hP_ne hP_prime hP_lies hP_conj_lies hP_ne_conj hP_mul using hsplit
  have hp_under_Z :
      ∀ b i,
        Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ) = (p b i).under ℤ := by
    intro b i
    haveI := (hp_fact b i).1
    exact Ideal.over_def (A := ℤ) (P := p b i)
      (p := Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ))
  have p_eq_imp_eq :
      ∀ {j k : Fin 𝒟.t × Fin 𝒟.f}, p j.1 j.2 = p k.1 k.2 → j = k := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ hp_eq
    have hspan :
        Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ) = Ideal.span ({(𝒟.q b' : ℤ)} : Set ℤ) := by
      calc
        Ideal.span ({(𝒟.q b : ℤ)} : Set ℤ) = (p b i).under ℤ := hp_under_Z b i
        _ = (p b' i').under ℤ := by simpa [hp_eq]
        _ = Ideal.span ({(𝒟.q b' : ℤ)} : Set ℤ) := (hp_under_Z b' i').symm
    have hassoc : Associated (𝒟.q b : ℤ) (𝒟.q b' : ℤ) :=
      (Ideal.span_singleton_eq_span_singleton).1 hspan
    have hq : 𝒟.q b = 𝒟.q b' := by
      have hnatAbs : ((𝒟.q b : ℤ).natAbs) = ((𝒟.q b' : ℤ).natAbs) :=
        (Int.associated_iff_natAbs).1 hassoc
      simpa using hnatAbs
    have hb : b = b' := 𝒟.q_inj hq
    subst hb
    by_cases hi : i = i'
    · subst hi
      rfl
    · exfalso
      exact (hp_dist b hi) hp_eq
  refine ⟨P, hP_ne, hP_prime, ?_, ?_, ?_⟩
  · intro j k hjk hEq
    apply hjk
    apply p_eq_imp_eq
    calc
      p j.1 j.2 = (P j).under (𝓞 𝒟.L) := by
        haveI := hP_lies j
        exact Ideal.over_def (A := 𝓞 𝒟.L) (P := P j) (p := p j.1 j.2)
      _ = (P k).under (𝓞 𝒟.L) := by simpa [hEq]
      _ = p k.1 k.2 := by
        haveI := hP_lies k
        exact (Ideal.over_def (A := 𝓞 𝒟.L) (P := P k) (p := p k.1 k.2)).symm
  · intro j k hEq
    have hp_eq : p j.1 j.2 = p k.1 k.2 := by
      calc
        p j.1 j.2 = (P j).under (𝓞 𝒟.L) := by
          haveI := hP_lies j
          exact Ideal.over_def (A := 𝓞 𝒟.L) (P := P j) (p := p j.1 j.2)
        _ = (proposition_2_2_conjIdeal 𝒟 (P k)).under (𝓞 𝒟.L) := by simpa [hEq]
        _ = p k.1 k.2 := by
          haveI := hP_conj_lies k
          exact (Ideal.over_def (A := 𝓞 𝒟.L)
            (P := proposition_2_2_conjIdeal 𝒟 (P k)) (p := p k.1 k.2)).symm
    have hjk : j = k := p_eq_imp_eq hp_eq
    cases hjk
    exact hP_ne_conj j hEq
  · calc
      ∏ j : Fin 𝒟.t × Fin 𝒟.f, P j * proposition_2_2_conjIdeal 𝒟 (P j)
          = ∏ j : Fin 𝒟.t × Fin 𝒟.f,
              Ideal.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) (p j.1 j.2) := by
            refine Finset.prod_congr rfl ?_
            intro j hj
            exact hP_mul j
      _ = ∏ b : Fin 𝒟.t, ∏ i : Fin 𝒟.f,
            Ideal.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) (p b i) := by
            simpa using
              (Fintype.prod_prod_type' (f := fun b i =>
                Ideal.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) (p b i)))
      _ = ∏ b : Fin 𝒟.t,
            Ideal.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)) (∏ i : Fin 𝒟.f, p b i) := by
            refine Finset.prod_congr rfl ?_
            intro b hb
            exact (map_prod (Ideal.mapHom (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)))
              (fun i : Fin 𝒟.f => p b i) Finset.univ).symm
      _ = ∏ b : Fin 𝒟.t,
            Ideal.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K))
              (Ideal.span ({(𝒟.q b : 𝓞 𝒟.L)} : Set (𝓞 𝒟.L))) := by
            refine Finset.prod_congr rfl ?_
            intro b hb
            rw [hp_prod b]
      _ = Ideal.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K))
            (∏ b : Fin 𝒟.t, Ideal.span ({(𝒟.q b : 𝓞 𝒟.L)} : Set (𝓞 𝒟.L))) := by
            symm
            exact (map_prod (Ideal.mapHom (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K)))
              (fun b : Fin 𝒟.t => Ideal.span ({(𝒟.q b : 𝓞 𝒟.L)} : Set (𝓞 𝒟.L)))
              Finset.univ)
      _ = Ideal.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K))
            (Ideal.span ({(∏ b : Fin 𝒟.t, (𝒟.q b : 𝓞 𝒟.L))} : Set (𝓞 𝒟.L))) := by
            congr 1
            simpa using
              (Ideal.prod_span_singleton (s := Finset.univ) (I := fun b : Fin 𝒟.t => (𝒟.q b : 𝓞 𝒟.L)))
      _ = Ideal.map (algebraMap (𝓞 𝒟.L) (𝓞 𝒟.K))
            (Ideal.span ({(𝒟.Q : 𝓞 𝒟.L)} : Set (𝓞 𝒟.L))) := by
            simp [AdmissibleDatum.Q]
      _ = proposition_2_2_qIdeal 𝒟 := by
            rw [Ideal.map_span]
            simp [proposition_2_2_qIdeal]

open scoped BigOperators in
theorem proposition_2_2_ideal_family_exists (𝒟 : AdmissibleDatum) :
    ∃ I : proposition_2_2_choice_type 𝒟 → Ideal (𝓞 𝒟.K),
      (∀ ε, I ε ≠ ⊥) ∧
      (∀ ε, I ε * proposition_2_2_conjIdeal 𝒟 (I ε) = proposition_2_2_qIdeal 𝒟) ∧
      (∀ {ε η : proposition_2_2_choice_type 𝒟},
        I ε * proposition_2_2_conjIdeal 𝒟 (I η) =
          I η * proposition_2_2_conjIdeal 𝒟 (I ε) → ε = η) := by
  classical
  let e : 𝓞 𝒟.K ≃ₐ[𝓞 𝒟.L] 𝓞 𝒟.K :=
    NumberField.RingOfIntegers.mapAlgEquiv
      (𝒟.c : 𝒟.K ≃ₐ[𝒟.L] 𝒟.K)
  have hconj_conj : ∀ I : Ideal (𝓞 𝒟.K), proposition_2_2_conjIdeal 𝒟 (proposition_2_2_conjIdeal 𝒟 I) = I := by
    intro I
    unfold proposition_2_2_conjIdeal
    change Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) (Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) I) = I
    rw [show Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) (Ideal.map (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) I)
          = Ideal.map ((e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)).comp (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))) I by
          simpa using (Ideal.map_map (I := I) (f := (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))) (g := (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))))]
    have hcomp : (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)).comp (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) = RingHom.id _ := by
      ext x
      change (𝒟.c (𝒟.c (x : 𝒟.K))) = (x : 𝒟.K)
      simpa using 𝒟.c_sq_eq_id (x : 𝒟.K)
    simp [hcomp]
  obtain ⟨P, hPnz, hPprime, hPneq, hPneqConj, hPprod⟩ := proposition_2_2_prime_family 𝒟
  let C : (Fin 𝒟.t × Fin 𝒟.f) → Ideal (𝓞 𝒟.K) := fun j => proposition_2_2_conjIdeal 𝒟 (P j)
  have hCnz : ∀ j, C j ≠ ⊥ := by
    intro j h
    exact hPnz j ((Ideal.map_eq_bot_iff_of_injective
      (show Function.Injective (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) from e.injective)).1
      (by simpa [C, proposition_2_2_conjIdeal, e] using h))
  have hCprime : ∀ j, (C j).IsPrime := by
    intro j
    dsimp [C, proposition_2_2_conjIdeal]
    let _ : (P j).IsPrime := hPprime j
    have heq : (e.toRingEquiv : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) =
        (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)) := by
      ext x
      rfl
    rw [← heq]
    exact Ideal.map_isPrime_of_equiv e.toRingEquiv (I := P j)
  let F : proposition_2_2_choice_type 𝒟 → (Fin 𝒟.t × Fin 𝒟.f) → Ideal (𝓞 𝒟.K) :=
    fun ε j => if ε j then P j else C j
  let G : proposition_2_2_choice_type 𝒟 → (Fin 𝒟.t × Fin 𝒟.f) → Ideal (𝓞 𝒟.K) :=
    fun ε j => if ε j then C j else P j
  let I : proposition_2_2_choice_type 𝒟 → Ideal (𝓞 𝒟.K) :=
    fun ε => ∏ j : Fin 𝒟.t × Fin 𝒟.f, F ε j
  have hconj_prod' (ε : proposition_2_2_choice_type 𝒟) (s : Finset (Fin 𝒟.t × Fin 𝒟.f)) :
      proposition_2_2_conjIdeal 𝒟 (∏ j ∈ s, F ε j) = ∏ j ∈ s, G ε j := by
    induction s using Finset.induction_on with
    | empty =>
        simpa [proposition_2_2_conjIdeal, e] using
          (Ideal.map_top (f := (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K))))
    | @insert a s ha hs =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        rw [show proposition_2_2_conjIdeal 𝒟 (F ε a * ∏ j ∈ s, F ε j) = proposition_2_2_conjIdeal 𝒟 (F ε a) * proposition_2_2_conjIdeal 𝒟 (∏ j ∈ s, F ε j) by
          simpa [proposition_2_2_conjIdeal, e] using
            (Ideal.map_mul (f := (e : (𝓞 𝒟.K) →+* (𝓞 𝒟.K)))
              (F ε a) (∏ j ∈ s, F ε j))]
        rw [hs]
        by_cases hεa : ε a
        · simp [F, G, C, hεa]
        · simp [F, G, C, hεa, hconj_conj]
  have hconjI (ε : proposition_2_2_choice_type 𝒟) : proposition_2_2_conjIdeal 𝒟 (I ε) = ∏ j : Fin 𝒟.t × Fin 𝒟.f, G ε j := by
    simpa [I] using hconj_prod' ε Finset.univ
  have hPmax : ∀ j, (P j).IsMaximal := by
    intro j
    exact Ideal.IsPrime.isMaximal (hPprime j) (hPnz j)
  have hCmax : ∀ j, (C j).IsMaximal := by
    intro j
    exact Ideal.IsPrime.isMaximal (hCprime j) (hCnz j)
  have hnot_le_Pj (j : Fin 𝒟.t × Fin 𝒟.f) {J : Ideal (𝓞 𝒟.K)} (hJmax : J.IsMaximal) (hne : J ≠ P j) :
      ¬ J ≤ P j := by
    intro hle
    have hsup : J ⊔ P j = ⊤ := Ideal.IsMaximal.coprime_of_ne hJmax (hPmax j) hne
    have hsup' : J ⊔ P j = P j := sup_eq_right.mpr hle
    exact (Ideal.IsMaximal.ne_top (hPmax j)) (hsup'.symm.trans hsup)
  have hprod_not_le (j : Fin 𝒟.t × Fin 𝒟.f) (H : (Fin 𝒟.t × Fin 𝒟.f) → Ideal (𝓞 𝒟.K))
      (hHprime : ∀ k, (H k).IsPrime) (hHnz : ∀ k, H k ≠ ⊥) (hHne : ∀ k, H k ≠ P j) :
      ¬ (∏ k : Fin 𝒟.t × Fin 𝒟.f, H k) ≤ P j := by
    intro hle
    rw [show (∏ k : Fin 𝒟.t × Fin 𝒟.f, H k) = ∏ k ∈ Finset.univ, H k by rfl] at hle
    rw [Ideal.IsPrime.prod_le (hp := hPprime j)] at hle
    rcases hle with ⟨k, hk, hkle⟩
    exact hnot_le_Pj j (Ideal.IsPrime.isMaximal (hHprime k) (hHnz k)) (hHne k) hkle
  have hneq_true_false (ε η : proposition_2_2_choice_type 𝒟) (j : Fin 𝒟.t × Fin 𝒟.f)
      (hε : ε j = true) (hη : ¬ η j = true) :
      I ε * proposition_2_2_conjIdeal 𝒟 (I η) ≠ I η * proposition_2_2_conjIdeal 𝒟 (I ε) := by
    intro hEq
    have hIε_le : I ε ≤ P j := by
      dsimp [I]
      rw [show (∏ k : Fin 𝒟.t × Fin 𝒟.f, F ε k) = ∏ k ∈ Finset.univ, F ε k by rfl]
      rw [Ideal.IsPrime.prod_le (hp := hPprime j)]
      refine ⟨j, by simp, by simp [F, hε]⟩
    have hleft_le : I ε * proposition_2_2_conjIdeal 𝒟 (I η) ≤ P j :=
      le_trans Ideal.mul_le_left hIε_le
    have hright_le : I η * proposition_2_2_conjIdeal 𝒟 (I ε) ≤ P j := by simpa [hEq] using hleft_le
    rw [hconjI ε] at hright_le
    dsimp [I] at hright_le
    rw [Ideal.IsPrime.mul_le (hp := hPprime j)] at hright_le
    rcases hright_le with hηle | hεle
    · have hFηprime : ∀ k, (F η k).IsPrime := by
        intro k
        by_cases hk : η k
        · simp [F, hk, hPprime k]
        · simp [F, hk, hCprime k]
      have hFηnz : ∀ k, F η k ≠ ⊥ := by
        intro k
        by_cases hk : η k
        · simp [F, hk, hPnz k]
        · simp [F, hk, hCnz k]
      have hFηne : ∀ k, F η k ≠ P j := by
        intro k
        by_cases hk : η k
        · by_cases hkj : k = j
          · subst hkj
            simpa [hη] using hk
          · simpa [F, hk] using hPneq (j := k) (k := j) hkj
        · simpa [F, hk, C] using (hPneqConj j k).symm
      exact (hprod_not_le j (F η) hFηprime hFηnz hFηne) hηle
    · have hGεprime : ∀ k, (G ε k).IsPrime := by
        intro k
        by_cases hk : ε k
        · simp [G, hk, hCprime k]
        · simp [G, hk, hPprime k]
      have hGεnz : ∀ k, G ε k ≠ ⊥ := by
        intro k
        by_cases hk : ε k
        · simp [G, hk, hCnz k]
        · simp [G, hk, hPnz k]
      have hGεne : ∀ k, G ε k ≠ P j := by
        intro k
        by_cases hk : ε k
        · simpa [G, hk, C] using (hPneqConj j k).symm
        · by_cases hkj : k = j
          · subst hkj
            simpa [hε] using hk
          · simpa [G, hk] using hPneq (j := k) (k := j) hkj
      exact (hprod_not_le j (G ε) hGεprime hGεnz hGεne) hεle
  refine ⟨I, ?_, ?_, ?_⟩
  · intro ε
    dsimp [I]
    simpa using (Finset.prod_ne_zero_iff (s := Finset.univ) (f := F ε)).2 (by
      intro j hj
      by_cases hε : ε j
      · simp [F, hε, hPnz j]
      · simp [F, hε, hCnz j])
  · intro ε
    rw [hconjI ε]
    dsimp [I]
    rw [← Finset.prod_mul_distrib]
    refine Eq.trans ?_ hPprod
    refine Finset.prod_congr rfl ?_
    intro j hj
    by_cases hε : ε j
    · simp [F, G, C, hε]
    · simp [F, G, C, hε, hconj_conj, mul_comm]
  · intro ε η hEq
    ext j
    by_cases hε : ε j <;> by_cases hη : η j <;> simp [hε, hη]
    · exact False.elim (hneq_true_false ε η j hε hη hEq)
    · exact False.elim (hneq_true_false η ε j hη hε hEq.symm)

theorem proposition_2_2 (𝒟 : AdmissibleDatum) (H : ℝ) (hH : 0 < H)
    (hClass : (NumberField.classNumber 𝒟.K : ℝ) ≤ H ^ 𝒟.f) :
    ∃ U : Finset 𝒟.K,
      (U.card : ℝ) ≥ Real.exp ((𝒟.t * Real.log 2 - Real.log H) * 𝒟.f) ∧
      (∀ u ∈ U, 𝒟.IsNormOneIntegral u) := by
  rcases proposition_2_2_ideal_family_exists 𝒟 with ⟨I, hI_nonzero, hI_mul_conj, hI_cross⟩
  rcases proposition_2_2_large_class_fiber 𝒟 H hH hClass I hI_nonzero with ⟨C, ε₀, hε₀, hfiber⟩
  rcases proposition_2_2_class_fiber_to_finset 𝒟 I hI_nonzero hI_mul_conj (fun {ε η} h => hI_cross h) C ε₀ hε₀ with ⟨U, hUcard, hUnorm⟩
  refine ⟨U, ?_, hUnorm⟩
  rw [hUcard]
  exact hfiber

noncomputable def complexUnitDatumOfFinset
    (𝒟 : AdmissibleDatum) (U : Finset 𝒟.K)
    (hU : ∀ u ∈ U, 𝒟.IsNormOneIntegral u) :
    Submission.Minkowski.ComplexUnitDatum 𝒟.f 𝒟.denom where
  K := 𝒟.K
  noRealPlaces := 𝒟.noRealPlaces
  complexPlaceEquiv := 𝒟.complexPlaceEquiv
  U := U
  denominator_integral := by
    intro u hu
    obtain ⟨x, hx⟩ := (hU u hu).2.2
    refine ⟨x, ?_⟩
    simpa [AdmissibleDatum.denom] using hx
  embedding_norm_one := by
    intro u hu σ
    exact (hU u hu).2.1 σ

theorem proposition_2_2_complexUnitDatum
    (𝒟 : AdmissibleDatum) (H : ℝ) (hH : 0 < H)
    (hClass : (NumberField.classNumber 𝒟.K : ℝ) ≤ H ^ 𝒟.f) :
    ∃ A : Submission.Minkowski.ComplexUnitDatum 𝒟.f 𝒟.denom,
      Real.exp ((𝒟.t * Real.log 2 - Real.log H) * 𝒟.f) ≤ A.U.card := by
  obtain ⟨U, hcard, hU⟩ := proposition_2_2 𝒟 H hH hClass
  exact ⟨complexUnitDatumOfFinset 𝒟 U hU, hcard⟩


end Submission.IdealClass
