import Submission.BurnsideDensity
import Mathlib.Algebra.Ring.GeomSum

namespace Submission.Helpers

open scoped BigOperators

noncomputable section

section FourierProjector

variable {K G V : Type} [Field K]
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V]

/-- Coefficients in the group algebra for the Fourier projector associated to
`g` and a group-exponent root `z`. -/
noncomputable def fourierCoefficient
    (g : G) (z : K) : G → K :=
  by
    classical
    exact fun h =>
      (Monoid.exponent G : K)⁻¹ *
        ∑ k ∈ Finset.range (Monoid.exponent G),
          if g ^ k = h then (z⁻¹) ^ k else 0

lemma groupSpanOperator_fourierCoefficient
    (fieldMap : K →+* ℂ) (rho : Representation ℂ G V)
    (g : G) (z : K) :
    groupSpanOperator fieldMap rho (fourierCoefficient g z) =
      (Monoid.exponent G : ℂ)⁻¹ •
        ∑ k ∈ Finset.range (Monoid.exponent G),
          (((fieldMap z)⁻¹ : ℂ) • rho g) ^ k := by
  classical
  apply LinearMap.ext
  intro x
  simp only [groupSpanOperator, fourierCoefficient,
    LinearMap.smul_apply, map_mul, map_inv₀, map_natCast,
    map_sum, apply_ite fieldMap, map_zero, Finset.smul_sum,
    LinearMap.sum_apply]
  simp_rw [mul_smul, Finset.sum_smul, Finset.smul_sum, smul_pow,
    LinearMap.smul_apply, ← map_pow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [ite_smul, smul_ite]
  simp [smul_smul]

lemma fourierProjector_range_eq_eigenspace
    (fieldMap : K →+* ℂ) (rho : Representation ℂ G V)
    (g : G) (z : K)
    (hz : z ^ Monoid.exponent G = 1) :
    (groupSpanOperator fieldMap rho
        (fourierCoefficient g z)).range =
      Module.End.eigenspace (rho g) (fieldMap z) := by
  classical
  let n := Monoid.exponent G
  let lambda : ℂ := fieldMap z
  let A : Module.End ℂ V := lambda⁻¹ • rho g
  let P : Module.End ℂ V :=
    groupSpanOperator fieldMap rho (fourierCoefficient g z)
  have hn : n ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hlambdaPow : lambda ^ n = 1 := by
    change fieldMap z ^ Monoid.exponent G = 1
    rw [← map_pow, hz, map_one]
  have hlambda : lambda ≠ 0 := by
    intro hzero
    exact (zero_ne_one : (0 : ℂ) ≠ 1) <| calc
        0 = 0 ^ n := (zero_pow hn).symm
        _ = lambda ^ n := congrArg (· ^ n) hzero.symm
        _ = 1 := hlambdaPow
  have hAP :
      P = (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, A ^ k := by
    simpa [P, A, n, lambda] using
      groupSpanOperator_fourierCoefficient fieldMap rho g z
  have hAn : A ^ n = 1 := by
    dsimp only [A]
    rw [smul_pow, ← map_pow, Monoid.pow_exponent_eq_one]
    simp [lambda, hlambdaPow]
  have hfix : A * P = P := by
    rw [hAP, mul_smul_comm]
    apply congrArg ((n : ℂ)⁻¹ • ·)
    have hgeom := mul_geom_sum A n
    rw [hAn, sub_self] at hgeom
    have :
        A * ∑ k ∈ Finset.range n, A ^ k =
          ∑ k ∈ Finset.range n, A ^ k := by
      apply sub_eq_zero.mp
      simpa [sub_mul] using hgeom
    exact this
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    have hfixx := LinearMap.congr_fun hfix x
    change A (P x) = P x at hfixx
    change rho g (P x) = lambda • P x
    calc
      rho g (P x) = lambda • A (P x) := by
        change rho g (P x) =
          lambda • (lambda⁻¹ • rho g) (P x)
        simp [hlambda]
      _ = lambda • P x := by rw [hfixx]
  · intro x hx
    refine ⟨x, ?_⟩
    change P x = x
    rw [hAP]
    have heigen : rho g x = lambda • x :=
      Module.End.mem_eigenspace_iff.mp hx
    have hApow : ∀ k : ℕ, (A ^ k) x = x := by
      intro k
      dsimp only [A]
      rw [smul_pow, ← map_pow, LinearMap.smul_apply]
      have hrhopow : rho (g ^ k) x = lambda ^ k • x := by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ, map_mul, Module.End.mul_apply, heigen,
              map_smul, ih, smul_smul]
            ring_nf
      rw [hrhopow, smul_smul]
      simp [hlambda]
    simp_rw [LinearMap.smul_apply, LinearMap.sum_apply, hApow]
    rw [Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn) x

end FourierProjector

section SimpleEigenvalueDescent

variable {G V : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An irreducible representation descends when one group element has a
one-dimensional eigenspace. -/
theorem irreducible_descends_of_simple_eigenspace
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (g : G) (lambda : ℂ)
    (hlambda : lambda ^ Monoid.exponent G = 1)
    (hrank :
      Module.finrank ℂ (Module.End.eigenspace (rho g) lambda) = 1) :
    Descends (cyclotomicEmbedding G) rho := by
  obtain ⟨z, hz⟩ :
      ∃ z : CyclotomicField (Monoid.exponent G) ℚ,
        cyclotomicEmbedding G z = lambda :=
    RingHom.mem_fieldRange.mp
      (mem_fieldRange_cyclotomicEmbedding_of_pow_exponent_eq_one
        G lambda hlambda)
  have hzpow : z ^ Monoid.exponent G = 1 := by
    apply (cyclotomicEmbedding G).injective
    rw [map_pow, hz, map_one]
    exact hlambda
  apply Descends.of_rankOne_groupSpan
    (cyclotomicEmbedding G) rho
    (character_mem_fieldRange_cyclotomic G V rho)
    (fourierCoefficient g z)
  rw [fourierProjector_range_eq_eigenspace
    (cyclotomicEmbedding G) rho g z hzpow, hz]
  exact hrank

end SimpleEigenvalueDescent

end

end Submission.Helpers
