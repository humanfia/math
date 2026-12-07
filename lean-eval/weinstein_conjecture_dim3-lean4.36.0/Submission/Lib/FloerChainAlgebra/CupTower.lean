-- Adapted from: here:o019
import Mathlib

/-! The algebraic nonvanishing in the rational triple-cup model of the
reducible tower. For a homogeneous differential of exterior degree three,
exactness would make the dimension polynomial divisible by 1 + X³.
Evaluating at 3 in ℤ/7 distinguishes it from (1 + X)ᵇ. -/

noncomputable section

namespace Submission.Lib.FloerChainAlgebra.CupComplex

open Finset Module

variable {K : Type*} [Field K] {V : ℕ → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  (D : ∀ i, V i →ₗ[K] V (i + 3))

/-- Boundaries for a differential of exterior degree three. -/
def boundaries : (i : ℕ) → Submodule K (V i)
  | 0 => ⊥
  | 1 => ⊥
  | 2 => ⊥
  | i + 3 => (D i).range

private theorem truncate (n : ℕ) (f : ℕ → ZMod 7) (hf : ∀ i > n, f i = 0) :
    ∑ i ∈ range (n + 4), f i = ∑ i ∈ range (n + 1), f i := by
  rw [show n + 4 = (n + 1) + 3 by omega, sum_range_add]
  exact add_eq_left.mpr (sum_eq_zero fun i _ => hf _ (by omega))

/-- Some exterior degree contains a cycle which is not a boundary. Only the
binomial dimensions and the exterior degree of the differential enter. -/
theorem exists_cycle [∀ i, FiniteDimensional K (V i)] (b : ℕ)
    (hV : ∀ i, finrank K (V i) = b.choose i)
    (hD : ∀ i x, D (i + 3) (D i x) = 0) :
    ∃ (i : ℕ) (z : V i), D i z = 0 ∧ z ∉ boundaries D i := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_contra! hex
  have heq (i : ℕ) : (D i).ker = boundaries D i := by
    apply le_antisymm (fun x hx => hex i x hx)
    match i with
    | 0 | 1 | 2 => exact bot_le
    | i + 3 =>
      rintro _ ⟨x, rfl⟩
      exact hD i x
  let q (i : ℕ) := finrank K (D i).range
  let c (i : ℕ) := finrank K (boundaries D i)
  have hdim (i : ℕ) : q i + c i = b.choose i := by
    dsimp only [q, c]
    rw [← heq i, (D i).finrank_range_add_finrank_ker, hV]
  have hq (i : ℕ) (hi : b < i) : q i = 0 := by
    have hz := hdim i
    rw [Nat.choose_eq_zero_of_lt hi] at hz
    omega
  let Q := ∑ i ∈ range (b + 1), (3 : ZMod 7) ^ i * (q i : ZMod 7)
  have hB : ∑ i ∈ range (b + 4), (3 : ZMod 7) ^ i * (b.choose i : ZMod 7) =
      (4 : ZMod 7) ^ b := by
    rw [truncate b _ (fun i hi => by simp [Nat.choose_eq_zero_of_lt hi])]
    simpa [show (3 + 1 : ZMod 7) = 4 by decide] using (add_pow (3 : ZMod 7) 1 b).symm
  have hC : ∑ i ∈ range (b + 4), (3 : ZMod 7) ^ i * (c i : ZMod 7) = 3 ^ 3 * Q := by
    rw [show b + 4 = 3 + (b + 1) by omega, sum_range_add]
    have hz : ∑ i ∈ range 3, (3 : ZMod 7) ^ i * (c i : ZMod 7) = 0 := by
      have h₀ : c 0 = 0 := finrank_bot K (V 0)
      have h₁ : c 1 = 0 := finrank_bot K (V 1)
      have h₂ : c 2 = 0 := finrank_bot K (V 2)
      simp [sum_range_succ, h₀, h₁, h₂]
    rw [hz, zero_add, show 3 ^ 3 * Q =
      ∑ i ∈ range (b + 1), (3 : ZMod 7) ^ 3 * (3 ^ i * (q i : ZMod 7)) by
        rw [← Finset.mul_sum]]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm 3 i, pow_add]
    change 3 ^ i * 3 ^ 3 * (q i : ZMod 7) = _
    ring
  have hsum : (4 : ZMod 7) ^ b = Q + 3 ^ 3 * Q := by
    rw [← hB, ← hC]
    simp only [← hdim, Nat.cast_add, mul_add, sum_add_distrib, add_left_inj]
    exact truncate b _ (fun i hi => by simp [hq i hi])
  have hn : (1 + 3 ^ 3 : ZMod 7) = 0 := by decide
  apply pow_ne_zero b (show (4 : ZMod 7) ≠ 0 by decide)
  calc
    _ = (1 + 3 ^ 3 : ZMod 7) * Q := by rw [hsum, add_mul, one_mul]
    _ = 0 := by rw [hn, zero_mul]

/-- In a fixed total degree, a component in exterior degree i stands for its
coefficient at the unique power of U of that degree. -/
def Homogeneous (k : ℤ) (z : (i : ℕ) → V i) : Prop :=
  ∀ i, z i ≠ 0 → Even (k - i)

/-- The differential on Laurent towers, in coefficient coordinates. The
exterior differential adds three and multiplication by U subtracts two. -/
def differential (z : (i : ℕ) → V i) : (i : ℕ) → V i
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | i + 3 => D i (z i)

theorem differential_homogeneous {k : ℤ} {z : (i : ℕ) → V i} (hz : Homogeneous k z) :
    Homogeneous (k + 1) (differential D z) := by
  intro i hi
  match i with
  | 0 | 1 | 2 => exact (hi rfl).elim
  | i + 3 =>
    have hzi : z i ≠ 0 := fun h => hi (by simp [differential, h])
    obtain ⟨l, hl⟩ := hz i hzi
    exact ⟨l - 1, by omega⟩

/-- The cup model of a Picard torus has nonzero homogeneous homology in all
integer degrees of at least one parity, including arbitrarily negative degrees. -/
theorem exterior_tower (W : Type*) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (d₃ : ∀ i : ℕ, (⋀[K]^i W) →ₗ[K] (⋀[K]^(i + 3) W))
    (hsq : ∀ i v, d₃ (i + 3) (d₃ i v) = 0) :
    ∃ p : ℕ, ∀ k : ℤ, Even (k - p) →
      ∃ z : (i : ℕ) → (⋀[K]^i W), Homogeneous k z ∧
        differential d₃ z = 0 ∧ ∀ w, differential d₃ w ≠ z := by
  classical
  obtain ⟨i, v, hv, hb⟩ := exists_cycle d₃ (finrank K W) (fun i => exteriorPower.finrank_eq K W i) hsq
  refine ⟨i, fun k hk => ⟨Pi.single i v, ?_, ?_, ?_⟩⟩
  · intro j hj
    have hji : j = i := by_contra fun h => hj (Pi.single_eq_of_ne h _)
    exact hji ▸ hk
  · funext j
    match j with
    | 0 | 1 | 2 => rfl
    | j + 3 =>
      by_cases h : j = i
      · subst j
        simpa [differential] using hv
      · simp [differential, Pi.single_eq_of_ne h]
  · intro w hw
    apply hb
    have hi := congrFun hw i
    rw [Pi.single_eq_same] at hi
    rw [← hi]
    match i with
    | 0 | 1 | 2 => exact Submodule.zero_mem _
    | j + 3 => exact ⟨w j, rfl⟩

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Multiplication on the right by the triple-cup element. -/
def tripleCup (ω : ⋀[K]^3 W) (i : ℕ) : (⋀[K]^i W) →ₗ[K] (⋀[K]^(i + 3) W) :=
  (exteriorPower.wedge K W i 3).flip ω

private theorem triple_anticomm (u v : ⋀[K]^3 W) :
    (u : ExteriorAlgebra K W) * v = -(v * (u : ExteriorAlgebra K W)) := by
  have hmem (t : ⋀[K]^3 W) :
      (t : ExteriorAlgebra K W) ∈ Submodule.span K (Set.range (ExteriorAlgebra.ιMulti K 3)) := by
    rw [exteriorPower.ιMulti_span_fixedDegree]
    exact t.property
  apply Submodule.span_induction₂ (p := fun x y _ _ => x * y = -(y * x))
    _ _ _ _ _ _ _ (hmem u) (hmem v)
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simpa only [show (-1 : ℤˣ) ^ (3 * 3) = -1 by decide, Units.neg_smul, one_smul]
      using ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm K x y
  · simp
  · simp
  · intro x y z _ _ _ hx hy
    rw [add_mul, mul_add, hx, hy, neg_add]
  · intro x y z _ _ _ hy hz
    rw [mul_add, add_mul, hy, hz, neg_add]
  · intro r x y _ _ hx
    rw [smul_mul_assoc, mul_smul_comm, hx, smul_neg]
  · intro r x y _ _ hy
    rw [mul_smul_comm, smul_mul_assoc, hy, smul_neg]

theorem tripleCup_sq [CharZero K] (ω : ⋀[K]^3 W) (i : ℕ) (x : ⋀[K]^i W) :
    tripleCup ω (i + 3) (tripleCup ω i x) = 0 := by
  have htwo : (2 : K) • ((ω : ExteriorAlgebra K W) * ω) = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    exact triple_anticomm ω ω
  have hω := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  apply Subtype.ext
  change ((x : ExteriorAlgebra K W) * ω) * ω = 0
  rw [mul_assoc, hω, mul_zero]

/-- Every rational triple-cup form, of any rank, gives nonboundary cycles in
all degrees of one parity in its periodic complex. -/
theorem tripleCup_tower [FiniteDimensional K W] [CharZero K] (ω : ⋀[K]^3 W) :
    ∃ p : ℕ, ∀ k : ℤ, Even (k - p) →
      ∃ z : (i : ℕ) → (⋀[K]^i W), Homogeneous k z ∧
        differential (tripleCup ω) z = 0 ∧ ∀ w, differential (tripleCup ω) w ≠ z :=
  exterior_tower W (tripleCup ω) (tripleCup_sq ω)

end Submission.Lib.FloerChainAlgebra.CupComplex
