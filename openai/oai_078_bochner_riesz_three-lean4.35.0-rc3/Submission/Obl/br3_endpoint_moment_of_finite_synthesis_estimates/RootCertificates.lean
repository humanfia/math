import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.EndpointPacking

/-!
Transfer of the exact root certificates to finite coefficient families.
The root hypothesis permits independently chosen canonical windows. It
therefore applies to each color of any coefficient subset after reindexing
that subset by `Fin` of its cardinality.
-/

namespace Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates

open Finset MeasureTheory
open scoped BigOperators ContDiff

/-- The window class in the original root hypothesis. -/
def CanonicalWindow (ψ : Plane → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ v, ψ v ≠ 0 → ‖v‖ ≤ 100) ∧
    ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤
      (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10

/-- The normalized squared root analysis pairing. -/
noncomputable def rootMass (Φ : ℝ → Plane → Plane → ℝ) (lam ρ : ℝ)
    (f : Plane → ℂ) (V X : Plane) (ψ : Plane → ℂ) : ℝ :=
  (ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
    ψ (ρ⁻¹ • (v - V)) * f v‖) ^ 2

theorem rootMass_nonneg (Φ : ℝ → Plane → Plane → ℝ) (lam ρ : ℝ)
    (f : Plane → ℂ) (V X : Plane) (ψ : Plane → ℂ) :
    0 ≤ rootMass Φ lam ρ f V X ψ := sq_nonneg _

/-- The two root conclusions at one fixed frequency and natural scale. -/
def RootBounds (Φ : ℝ → Plane → Plane → ℝ) (lam ρ B s : ℝ) (f : Plane → ℂ) : Prop :=
  ∀ (n : ℕ) (V X : Fin n → Plane) (ψ : Fin n → Plane → ℂ),
    (∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) →
    (∀ i, CanonicalWindow (ψ i)) →
    (∑ i, rootMass Φ lam ρ f (V i) (X i) (ψ i)) ≤ B * s ∧
      ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
        ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
          (∀ i, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧
            |(U (V i - z)) 1| ≤ lam ^ (-a)) →
          (∑ i, rootMass Φ lam ρ f (V i) (X i) (ψ i)) ≤
            B * lam ^ (-(a + b))

/-- Reindexing permits using the full-family root bounds on an arbitrary
finite separated subset. -/
theorem RootBounds.on_finset {Φ : ℝ → Plane → Plane → ℝ} {lam ρ B s : ℝ}
    {f : Plane → ℂ} (hroot : RootBounds Φ lam ρ B s f)
    {n : ℕ} (q : Finset (Fin n)) (V X : Fin n → Plane) (ψ : Fin n → Plane → ℂ)
    (hsep : ∀ i ∈ q, ∀ j ∈ q, i ≠ j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hψ : ∀ i ∈ q, CanonicalWindow (ψ i)) :
    (∑ i ∈ q, rootMass Φ lam ρ f (V i) (X i) (ψ i)) ≤ B * s ∧
      ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
        ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
          (∀ i ∈ q, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧
            |(U (V i - z)) 1| ≤ lam ^ (-a)) →
          (∑ i ∈ q, rootMass Φ lam ρ f (V i) (X i) (ψ i)) ≤
            B * lam ^ (-(a + b)) := by
  classical
  let e : Fin q.card ≃ q := q.equivFin.symm
  have hsum : (∑ j : Fin q.card,
      rootMass Φ lam ρ f (V (e j)) (X (e j)) (ψ (e j))) =
      ∑ i ∈ q, rootMass Φ lam ρ f (V i) (X i) (ψ i) := by
    rw [e.sum_comp (fun i : q => rootMass Φ lam ρ f (V i) (X i) (ψ i))]
    exact (Finset.sum_subtype q (fun _ => Iff.rfl)
      (fun i : Fin n => rootMass Φ lam ρ f (V i) (X i) (ψ i))).symm
  have hsep' : ∀ i j : Fin q.card, i ≠ j →
      ρ ≤ ‖V (e i) - V (e j)‖ ∨ ρ ≤ ‖X (e i) - X (e j)‖ := by
    intro i j hij
    apply hsep _ (e i).property _ (e j).property
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  obtain ⟨henergy, hcap⟩ := hroot q.card
    (fun j => V (e j)) (fun j => X (e j)) (fun j => ψ (e j)) hsep'
    (fun j => hψ _ (e j).property)
  rw [hsum] at henergy
  refine ⟨henergy, ?_⟩
  intro b a hb hba ha U z hV
  have h := hcap b a hb hba ha U z (fun j => hV _ (e j).property)
  rwa [hsum] at h

/-- Fixed coloring and fixed multiples of canonical root tests preserve
both total energy and every velocity-cap bound. -/
theorem energy_and_caps_of_colored_root
    {Φ : ℝ → Plane → Plane → ℝ} {lam ρ B s K : ℝ} {f : Plane → ℂ}
    (hK : 0 ≤ K) (hroot : RootBounds Φ lam ρ B s f)
    {n J : ℕ} (V X : Fin n → Plane) (ψ : Fin n → Plane → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖)
    (hψ : ∀ i, CanonicalWindow (ψ i))
    (hco : ∀ i, ‖co i‖ ^ 2 ≤ K * rootMass Φ lam ρ f (V i) (X i) (ψ i)) :
    (∑ i, ‖co i‖ ^ 2) ≤ ((J : ℝ) * K * B) * s ∧
      ∀ (q : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
        ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
          (∀ i ∈ q, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧
            |(U (V i - z)) 1| ≤ lam ^ (-a)) →
          (∑ i ∈ q, ‖co i‖ ^ 2) ≤ ((J : ℝ) * K * B) * lam ^ (-(a + b)) := by
  classical
  have hsub (q : Finset (Fin n)) (j : Fin J) :=
    hroot.on_finset (q.filter (fun i => col i = j)) V X ψ
      (fun i hi i' hi' hii' => hsep i i' hii'
        ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm))
      (fun i _ => hψ i)
  have hcompare (q : Finset (Fin n)) :
      (∑ i ∈ q, ‖co i‖ ^ 2) ≤ K * ∑ i ∈ q, rootMass Φ lam ρ f (V i) (X i) (ψ i) := by
    simpa only [mul_sum] using sum_le_sum (fun i (_ : i ∈ q) => hco i)
  constructor
  · calc
      (∑ i, ‖co i‖ ^ 2) = ∑ j : Fin J,
          ∑ i ∈ univ.filter (fun i => col i = j), ‖co i‖ ^ 2 :=
        (sum_fiberwise univ col (fun i => ‖co i‖ ^ 2)).symm
      _ ≤ ∑ j : Fin J, K * (B * s) := by
        apply sum_le_sum
        intro j _
        exact (hcompare _).trans (mul_le_mul_of_nonneg_left (hsub univ j).1 hK)
      _ = ((J : ℝ) * K * B) * s := by simp; ring
  · intro q b a hb hba ha U z hV
    calc
      (∑ i ∈ q, ‖co i‖ ^ 2) = ∑ j : Fin J,
          ∑ i ∈ q.filter (fun i => col i = j), ‖co i‖ ^ 2 :=
        (sum_fiberwise q col (fun i => ‖co i‖ ^ 2)).symm
      _ ≤ ∑ j : Fin J, K * (B * lam ^ (-(a + b))) := by
        apply sum_le_sum
        intro j _
        apply (hcompare _).trans
        apply mul_le_mul_of_nonneg_left _ hK
        exact (hsub q j).2 b a hb hba ha U z
          (fun i hi => hV i (mem_filter.mp hi).1)
      _ = ((J : ℝ) * K * B) * lam ^ (-(a + b)) := by simp; ring

/-- Parseval's quadratic energy bound and the original cubic norm option
give the cubic coefficient-energy certificate. -/
theorem energy_rpow_le_of_quadratic_bound {E P F B s : ℝ}
    (hE : 0 ≤ E) (hP : 0 ≤ P) (hF : 0 ≤ F)
    (henergy : E ≤ P * F ^ 2) (hnorm : F ^ 3 ≤ B * s) :
    E ^ ((3 : ℝ) / 2) ≤ (P ^ ((3 : ℝ) / 2) * B) * s := by
  have hpow : (F ^ 2) ^ ((3 : ℝ) / 2) = F ^ 3 := by
    rw [← Real.rpow_natCast F 2, ← Real.rpow_mul hF]
    norm_num
  calc
    E ^ ((3 : ℝ) / 2) ≤ (P * F ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hE henergy (by norm_num)
    _ = P ^ ((3 : ℝ) / 2) * F ^ 3 := by
      rw [Real.mul_rpow hP (sq_nonneg F), hpow]
    _ ≤ P ^ ((3 : ℝ) / 2) * (B * s) :=
      mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hP _)
    _ = (P ^ ((3 : ℝ) / 2) * B) * s := by ring

end Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates
