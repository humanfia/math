import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.WeakEquation

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- Global elliptic gain of two weak derivatives for compactly supported
solutions. No symmetry of the coefficient matrix is required. -/
theorem compact_elliptic_gain
    {a : Fin 2 → Fin 2 → R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    {c L : ℝ} (hc : 0 < c)
    (hell : ∀ x (v : Fin 2 → ℝ),
      c * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a i j x * v j * v i)
    (hDa : ∀ i j x, ‖fderiv ℝ (a i j) x‖ ≤ L)
    (n : ℕ) {u F : R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    (hu : CompactSobolev 0 u) (hG : ∀ j, CompactSobolev 0 (G j))
    (hgrad : ∀ j, HasWeakPartial u (G j) j) (hdiv : WeakElliptic a G F)
    (hF : CompactSobolev n F) : CompactSobolev (n + 2) u := by
  induction n generalizing u G F with
  | zero =>
    obtain ⟨H, hH⟩ := exists_compact_weak_second_partials ha hu hG hF.memLp hgrad
      ((weakElliptic_iff_divergence ha (fun j => (hG j).locallyIntegrable)).mp hdiv) hc hell hDa
    refine ⟨hu, fun j => ⟨G j, hgrad j, hG j, ?_⟩⟩
    intro k
    exact ⟨H k j, (hH k j).2, (hH k j).1⟩
  | succ n ih =>
    have huS : CompactSobolev (n+2) u := ih hu hG hgrad hdiv hF.lower
    have hGS (j : Fin 2) : CompactSobolev (n+1) (G j) :=
      huS.partial (hgrad j) (hG j).locallyIntegrable (hG j).support
    have hex (i j : Fin 2) : ∃ h : R2 → ℝ,
        HasWeakPartial (G j) h i ∧ CompactSobolev n h := (hGS j).2 i
    choose H hHder hHS using hex
    have hGgain (k : Fin 2) : CompactSobolev (n+2) (G k) := by
      obtain ⟨Fk, hFkder, hFkS⟩ := hF.2 k
      have hsource : CompactSobolev n (ellipticDerivativeSource a G H Fk k) :=
        ellipticDerivativeSource_sobolev ha (fun j => (hGS j).lower) hHS hFkS k
      have hdiff := hdiv.differentiate ha (fun j => (hG j).locallyIntegrable)
        (fun i j => (hHS i j).locallyIntegrable) hFkS.locallyIntegrable hHder hFkder
      exact ih (hG k) (fun j => (hHS k j).mono (Nat.zero_le _))
        (fun j => (hgrad j).swap (hgrad k) (hHder k j)) hdiff hsource
    exact ⟨hu, fun j => ⟨G j, hgrad j, hGgain j⟩⟩

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
