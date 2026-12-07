import Mathlib
import Submission.Lib.BR3ContactJump

/-!
# Weak derivatives of a Lipschitz potential are its a.e. derivatives

The two weak derivative identities of the potential `Φ` on the open strip hold pointwise almost
everywhere there: `Φ` is differentiable a.e. (Rademacher) and its derivative in a direction is
the prescribed weak field (integration by parts against Lipschitz tests, and the fundamental
lemma of the calculus of variations).

Adapted from the o104 branch `x0377`,
`Submission/Obl/br3_obstacle_plane_certificate_exclusion/WeakGradient.lean` (session x0377's own
code, checked against Mathlib only), renamed into this obligation's namespace.
-/

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Filter Set MeasureTheory
open scoped NNReal Topology

/-- A bounded measurable field is locally integrable on the plane. -/
theorem locallyIntegrable_of_abs_le {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hg : Measurable g) (hbound : ∀ q, |g q| ≤ M) : LocallyIntegrable g :=
  Submission.Lib.BR3ContactJump.locallyIntegrable_of_bounded hg hbound

/-- The weak derivative of a Lipschitz potential agrees with its line derivative a.e. on the
open set of the tests. -/
theorem ae_lineDeriv_eq_of_weak
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Φ g : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) (hg : LocallyIntegrable g) (v : ℝ × ℝ)
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ q, Φ q * fderiv ℝ φ q v) = -(∫ q, g q * φ q)) :
    ∀ᵐ q, q ∈ U → lineDeriv ℝ Φ q v = g q := by
  have hloc := (hΦ.locallyIntegrable_lineDeriv v).sub hg
  have hzero : ∀ᵐ q, q ∈ U → lineDeriv ℝ Φ q v - g q = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn U)
    intro φ hφ hs hsub
    obtain ⟨C, hLip⟩ := hφ.lipschitzWith_of_hasCompactSupport hs (by simp)
    have hibp := hΦ.integral_lineDeriv_mul_eq hLip hs v (μ := volume)
    have hline (q : ℝ × ℝ) : lineDeriv ℝ φ q (-v) = -(fderiv ℝ φ q v) := by
      rw [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
      exact map_neg _ _
    simp_rw [hline, neg_mul, mul_comm (fderiv ℝ φ _ v), integral_neg] at hibp
    have heq : (∫ q, φ q * lineDeriv ℝ Φ q v) = ∫ q, φ q * g q := by
      calc
        _ = ∫ q, lineDeriv ℝ Φ q v * φ q := by congr 1; ext q; ring
        _ = -(∫ q, Φ q * fderiv ℝ φ q v) := hibp
        _ = ∫ q, g q * φ q := by rw [hweak φ (hφ.of_le (by simp)) hs hsub, neg_neg]
        _ = _ := by congr 1; ext q; ring
    have h₁ := (hΦ.locallyIntegrable_lineDeriv v (μ := volume)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hs
    have h₂ := hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hs
    simp only [smul_eq_mul] at h₁ h₂
    change (∫ q, φ q * (lineDeriv ℝ Φ q v - g q)) = 0
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂, heq, sub_self]
  filter_upwards [hzero] with q hq hqU
  exact sub_eq_zero.mp (hq hqU)

/-- The two weak gradient identities hold pointwise almost everywhere on the open set, and
give the derivative in every direction `(-p, 1)`: a characteristic clock (`c j = p`) has no
coefficient there. -/
theorem ae_tangent_derivative {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ D : ℝ × ℝ → ℝ} {a : Fin 4 → (ℝ × ℝ) → ℝ} {c : Fin 4 → ℝ}
    {K : ℝ≥0} {M : ℝ} (hΦ : LipschitzWith K Φ)
    (ha : ∀ j, Measurable (a j)) (hD : Measurable D)
    (habound : ∀ j q, 0 ≤ a j q ∧ a j q ≤ 1)
    (hDbound : ∀ q, 0 ≤ D q ∧ D q ≤ M)
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ q, Φ q * fderiv ℝ φ q (1, 0)) = -(∫ q, (∑ j, a j q) * φ q) ∧
      (∫ q, Φ q * fderiv ℝ φ q (0, 1)) = -(∫ q, ((∑ j, c j * a j q) + D q) * φ q)) :
    ∀ᵐ q, q ∈ U → DifferentiableAt ℝ Φ q ∧
      ∀ p : ℝ, fderiv ℝ Φ q (-p, 1) = (∑ j, (c j - p) * a j q) + D q := by
  have hai (j : Fin 4) : LocallyIntegrable (a j) :=
    locallyIntegrable_of_abs_le (ha j) (fun q => by
      simpa [abs_of_nonneg (habound j q).1] using (habound j q).2)
  have hDi : LocallyIntegrable D := locallyIntegrable_of_abs_le hD
    (fun q => by simpa [abs_of_nonneg (hDbound q).1] using (hDbound q).2)
  have hsum : LocallyIntegrable (fun q => ∑ j, a j q) :=
    locallyIntegrable_finsetSum _ (fun j _ => hai j)
  have hweight : LocallyIntegrable (fun q => (∑ j, c j * a j q) + D q) :=
    (locallyIntegrable_finsetSum _ (fun j _ => (hai j).smul (c j))).add hDi
  have hi := ae_lineDeriv_eq_of_weak hU hΦ hsum (1, 0)
    (fun φ hφ hs hsub => (hweak φ hφ hs hsub).1)
  have hu := ae_lineDeriv_eq_of_weak hU hΦ hweight (0, 1)
    (fun φ hφ hs hsub => (hweak φ hφ hs hsub).2)
  filter_upwards [hΦ.ae_differentiableAt, hi, hu] with q hq hi hu hqU
  refine ⟨hq, fun p => ?_⟩
  have hi' : fderiv ℝ Φ q (1, 0) = ∑ j, a j q := hq.lineDeriv_eq_fderiv (v := (1, 0)) ▸ hi hqU
  have hu' : fderiv ℝ Φ q (0, 1) = (∑ j, c j * a j q) + D q :=
    hq.lineDeriv_eq_fderiv (v := (0, 1)) ▸ hu hqU
  have hv : (-p, (1 : ℝ)) = (-p) • (1, (0 : ℝ)) + (0, (1 : ℝ)) := by ext <;> simp
  rw [hv, map_add, map_smul, hi', hu']
  simp only [smul_eq_mul, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib,
    neg_mul, Finset.sum_neg_distrib]
  ring

end Submission.Obl.br3_weak_contact_tangential_trace_identity
