import Mathlib
import ChallengeDeps
import Submission.Obl.br3_weak_contact_tangential_trace_identity.Trace
import Submission.Obl.br3_weak_contact_tangential_trace_identity.Coordinates
import Submission.Obl.br3_weak_contact_tangential_trace_identity.TraceRectangles
import Submission.Obl.br3_weak_contact_tangential_trace_identity.ContactDerivative
import Submission.Obl.br3_weak_contact_tangential_trace_identity.TangentChart
import Submission.Obl.br3_weak_contact_tangential_trace_identity.ThinRectangle
import Submission.Obl.br3_weak_contact_tangential_trace_identity.WeakGradient
import Submission.Obl.br3_weak_contact_tangential_trace_identity.TraceIdentity
set_option linter.unusedVariables false

/-!
# `Submission.br3_weak_contact_tangential_trace_identity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_weak_contact_tangential_trace_identity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_weak_contact_tangential_trace_identity/`
belong to this obligation.
-/

open Filter Set MeasureTheory
open scoped Topology NNReal
open Submission.Obl.br3_weak_contact_tangential_trace_identity

theorem Submission.br3_weak_contact_tangential_trace_identity : ∀ (γ β m : ℝ) (c : Fin 4 → ℝ) (W : Set (ℝ × ℝ)) (K : NNReal) (a : Fin 4 → (ℝ × ℝ) → ℝ) (D Φ : (ℝ × ℝ) → ℝ) (b S : ℝ → ℝ), W = {q | q.2 ∈ Set.Ioo (0:ℝ) 1} → (LipschitzWith K Φ ∧ LipschitzWith K b ∧ LipschitzWith K S) → (∀ j, Measurable (a j)) → Measurable D → (∃ M : ℝ, ∀ q, (∀ j, 0 ≤ a j q ∧ a j q ≤ 1) ∧ 0 ≤ D q ∧ D q ≤ M) → (∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q, Φ q*(fderiv ℝ φ q) (1,0)) = -(∫ q, (∑ j, a j q)*φ q) ∧ (∫ q, Φ q*(fderiv ℝ φ q) (0,1)) = -(∫ q, ((∑ j, c j*a j q)+D q)*φ q)) → (∀ u ∈ Set.Ioo (0:ℝ) 1, Φ (b u,u) = 2*b u+(1-γ)*m*u+2*S u-β*u) → ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1), ∀ (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ), (∀ k : Fin 2, (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) D (b u) u (-deriv b u) (d k) k ∧ ∀ j : Fin 4, c j ≠ -deriv b u → (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) (a j) (b u) u (-deriv b u) (A k j) k) → ∀ k : Fin 2, (∑ j, (c j-(-deriv b u))*A k j)+d k = 2*deriv b u+(1-γ)*m+2*deriv S u-β := by
  rintro γ β m c W K a D Φ b S rfl ⟨hΦ, hb, hS⟩ ha hD ⟨M, hbound⟩ hweak hcontact
  have habound (j : Fin 4) (q : ℝ × ℝ) : 0 ≤ a j q ∧ a j q ≤ 1 := (hbound q).1 j
  have hDbound (q : ℝ × ℝ) : 0 ≤ D q ∧ D q ≤ M := (hbound q).2
  have haAbs (j : Fin 4) : ∃ N : ℝ, ∀ q, |a j q| ≤ N := by
    refine ⟨1, fun q => ?_⟩
    simpa only [abs_of_nonneg (habound j q).1] using (habound j q).2
  have hDAbs : ∃ N : ℝ, ∀ q, |D q| ≤ N := by
    refine ⟨M, fun q => ?_⟩
    simpa only [abs_of_nonneg (hDbound q).1] using (hDbound q).2
  have hopen : IsOpen {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage continuous_snd
  have hgradient := ae_tangent_derivative hopen hΦ ha hD habound hDbound hweak
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hb.ae_differentiableAt, ae_restrict_of_ae hS.ae_differentiableAt]
    with u hu hbu hSu
  intro A d htr k
  let p : ℝ := -deriv b u
  let g : (ℝ × ℝ) → ℝ := fun q => (∑ j, (c j - p) * a j q) + D q
  let G : ℝ := (∑ j, (c j - p) * A k j) + d k
  have hat (j : Fin 4) (hw : c j - p ≠ 0) :
      HasSideTrace (a j) (b u, u) p (A k j) k := by
    apply (htr k).2 j
    intro hc
    exact hw (sub_eq_zero.mpr hc)
  have htrace : HasSideTrace g (b u, u) p G k :=
    hasSideTrace_weighted_sum ha hD haAbs hDAbs (fun j => c j - p) (A k) (d k)
      hat (htr k).1
  have hgm : Measurable g := by
    dsimp only [g]
    fun_prop
  have hgb : ∀ q, |g q| ≤ (∑ j, |c j - p|) + M := by
    intro q
    have hsum : |∑ j, (c j - p) * a j q| ≤ ∑ j, |c j - p| := by
      calc
        _ ≤ ∑ j, |(c j - p) * a j q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |c j - p| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_of_nonneg (habound j q).1]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (habound j q).2 (abs_nonneg (c j - p))
    exact (abs_add_le _ _).trans (add_le_add hsum (by
      simpa only [abs_of_nonneg (hDbound q).1] using (hDbound q).2))
  have hgrad : ∀ᵐ q : ℝ × ℝ, q.2 ∈ Ioo (0 : ℝ) 1 →
      DifferentiableAt ℝ Φ q ∧ fderiv ℝ Φ q (-p, 1) = g q := by
    filter_upwards [hgradient] with q hq hqU
    exact ⟨(hq hqU).1, (hq hqU).2 p⟩
  have hline : HasLineDerivAt ℝ Φ
      (2 * deriv b u + (1 - γ) * m + 2 * deriv S u - β) (b u, u) (-p, 1) := by
    simpa only [p, neg_neg] using contact_hasLineDerivAt hΦ hu hbu hSu hcontact
  exact sideTrace_eq_lineDeriv hΦ hgm hgb hu hgrad hline htrace
