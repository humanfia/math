import Mathlib
import ChallengeDeps
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Local
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Reduction
set_option linter.unusedVariables false

/-!
# `Submission.br3_obstacle_inward_rate_tuple_selection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_obstacle_inward_rate_tuple_selection/`
belong to this obligation.
-/

theorem Submission.br3_obstacle_inward_rate_tuple_selection : ∀ (γ β m L : ℝ) (c : Fin 4 → ℝ) (W : Set (ℝ × ℝ)) (K : NNReal) (a : Fin 4 → (ℝ × ℝ) → ℝ) (D Φ : (ℝ × ℝ) → ℝ) (b S : ℝ → ℝ), L = 1+m → c = ![0,1,m,L] → W = {q | q.2 ∈ Set.Ioo (0:ℝ) 1} → 0 < γ → 0 < m → (LipschitzWith K Φ ∧ LipschitzWith K b ∧ LipschitzWith K S) → (∀ j, Measurable (a j)) → Measurable D → (∃ M : ℝ, ∀ q, (∀ j, 0 ≤ a j q ∧ a j q ≤ 1) ∧ 0 ≤ D q ∧ D q ≤ M) → (∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∫ q, Φ q*(fderiv ℝ φ q) (1,0)) = -(∫ q, (∑ j, a j q)*φ q)) → (∀ u ∈ Set.Ioo (0:ℝ) 1, 0 ≤ b u ∧ b u+L*u ≤ L) → (∀ q ∈ W, 0 ≤ q.1 → q.1+L*q.2 ≤ L → 2*q.1+(1-γ)*m*q.2+2*S q.2-β*q.2 ≤ Φ q) → (∀ u ∈ Set.Ioo (0:ℝ) 1, Φ (b u,u) = 2*b u+(1-γ)*m*u+2*S u-β*u) → (∀ᵐ q ∂MeasureTheory.volume.restrict W, 0 < q.1 → q.1+L*q.2 < L → (fun (s : ℝ) (r : Fin 4 → ℝ) => (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧ ((0 < r 0 → r 3 < 1 → 1+s ≤ ((∑ j, c j*r j)-m)-L/2*((∑ j, r j)-2)) ∧ (0 < r 0 → 1+s ≤ ((∑ j, c j*r j)-m)+L*(1-r 3)) ∧ (r 3 < 1 → 1+s ≤ ((∑ j, c j*r j)-m)-L*((∑ j, r j)-2)+L*r 0) ∧ (0 < r 0 → r 3 < 1 → ∀ v : ℝ, 0 ≤ v → v ≤ L/2 → 1+s ≤ ((∑ j, c j*r j)-m)-v*((∑ j, r j)-2)+(L-v)*(1-r 3)))) (deriv S q.2) (fun j => a j q)) → (∀ l : ℝ, 0 < l → l < min 1 m → ∀ u ∈ Set.Ioo (0:ℝ) 1, ∃ e : ℝ, 0 < e ∧ e < u ∧ ∀ᵐ h ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) e), γ*l*h ≤ ∫ i in Set.Icc (b u) (b u+l*h), a 0 (i,u-h)) → ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1), ∀ (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ), (∀ k : Fin 2, (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) D (b u) u (-deriv b u) (d k) k ∧ ∀ j : Fin 4, c j ≠ -deriv b u → (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) (a j) (b u) u (-deriv b u) (A k j) k) → 0 ≤ -deriv b u → -deriv b u ≤ L → ∃ (r : Fin 3 → Fin 4 → ℝ) (δ : Fin 3 → ℝ), (∀ k, (fun (s : ℝ) (r : Fin 4 → ℝ) => (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧ ((0 < r 0 → r 3 < 1 → 1+s ≤ ((∑ j, c j*r j)-m)-L/2*((∑ j, r j)-2)) ∧ (0 < r 0 → 1+s ≤ ((∑ j, c j*r j)-m)+L*(1-r 3)) ∧ (r 3 < 1 → 1+s ≤ ((∑ j, c j*r j)-m)-L*((∑ j, r j)-2)+L*r 0) ∧ (0 < r 0 → r 3 < 1 → ∀ v : ℝ, 0 ≤ v → v ≤ L/2 → 1+s ≤ ((∑ j, c j*r j)-m)-v*((∑ j, r j)-2)+(L-v)*(1-r 3)))) (deriv S u) (r k) ∧ 0 ≤ δ k) ∧ (0 < -deriv b u → (∑ j, r 0 j)-2 ≤ 0 ∧ γ ≤ r 0 0 ∧ δ 0 = d 0 ∧ ∀ j, c j ≠ -deriv b u → r 0 j = A 0 j) ∧ (-deriv b u < L → 0 ≤ (∑ j, r 1 j)-2 ∧ δ 1 = d 1 ∧ ∀ j, c j ≠ -deriv b u → r 1 j = A 1 j) ∧ (-deriv b u = 0 → γ ≤ r 2 0 ∧ δ 2 = d 1 ∧ ∀ j, c j ≠ -deriv b u → r 2 j = A 1 j) := by
  intro γ β m L c W K a D Φ b S hL hc hW hγ hm hLip ha hD hbound hweak hb_range hobst hcontact
    hlaw hwedge
  obtain ⟨hΦ, hb, hS⟩ := hLip
  obtain ⟨M, hM⟩ := hbound
  have hcap : ∀ q j, 0 ≤ a j q ∧ a j q ≤ 1 := fun q j => (hM q).1 j
  have hregions : Submission.Obl.br3_obstacle_inward_rate_tuple_selection.LocalRegions
      γ L c a D b S :=
    Submission.Obl.br3_obstacle_inward_rate_tuple_selection.localRegions_holds
      hL hc hW hm hΦ hb hS ha hD hM hweak hb_range hobst hcontact hwedge
  have hlaw' := Submission.Obl.br3_obstacle_inward_rate_tuple_selection.ae_rateLaw_lawDomain
    c m L a S hW hlaw
  exact Submission.Obl.br3_obstacle_inward_rate_tuple_selection.selection_of_localRegions
    γ m L c a D b S (by linarith) (by rw [hc]; rfl) hcap hlaw' hregions
