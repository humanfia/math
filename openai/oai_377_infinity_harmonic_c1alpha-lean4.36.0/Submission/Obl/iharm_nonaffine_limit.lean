import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_normalized_physical_fits
import Submission.Obl.iharm_sheared_fit_transfer
import Submission.Obl.iharm_sheared_fit_compactness
import Submission.Obl.iharm_rescaled_limit_equation
import Submission.Obl.iharm_bad_fit_nonaffine_limit
set_option linter.unusedVariables false

/-!
# `Submission.iharm_nonaffine_limit`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_nonaffine_limit`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_nonaffine_limit/`
belong to this obligation.
-/

theorem Submission.iharm_nonaffine_limit : (∀ (n : ℕ) (a b : ℝ), 0 < a → ∃ C : ℝ, ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ) (z w N N' : EuclideanSpace ℝ (Fin n)) (c c' H H' l : ℝ), 0 < l → l < 1 → 0 < H → ‖N‖ = 1 → ‖N'‖ = 1 → a ≤ c → c ≤ b → a ≤ c' → c' ≤ b → (∀ Z : EuclideanSpace ℝ (Fin n), |inner ℝ N (Z - z)| ≤ H → ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt l * H → |U Z - U z - c * inner ℝ N (Z - z)| ≤ l * H) → (∀ Z : EuclideanSpace ℝ (Fin n), |inner ℝ N' (Z - w)| ≤ H' → ‖Z - w - inner ℝ N' (Z - w) • N'‖ ≤ Real.sqrt l * H' → |U Z - U w - c' * inner ℝ N' (Z - w)| ≤ l * H') → (w = z ∧ H ≤ H' ∧ H' ≤ 2 * H ∨ H' = H ∧ |inner ℝ N (w - z)| ≤ H / 4 ∧ ‖w - z - inner ℝ N (w - z) • N‖ ≤ Real.sqrt l * H / 4) → ‖c • N - c' • N'‖ + ‖N - N'‖ ≤ C * Real.sqrt l ∧ |c - c'| ≤ C * l) → ∀ (m : ℕ) (e : EuclideanSpace ℝ (Fin (m + 1))) (L : ℝ) (U : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin (m + 1))) (r l : ℕ → ℝ), 1 ≤ m → ‖e‖ = 1 → (∀ i, IsInfinityHarmonic (Metric.ball 0 1) (U i)) → (∀ i, U i 0 = 0) → (∀ i (Z : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ), U i (Z + s • e) = U i Z + s) → (∀ i, ∀ Z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8), ∀ W ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8), |U i Z - U i W| ≤ L * ‖Z - W‖) → (∀ i, ‖z i‖ < 3 / 4 ∧ 0 < r i ∧ 0 < l i ∧ ¬(∃ (N : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ), ‖N‖ = 1 ∧ 0 < c ∧ ∀ Z : EuclideanSpace ℝ (Fin (m + 1)), |inner ℝ N (Z - z i)| ≤ r i → ‖Z - z i - inner ℝ N (Z - z i) • N‖ ≤ Real.sqrt (l i) * r i → |U i Z - U i (z i) - c * inner ℝ N (Z - z i)| ≤ l i * r i)) → Filter.Tendsto (fun i => r i / (3 / 4 - ‖z i‖)) Filter.atTop (nhds 0) → Filter.Tendsto l Filter.atTop (nhds 0) → (∀ M : ℝ, 2 ≤ M → ∀ᶠ i in Filter.atTop, ∀ (w : EuclideanSpace ℝ (Fin (m + 1))) (ρ : ℝ), ‖w - z i‖ ≤ M * r i → 0 < ρ → ρ ≤ M * r i → ∃ (N : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ), ‖N‖ = 1 ∧ 0 < c ∧ ∀ Z : EuclideanSpace ℝ (Fin (m + 1)), |inner ℝ N (Z - w)| ≤ ρ → ‖Z - w - inner ℝ N (Z - w) • N‖ ≤ Real.sqrt (32 * l i) * ρ → |U i Z - U i w - c * inner ℝ N (Z - w)| ≤ (32 * l i) * ρ) → ∃ (C0 : ℝ) (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ), Continuous v ∧ (∀ (z : EuclideanSpace ℝ (Fin m) × ℝ) (φ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ≤ 0)) ∧ (∀ (x : EuclideanSpace ℝ (Fin m)) (t R : ℝ), 0 < R → ∃ (p : EuclideanSpace ℝ (Fin m)) (a : ℝ), ∀ (h : EuclideanSpace ℝ (Fin m)) (ℓ : ℝ), |ℓ| ≤ R → ‖h - ℓ • p‖ ≤ R → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * R) ∧ ¬∃ (p : EuclideanSpace ℝ (Fin m)) (q c : ℝ), ∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), v (x, t) = inner ℝ p x + q * t + c := by
  intro _comparison m e L U z r l hm he hU hU0 hinc hlip hbad hrel hl hgood
  have hz : ∀ i, ‖z i‖ < 3 / 4 := fun i => (hbad i).1
  have hr : ∀ i, 0 < r i := fun i => (hbad i).2.1
  have hlpos : ∀ i, 0 < l i := fun i => (hbad i).2.2.1
  obtain ⟨Q, c, v, hcpos, hcbound, hQ, hscale, hvzero, hvcont, hphysical⟩ :=
    Submission.iharm_normalized_physical_fits m e L U z r l hm he
      (fun i => (hU i).1) hinc hlip hz hr hlpos hrel hl hgood
  have hclower : ∀ᶠ i in Filter.atTop, 1 / 2 ≤ c i :=
    hcbound.mono (fun _ hi => hi.1)
  have hcupper : ∀ᶠ i in Filter.atTop, c i ≤ L + 1 :=
    hcbound.mono (fun _ hi => hi.2)
  have hsheared := Submission.iharm_sheared_fit_transfer m U z r l c Q v
    hr hlpos hl hclower hQ hscale hphysical
  obtain ⟨s, g, hs, hconv, hgcont, hgzero, hgfit⟩ :=
    Submission.iharm_sheared_fit_compactness m v hvzero hvcont hsheared
  have hgpde := Submission.iharm_rescaled_limit_equation m U z r l c Q v s g
    hU hz hr hlpos hcpos hrel hl hQ hscale hs hconv hgcont
  have hgnonaffine := Submission.iharm_bad_fit_nonaffine_limit m U z r l c Q v s g
    (L + 1) hr hlpos hcpos hcupper hl hQ hscale
    (fun i => (hbad i).2.2.2) hs hconv hgzero
  exact ⟨256, g, hgcont, hgpde, hgfit, hgnonaffine⟩
