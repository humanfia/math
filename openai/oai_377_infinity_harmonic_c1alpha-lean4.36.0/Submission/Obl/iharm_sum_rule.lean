import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_sum_regularization
import Submission.Obl.iharm_semiconvex_jensen
import Submission.Obl.iharm_semiconvex_contact_jets
import Submission.Obl.iharm_sum_rule.BilinearTests
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# `Submission.iharm_sum_rule`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_sum_rule`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_sum_rule/`
belong to this obligation.
-/

namespace Submission.Obl.iharm_sum_rule

/-- Continuous evaluation of a convergent sequence of bilinear forms on
    a convergent sequence of directions preserves nonnegativity. -/
private theorem nonneg_bilinear_limit
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {B₀ : E →L[ℝ] E →L[ℝ] ℝ}
    {v : ℕ → E} {v₀ : E}
    (hB : Filter.Tendsto B Filter.atTop (nhds B₀))
    (hv : Filter.Tendsto v Filter.atTop (nhds v₀))
    (h : ∀ n, 0 ≤ B n (v n) (v n)) : 0 ≤ B₀ v₀ v₀ := by
  have hc : Continuous (fun t : (E →L[ℝ] E →L[ℝ] ℝ) × E => t.1 t.2 t.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  exact ge_of_tendsto (hc.continuousAt.tendsto.comp (hB.prodMk_nhds hv))
    (Filter.Eventually.of_forall h)

end Submission.Obl.iharm_sum_rule

theorem Submission.iharm_sum_rule : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ) (U : Fin N → Set V) (g : Fin N → V → ℝ) (ξ : Fin N → (V →L[ℝ] ℝ) → V) (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V) (c : Fin N → ℝ), (∀ j, IsOpen (U j)) → (∀ j, ContinuousOn (g j) (U j)) → (∀ j, Continuous (ξ j)) → (∀ j, ∀ z ∈ U j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g j z → (∀ᶠ y in nhds z, g j y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ j (fderiv ℝ φ z)) (ξ j (fderiv ℝ φ z))) → (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh → (∀ᶠ z in nhds zh, Finset.univ.sum (fun j => g j (z j)) - Ψ z ≤ Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) → 0 ≤ fderiv ℝ (fderiv ℝ Ψ) zh (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) := by
  classical
  intro V _ _ _ N U g ξ Ψ zh c hU hg hξ hsub hzh hΨ hmax
  obtain ⟨W, f, Φ, z, hp, hH, hreg⟩ :=
    Submission.iharm_sum_regularization V N U g ξ Ψ zh hU hg hsub hzh hΨ hmax
  have hnonneg : ∀ k, 0 ≤ fderiv ℝ (fderiv ℝ (Φ k)) (z k)
      (fun j => c j • ξ j
        (fderiv ℝ (fun y => Φ k (Function.update (z k) j y)) (z k j)))
      (fun j => c j • ξ j
        (fderiv ℝ (fun y => Φ k (Function.update (z k) j y)) (z k j))) := by
    intro k
    obtain ⟨hW, hf, hconv, hsubf, hz, hΦ, hmaxf⟩ := hreg k
    obtain ⟨x, p, A, B, hp', hB, hjet⟩ :=
      Submission.iharm_semiconvex_contact_jets Submission.iharm_semiconvex_jensen
        V N (W k) (f k) (Φ k) (z k)
        hW hf hconv hz hΦ hmaxf
    have hBn : ∀ n, 0 ≤ B n (fun j => c j • ξ j (p n j))
        (fun j => c j • ξ j (p n j)) := by
      intro n
      obtain ⟨hx, hupper, hblock⟩ := hjet n
      have hA : ∀ j, 0 ≤ A n j (ξ j (p n j)) (ξ j (p n j)) := by
        intro j
        exact Submission.Obl.iharm_sum_rule.directional_nonneg_of_bilinear_upper
          (hsubf j) (hx j) (hupper j)
      have hsum : 0 ≤ Finset.univ.sum
          (fun j => A n j (c j • ξ j (p n j)) (c j • ξ j (p n j))) := by
        apply Finset.sum_nonneg
        intro j _
        calc
          0 ≤ (c j) ^ 2 * A n j (ξ j (p n j)) (ξ j (p n j)) :=
            mul_nonneg (sq_nonneg (c j)) (hA j)
          _ = A n j (c j • ξ j (p n j)) (c j • ξ j (p n j)) := by
            simp only [map_smul, smul_apply, smul_eq_mul]
            ring
      exact hsum.trans (hblock (fun j => c j • ξ j (p n j)))
    apply Submission.Obl.iharm_sum_rule.nonneg_bilinear_limit hB _ hBn
    exact tendsto_pi_nhds.mpr fun j =>
      tendsto_const_nhds.smul ((hξ j).continuousAt.tendsto.comp (hp' j))
  apply Submission.Obl.iharm_sum_rule.nonneg_bilinear_limit hH _ hnonneg
  exact tendsto_pi_nhds.mpr fun j =>
    tendsto_const_nhds.smul ((hξ j).continuousAt.tendsto.comp (hp j))
