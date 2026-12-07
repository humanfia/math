import Mathlib
open Filter Topology Metric
open scoped NNReal
namespace Submission.Obl.Root
lemma isCompact_lipschitz_at_zero {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [ProperSpace Y] (K : ℝ≥0) (B : ℝ) :
    IsCompact {f : C(X, Y) | LipschitzWith K f ∧ ‖f 0‖ ≤ B} := by
  let S : Set C(X, Y) := {f | LipschitzWith K f ∧ ‖f 0‖ ≤ B}
  let T : Set (X → Y) := {f | LipschitzWith K f ∧ ‖f 0‖ ≤ B}
  have he : ContinuousMap.toFun '' S = T := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f, hf.1.continuous⟩, hf, rfl⟩
  have hTclosed : IsClosed T :=
    (isClosed_setOfPred_lipschitzWith K).inter
      (isClosed_le ((continuous_apply (0 : X)).norm) continuous_const)
  have hTcompact : IsCompact T := by
    apply (isCompact_univ_pi (fun x : X => isCompact_closedBall (0 : Y) (K * ‖x‖ + B))).of_isClosed_subset hTclosed
    intro f hf x _
    change dist (f x) 0 ≤ K * ‖x‖ + B
    rw [dist_zero_right]
    calc
      ‖f x‖ ≤ ‖f x - f 0‖ + ‖f 0‖ := by simpa only [add_comm] using norm_le_insert' (f x) (f 0)
      _ ≤ K * ‖x‖ + B := add_le_add (by simpa [dist_eq_norm] using hf.1.dist_le_mul x 0) hf.2
  apply ArzelaAscoli.isCompact_of_equicontinuous S (he.symm ▸ hTcompact)
  apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => K * t)
    (by simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).const_mul (K : ℝ)))
  exact fun x y f => f.property.1.dist_le_mul x y

lemma exists_locallyUniform_subseq_of_lipschitz {m : ℕ}
    {F : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} {B : ℝ} (hF : ∀ n, LipschitzWith K (F n)) (hB : ∀ n, ‖F n 0‖ ≤ B) :
    ∃ G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      LipschitzWith K G ∧ ‖G 0‖ ≤ B ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformly (fun n => F (σ n)) G atTop := by
  let Fn : ℕ → C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m)) :=
    fun n => ⟨F n, (hF n).continuous⟩
  obtain ⟨G, hG, σ, hσ, hlim⟩ :=
    (isCompact_lipschitz_at_zero (X := EuclideanSpace ℝ (Fin m)) K B).isSeqCompact
      (fun n => show LipschitzWith K (Fn n) ∧ ‖Fn n 0‖ ≤ B from ⟨hF n, hB n⟩)
  exact ⟨G, hG.1, hG.2, σ, hσ, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hlim⟩
end Submission.Obl.Root
