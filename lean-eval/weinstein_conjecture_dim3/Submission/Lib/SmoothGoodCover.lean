import Submission.Lib.ModTwoCech
import Submission.Lib.SmoothGoodCover.ConvexDistance

-- Adapted from: here:o026

/-! # Finite good refinements of smooth manifold covers -/

open Function Set Filter Metric Topology
open scoped Manifold ContDiff
open Submission.Lib.ModTwoCech

namespace Submission.Lib.SmoothGoodCover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]

private noncomputable def chart (x : M) : PartialHomeomorph M E where
  toPartialEquiv := extChartAt I x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
  (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) e x))

include he hi in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- In the preferred chart, the embedding has injective ordinary derivative. -/
private theorem immersion_in_chart (x : M) :
    ContDiffAt ℝ 2 (e ∘ (chart I x).symm) (chart I x x) ∧
    Injective (fderiv ℝ (e ∘ (chart I x).symm) (chart I x x)) := by
  have h := (contMDiffAt_iff.mp (he x)).2
  rw [I.range_eq_univ, contDiffWithinAt_univ, extChartAt_model_space_eq_id] at h
  have hm := ((he x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at hm
  have hf := hm.fderiv
  rw [writtenInExtChartAt, extChartAt_model_space_eq_id] at hf
  have eq : fderiv ℝ (e ∘ (chart I x).symm) (chart I x x) = _ := hf
  refine ⟨h.of_le (by norm_cast), ?_⟩
  rw [eq]
  exact (tangentSpaceCastModel 𝓘(ℝ,F) (e x)).injective.comp
    ((hi x).comp (tangentSpaceCastModel I x).symm.injective)

include he hi in
omit [IsManifold I ∞ M] in
/-- The same coordinate domain works for all small extrinsic balls with nearby centers. -/
private theorem convex_chart_neighborhood (x : M) :
    ∃ (W : Set M) (B : Set E), IsOpen W ∧ x ∈ W ∧ W ⊆ (chart I x).source ∧
      MapsTo (chart I x) W B ∧ B ⊆ (chart I x).target ∧
      ∀ p ∈ W, ∀ r > 0, Convex ℝ {u | u ∈ B ∧ e ((chart I x).symm u) ∈ ball (e p) r} := by
  let φ := chart I x
  let g := e ∘ φ.symm
  obtain ⟨hg, hgi⟩ := immersion_in_chart I he hi x
  obtain ⟨r, hr, s, hs, hc⟩ := exists_convex_distance_sq hg hgi
  obtain ⟨t, ht, ht'⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := I) x)
  let B := ball (φ x) (min r t)
  have Bt : B ⊆ φ.target := (ball_subset_ball (min_le_right r t)).trans ht'
  let W := φ.source ∩ φ ⁻¹' B ∩ e ⁻¹' ball (g (φ x)) s
  have hx : x ∈ φ.source := mem_extChartAt_source x
  refine ⟨W, B, (isOpen_extChartAt_preimage' (I := I) x isOpen_ball).inter
    (isOpen_ball.preimage he.continuous), ⟨⟨hx, mem_ball_self (lt_min hr ht)⟩, ?_⟩,
    fun _ h => h.1.1, fun _ h => h.1.2, Bt, fun p hp d hd => ?_⟩
  · simpa [g, φ.left_inv hx] using mem_ball_self (x := e x) hs
  have hconv := (hc (e p) hp.2).subset (ball_subset_ball (min_le_left r t)) (convex_ball _ _)
  have hset : {u | u ∈ B ∧ e (φ.symm u) ∈ ball (e p) d} =
      {u | u ∈ B ∧ ‖g u - e p‖ ^ 2 < d ^ 2} := by
    ext u
    simp only [mem_ofPred_eq, mem_ball, dist_eq_norm]
    exact and_congr_right' (sq_lt_sq₀ (norm_nonneg _) hd.le).symm
  rw [hset]
  exact hconv.convex_lt _

include I in
/-- Every finite open cover of a compact Hausdorff boundaryless smooth real manifold
admits a finite good open refinement. The patches are small extrinsic balls of a
smooth Euclidean embedding. -/
theorem exists_good_refinement [CompactSpace M] [T2Space M] (U : Cover M) :
    ∃ (V : Cover M) (r : Fin V.size → Fin U.size),
      (∀ i, V.patch i ⊆ U.patch (r i)) ∧ V.IsGood := by
  classical
  obtain ⟨N, e, he, hemb, hi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let : MetricSpace M := hemb.isEmbedding.comapMetricSpace e
  choose W B hWo hxW hsrc hmap htar hconv using convex_chart_neighborhood I he hi
  choose a ha using U.cover
  let D (x : M) := W x ∩ U.patch (a x)
  have hDo (x : M) : IsOpen (D x) := (hWo x).inter (U.isOpen_patch _)
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ hDo
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x, ha x⟩)
  choose c hc using fun x => hcover x (mem_univ x)
  let ε := δ / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  let V (x : M) := ball x ε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hε⟩)
  let l := (Fintype.equivFin t).symm
  let p (i : Fin (Fintype.card t)) : M := l i
  have hp (x : M) : ∃ i, x ∈ V (p i) := by
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨l.symm ⟨y, hy⟩, by simpa [p] using hx⟩
  let V' : Cover M := ⟨_, fun i => V (p i), fun _ => isOpen_ball, hp⟩
  have hle : ε ≤ δ := by dsimp [ε]; linarith
  refine ⟨V', fun i => a (c (p i)), fun i x hx => (hc _ (ball_subset_ball hle hx)).2, ?_⟩
  intro s hs hne
  obtain ⟨z, hz⟩ := hne
  let S := ⋂ i ∈ s, V'.patch i
  let x := c z
  let φ := chart I x
  have hcent (i : Fin V'.size) (his : i ∈ s) : dist (p i) z < ε :=
    (dist_comm z (p i)) ▸ mem_ball.mp (mem_iInter₂.mp hz i his)
  have cp (i : Fin V'.size) (his : i ∈ s) : p i ∈ W x :=
    (hc z (mem_ball.mpr ((hcent i his).trans_le hle))).1
  have hSW : S ⊆ W x := by
    obtain ⟨i, his⟩ := hs
    intro y hy
    have hyi : dist y (p i) < ε := mem_iInter₂.mp hy i his
    apply (hc z ?_).1
    apply mem_ball.mpr
    dsimp [ε] at hyi
    have hi' := hcent i his
    dsimp [ε] at hi'
    linarith [dist_triangle y (p i) z]
  let T := ⋂ i ∈ s, {u | u ∈ B x ∧ e (φ.symm u) ∈ ball (e (p i)) ε}
  have hT : Convex ℝ T := convex_iInter₂ fun i his => hconv x (p i) (cp i his) ε hε
  have hST : φ '' S = T := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      apply mem_iInter₂.mpr
      intro i his
      refine ⟨hmap x (hSW hy), ?_⟩
      rw [φ.left_inv (hsrc x (hSW hy))]
      exact mem_iInter₂.mp hy i his
    · intro u hu
      obtain ⟨i, his⟩ := hs
      have huB := (mem_iInter₂.mp hu i his).1
      exact ⟨φ.symm u, mem_iInter₂.mpr (fun j hjs => (mem_iInter₂.mp hu j hjs).2),
        φ.right_inv (htar x huB)⟩
  let h := φ.homeomorphOfImageSubsetSource (hSW.trans (hsrc x)) hST
  exact h.contractibleSpace_iff.mpr (hT.contractibleSpace (hST ▸ Nonempty.image _ ⟨z, hz⟩))

end Submission.Lib.SmoothGoodCover
