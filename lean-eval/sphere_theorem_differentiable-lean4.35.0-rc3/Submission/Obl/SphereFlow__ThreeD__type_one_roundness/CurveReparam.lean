import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- Move a curve to the unit interval without changing its endpoints, regularity,
or the lengths of corresponding initial segments. -/
theorem exists_unit_interval_reparam
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n γ (Icc a b)) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ 1 = γ b ∧
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n δ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        pathELength I δ 0 t = pathELength I γ a (AffineMap.lineMap a b t) := by
  let η : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.lineMap a b
  have hη0 : η 0 = a := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  have hη1 : η 1 = b := by simp [η, ContinuousAffineMap.coe_lineMap_eq]
  have hηmono : Monotone η := by
    simpa only [η, ContinuousAffineMap.coe_lineMap_eq] using AffineMap.lineMap_mono hab
  have hηmap : MapsTo η (Icc (0 : ℝ) 1) (Icc a b) := by
    intro t ht
    exact ⟨by simpa only [hη0] using hηmono ht.1,
      by simpa only [hη1] using hηmono ht.2⟩
  have hδ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n (γ ∘ η) (Icc 0 1) :=
    hγ.comp (by rw [contMDiffOn_iff_contDiffOn]; exact η.contDiff.contDiffOn) hηmap
  refine ⟨γ ∘ η, by simp [hη0], by simp [hη1], hδ, ?_⟩
  intro t ht
  have hsub : Icc (η 0) (η t) ⊆ Icc a b := by
    rw [hη0]
    exact Icc_subset_Icc le_rfl (hηmap ht).2
  have hlen := pathELength_comp_of_monotoneOn (I := I) ht.1 (hηmono.monotoneOn _)
    η.differentiableOn ((hγ.of_le hn).mdifferentiableOn one_ne_zero |>.mono hsub)
  simpa only [hη0, η, ContinuousAffineMap.coe_lineMap_eq] using hlen

/-- A minimizing curve on any compact interval supplies one on the unit interval. -/
theorem exists_unit_interval_minimizer
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n γ (Icc a b))
    (hmin : pathELength I γ a b = riemannianEDist I (γ a) (γ b)) :
    ∃ δ : ℝ → M, δ 0 = γ a ∧ δ 1 = γ b ∧
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n δ (Icc 0 1) ∧
      pathELength I δ 0 1 = riemannianEDist I (γ a) (γ b) := by
  obtain ⟨δ, hδ0, hδ1, hδ, hlen⟩ := exists_unit_interval_reparam hn hab hγ
  refine ⟨δ, hδ0, hδ1, hδ, ?_⟩
  simpa only [AffineMap.lineMap_apply_one, hmin] using hlen 1 ⟨zero_le_one, le_rfl⟩

/-- Minimizing against all `C¹` competitors is equivalent to realizing the
Riemannian distance. The competitors may always be taken on the unit interval. -/
theorem pathELength_eq_distance_iff_minimal
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b)) :
    pathELength I γ a b = riemannianEDist I (γ a) (γ b) ↔
      ∀ δ : ℝ → M, δ 0 = γ a → δ 1 = γ b →
        ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 δ (Icc 0 1) →
        pathELength I γ a b ≤ pathELength I δ 0 1 := by
  constructor
  · intro hmin δ hδ0 hδ1 hδ
    rw [hmin]
    exact riemannianEDist_le_pathELength hδ hδ0 hδ1 zero_le_one
  · intro hmin
    apply le_antisymm _ (riemannianEDist_le_pathELength hγ rfl rfl hab)
    apply le_of_forall_gt
    intro r hr
    obtain ⟨δ, hδ0, hδ1, hδ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
    exact (hmin δ hδ0 hδ1 hδ).trans_lt hlen

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
