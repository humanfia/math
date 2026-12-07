import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.PathClosing

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private theorem squared_myers_bound {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (h : L ≤ Real.pi / Real.sqrt r) : r * L ^ 2 ≤ Real.pi ^ 2 := by
  have hm := (le_div_iff₀ (Real.sqrt_pos.2 hr)).mp h
  have hs := (sq_le_sq₀ (mul_nonneg hL (Real.sqrt_nonneg r)) Real.pi_pos.le).mpr hm
  simpa only [mul_pow, Real.sq_sqrt hr.le, mul_comm] using hs

/-- Static closing with the same curve regularity in the existence and comparison
inputs. Only one derivative is used by the path analysis. -/
theorem scalar_close_of_minimizing_paths_of_regularity
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (g : RiemannianMetric (TangentSpace I : M → Type _)),
      Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) →
      ∀ S : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) 1 S →
      ∀ Lower : ℝ → M → Prop,
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
        ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
          ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n γ (Icc 0 1) ∧
          pathELength I γ 0 1 = riemannianEDist I x y) →
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
        ∀ (γ : ℝ → M) (a b r : ℝ), a < b → 0 < r →
          ContMDiffOn (modelWithCornersSelf ℝ ℝ) I n γ (Icc a b) →
          pathELength I γ a b = riemannianEDist I (γ a) (γ b) →
          (∀ s ∈ Icc a b, Lower r (γ s)) →
          (pathELength I γ a b).toReal ≤ Real.pi / Real.sqrt r) →
      ∀ x₀ : M, 0 < S x₀ →
        (∀ x : M, (1 - θ) * S x₀ ≤ S x → Lower (κ * S x₀) x) →
        (∀ x (v : TangentSpace I x), g.inner x v v = 1 →
          (mvfderiv I S x v) ^ 2 ≤ η ^ 2 * S x₀ ^ 3) →
        ∀ y : M, (1 - θ) * S x₀ ≤ S y := by
  obtain ⟨η, hη, hclose⟩ := scalar_close_of_initial_length_bound (I := I) (M := M) hκ hθ (sq_nonneg Real.pi)
  refine ⟨η, hη, ?_⟩
  intro g hg S hS Lower hmin hmy x₀ hA hlower hgrad
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  apply hclose g hg S hS x₀ hA ?_ hgrad
  intro y
  obtain ⟨γ, hγ0, hγ1, hγ, hγmin⟩ := hmin x₀ y
  have hmin' : pathELength I γ 0 1 = riemannianEDist I (γ 0) (γ 1) := by
    simpa only [hγ0, hγ1] using hγmin
  have hγC1 := hγ.of_le hn
  refine ⟨γ, hγ0, hγ1, hγC1, ?_⟩
  intro t ht hregion
  have hsub := hγ.mono (Icc_subset_Icc le_rfl ht.2)
  have hsegment := initial_length_eq_distance_of_minimizing ⟨ht.1.le, ht.2⟩ hγC1
    (pathELength_ne_top_of_contMDiffOn zero_le_one hγC1) hmin'
  have hr : 0 < κ * S x₀ := mul_pos hκ hA
  exact squared_myers_bound hr ENNReal.toReal_nonneg
    (hmy γ 0 t (κ * S x₀) ht.1 hr hsub hsegment
      (fun s hs => hlower (γ s) (hregion s hs)))

/-- The static closing argument with minimizing `C¹` curves and Myers' bound. -/
theorem scalar_close_of_minimizing_paths
    {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (g : RiemannianMetric (TangentSpace I : M → Type _)),
      Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) →
      ∀ S : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) 1 S →
      ∀ Lower : ℝ → M → Prop,
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
        ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
          ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc 0 1) ∧
          pathELength I γ 0 1 = riemannianEDist I x y) →
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
        ∀ (γ : ℝ → M) (a b r : ℝ), a < b → 0 < r →
          ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b) →
          pathELength I γ a b = riemannianEDist I (γ a) (γ b) →
          (∀ s ∈ Icc a b, Lower r (γ s)) →
          (pathELength I γ a b).toReal ≤ Real.pi / Real.sqrt r) →
      ∀ x₀ : M, 0 < S x₀ →
        (∀ x : M, (1 - θ) * S x₀ ≤ S x → Lower (κ * S x₀) x) →
        (∀ x (v : TangentSpace I x), g.inner x v v = 1 →
          (mvfderiv I S x v) ^ 2 ≤ η ^ 2 * S x₀ ^ 3) →
        ∀ y : M, (1 - θ) * S x₀ ≤ S y :=
  scalar_close_of_minimizing_paths_of_regularity (I := I) (M := M) (n := 1) le_rfl hκ hθ

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
