import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CumulativeClosing

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [IsManifold I 1 M] in
/-- Every initial segment of a finite distance-realizing curve realizes the distance. -/
theorem initial_length_eq_distance_of_minimizing
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b))
    (hfinite : pathELength I γ a b ≠ ⊤)
    (hmin : pathELength I γ a b = riemannianEDist I (γ a) (γ b)) :
    pathELength I γ a t = riemannianEDist I (γ a) (γ t) := by
  have hleft := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) rfl rfl ht.1
  have hright := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl rfl ht.2
  refine le_antisymm ?_ hleft
  apply ENNReal.le_of_add_le_add_right
    (ne_top_of_le_ne_top hfinite (pathELength_mono ht.1 le_rfl))
  calc
    pathELength I γ a t + pathELength I γ t b = pathELength I γ a b :=
      pathELength_add ht.1 ht.2
    _ = riemannianEDist I (γ a) (γ b) := hmin
    _ ≤ riemannianEDist I (γ a) (γ t) + riemannianEDist I (γ t) (γ b) :=
      riemannianEDist_triangle
    _ ≤ riemannianEDist I (γ a) (γ t) + pathELength I γ t b := add_le_add le_rfl hright

/-- Static closing from a Myers bound on the initial segments of chosen curves.
All analytic input about the curves is supplied here; the remaining premise is geometric. -/
theorem scalar_close_of_initial_length_bound
    {κ θ C : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ (g : RiemannianMetric (TangentSpace I : M → Type _)),
      Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) →
      ∀ S : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) 1 S →
      ∀ x₀ : M, 0 < S x₀ →
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      (∀ y : M, ∃ γ : ℝ → M, γ 0 = x₀ ∧ γ 1 = y ∧
        ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc 0 1) ∧
        ∀ t ∈ Ioc 0 1, (∀ s ∈ Icc 0 t, (1 - θ) * S x₀ ≤ S (γ s)) →
          κ * S x₀ * (pathELength I γ 0 t).toReal ^ 2 ≤ C) →
      (∀ x (v : TangentSpace I x), g.inner x v v = 1 →
        (mvfderiv I S x v) ^ 2 ≤ η ^ 2 * S x₀ ^ 3) →
      ∀ y : M, (1 - θ) * S x₀ ≤ S y := by
  obtain ⟨η, hη, hclose⟩ := scalar_close_of_threshold_comparison hκ hθ hC
  refine ⟨η, hη, ?_⟩
  intro g hg S hS x₀ hA
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  intro hpaths hgrad y
  obtain ⟨γ, hγ0, hγ1, hγ, hmy⟩ := hpaths y
  let K := η * S x₀ * Real.sqrt (S x₀)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK2 : K ^ 2 = η ^ 2 * S x₀ ^ 3 := by
    dsimp [K]
    simp only [mul_pow, Real.sq_sqrt hA.le]
    ring
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      |S (γ t) - S x₀| ≤ η * S x₀ * Real.sqrt (S x₀) * (pathELength I γ 0 t).toReal := by
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
    have hf := pathELength_ne_top_of_contMDiffOn ht.1 (hγ.mono hsub)
    have he := scalar_variation_pathLength g ht.1 hK hS (hγ.mono hsub)
      (fun x v hv => by rw [hK2]; exact hgrad x v hv) hf
    simpa only [hγ0] using he
  have hres := hclose (S x₀) (fun s => S (γ s))
    (fun s => (pathELength I γ 0 s).toReal) hA
    (continuousOn_pathLength_initial zero_lt_one hγ)
    (monotoneOn_pathLength_initial zero_le_one hγ) (by simp) hb hmy
  simpa only [hγ1] using hres

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
