-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ChartLocalExistence/Selection.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ChartLocalExistence/ChartOverlapUniqueness.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Bijective/ChartCoverBijective.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Bijective/UniformBijective.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Submission.DG.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.UniformExistence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ChartLocalExistence/Selection.lean ======
section


namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem chart_local_picard_flow_selection
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α) :
    ∃ T : ℝ, 0 < T ∧
      ∃ S : Finset M, (⋃ α ∈ S, (hper α).U) = (Set.univ : Set M) ∧
        ∃ Φ : ℝ → M → M,
          (∀ x : M, Φ 0 x = x) ∧
          ∀ x : M, ∃ α ∈ S, x ∈ (hper α).U ∧
            T ≤ (hper α).T ∧
            ∀ s : ℝ,
              Φ s x = (chartAt H α).symm
                (I.symm ((hper α).flow (I ((chartAt H α) x)) s)) := by
  obtain ⟨T, hT_pos, S, hCoverEq, hTle⟩ :=
    chart_local_picard_uniform_time X hper
  have hMem : ∀ x : M, ∃ α ∈ S, x ∈ (hper α).U := by
    intro x
    have hx : x ∈ (⋃ α ∈ S, (hper α).U) := by
      rw [hCoverEq]; exact Set.mem_univ x
    rcases Set.mem_iUnion₂.mp hx with ⟨α, hαS, hxU⟩
    exact ⟨α, hαS, hxU⟩
  classical
  let αRep : M → M := fun x => (hMem x).choose
  have hαRep_S : ∀ x : M, αRep x ∈ S := fun x => (hMem x).choose_spec.1
  have hαRep_U : ∀ x : M, x ∈ (hper (αRep x)).U :=
    fun x => (hMem x).choose_spec.2
  have hxChart_closedBall :
      ∀ x : M, I ((chartAt H (αRep x)) x) ∈
        Metric.closedBall (I ((chartAt H (αRep x)) (αRep x))) (hper (αRep x)).r := by
    intro x
    have hxU := hαRep_U x
    have hball : I ((chartAt H (αRep x)) x) ∈
        Metric.ball (I ((chartAt H (αRep x)) (αRep x))) (hper (αRep x)).r := by
      have : (chartAt H (αRep x)) x ∈
          I ⁻¹' Metric.ball (I ((chartAt H (αRep x)) (αRep x))) (hper (αRep x)).r := by
        unfold ChartLocalPicardData.U at hxU
        exact hxU.2
      exact this
    exact Metric.ball_subset_closedBall hball
  have hxChart_source : ∀ x : M, x ∈ (chartAt H (αRep x)).source := by
    intro x
    have hxU := hαRep_U x
    unfold ChartLocalPicardData.U at hxU
    exact hxU.1
  let Φ : ℝ → M → M := fun s x =>
    (chartAt H (αRep x)).symm
      (I.symm ((hper (αRep x)).flow (I ((chartAt H (αRep x)) x)) s))
  have hΦ_initial : ∀ x : M, Φ 0 x = x := by
    intro x
    obtain ⟨hinit, _⟩ :=
      (hper (αRep x)).flow_spec (I ((chartAt H (αRep x)) x)) (hxChart_closedBall x)
    change (chartAt H (αRep x)).symm
        (I.symm ((hper (αRep x)).flow (I ((chartAt H (αRep x)) x)) 0)) = x
    rw [hinit]
    have hI_left : I.symm (I ((chartAt H (αRep x)) x)) = (chartAt H (αRep x)) x :=
      I.left_inv ((chartAt H (αRep x)) x)
    rw [hI_left]
    exact (chartAt H (αRep x)).left_inv (hxChart_source x)
  refine ⟨T, hT_pos, S, hCoverEq, Φ, hΦ_initial, ?_⟩
  intro x
  refine ⟨αRep x, hαRep_S x, hαRep_U x, hTle (αRep x) (hαRep_S x), ?_⟩
  intro s
  rfl

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ChartLocalExistence/Selection.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ChartLocalExistence/ChartOverlapUniqueness.lean ======
section



namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_alpha_coord_gronwall_uniqueness
    (X : ℝ → ∀ x : M, TangentSpace I x) (α₁ : M)
    (T r r' : ℝ) (K : NNReal) (hr_lt_r' : r < r')
    (u v : ℝ → E)
    (hLip : ∀ t ∈ Set.Ico (0 : ℝ) T,
      LipschitzOnWith K
        (fun y : E => (X t ((chartAt H α₁).symm (I.symm y)) : E))
        (Metric.ball (I ((chartAt H α₁) α₁)) r'))
    (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) T))
    (hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) T))
    (hu_ode : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt u
        ((X t ((chartAt H α₁).symm (I.symm (u t)))) : E)
        (Set.Ici t) t)
    (hv_ode : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt v
        ((X t ((chartAt H α₁).symm (I.symm (v t)))) : E)
        (Set.Ici t) t)
    (hu_ball : ∀ t ∈ Set.Ico (0 : ℝ) T,
      u t ∈ Metric.closedBall (I ((chartAt H α₁) α₁)) r)
    (hv_ball : ∀ t ∈ Set.Ico (0 : ℝ) T,
      v t ∈ Metric.closedBall (I ((chartAt H α₁) α₁)) r)
    (heq0 : u 0 = v 0) :
    Set.EqOn u v (Set.Icc (0 : ℝ) T) := by
  set f : ℝ → E → E :=
    fun t y => (X t ((chartAt H α₁).symm (I.symm y)) : E) with hf_def
  set s : ℝ → Set E := fun _ => Metric.ball (I ((chartAt H α₁) α₁)) r' with hs_def
  have hv_lip : ∀ t ∈ Set.Ico (0 : ℝ) T, LipschitzOnWith K (f t) (s t) := by
    intro t ht
    exact hLip t ht
  have hf_u : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt u (f t (u t)) (Set.Ici t) t := by
    intro t ht
    exact hu_ode t ht
  have hf_v : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt v (f t (v t)) (Set.Ici t) t := by
    intro t ht
    exact hv_ode t ht
  have hus : ∀ t ∈ Set.Ico (0 : ℝ) T, u t ∈ s t := by
    intro t ht
    have h := hu_ball t ht
    rw [Metric.mem_closedBall] at h
    rw [hs_def]
    exact Metric.mem_ball.mpr (lt_of_le_of_lt h hr_lt_r')
  have hvs : ∀ t ∈ Set.Ico (0 : ℝ) T, v t ∈ s t := by
    intro t ht
    have h := hv_ball t ht
    rw [Metric.mem_closedBall] at h
    rw [hs_def]
    exact Metric.mem_ball.mpr (lt_of_le_of_lt h hr_lt_r')
  exact ODE_solution_unique_of_mem_Icc_right
    (v := f) (s := s) (K := K)
    hv_lip hu_cont hf_u hus hv_cont hf_v hvs heq0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_cover_flow_unique_on_overlap_chart_alpha_coord
    (X : ℝ → ∀ x : M, TangentSpace I x) (α₁ α₂ : M)
    (hper₁ : ChartLocalPicardData X α₁) (hper₂ : ChartLocalPicardData X α₂)
    (S r r' : ℝ) (K : NNReal) (hr_lt_r' : r < r')
    (hS_le₁ : S ≤ hper₁.T)
    (x : M) (hx₁ : x ∈ hper₁.U) (hx₂ : x ∈ hper₂.U)
    (hLip : ∀ t ∈ Set.Ico (0 : ℝ) S,
      LipschitzOnWith K
        (fun y : E => (X t ((chartAt H α₁).symm (I.symm y)) : E))
        (Metric.ball (I ((chartAt H α₁) α₁)) r'))
    (hu1_ball : ∀ t ∈ Set.Ico (0 : ℝ) S,
      (hper₁).flow (I ((chartAt H α₁) x)) t ∈
        Metric.closedBall (I ((chartAt H α₁) α₁)) r)
    (hu2_ball : ∀ t ∈ Set.Ico (0 : ℝ) S,
      I ((chartAt H α₁) ((chartAt H α₂).symm
        (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))) ∈
        Metric.closedBall (I ((chartAt H α₁) α₁)) r)
    (hu2_cont : ContinuousOn
      (fun t : ℝ => I ((chartAt H α₁) ((chartAt H α₂).symm
        (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))))
      (Set.Icc (0 : ℝ) S))
    (hu2_ode : ∀ t ∈ Set.Ico (0 : ℝ) S,
      HasDerivWithinAt
        (fun s : ℝ => I ((chartAt H α₁) ((chartAt H α₂).symm
          (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))))
        ((X t ((chartAt H α₁).symm (I.symm
          (I ((chartAt H α₁) ((chartAt H α₂).symm
            (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))))))) : E)
        (Set.Ici t) t)
    (hx_α₂_pullback_eq_x :
      (chartAt H α₂).symm (I.symm (I ((chartAt H α₂) x))) = x)
    (hα₂_in_α₁_source : ∀ s ∈ Set.Icc (0 : ℝ) S,
      (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
        ∈ (chartAt H α₁).source) :
    ∀ s ∈ Set.Icc (0 : ℝ) S,
      (chartAt H α₁).symm (I.symm ((hper₁).flow (I ((chartAt H α₁) x)) s))
        = (chartAt H α₂).symm
          (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)) := by
  classical
  set u₁ : ℝ → E := fun s => (hper₁).flow (I ((chartAt H α₁) x)) s with hu₁_def
  set u₂ : ℝ → E := fun s => I ((chartAt H α₁) ((chartAt H α₂).symm
    (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))) with hu₂_def
  have hxChart₁_closedBall_r₁ : I ((chartAt H α₁) x) ∈
      Metric.closedBall (I ((chartAt H α₁) α₁)) hper₁.r := by
    unfold ChartLocalPicardData.U at hx₁
    have h : (chartAt H α₁) x ∈
        I ⁻¹' Metric.ball (I ((chartAt H α₁) α₁)) hper₁.r := hx₁.2
    exact Metric.ball_subset_closedBall h
  obtain ⟨hflow₁_initial, hu₁_ode_full⟩ :=
    (hper₁).flow_spec (I ((chartAt H α₁) x)) hxChart₁_closedBall_r₁
  have hu₁_initial : u₁ 0 = I ((chartAt H α₁) x) := hflow₁_initial
  have hxChart₂_closedBall_r₂ : I ((chartAt H α₂) x) ∈
      Metric.closedBall (I ((chartAt H α₂) α₂)) hper₂.r := by
    unfold ChartLocalPicardData.U at hx₂
    have h : (chartAt H α₂) x ∈
        I ⁻¹' Metric.ball (I ((chartAt H α₂) α₂)) hper₂.r := hx₂.2
    exact Metric.ball_subset_closedBall h
  obtain ⟨hflow₂_initial, _⟩ :=
    (hper₂).flow_spec (I ((chartAt H α₂) x)) hxChart₂_closedBall_r₂
  have hu₂_initial : u₂ 0 = I ((chartAt H α₁) x) := by
    change I ((chartAt H α₁) ((chartAt H α₂).symm
      (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) 0)))) = I ((chartAt H α₁) x)
    rw [hflow₂_initial, hx_α₂_pullback_eq_x]
  have heq0 : u₁ 0 = u₂ 0 := by rw [hu₁_initial, hu₂_initial]
  have hu₁_cont_full : ContinuousOn u₁ (Set.Icc (0 : ℝ) hper₁.T) := by
    intro t ht
    have hderiv := hu₁_ode_full t ht
    exact hderiv.continuousWithinAt
  have hu₁_cont : ContinuousOn u₁ (Set.Icc (0 : ℝ) S) :=
    hu₁_cont_full.mono (Set.Icc_subset_Icc le_rfl hS_le₁)
  have hu₁_ode : ∀ t ∈ Set.Ico (0 : ℝ) S,
      HasDerivWithinAt u₁
        ((X t ((chartAt H α₁).symm (I.symm (u₁ t)))) : E)
        (Set.Ici t) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) hper₁.T :=
      ⟨ht.1, ht.2.le.trans hS_le₁⟩
    have hderiv := hu₁_ode_full t ht'
    have hderiv_inter : HasDerivWithinAt u₁
        ((X t ((chartAt H α₁).symm (I.symm (u₁ t)))) : E)
        (Set.Ici t ∩ Set.Icc 0 hper₁.T) t :=
      hderiv.mono Set.inter_subset_right
    have ht_lt : t < hper₁.T := lt_of_lt_of_le ht.2 hS_le₁
    have ht_ge : (0 : ℝ) ≤ t := ht.1
    have h_nhdsWithin :
        Set.Ici t ∩ Set.Icc 0 hper₁.T ∈ nhdsWithin t (Set.Ici t) := by
      have h_subset : Set.Ico t hper₁.T ⊆ Set.Ici t ∩ Set.Icc 0 hper₁.T := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        refine ⟨le_trans ht_ge hs.1, hs.2.le⟩
      have h_mem_open : Set.Ico t hper₁.T ∈ nhdsWithin t (Set.Ici t) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio hper₁.T, isOpen_Iio, ht_lt, ?_⟩
        intro s hs
        exact ⟨hs.2, hs.1⟩
      exact Filter.mem_of_superset h_mem_open h_subset
    exact hderiv_inter.mono_of_mem_nhdsWithin h_nhdsWithin
  have hEqOn : Set.EqOn u₁ u₂ (Set.Icc (0 : ℝ) S) :=
    chart_alpha_coord_gronwall_uniqueness (M := M) (I := I) (E := E)
      X α₁ S r r' K hr_lt_r' u₁ u₂
      hLip hu₁_cont hu2_cont hu₁_ode hu2_ode hu1_ball hu2_ball heq0
  intro s hs
  have hEq := hEqOn hs
  have hEq' : (hper₁).flow (I ((chartAt H α₁) x)) s
      = I ((chartAt H α₁) ((chartAt H α₂).symm
        (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))) := by
    have := hEq
    rw [hu₁_def, hu₂_def] at this
    exact this
  change (chartAt H α₁).symm (I.symm ((hper₁).flow (I ((chartAt H α₁) x)) s))
    = (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
  rw [hEq']
  rw [I.left_inv]
  have hmem : (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
      ∈ (chartAt H α₁).source := hα₂_in_α₁_source s hs
  exact (chartAt H α₁).left_inv hmem

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_overlap_alpha_in_alpha_source_short_time
    (X : ℝ → ∀ x : M, TangentSpace I x) (α₁ α₂ : M)
    (hper₂ : ChartLocalPicardData X α₂)
    (x : M) (hx₁ : x ∈ (chartAt H α₁).source) (hx₂ : x ∈ hper₂.U) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ ≤ hper₂.T ∧
      ∀ s ∈ Set.Icc (0 : ℝ) S₀,
        (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
          ∈ (chartAt H α₁).source := by
  classical
  set y₂ : E := I ((chartAt H α₂) x) with hy₂_def
  have hx₂_source : x ∈ (chartAt H α₂).source := by
    unfold ChartLocalPicardData.U at hx₂
    exact hx₂.1
  have hy₂_closedBall : y₂ ∈
      Metric.closedBall (I ((chartAt H α₂) α₂)) hper₂.r := by
    unfold ChartLocalPicardData.U at hx₂
    have h : (chartAt H α₂) x ∈
        I ⁻¹' Metric.ball (I ((chartAt H α₂) α₂)) hper₂.r := hx₂.2
    exact Metric.ball_subset_closedBall h
  set u₂ : ℝ → E := fun s => (hper₂).flow y₂ s with hu₂_def
  obtain ⟨hflow₂_initial, hflow₂_ode⟩ := (hper₂).flow_spec y₂ hy₂_closedBall
  have hu₂_initial : u₂ 0 = y₂ := hflow₂_initial
  have hu₂_cont : ContinuousOn u₂ (Set.Icc (0 : ℝ) hper₂.T) := by
    intro t ht
    exact (hflow₂_ode t ht).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) hper₂.T :=
    ⟨le_rfl, (hper₂).T_pos.le⟩
  have hu₂_cont0 : ContinuousWithinAt u₂ (Set.Icc (0 : ℝ) hper₂.T) 0 :=
    hu₂_cont 0 h0_mem
  have hIsymm_cont : Continuous (I.symm : E → H) := I.continuous_invFun
  have hIsymm_at0 : I.symm (u₂ 0) = (chartAt H α₂) x := by
    rw [hu₂_initial, hy₂_def, I.left_inv]
  have hChart2_target : (chartAt H α₂) x ∈ (chartAt H α₂).target :=
    (chartAt H α₂).map_source hx₂_source
  have hChart2_target_open : IsOpen (chartAt H α₂).target :=
    (chartAt H α₂).open_target
  set γ₂ : ℝ → M := fun s =>
    (chartAt H α₂).symm (I.symm (u₂ s)) with hγ₂_def
  have hγ₂_initial : γ₂ 0 = x := by
    change (chartAt H α₂).symm (I.symm (u₂ 0)) = x
    rw [hIsymm_at0]
    exact (chartAt H α₂).left_inv hx₂_source
  have hγ₂_cont0 : ContinuousWithinAt γ₂ (Set.Icc (0 : ℝ) hper₂.T) 0 := by
    have h1 : ContinuousWithinAt (fun s => I.symm (u₂ s))
        (Set.Icc (0 : ℝ) hper₂.T) 0 := by
      exact hIsymm_cont.continuousAt.comp_continuousWithinAt hu₂_cont0
    have h_at0_target : (fun s => I.symm (u₂ s)) 0 ∈ (chartAt H α₂).target := by
      change I.symm (u₂ 0) ∈ (chartAt H α₂).target
      rw [hIsymm_at0]; exact hChart2_target
    have h_chart2symm_cont : ContinuousAt (chartAt H α₂).symm (I.symm (u₂ 0)) := by
      rw [hIsymm_at0]
      exact ((chartAt H α₂).continuousAt_symm hChart2_target)
    have hcomp : ContinuousWithinAt
        ((chartAt H α₂).symm ∘ (fun s => I.symm (u₂ s)))
        (Set.Icc (0 : ℝ) hper₂.T) 0 :=
      ContinuousAt.comp_continuousWithinAt
        (g := (chartAt H α₂).symm)
        (f := fun s => I.symm (u₂ s))
        h_chart2symm_cont h1
    exact hcomp
  have hChart1_source_open : IsOpen (chartAt H α₁).source :=
    (chartAt H α₁).open_source
  have hγ₂_initial_mem : γ₂ 0 ∈ (chartAt H α₁).source := by
    rw [hγ₂_initial]; exact hx₁
  have hpreim : γ₂ ⁻¹' (chartAt H α₁).source ∈
      nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) hper₂.T) := by
    apply hγ₂_cont0
    exact hChart1_source_open.mem_nhds hγ₂_initial_mem
  rw [mem_nhdsWithin] at hpreim
  obtain ⟨V, hV_open, hV_mem, hV_subset⟩ := hpreim
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hV_open 0 hV_mem
  set S₀ : ℝ := min (ε / 2) hper₂.T with hS₀_def
  have hS₀_pos : 0 < S₀ := by
    apply lt_min
    · linarith
    · exact (hper₂).T_pos
  have hS₀_le_T : S₀ ≤ hper₂.T := min_le_right _ _
  have hS₀_lt_ε : S₀ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨S₀, hS₀_pos, hS₀_le_T, ?_⟩
  intro s hs
  have hs_in_Icc : s ∈ Set.Icc (0 : ℝ) hper₂.T :=
    ⟨hs.1, hs.2.trans hS₀_le_T⟩
  have hs_in_ε : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 hS₀_lt_ε
  have hs_in_V : s ∈ V := hε_ball hs_in_ε
  have : s ∈ γ₂ ⁻¹' (chartAt H α₁).source := hV_subset ⟨hs_in_V, hs_in_Icc⟩
  exact this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_overlap_chart_alpha_coord_ode
    (X : ℝ → ∀ x : M, TangentSpace I x) (α₁ α₂ : M)
    (hper₂ : ChartLocalPicardData X α₂)
    (S : ℝ) (hS_le₂ : S ≤ hper₂.T)
    (x : M) (hx₂ : x ∈ hper₂.U)
    (hcompat : ∀ t ∈ Set.Ico (0 : ℝ) S,
      ∃ L : E →L[ℝ] E,
        HasFDerivAt
          (fun y : E =>
            I ((chartAt H α₁) ((chartAt H α₂).symm (I.symm y))))
          L
          ((hper₂).flow (I ((chartAt H α₂) x)) t) ∧
        L (X t ((chartAt H α₂).symm
            (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t))) : E)
          = (X t ((chartAt H α₂).symm
            (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t))) : E))
    (hα₂_in_α₁_source : ∀ s ∈ Set.Ico (0 : ℝ) S,
      (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
        ∈ (chartAt H α₁).source) :
    ∀ t ∈ Set.Ico (0 : ℝ) S,
      HasDerivWithinAt
        (fun s : ℝ => I ((chartAt H α₁) ((chartAt H α₂).symm
          (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))))
        ((X t ((chartAt H α₁).symm (I.symm
          (I ((chartAt H α₁) ((chartAt H α₂).symm
            (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))))))) : E)
        (Set.Ici t) t := by
  classical
  set y₂ : E := I ((chartAt H α₂) x) with hy₂_def
  set u₂ : ℝ → E := fun s => (hper₂).flow y₂ s with hu₂_def
  set g : E → E := fun y =>
    I ((chartAt H α₁) ((chartAt H α₂).symm (I.symm y))) with hg_def
  have hy₂_closedBall : y₂ ∈
      Metric.closedBall (I ((chartAt H α₂) α₂)) hper₂.r := by
    unfold ChartLocalPicardData.U at hx₂
    have h : (chartAt H α₂) x ∈
        I ⁻¹' Metric.ball (I ((chartAt H α₂) α₂)) hper₂.r := hx₂.2
    exact Metric.ball_subset_closedBall h
  obtain ⟨_hflow₂_initial, hflow₂_ode⟩ := (hper₂).flow_spec y₂ hy₂_closedBall
  intro t ht
  have ht_T : t ∈ Set.Icc (0 : ℝ) hper₂.T :=
    ⟨ht.1, ht.2.le.trans hS_le₂⟩
  have hu₂_deriv : HasDerivWithinAt u₂
      ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E)
      (Set.Icc (0 : ℝ) hper₂.T) t :=
    hflow₂_ode t ht_T
  have ht_lt_T : t < hper₂.T := lt_of_lt_of_le ht.2 hS_le₂
  have ht_ge : (0 : ℝ) ≤ t := ht.1
  have h_nhdsWithin_T :
      Set.Ici t ∩ Set.Icc 0 hper₂.T ∈ nhdsWithin t (Set.Ici t) := by
    have h_subset : Set.Ico t hper₂.T ⊆ Set.Ici t ∩ Set.Icc 0 hper₂.T := by
      intro s hs
      refine ⟨hs.1, ?_⟩
      refine ⟨le_trans ht_ge hs.1, hs.2.le⟩
    have h_mem_open : Set.Ico t hper₂.T ∈ nhdsWithin t (Set.Ici t) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio hper₂.T, isOpen_Iio, ht_lt_T, ?_⟩
      intro s hs
      exact ⟨hs.2, hs.1⟩
    exact Filter.mem_of_superset h_mem_open h_subset
  have hu₂_deriv_inter : HasDerivWithinAt u₂
      ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E)
      (Set.Ici t ∩ Set.Icc 0 hper₂.T) t :=
    hu₂_deriv.mono Set.inter_subset_right
  have hu₂_deriv_Ici : HasDerivWithinAt u₂
      ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E)
      (Set.Ici t) t :=
    hu₂_deriv_inter.mono_of_mem_nhdsWithin h_nhdsWithin_T
  obtain ⟨L_t, hL_t_deriv, hL_t_fix⟩ := hcompat t ht
  have h_chain : HasDerivWithinAt (g ∘ u₂)
      (L_t ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E))
      (Set.Ici t) t := by
    have : HasDerivWithinAt (g ∘ u₂)
        (L_t ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E))
        (Set.Ici t) t := hL_t_deriv.comp_hasDerivWithinAt t hu₂_deriv_Ici
    exact this
  have h_chain' : HasDerivWithinAt (g ∘ u₂)
      ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E)
      (Set.Ici t) t := by
    rw [hL_t_fix] at h_chain
    exact h_chain
  have hI_li : I.symm (I ((chartAt H α₁) ((chartAt H α₂).symm (I.symm (u₂ t)))))
      = (chartAt H α₁) ((chartAt H α₂).symm (I.symm (u₂ t))) :=
    I.left_inv _
  have hChart1_li : (chartAt H α₁).symm
      ((chartAt H α₁) ((chartAt H α₂).symm (I.symm (u₂ t))))
      = (chartAt H α₂).symm (I.symm (u₂ t)) :=
    (chartAt H α₁).left_inv (hα₂_in_α₁_source t ht)
  have h_rhs_eq :
      ((X t ((chartAt H α₁).symm (I.symm
        (I ((chartAt H α₁) ((chartAt H α₂).symm
          (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))))))) : E)
      = ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E) := by
    have : (chartAt H α₁).symm (I.symm
        (I ((chartAt H α₁) ((chartAt H α₂).symm (I.symm (u₂ t))))))
        = (chartAt H α₂).symm (I.symm (u₂ t)) := by
      rw [hI_li, hChart1_li]
    rw [hu₂_def]
    rw [this]
  have h_lhs_eq :
      (fun s : ℝ => I ((chartAt H α₁) ((chartAt H α₂).symm
        (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))))
      = g ∘ u₂ := by
    funext s
    rfl
  rw [h_lhs_eq, h_rhs_eq]
  exact h_chain'

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/ChartLocalExistence/ChartOverlapUniqueness.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Bijective/ChartCoverBijective.lean ======
section



namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem chart_pullback_to_manifold_eq_via_chart_coord_inv
    (α : M) (cflow : ℝ → E) (t : ℝ) (x q : M)
    (hx_source : x ∈ (chartAt H α).source)
    (hq_repr : q = (chartAt H α).symm (I.symm (cflow t)))
    (hChartCoord_eq : cflow t = I ((chartAt H α) x)) :
    q = x := by
  rw [hq_repr, hChartCoord_eq, I.left_inv]
  exact (chartAt H α).left_inv hx_source

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem chart_cover_flow_bijective_single_chart_short_time
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    (hperNeg : ChartLocalPicardData (fun t x => -(X t x)) α)
    (Ψ : ℝ → M → M) (Φtx : M) (t : ℝ)
    (x : M) (hx_source : x ∈ (chartAt H α).source)
    (hΨ_repr_at_Φt : Ψ t Φtx = (chartAt H α).symm
      (I.symm ((hperNeg).flow (I ((chartAt H α) Φtx)) t)))
    (hChartCoord_inv :
      (hperNeg).flow (I ((chartAt H α) Φtx)) t = I ((chartAt H α) x)) :
    Ψ t Φtx = x := by
  exact chart_pullback_to_manifold_eq_via_chart_coord_inv
    (α := α)
    (cflow := fun s => (hperNeg).flow (I ((chartAt H α) Φtx)) s)
    (t := t) (x := x) (q := Ψ t Φtx)
    hx_source hΨ_repr_at_Φt hChartCoord_inv

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_cover_flow_bijective_on_short_time
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hperNeg : ∀ α : M, ChartLocalPicardData (fun t x => -(X t x)) α)
    (Φ Ψ : ℝ → M → M) (T : ℝ)
    (hPick : ∀ x : M, ∃ S : ℝ, 0 < S ∧ S ≤ T ∧
      ∃ α_x : M,
        x ∈ (chartAt H α_x).source ∧
        (∀ s ∈ Set.Ico (0 : ℝ) S,
          Ψ s (Φ s x) = (chartAt H α_x).symm
            (I.symm ((hperNeg α_x).flow
              (I ((chartAt H α_x) (Φ s x))) s))) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) S,
          (hperNeg α_x).flow
            (I ((chartAt H α_x) (Φ s x))) s
            = I ((chartAt H α_x) x))) :
    ∀ x : M, ∃ S : ℝ, 0 < S ∧ S ≤ T ∧
      ∀ s ∈ Set.Ico (0 : ℝ) S, Ψ s (Φ s x) = x := by
  classical
  intro x
  obtain ⟨S, hS_pos, hS_le, α_x, hx_source, hΨ_repr_at_Φ, hChartCoord_inv⟩ :=
    hPick x
  refine ⟨S, hS_pos, hS_le, ?_⟩
  intro s hs
  exact chart_cover_flow_bijective_single_chart_short_time
    (X := X) (α := α_x) (hperNeg := hperNeg α_x)
    (Ψ := Ψ) (Φtx := Φ s x) (t := s)
    (x := x) (hx_source := hx_source)
    (hΨ_repr_at_Φ s hs) (hChartCoord_inv s hs)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_cover_flow_bijective_on_short_time_symm
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α)
    (Φ Ψ : ℝ → M → M) (T : ℝ)
    (hPick : ∀ x : M, ∃ S : ℝ, 0 < S ∧ S ≤ T ∧
      ∃ α_x : M,
        x ∈ (chartAt H α_x).source ∧
        (∀ s ∈ Set.Ico (0 : ℝ) S,
          Φ s (Ψ s x) = (chartAt H α_x).symm
            (I.symm ((hper α_x).flow
              (I ((chartAt H α_x) (Ψ s x))) s))) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) S,
          (hper α_x).flow
            (I ((chartAt H α_x) (Ψ s x))) s
            = I ((chartAt H α_x) x))) :
    ∀ x : M, ∃ S : ℝ, 0 < S ∧ S ≤ T ∧
      ∀ s ∈ Set.Ico (0 : ℝ) S, Φ s (Ψ s x) = x := by
  classical
  intro x
  obtain ⟨S, hS_pos, hS_le, α_x, hx_source, hΦ_repr_at_Ψ, hChartCoord_inv⟩ :=
    hPick x
  refine ⟨S, hS_pos, hS_le, ?_⟩
  intro s hs
  exact chart_pullback_to_manifold_eq_via_chart_coord_inv
    (α := α_x)
    (cflow := fun u => (hper α_x).flow (I ((chartAt H α_x) (Ψ s x))) u)
    (t := s) (x := x) (q := Φ s (Ψ s x))
    hx_source (hΦ_repr_at_Ψ s hs) (hChartCoord_inv s hs)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_cover_flow_bijective_two_sided_on_short_time
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (fun t x => -(X t x)) α)
    (Φ Ψ : ℝ → M → M) (T : ℝ)
    (hPickFwd : ∀ x : M, ∃ S : ℝ, 0 < S ∧ S ≤ T ∧
      ∃ α_x : M,
        x ∈ (chartAt H α_x).source ∧
        (∀ s ∈ Set.Ico (0 : ℝ) S,
          Ψ s (Φ s x) = (chartAt H α_x).symm
            (I.symm ((hperNeg α_x).flow
              (I ((chartAt H α_x) (Φ s x))) s))) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) S,
          (hperNeg α_x).flow
            (I ((chartAt H α_x) (Φ s x))) s
            = I ((chartAt H α_x) x)))
    (hPickRev : ∀ x : M, ∃ S : ℝ, 0 < S ∧ S ≤ T ∧
      ∃ α_x : M,
        x ∈ (chartAt H α_x).source ∧
        (∀ s ∈ Set.Ico (0 : ℝ) S,
          Φ s (Ψ s x) = (chartAt H α_x).symm
            (I.symm ((hper α_x).flow
              (I ((chartAt H α_x) (Ψ s x))) s))) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) S,
          (hper α_x).flow
            (I ((chartAt H α_x) (Ψ s x))) s
            = I ((chartAt H α_x) x))) :
    ∀ x : M, ∃ S : ℝ, 0 < S ∧ S ≤ T ∧
      ∀ s ∈ Set.Ico (0 : ℝ) S,
        Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x := by
  classical
  intro x
  obtain ⟨S₁, hS₁_pos, hS₁_le, hBij_fwd⟩ :=
    chart_cover_flow_bijective_on_short_time
      (M := M) (I := I) (E := E)
      X hperNeg Φ Ψ T hPickFwd x
  obtain ⟨S₂, hS₂_pos, hS₂_le, hBij_rev⟩ :=
    chart_cover_flow_bijective_on_short_time_symm
      (M := M) (I := I) (E := E)
      X hper Φ Ψ T hPickRev x
  refine ⟨min S₁ S₂, lt_min hS₁_pos hS₂_pos,
    (min_le_left _ _).trans hS₁_le, ?_⟩
  intro s hs
  have hs_S₁ : s ∈ Set.Ico (0 : ℝ) S₁ :=
    ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hs_S₂ : s ∈ Set.Ico (0 : ℝ) S₂ :=
    ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  exact ⟨hBij_fwd s hs_S₁, hBij_rev s hs_S₂⟩

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Bijective/ChartCoverBijective.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Bijective/UniformBijective.lean ======
section


namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem compact_uniform_horizon_extraction
    (U : M → Set M) (S : M → ℝ) (P : ℝ → M → Prop)
    (hU_open : ∀ α : M, IsOpen (U α))
    (hU_mem : ∀ α : M, α ∈ U α)
    (hS_pos : ∀ α : M, 0 < S α)
    (hP : ∀ α : M, ∀ x ∈ U α, ∀ s ∈ Set.Ico (0 : ℝ) (S α), P s x) :
    ∃ T : ℝ, 0 < T ∧ ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, P s x := by
  have hCover : (Set.univ : Set M) ⊆ ⋃ α : M, U α := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hU_mem x⟩
  obtain ⟨Sfin, hSfin⟩ :=
    isCompact_univ.elim_finite_subcover U hU_open hCover
  rcases Sfin.eq_empty_or_nonempty with hSempty | hSnonempty
  · refine ⟨1, one_pos, ?_⟩
    intro s _ x
    have : x ∈ ⋃ α ∈ Sfin, U α := hSfin (Set.mem_univ x)
    rw [hSempty] at this
    simp at this
  · let Tmin : ℝ := Sfin.image S |>.min' (by
      rw [Finset.image_nonempty]; exact hSnonempty)
    have hTmin_pos : 0 < Tmin := by
      have hmem : Tmin ∈ Sfin.image S := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨α₀, _, hα₀_eq⟩
      rw [← hα₀_eq]; exact hS_pos α₀
    have hTmin_le : ∀ α ∈ Sfin, Tmin ≤ S α := by
      intro α hα
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨α, hα, rfl⟩
    refine ⟨Tmin, hTmin_pos, ?_⟩
    intro s hs x
    have hx_cover : x ∈ ⋃ α ∈ Sfin, U α := hSfin (Set.mem_univ x)
    rcases Set.mem_iUnion₂.mp hx_cover with ⟨α, hαS, hxU⟩
    have hs_α : s ∈ Set.Ico (0 : ℝ) (S α) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (hTmin_le α hαS)⟩
    exact hP α x hxU s hs_α

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem chart_cover_flow_bijective_two_sided_uniform_horizon
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (fun t x => -(X t x)) α)
    (Φ Ψ : ℝ → M → M)
    (hBijPerChart : ∀ α : M,
      ∃ S_α : ℝ, 0 < S_α ∧
        ∀ x ∈ (hper α).U ∩ (hperNeg α).U,
          ∀ s ∈ Set.Ico (0 : ℝ) S_α,
            Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Ψ s (Φ s x) = x) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Φ s (Ψ s x) = x) := by
  classical
  have hExtracted := compact_uniform_horizon_extraction
    (fun α => (hper α).U ∩ (hperNeg α).U)
    (fun α => (hBijPerChart α).choose)
    (fun s x => Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x)
    (fun α => (hper α).isOpen_U.inter (hperNeg α).isOpen_U)
    (fun α => ⟨(hper α).mem_U_self, (hperNeg α).mem_U_self⟩)
    (fun α => (hBijPerChart α).choose_spec.1)
    (fun α x hx s hs => (hBijPerChart α).choose_spec.2 x hx s hs)
  obtain ⟨T, hT_pos, hT_bij⟩ := hExtracted
  exact ⟨T, hT_pos, fun s hs x => (hT_bij s hs x).1, fun s hs x => (hT_bij s hs x).2⟩

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/Bijective/UniformBijective.lean ======
