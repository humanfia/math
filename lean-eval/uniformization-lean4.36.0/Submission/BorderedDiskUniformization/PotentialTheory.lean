import Submission.ThirdParty.LeanPool.Rado.Surface.Perron

/-!
# Potential theory on a relatively compact Riemann-surface domain

The pooled Radó development supplies chart-independent subharmonicity and Perron's principle.
This file records the surface maximum/comparison statements needed for a bordered disk.
-/

open Set Topology Metric Filter

namespace Submission.BorderedDiskUniformization

open Rado

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

noncomputable section

namespace SurfaceSubharmonicOn

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Constant functions are subharmonic on every surface set. -/
theorem const (c : ℝ) (s : Set X) :
    Rado.SurfaceSubharmonicOn (fun _ : X ↦ c) s where
  continuousOn := continuousOn_const
  subMeanOn := by
    intro e _
    change Rado.SubMeanOn (fun _ : ℂ ↦ c) (Rado.chartImage e s)
    exact Rado.SubMeanOn.const

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A sum of surface-subharmonic functions is surface-subharmonic. -/
theorem add {g h : X → ℝ} {s : Set X} (hg : Rado.SurfaceSubharmonicOn g s)
    (hh : Rado.SurfaceSubharmonicOn h s) :
    Rado.SurfaceSubharmonicOn (fun x ↦ g x + h x) s where
  continuousOn := hg.continuousOn.add hh.continuousOn
  subMeanOn := by
    intro e he
    have hg' := hg.subMeanOn e he
    have hh' := hh.subMeanOn e he
    refine ⟨hg'.continuousOn.add hh'.continuousOn, ?_⟩
    intro c r hr hball
    have hsphere : Metric.sphere c r ⊆ Rado.chartImage e s :=
      Metric.sphere_subset_closedBall.trans hball
    have hig : CircleIntegrable (g ∘ e.symm) c r :=
      (hg'.continuousOn.mono hsphere).circleIntegrable hr.le
    have hih : CircleIntegrable (h ∘ e.symm) c r :=
      (hh'.continuousOn.mono hsphere).circleIntegrable hr.le
    have hfun : (fun x ↦ g x + h x) ∘ e.symm =
        (g ∘ e.symm) + (h ∘ e.symm) := by
      funext w
      rfl
    rw [hfun, Real.circleAverage_add hig hih]
    exact add_le_add (hg'.submean c r hr hball) (hh'.submean c r hr hball)

omit [T2Space X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Multiplication by a nonnegative scalar preserves surface subharmonicity. -/
theorem nonneg_smul {g : X → ℝ} {s : Set X} (hg : Rado.SurfaceSubharmonicOn g s)
    {c : ℝ} (hc : 0 ≤ c) : Rado.SurfaceSubharmonicOn (fun x ↦ c * g x) s where
  continuousOn := continuousOn_const.mul hg.continuousOn
  subMeanOn := by
    intro e he
    have hg' := hg.subMeanOn e he
    refine ⟨continuousOn_const.mul hg'.continuousOn, ?_⟩
    intro z r hr hball
    have hfun : (fun x ↦ c * g x) ∘ e.symm = c • (g ∘ e.symm) := by
      funext w
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, Real.circleAverage_smul]
    exact smul_le_smul_of_nonneg_left (hg'.submean z r hr hball) hc

end SurfaceSubharmonicOn

omit [T2Space X] in
/-- A surface-subharmonic function which has a maximum at an interior point is locally constant
there. -/
theorem SurfaceSubharmonicOn.eventuallyEq_const_of_isMaxOn
    {g : X → ℝ} {s : Set X} (hg : Rado.SurfaceSubharmonicOn g s)
    (hs : IsOpen s) {x : X} (hx : x ∈ s) (hmax : IsMaxOn g s x) :
    g =ᶠ[𝓝 x] fun _ ↦ g x := by
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ x
  have he : e ∈ Rado.riemannAtlas X := Rado.chartAt_mem_riemannAtlas x
  have hxe : x ∈ e.source := ChartedSpace.mem_chart_source x
  have hex : e x ∈ Rado.chartImage e s := Rado.mem_chartImage_of_mem hx hxe
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Rado.isOpen_chartImage e hs).mem_nhds hex)
  have hsub : Rado.SubMeanOn (g ∘ e.symm) (Metric.ball (e x) r) :=
    (hg.subMeanOn e he).mono (Metric.ball_subset_closedBall.trans hball)
  have hrepMax : IsMaxOn (g ∘ e.symm) (Metric.ball (e x) r) (e x) := by
    intro w hw
    have hwImage : w ∈ Rado.chartImage e s :=
      hball (Metric.ball_subset_closedBall hw)
    obtain ⟨y, ⟨hys, hye⟩, rfl⟩ := hwImage
    change g (e.symm (e y)) ≤ g (e.symm (e x))
    rw [e.left_inv hye, e.left_inv hxe]
    exact hmax hys
  have heq := hsub.eqOn_const_of_isMaxOn Metric.isOpen_ball
    Metric.isPreconnected_ball (Metric.mem_ball_self hr) hrepMax
  have hpre : e ⁻¹' Metric.ball (e x) r ∈ 𝓝 x :=
    (e.continuousAt hxe).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  filter_upwards [e.open_source.mem_nhds hxe, hpre] with y hye hyball
  have h := heq hyball
  simpa only [Function.comp_apply, e.left_inv hye, e.left_inv hxe] using h

omit [T2Space X] in
/-- Strong maximum principle on a connected open subset of a Riemann surface. -/
theorem SurfaceSubharmonicOn.eqOn_const_of_isMaxOn
    {g : X → ℝ} {s : Set X} (hg : Rado.SurfaceSubharmonicOn g s)
    (hs : IsOpen s) (hsc : IsPreconnected s) {x : X} (hx : x ∈ s)
    (hmax : IsMaxOn g s x) : EqOn g (fun _ ↦ g x) s := by
  let A : Set X := {y | y ∈ s ∧ g y = g x}
  let B : Set X := {y | y ∈ s ∧ g y ≠ g x}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hys, hgy⟩
    have hymax : IsMaxOn g s y := by
      intro z hzs
      rw [hgy]
      exact hmax hzs
    have hlocal :=
      Submission.BorderedDiskUniformization.SurfaceSubharmonicOn.eventuallyEq_const_of_isMaxOn
        hg hs hys hymax
    have hsN : s ∈ 𝓝 y := hs.mem_nhds hys
    filter_upwards [hsN, hlocal] with z hzs hz
    exact ⟨hzs, hz.trans hgy⟩
  have hBopen : IsOpen B := by
    have hBeq : B = s ∩ g ⁻¹' ({g x} : Set ℝ)ᶜ := by
      ext y
      simp [B]
    rw [hBeq]
    exact hg.continuousOn.isOpen_inter_preimage hs isOpen_compl_singleton
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro y ⟨_, hy⟩ ⟨_, hy'⟩
    exact hy' hy
  have hcover : s ⊆ A ∪ B := by
    intro y hys
    by_cases hy : g y = g x
    · exact Or.inl ⟨hys, hy⟩
    · exact Or.inr ⟨hys, hy⟩
  rcases hsc.subset_or_subset hAopen hBopen hdisj hcover with hsA | hsB
  · intro y hys
    exact (hsA hys).2
  · exact False.elim ((hsB hx).2 rfl)

omit [T2Space X] in
/-- Boundary comparison on a relatively compact connected surface domain.  The explicit
nonempty-frontier hypothesis rules out the empty-boundary constant-function exception. -/
theorem SurfaceSubharmonicOn.le_of_frontier_le
    {g : X → ℝ} {s : Set X} (hg : Rado.SurfaceSubharmonicOn g s)
    (hs : IsOpen s) (hsc : IsPreconnected s) (_hsne : s.Nonempty)
    (hcompact : IsCompact (closure s)) (hgcont : ContinuousOn g (closure s))
    (hfrontier : (frontier s).Nonempty) {M : ℝ}
    (hbd : ∀ x ∈ frontier s, g x ≤ M) :
    ∀ x ∈ closure s, g x ≤ M := by
  intro x hx
  obtain ⟨z, hzcl, hzmax⟩ := hcompact.exists_isMaxOn ⟨x, hx⟩ hgcont
  suffices hz : g z ≤ M from (hzmax hx).trans hz
  by_cases hzs : z ∈ s
  · have hzmaxs : IsMaxOn g s z := fun y hy ↦ hzmax (subset_closure hy)
    have heq : EqOn g (fun _ ↦ g z) s :=
      Submission.BorderedDiskUniformization.SurfaceSubharmonicOn.eqOn_const_of_isMaxOn
        hg hs hsc hzs hzmaxs
    obtain ⟨q, hq⟩ := hfrontier
    have hqcl : q ∈ closure s := frontier_subset_closure hq
    have hgq : g q = g z :=
      ((hgcont q hqcl).mono subset_closure).eq_const_of_mem_closure hqcl heq
    rw [← hgq]
    exact hbd q hq
  · exact hbd z (by
      rw [hs.frontier_eq]
      exact ⟨hzcl, hzs⟩)

end

end Submission.BorderedDiskUniformization
