import Submission.Rado.Dirichlet
import Submission.Rado.Harnack

namespace Submission.Rado

open Complex InnerProductSpace Metric Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

structure CoordinateDiskData (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  base : X
  center : ℂ
  radius : NNReal
  radius_pos : 0 < radius
  closedBall_subset_target : closedBall center radius ⊆ (chartAt ℂ base).target

namespace CoordinateDiskData

variable (disk : CoordinateDiskData X)

def openDisk : Set X :=
  (chartAt ℂ disk.base).source ∩ (chartAt ℂ disk.base) ⁻¹' ball disk.center disk.radius

def closedDisk : Set X :=
  (chartAt ℂ disk.base).source ∩ (chartAt ℂ disk.base) ⁻¹' closedBall disk.center disk.radius

def boundaryCircle : Set X :=
  (chartAt ℂ disk.base).source ∩ (chartAt ℂ disk.base) ⁻¹' sphere disk.center disk.radius

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem openDisk_eq_image : disk.openDisk =
    (chartAt ℂ disk.base).symm '' ball disk.center disk.radius := by
  unfold openDisk
  exact ((chartAt ℂ disk.base).symm_image_eq_source_inter_preimage
    (ball_subset_closedBall.trans disk.closedBall_subset_target)).symm

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem closedDisk_eq_image : disk.closedDisk =
    (chartAt ℂ disk.base).symm '' closedBall disk.center disk.radius := by
  unfold closedDisk
  exact ((chartAt ℂ disk.base).symm_image_eq_source_inter_preimage
    disk.closedBall_subset_target).symm

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem boundaryCircle_eq_image : disk.boundaryCircle =
    (chartAt ℂ disk.base).symm '' sphere disk.center disk.radius := by
  unfold boundaryCircle
  exact ((chartAt ℂ disk.base).symm_image_eq_source_inter_preimage
    (sphere_subset_closedBall.trans disk.closedBall_subset_target)).symm

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isCompact_closedDisk : IsCompact disk.closedDisk := by
  rw [disk.closedDisk_eq_image]
  exact (isCompact_closedBall disk.center disk.radius).image_of_continuousOn
    ((chartAt ℂ disk.base).symm.continuousOn.mono disk.closedBall_subset_target)

omit [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isClosed_closedDisk : IsClosed disk.closedDisk :=
  disk.isCompact_closedDisk.isClosed

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem closedDisk_ne_univ : disk.closedDisk ≠ (Set.univ : Set X) := by
  intro hall
  have himage : (chartAt ℂ disk.base) '' disk.closedDisk =
      closedBall disk.center disk.radius := by
    rw [disk.closedDisk_eq_image]
    exact (chartAt ℂ disk.base).toPartialEquiv.image_symm_image_of_subset_target
      disk.closedBall_subset_target
  have hopen_disk : IsOpen disk.closedDisk := by
    rw [hall]
    exact isOpen_univ
  have hopen_ball : IsOpen (closedBall disk.center disk.radius) := by
    rw [← himage]
    exact (chartAt ℂ disk.base).isOpen_image_of_subset_source hopen_disk inter_subset_left
  have hball_eq : ball disk.center disk.radius = closedBall disk.center disk.radius := by
    rw [← hopen_ball.interior_eq]
    exact (interior_closedBall disk.center
      (NNReal.coe_ne_zero.mpr disk.radius_pos.ne')).symm
  obtain ⟨z, hz⟩ :=
    NormedSpace.sphere_nonempty (E := ℂ) |>.mpr disk.radius.coe_nonneg
  have hzball : z ∈ ball disk.center disk.radius := by
    rw [hball_eq]
    exact sphere_subset_closedBall hz
  have hzlt := mem_ball.mp hzball
  have hzeq := mem_sphere.mp hz
  linarith

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isOpen_openDisk : IsOpen disk.openDisk :=
  (chartAt ℂ disk.base).isOpen_inter_preimage isOpen_ball

omit [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem frontier_closedDisk_subset_boundaryCircle :
    frontier disk.closedDisk ⊆ disk.boundaryCircle := by
  intro x hx
  have hxclosed : x ∈ disk.closedDisk := by
    rw [← disk.isClosed_closedDisk.closure_eq]
    exact frontier_subset_closure hx
  have hxnotopen : x ∉ disk.openDisk := by
    intro hxopen
    have hopen_subset : disk.openDisk ⊆ interior disk.closedDisk := by
      rw [← disk.isOpen_openDisk.interior_eq]
      exact interior_mono (fun y hy => ⟨hy.1, ball_subset_closedBall hy.2⟩)
    have hxinterior : x ∈ interior disk.closedDisk := hopen_subset hxopen
    exact (mem_frontier_iff_notMem_interior hxclosed).mp hx hxinterior
  exact ⟨hxclosed.1, by
    rw [← closedBall_sdiff_ball]
    exact ⟨hxclosed.2, fun h => hxnotopen ⟨hxclosed.1, h⟩⟩⟩

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem closedDisk_sdiff_openDisk_subset_boundaryCircle :
    disk.closedDisk \ disk.openDisk ⊆ disk.boundaryCircle := by
  intro x hx
  exact ⟨hx.1.1, by
    rw [← closedBall_sdiff_ball]
    exact ⟨hx.1.2, fun h => hx.2 ⟨hx.1.1, h⟩⟩⟩

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem symm_mem_closedDisk {z : ℂ} (hz : z ∈ closedBall disk.center disk.radius) :
    (chartAt ℂ disk.base).symm z ∈ disk.closedDisk := by
  have htarget := disk.closedBall_subset_target hz
  constructor
  · exact (chartAt ℂ disk.base).symm.map_source htarget
  · change chartAt ℂ disk.base ((chartAt ℂ disk.base).symm z) ∈
      closedBall disk.center disk.radius
    simpa only [(chartAt ℂ disk.base).right_inv htarget] using hz

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem symm_mem_openDisk {z : ℂ} (hz : z ∈ ball disk.center disk.radius) :
    (chartAt ℂ disk.base).symm z ∈ disk.openDisk := by
  have htarget := disk.closedBall_subset_target (ball_subset_closedBall hz)
  constructor
  · exact (chartAt ℂ disk.base).symm.map_source htarget
  · change chartAt ℂ disk.base ((chartAt ℂ disk.base).symm z) ∈
      ball disk.center disk.radius
    simpa only [(chartAt ℂ disk.base).right_inv htarget] using hz

noncomputable def diskSolutionOfChartwiseHarmonic (u : X → ℝ)
    (hcontinuous : ContinuousOn u disk.closedDisk)
    (hharmonic : ChartwiseHarmonicOn u disk.openDisk) :
    DiskDirichletSolution disk.center disk.radius (u ∘ (chartAt ℂ disk.base).symm) where
  u := u ∘ (chartAt ℂ disk.base).symm
  continuousOn_closedBall := hcontinuous.comp
    ((chartAt ℂ disk.base).symm.continuousOn.mono disk.closedBall_subset_target)
    (fun _ hz => disk.symm_mem_closedDisk hz)
  harmonicOn_ball := by
    intro z hz
    have hx := disk.symm_mem_openDisk hz
    have h := hharmonic.harmonicAt_inCoordinates hx hx.1
    have htarget := disk.closedBall_subset_target (ball_subset_closedBall hz)
    simpa only [(chartAt ℂ disk.base).right_inv htarget] using h
  eqOn_sphere := fun _ _ => rfl

omit [T2Space X] [ConnectedSpace X] in
theorem leOn_closedDisk {u h : X → ℝ}
    (huContinuous : ContinuousOn u disk.closedDisk)
    (hhContinuous : ContinuousOn h disk.closedDisk)
    (huHarmonic : ChartwiseHarmonicOn u disk.openDisk)
    (hhHarmonic : ChartwiseHarmonicOn h disk.openDisk)
    (hboundary : ∀ x ∈ disk.boundaryCircle, u x ≤ h x) :
    ∀ x ∈ disk.closedDisk, u x ≤ h x := by
  let first := disk.diskSolutionOfChartwiseHarmonic u huContinuous huHarmonic
  let second := disk.diskSolutionOfChartwiseHarmonic h hhContinuous hhHarmonic
  have hcoordinate : ∀ z ∈ closedBall disk.center disk.radius,
      first.u z ≤ second.u z := by
    apply first.leOn_closedBall second
    intro z hz
    exact hboundary ((chartAt ℂ disk.base).symm z) ⟨
      disk.symm_mem_closedDisk (sphere_subset_closedBall hz) |>.1, by
        have htarget := disk.closedBall_subset_target (sphere_subset_closedBall hz)
        change chartAt ℂ disk.base ((chartAt ℂ disk.base).symm z) ∈
          sphere disk.center disk.radius
        simpa only [(chartAt ℂ disk.base).right_inv htarget] using hz⟩
  intro x hx
  have hvalue := hcoordinate (chartAt ℂ disk.base x) hx.2
  change u ((chartAt ℂ disk.base).symm (chartAt ℂ disk.base x)) ≤
    h ((chartAt ℂ disk.base).symm (chartAt ℂ disk.base x)) at hvalue
  simpa only [(chartAt ℂ disk.base).left_inv hx.1] using hvalue

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem ChartwiseHarmonicOn.sub {u v : X → ℝ} {s : Set X}
    (hu : ChartwiseHarmonicOn u s) (hv : ChartwiseHarmonicOn v s) :
    ChartwiseHarmonicOn (fun x => u x - v x) s := by
  intro x hx
  exact (hu x hx).sub (hv x hx)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem chartwiseHarmonic_nonpos_on_compact {q : X → ℝ} {K O : Set X}
    (hqContinuous : Continuous q) (hKCompact : IsCompact K) (hOOpen : IsOpen O)
    (hO_subset_K : O ⊆ K) (hK_ne_univ : K ≠ Set.univ)
    (hqHarmonic : ChartwiseHarmonicOn q O)
    (hboundary : ∀ x ∈ K \ O, q x ≤ 0) :
    ∀ x ∈ K, q x ≤ 0 := by
  intro x hx
  by_contra hxpos
  have hxpos' : 0 < q x := lt_of_not_ge hxpos
  obtain ⟨p, hpK, hpmax⟩ :=
    hKCompact.exists_isMaxOn ⟨x, hx⟩ hqContinuous.continuousOn
  let A : Set X := K ∩ {y | q y = q p}
  have hpA : p ∈ A := ⟨hpK, rfl⟩
  have hqp_pos : 0 < q p := hxpos'.trans_le (hpmax hx)
  have hA_subset_O : A ⊆ O := by
    intro y hy
    by_contra hyO
    have hy_nonpos := hboundary y ⟨hy.1, hyO⟩
    rw [hy.2] at hy_nonpos
    linarith
  have hAClosed : IsClosed A :=
    hKCompact.isClosed.inter (isClosed_eq hqContinuous continuous_const)
  have hAOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hyO := hA_subset_O hy
    have hlocalMax : IsLocalMax q y := by
      filter_upwards [hOOpen.eventually_mem hyO] with z hzO
      rw [hy.2]
      exact hpmax (hO_subset_K hzO)
    have heq := hqHarmonic.eventuallyEq_const_of_isLocalMax hyO hlocalMax
    filter_upwards [hOOpen.eventually_mem hyO, heq] with z hzO hzEq
    exact ⟨hO_subset_K hzO, hzEq.trans hy.2⟩
  have hAClopen : IsClopen A := ⟨hAClosed, hAOpen⟩
  have hA_univ : A = Set.univ := hAClopen.eq_univ ⟨p, hpA⟩
  apply hK_ne_univ
  apply Set.Subset.antisymm (subset_univ K)
  rw [← hA_univ]
  exact inter_subset_left

def ChartwiseSubharmonicOn (u : X → ℝ) (s : Set X) : Prop :=
  Continuous u ∧
    ∀ (disk : CoordinateDiskData X), disk.closedDisk ⊆ s →
      ∀ h : X → ℝ, Continuous h →
        ChartwiseHarmonicOn h disk.openDisk →
          (∀ x ∈ disk.boundaryCircle, u x ≤ h x) →
            ∀ x ∈ disk.closedDisk, u x ≤ h x

namespace ChartwiseSubharmonicOn

variable {u v : X → ℝ} {s : Set X}

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous (hu : ChartwiseSubharmonicOn u s) : Continuous u :=
  hu.1

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem leOn_coordinateDisk (hu : ChartwiseSubharmonicOn u s)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ s)
    {h : X → ℝ} (hhContinuous : Continuous h)
    (hhHarmonic : ChartwiseHarmonicOn h disk.openDisk)
    (hboundary : ∀ x ∈ disk.boundaryCircle, u x ≤ h x) :
    ∀ x ∈ disk.closedDisk, u x ≤ h x :=
  hu.2 disk hdisk h hhContinuous hhHarmonic hboundary

omit [T2Space X] [ConnectedSpace X] in
theorem of_harmonic (huContinuous : Continuous u)
    (huHarmonic : ChartwiseHarmonicOn u s) : ChartwiseSubharmonicOn u s := by
  refine ⟨huContinuous, fun disk hdisk h hhContinuous hhHarmonic hboundary => ?_⟩
  exact disk.leOn_closedDisk huContinuous.continuousOn hhContinuous.continuousOn
    (fun x hx => huHarmonic x (hdisk ⟨hx.1, ball_subset_closedBall hx.2⟩))
    hhHarmonic hboundary

omit [T2Space X] [ConnectedSpace X] in
theorem const (c : ℝ) : ChartwiseSubharmonicOn (fun _ : X => c) s := by
  apply of_harmonic continuous_const
  intro x _
  exact harmonicAt_const c

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem max (hu : ChartwiseSubharmonicOn u s) (hv : ChartwiseSubharmonicOn v s) :
    ChartwiseSubharmonicOn (fun x => max (u x) (v x)) s := by
  refine ⟨hu.continuous.sup hv.continuous, ?_⟩
  intro disk hdisk h hhContinuous hhHarmonic hboundary
  have huBoundary : ∀ x ∈ disk.boundaryCircle, u x ≤ h x := by
    intro x hx
    exact le_max_left _ _ |>.trans (hboundary x hx)
  have hvBoundary : ∀ x ∈ disk.boundaryCircle, v x ≤ h x := by
    intro x hx
    exact le_max_right _ _ |>.trans (hboundary x hx)
  have huDisk := hu.leOn_coordinateDisk disk hdisk hhContinuous hhHarmonic huBoundary
  have hvDisk := hv.leOn_coordinateDisk disk hdisk hhContinuous hhHarmonic hvBoundary
  exact fun x hx => max_le (huDisk x hx) (hvDisk x hx)

end ChartwiseSubharmonicOn

structure HarmonicReplacement (disk : CoordinateDiskData X) (v : X → ℝ) where
  localSolution : CoordinateDiskDirichletSolution (chartAt ℂ disk.base)
    disk.center disk.radius v

noncomputable def HarmonicReplacement.toFun {disk : CoordinateDiskData X} {v : X → ℝ}
    (replacement : HarmonicReplacement disk v) : X → ℝ := by
  classical
  exact disk.closedDisk.piecewise replacement.localSolution.u v

instance {disk : CoordinateDiskData X} {v : X → ℝ} :
    CoeFun (HarmonicReplacement disk v) (fun _ => X → ℝ) :=
  ⟨HarmonicReplacement.toFun⟩

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem exists_harmonicReplacement (v : X → ℝ)
    (hv : Continuous v) : Nonempty (HarmonicReplacement disk v) := by
  have hboundary : ContinuousOn (v ∘ (chartAt ℂ disk.base).symm)
      (sphere disk.center disk.radius) := by
    exact hv.comp_continuousOn
      ((chartAt ℂ disk.base).symm.continuousOn.mono
        (sphere_subset_closedBall.trans disk.closedBall_subset_target))
  obtain ⟨solution⟩ := exists_coordinateDiskDirichletSolution
    (chartAt ℂ disk.base) disk.center disk.radius_pos disk.closedBall_subset_target v hboundary
  exact ⟨⟨solution⟩⟩

namespace HarmonicReplacement

variable {disk : CoordinateDiskData X} {v : X → ℝ}
    (replacement : HarmonicReplacement disk v)

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem eq_localSolution_on_closedDisk :
    EqOn replacement replacement.localSolution.u disk.closedDisk := by
  intro x hx
  classical
  exact piecewise_eq_of_mem disk.closedDisk replacement.localSolution.u v hx

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem eq_original_off_closedDisk :
    EqOn replacement v disk.closedDiskᶜ := by
  intro x hx
  classical
  exact piecewise_eq_of_notMem disk.closedDisk replacement.localSolution.u v hx

omit [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem eq_original_on_frontier :
    EqOn replacement.localSolution.u v (frontier disk.closedDisk) := by
  intro x hx
  exact replacement.localSolution.eqOn_boundaryCircle
    (disk.frontier_closedDisk_subset_boundaryCircle hx)

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem eq_original_on_boundaryCircle :
    EqOn replacement v disk.boundaryCircle := by
  intro x hx
  rw [replacement.eq_localSolution_on_closedDisk
    ⟨hx.1, sphere_subset_closedBall hx.2⟩]
  exact replacement.localSolution.eqOn_boundaryCircle hx

omit [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous (hv : Continuous v) : Continuous replacement := by
  classical
  apply continuous_piecewise replacement.eq_original_on_frontier
  · rw [disk.isClosed_closedDisk.closure_eq]
    exact replacement.localSolution.continuousOn_closedDisk
  · exact hv.continuousOn.mono (subset_univ _)

omit [T2Space X] [ConnectedSpace X] in
theorem chartwiseHarmonicOn_openDisk :
    ChartwiseHarmonicOn replacement disk.openDisk := by
  intro x hx
  have hlocal := replacement.localSolution.harmonicAt_inChart hx.1 hx.2
  have heq : replacement =ᶠ[𝓝 x] replacement.localSolution.u := by
    filter_upwards [disk.isOpen_openDisk.eventually_mem hx] with y hy
    exact replacement.eq_localSolution_on_closedDisk ⟨hy.1, ball_subset_closedBall hy.2⟩
  have hchart : Filter.Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
    have hcont := (chartAt ℂ x).continuousAt_symm
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    simpa only [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hcont
  exact (harmonicAt_congr_nhds (heq.symm.comp_tendsto hchart)).mp hlocal

omit [ConnectedSpace X] in
theorem original_le {s : Set X} (hv : ChartwiseSubharmonicOn v s)
    (hdisk : disk.closedDisk ⊆ s) : ∀ x, v x ≤ replacement x := by
  have hboundary : ∀ x ∈ disk.boundaryCircle,
      v x ≤ replacement x := by
    intro x hx
    rw [replacement.eq_localSolution_on_closedDisk
      ⟨hx.1, sphere_subset_closedBall hx.2⟩]
    exact (replacement.localSolution.eqOn_boundaryCircle hx).ge
  have hclosed := hv.leOn_coordinateDisk disk hdisk
    (replacement.continuous hv.continuous) replacement.chartwiseHarmonicOn_openDisk hboundary
  intro x
  by_cases hx : x ∈ disk.closedDisk
  · exact hclosed x hx
  · rw [replacement.eq_original_off_closedDisk (mem_compl hx)]

theorem subharmonicOn {s : Set X} (hv : ChartwiseSubharmonicOn v s)
    (hdisk : disk.closedDisk ⊆ s) : ChartwiseSubharmonicOn replacement s := by
  have hv_le := replacement.original_le hv hdisk
  refine ⟨replacement.continuous hv.continuous, ?_⟩
  intro test htest h hcontinuous hharmonic hboundary
  have hvBoundary : ∀ x ∈ test.boundaryCircle, v x ≤ h x := by
    intro x hx
    exact (hv_le x).trans (hboundary x hx)
  have hvTest := hv.leOn_coordinateDisk test htest hcontinuous hharmonic hvBoundary
  let K := disk.closedDisk ∩ test.closedDisk
  let O := disk.openDisk ∩ test.openDisk
  have hKCompact : IsCompact K :=
    disk.isCompact_closedDisk.inter test.isCompact_closedDisk
  have hOOpen : IsOpen O := disk.isOpen_openDisk.inter test.isOpen_openDisk
  have hO_subset_K : O ⊆ K := fun x hx =>
    ⟨⟨hx.1.1, ball_subset_closedBall hx.1.2⟩,
      ⟨hx.2.1, ball_subset_closedBall hx.2.2⟩⟩
  have hK_ne_univ : K ≠ (Set.univ : Set X) := by
    intro hK
    apply disk.closedDisk_ne_univ
    apply Set.Subset.antisymm (subset_univ _)
    rw [← hK]
    exact inter_subset_left
  have hqHarmonic :
      ChartwiseHarmonicOn (fun x => replacement x - h x) O :=
    ChartwiseHarmonicOn.sub
      (fun x hx => replacement.chartwiseHarmonicOn_openDisk x hx.1)
      (fun x hx => hharmonic x hx.2)
  have hboundaryK : ∀ x ∈ K \ O, replacement x - h x ≤ 0 := by
    intro x hx
    rw [sub_nonpos]
    by_cases hxdisk : x ∈ disk.openDisk
    · have hxtest_not : x ∉ test.openDisk := fun h => hx.2 ⟨hxdisk, h⟩
      exact hboundary x (test.closedDisk_sdiff_openDisk_subset_boundaryCircle
        ⟨hx.1.2, hxtest_not⟩)
    · rw [replacement.eq_original_on_boundaryCircle
        (disk.closedDisk_sdiff_openDisk_subset_boundaryCircle ⟨hx.1.1, hxdisk⟩)]
      exact hvTest x hx.1.2
  have hKle := chartwiseHarmonic_nonpos_on_compact
    (replacement.continuous hv.continuous |>.sub hcontinuous) hKCompact hOOpen
    hO_subset_K hK_ne_univ hqHarmonic hboundaryK
  intro x hx
  by_cases hxdisk : x ∈ disk.closedDisk
  · exact sub_nonpos.mp (hKle x ⟨hxdisk, hx⟩)
  · rw [replacement.eq_original_off_closedDisk (mem_compl hxdisk)]
    exact hvTest x hx

omit [T2Space X] [ConnectedSpace X] in
theorem le_const {c : ℝ} (hvc : ∀ x, v x ≤ c) :
    ∀ x, replacement x ≤ c := by
  have hlocal : ∀ x ∈ disk.closedDisk, replacement.localSolution.u x ≤ c := by
    apply disk.leOn_closedDisk replacement.localSolution.continuousOn_closedDisk
      continuousOn_const replacement.localSolution.chartwiseHarmonicOn_coordinateDisk
      (fun _ _ => harmonicAt_const c)
    intro x hx
    rw [replacement.localSolution.eqOn_boundaryCircle hx]
    exact hvc x
  intro x
  by_cases hx : x ∈ disk.closedDisk
  · rw [replacement.eq_localSolution_on_closedDisk hx]
    exact hlocal x hx
  · rw [replacement.eq_original_off_closedDisk (mem_compl hx)]
    exact hvc x

end HarmonicReplacement

end CoordinateDiskData

structure PerronFamily (data : TwoDisksData X) (v : X → ℝ) : Prop where
  subharmonicOn : CoordinateDiskData.ChartwiseSubharmonicOn v data.Y
  le_one : ∀ x, v x ≤ 1
  le_zero_on_frontier_K₀ : ∀ x ∈ frontier data.K₀, v x ≤ 0
  le_one_on_frontier_K₁ : ∀ x ∈ frontier data.K₁, v x ≤ 1

namespace PerronFamily

variable {data : TwoDisksData X} {u v : X → ℝ}

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous (hv : PerronFamily data v) : Continuous v :=
  hv.subharmonicOn.continuous

theorem zero : PerronFamily data (fun _ => 0) := by
  refine ⟨CoordinateDiskData.ChartwiseSubharmonicOn.const 0, ?_, ?_, ?_⟩ <;>
    intros <;> norm_num

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem max (hu : PerronFamily data u) (hv : PerronFamily data v) :
    PerronFamily data (fun x => max (u x) (v x)) := by
  refine ⟨hu.subharmonicOn.max hv.subharmonicOn, ?_, ?_, ?_⟩
  · intro x
    exact max_le (hu.le_one x) (hv.le_one x)
  · intro x hx
    exact max_le (hu.le_zero_on_frontier_K₀ x hx) (hv.le_zero_on_frontier_K₀ x hx)
  · intro x hx
    exact max_le (hu.le_one_on_frontier_K₁ x hx) (hv.le_one_on_frontier_K₁ x hx)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem not_mem_Y_of_mem_frontier_K₀ {x : X} (hx : x ∈ frontier data.K₀) :
    x ∉ data.Y := by
  have hxK₀ : x ∈ data.K₀ := by
    rw [← data.isCompact_K₀.isClosed.closure_eq]
    exact frontier_subset_closure hx
  exact fun hxY => hxY (Or.inl hxK₀)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem not_mem_Y_of_mem_frontier_K₁ {x : X} (hx : x ∈ frontier data.K₁) :
    x ∉ data.Y := by
  have hxK₁ : x ∈ data.K₁ := by
    rw [← data.isCompact_K₁.isClosed.closure_eq]
    exact frontier_subset_closure hx
  exact fun hxY => hxY (Or.inr hxK₁)

theorem harmonicReplacement {disk : CoordinateDiskData X}
    (hv : PerronFamily data v) (hdisk : disk.closedDisk ⊆ data.Y)
    (replacement : disk.HarmonicReplacement v) : PerronFamily data replacement := by
  refine ⟨replacement.subharmonicOn hv.subharmonicOn hdisk,
    replacement.le_const hv.le_one, ?_, ?_⟩
  · intro x hx
    have hxnot : x ∉ disk.closedDisk := fun h =>
      not_mem_Y_of_mem_frontier_K₀ hx (hdisk h)
    rw [replacement.eq_original_off_closedDisk (mem_compl hxnot)]
    exact hv.le_zero_on_frontier_K₀ x hx
  · intro x hx
    have hxnot : x ∉ disk.closedDisk := fun h =>
      not_mem_Y_of_mem_frontier_K₁ hx (hdisk h)
    rw [replacement.eq_original_off_closedDisk (mem_compl hxnot)]
    exact hv.le_one_on_frontier_K₁ x hx

end PerronFamily

end
end Submission.Rado
