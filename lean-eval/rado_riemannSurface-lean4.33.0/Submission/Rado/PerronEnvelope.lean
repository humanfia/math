import Submission.Rado.Perron

namespace Submission.Rado

open Filter InnerProductSpace Metric Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

variable (data : TwoDisksData X)

def perronValues (x : X) : Set ℝ :=
  {r | ∃ v : X → ℝ, PerronFamily data v ∧ r = v x}

noncomputable def perronEnvelope (x : X) : ℝ := sSup (perronValues data x)

namespace PerronFamily

variable {data : TwoDisksData X} {v : X → ℝ}

theorem values_nonempty (x : X) : (perronValues data x).Nonempty := by
  exact ⟨0, fun _ => 0, PerronFamily.zero, rfl⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem values_bddAbove (x : X) : BddAbove (perronValues data x) := by
  refine ⟨1, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  exact hw.le_one x

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem le_envelope (hv : PerronFamily data v) (x : X) : v x ≤ perronEnvelope data x := by
  apply le_csSup (values_bddAbove x)
  exact ⟨v, hv, rfl⟩

theorem envelope_le_one (x : X) : perronEnvelope data x ≤ 1 := by
  apply csSup_le (values_nonempty x)
  rintro _ ⟨v, hv, rfl⟩
  exact hv.le_one x

theorem envelope_nonneg (x : X) : 0 ≤ perronEnvelope data x := by
  exact PerronFamily.le_envelope PerronFamily.zero x

theorem exists_gt_envelope_sub (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : X → ℝ, PerronFamily data v ∧ perronEnvelope data x - ε < v x := by
  have hlt : perronEnvelope data x - ε < perronEnvelope data x := sub_lt_self _ hε
  rw [perronEnvelope, lt_csSup_iff (values_bddAbove x) (values_nonempty x)] at hlt
  obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := hlt
  exact ⟨v, hv, hr⟩

noncomputable def approximation (x : X) (n : ℕ) : X → ℝ :=
  Classical.choose (exists_gt_envelope_sub (data := data) x
    (by positivity : (0 : ℝ) < 1 / (n + 1)))

theorem approximation_mem (x : X) (n : ℕ) : PerronFamily data (approximation (data := data) x n) :=
  (Classical.choose_spec (exists_gt_envelope_sub (data := data) x
    (by positivity : (0 : ℝ) < 1 / (n + 1)))).1

theorem envelope_sub_lt_approximation (x : X) (n : ℕ) :
    perronEnvelope data x - 1 / (n + 1) < approximation (data := data) x n x :=
  (Classical.choose_spec (exists_gt_envelope_sub (data := data) x
    (by positivity : (0 : ℝ) < 1 / (n + 1)))).2

noncomputable def increasingApproximation (x : X) : ℕ → X → ℝ
  | 0 => approximation (data := data) x 0
  | n + 1 => fun y => Max.max (increasingApproximation x n y) (approximation (data := data) x (n + 1) y)

theorem increasingApproximation_mem (x : X) :
    ∀ n, PerronFamily data (increasingApproximation (data := data) x n)
  | 0 => approximation_mem (data := data) x 0
  | n + 1 => by
      change PerronFamily data (fun y => Max.max
        (increasingApproximation (data := data) x n y)
        (approximation (data := data) x (n + 1) y))
      exact (increasingApproximation_mem x n).max
        (approximation_mem (data := data) x (n + 1))

theorem approximation_le_increasingApproximation (x : X) :
    ∀ n y, approximation (data := data) x n y ≤
      increasingApproximation (data := data) x n y := by
  intro n y
  cases n with
  | zero => rfl
  | succ n =>
      change approximation (data := data) x (n + 1) y ≤ Max.max
        (increasingApproximation (data := data) x n y)
        (approximation (data := data) x (n + 1) y)
      exact le_max_right _ _

theorem increasingApproximation_mono (x y : X) :
    Monotone fun n => increasingApproximation (data := data) x n y := by
  apply monotone_nat_of_le_succ
  intro n
  change increasingApproximation (data := data) x n y ≤ Max.max
    (increasingApproximation (data := data) x n y)
    (approximation (data := data) x (n + 1) y)
  exact le_max_left _ _

theorem increasingApproximation_tendsto (x : X) :
    Tendsto (fun n => increasingApproximation (data := data) x n x) atTop
      (𝓝 (perronEnvelope data x)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub
      (perronEnvelope data x)
  · exact tendsto_const_nhds
  · intro n
    simpa only [one_div] using
      (envelope_sub_lt_approximation (data := data) x n).le.trans
        (approximation_le_increasingApproximation (data := data) x n x)
  · intro n
    exact (increasingApproximation_mem (data := data) x n).le_envelope x

end PerronFamily

structure IncreasingPerronSequence (data : TwoDisksData X) where
  u : ℕ → X → ℝ
  mem : ∀ n, PerronFamily data (u n)
  monotone : ∀ x, Monotone fun n => u n x

namespace IncreasingPerronSequence

variable {data : TwoDisksData X}

noncomputable def focused (x : X) : IncreasingPerronSequence data where
  u := PerronFamily.increasingApproximation (data := data) x
  mem := PerronFamily.increasingApproximation_mem (data := data) x
  monotone := PerronFamily.increasingApproximation_mono (data := data) x

theorem focused_tendsto (x : X) :
    Tendsto (fun n => (focused (data := data) x).u n x) atTop
      (𝓝 (perronEnvelope data x)) :=
  PerronFamily.increasingApproximation_tendsto (data := data) x

def sup (first second : IncreasingPerronSequence data) : IncreasingPerronSequence data where
  u n x := max (first.u n x) (second.u n x)
  mem n := (first.mem n).max (second.mem n)
  monotone x := fun _ _ hnm => max_le_max (first.monotone x hnm) (second.monotone x hnm)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem le_sup_left (first second : IncreasingPerronSequence data) (n : ℕ) (x : X) :
    first.u n x ≤ (first.sup second).u n x :=
  le_max_left _ _

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem le_sup_right (first second : IncreasingPerronSequence data) (n : ℕ) (x : X) :
    second.u n x ≤ (first.sup second).u n x :=
  le_max_right _ _

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem sup_tendsto_of_left {first second : IncreasingPerronSequence data} {x : X}
    (hfirst : Tendsto (fun n => first.u n x) atTop (𝓝 (perronEnvelope data x))) :
    Tendsto (fun n => (first.sup second).u n x) atTop
      (𝓝 (perronEnvelope data x)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hfirst tendsto_const_nhds
  · exact fun n => first.le_sup_left second n x
  · exact fun n => ((first.sup second).mem n).le_envelope x

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem sup_tendsto_of_right {first second : IncreasingPerronSequence data} {x : X}
    (hsecond : Tendsto (fun n => second.u n x) atTop (𝓝 (perronEnvelope data x))) :
    Tendsto (fun n => (first.sup second).u n x) atTop
      (𝓝 (perronEnvelope data x)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hsecond tendsto_const_nhds
  · exact fun n => first.le_sup_right second n x
  · exact fun n => ((first.sup second).mem n).le_envelope x

noncomputable def replacement (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (n : ℕ) : disk.HarmonicReplacement (sequence.u n) :=
  Classical.choice (disk.exists_harmonicReplacement (sequence.u n) (sequence.mem n).continuous)

theorem replacement_mem (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ data.Y) (n : ℕ) :
    PerronFamily data (sequence.replacement disk n) :=
  (sequence.mem n).harmonicReplacement hdisk (sequence.replacement disk n)

theorem replacement_mono (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (x : X) :
    Monotone fun n => sequence.replacement disk n x := by
  intro n m hnm
  change sequence.replacement disk n x ≤ sequence.replacement disk m x
  by_cases hx : x ∈ disk.closedDisk
  · apply disk.leOn_closedDisk
      ((sequence.replacement disk n).continuous (sequence.mem n).continuous).continuousOn
      ((sequence.replacement disk m).continuous (sequence.mem m).continuous).continuousOn
      (sequence.replacement disk n).chartwiseHarmonicOn_openDisk
      (sequence.replacement disk m).chartwiseHarmonicOn_openDisk
      (fun y hy => ?_) x hx
    rw [(sequence.replacement disk n).eq_original_on_boundaryCircle hy,
      (sequence.replacement disk m).eq_original_on_boundaryCircle hy]
    exact sequence.monotone y hnm
  · rw [(sequence.replacement disk n).eq_original_off_closedDisk (mem_compl hx),
      (sequence.replacement disk m).eq_original_off_closedDisk (mem_compl hx)]
    exact sequence.monotone x hnm

def replacementInCoordinates (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (n : ℕ) : ℂ → ℝ := fun z =>
  sequence.replacement disk n ((chartAt ℂ disk.base).symm z)

noncomputable def replacementLimit (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) : ℂ → ℝ := fun z =>
  ⨆ n, sequence.replacementInCoordinates disk n z

theorem replacementInCoordinates_bddAbove (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ data.Y) (z : ℂ) :
    BddAbove (Set.range fun n => sequence.replacementInCoordinates disk n z) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (sequence.replacement_mem disk hdisk n).le_one _

theorem replacementInCoordinates_tendsto (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ data.Y) (z : ℂ) :
    Tendsto (fun n => sequence.replacementInCoordinates disk n z) atTop
      (𝓝 (sequence.replacementLimit disk z)) := by
  exact tendsto_atTop_ciSup
    (fun _ _ hnm => sequence.replacement_mono disk _ hnm)
    (sequence.replacementInCoordinates_bddAbove disk hdisk z)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem harmonic_replacementInCoordinates (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (n : ℕ) :
    HarmonicOnNhd (sequence.replacementInCoordinates disk n)
      (ball disk.center disk.radius) := by
  intro z hz
  have heq : sequence.replacementInCoordinates disk n =ᶠ[𝓝 z]
      (sequence.replacement disk n).localSolution.u ∘ (chartAt ℂ disk.base).symm := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    exact (sequence.replacement disk n).eq_localSolution_on_closedDisk
      (disk.symm_mem_closedDisk (ball_subset_closedBall hw))
  rw [harmonicAt_congr_nhds heq]
  exact (sequence.replacement disk n).localSolution.harmonicOn_ball_inCoordinates z hz

theorem harmonic_replacementLimit (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ data.Y) :
    HarmonicOnNhd (sequence.replacementLimit disk) (ball disk.center disk.radius) := by
  apply harnack_limit_harmonic_on_ball disk.radius_pos
  · exact sequence.harmonic_replacementInCoordinates disk
  · intro z _
    exact fun _ _ hnm => sequence.replacement_mono disk _ hnm
  · intro z _
    exact sequence.replacementInCoordinates_tendsto disk hdisk z

theorem replacementLimit_le_envelope (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ data.Y) (z : ℂ) :
    sequence.replacementLimit disk z ≤
      perronEnvelope data ((chartAt ℂ disk.base).symm z) := by
  apply ciSup_le
  intro n
  exact (sequence.replacement_mem disk hdisk n).le_envelope _

theorem replacementLimit_eq_envelope_at (sequence : IncreasingPerronSequence data)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ data.Y) {x : X}
    (hx : x ∈ (chartAt ℂ disk.base).source)
    (htendsto : Tendsto (fun n => sequence.u n x) atTop (𝓝 (perronEnvelope data x))) :
    sequence.replacementLimit disk (chartAt ℂ disk.base x) = perronEnvelope data x := by
  have hreplacement : Tendsto (fun n => sequence.replacement disk n x) atTop
      (𝓝 (perronEnvelope data x)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le htendsto tendsto_const_nhds
    · exact fun n => (sequence.replacement disk n).original_le
        (sequence.mem n).subharmonicOn hdisk x
    · exact fun n => (sequence.replacement_mem disk hdisk n).le_envelope x
  have hcoordinate : Tendsto
      (fun n => sequence.replacementInCoordinates disk n (chartAt ℂ disk.base x)) atTop
      (𝓝 (perronEnvelope data x)) := by
    simpa only [replacementInCoordinates, (chartAt ℂ disk.base).left_inv hx] using hreplacement
  exact tendsto_nhds_unique (sequence.replacementInCoordinates_tendsto disk hdisk _) hcoordinate

theorem replacement_le_of_le {first second : IncreasingPerronSequence data}
    (hseq : ∀ n x, first.u n x ≤ second.u n x)
    (disk : CoordinateDiskData X) (x : X) (n : ℕ) :
    first.replacement disk n x ≤ second.replacement disk n x := by
  by_cases hx : x ∈ disk.closedDisk
  · apply disk.leOn_closedDisk
      ((first.replacement disk n).continuous (first.mem n).continuous).continuousOn
      ((second.replacement disk n).continuous (second.mem n).continuous).continuousOn
      (first.replacement disk n).chartwiseHarmonicOn_openDisk
      (second.replacement disk n).chartwiseHarmonicOn_openDisk
      (fun y hy => ?_) x hx
    rw [(first.replacement disk n).eq_original_on_boundaryCircle hy,
      (second.replacement disk n).eq_original_on_boundaryCircle hy]
    exact hseq n y
  · rw [(first.replacement disk n).eq_original_off_closedDisk (mem_compl hx),
      (second.replacement disk n).eq_original_off_closedDisk (mem_compl hx)]
    exact hseq n x

theorem replacementLimit_le_of_le {first second : IncreasingPerronSequence data}
    (hseq : ∀ n x, first.u n x ≤ second.u n x)
    (disk : CoordinateDiskData X) (hdisk : disk.closedDisk ⊆ data.Y) (z : ℂ) :
    first.replacementLimit disk z ≤ second.replacementLimit disk z := by
  apply ciSup_le
  intro n
  exact (first.replacement_le_of_le hseq disk _ n).trans
    (le_ciSup (second.replacementInCoordinates_bddAbove disk hdisk z) n)

end IncreasingPerronSequence

theorem harmonic_eq_of_le_of_eq_center {f g : ℂ → ℝ} {c : ℂ} {R : NNReal}
    (hR : 0 < R) (hf : HarmonicOnNhd f (ball c R))
    (hg : HarmonicOnNhd g (ball c R))
    (hle : ∀ z ∈ ball c R, f z ≤ g z) (hcenter : f c = g c) :
    EqOn f g (ball c R) := by
  intro z hz
  let ρ : NNReal := ⟨(dist z c + (R : ℝ)) / 2, by positivity⟩
  have hρ_pos : 0 < ρ := by
    change 0 < (dist z c + (R : ℝ)) / 2
    positivity
  have hρR : (ρ : ℝ) < R := by
    change (dist z c + (R : ℝ)) / 2 < R
    linarith [mem_ball.mp hz]
  have hdistρ : dist z c < ρ := by
    change dist z c < (dist z c + (R : ℝ)) / 2
    linarith [mem_ball.mp hz]
  have hclosed_subset : closedBall c (ρ : ℝ) ⊆ ball c (R : ℝ) := by
    intro w hw
    exact mem_ball.mpr ((mem_closedBall.mp hw).trans_lt hρR)
  let q : ℂ → ℝ := fun w => g w - f w
  have hqHarmonic : HarmonicOnNhd q (closedBall c (ρ : ℝ)) :=
    (hg.sub hf).mono hclosed_subset
  have hqNonneg : ∀ w ∈ closedBall c (ρ : ℝ), 0 ≤ q w := by
    intro w hw
    exact sub_nonneg.mpr (hle w (hclosed_subset hw))
  have hzInner : z ∈ closedBall c (dist z c) := mem_closedBall.mpr le_rfl
  have hbound := harnack_le hρ_pos hdistρ hqHarmonic hqNonneg hzInner
  have hqCenter : q c = 0 := by
    dsimp [q]
    linarith
  rw [hqCenter, mul_zero] at hbound
  exact le_antisymm (hle z hz) (sub_nonpos.mp hbound)

namespace IncreasingPerronSequence

variable {data : TwoDisksData X}

theorem focused_replacementLimit_eq_envelope (disk : CoordinateDiskData X)
    (hdisk : disk.closedDisk ⊆ data.Y) :
    EqOn ((focused (data := data) ((chartAt ℂ disk.base).symm disk.center)).replacementLimit disk)
      (perronEnvelope data ∘ (chartAt ℂ disk.base).symm)
      (ball disk.center disk.radius) := by
  let centerPoint : X := (chartAt ℂ disk.base).symm disk.center
  let centerSequence : IncreasingPerronSequence data := focused centerPoint
  have hcenterTarget : disk.center ∈ (chartAt ℂ disk.base).target :=
    disk.closedBall_subset_target (mem_closedBall_self disk.radius.coe_nonneg)
  have hcenterSource : centerPoint ∈ (chartAt ℂ disk.base).source := by
    exact (chartAt ℂ disk.base).symm.map_source hcenterTarget
  have hchartCenter : chartAt ℂ disk.base centerPoint = disk.center := by
    exact (chartAt ℂ disk.base).right_inv hcenterTarget
  have hcenterLimit : centerSequence.replacementLimit disk disk.center =
      perronEnvelope data centerPoint := by
    rw [← hchartCenter]
    exact centerSequence.replacementLimit_eq_envelope_at disk hdisk hcenterSource
      (focused_tendsto centerPoint)
  intro z hz
  let point : X := (chartAt ℂ disk.base).symm z
  let pointSequence : IncreasingPerronSequence data := focused point
  let combined : IncreasingPerronSequence data := centerSequence.sup pointSequence
  have hzTarget : z ∈ (chartAt ℂ disk.base).target :=
    disk.closedBall_subset_target (ball_subset_closedBall hz)
  have hpointSource : point ∈ (chartAt ℂ disk.base).source := by
    exact (chartAt ℂ disk.base).symm.map_source hzTarget
  have hchartPoint : chartAt ℂ disk.base point = z := by
    exact (chartAt ℂ disk.base).right_inv hzTarget
  have hpointLimit : pointSequence.replacementLimit disk z =
      perronEnvelope data point := by
    rw [← hchartPoint]
    exact pointSequence.replacementLimit_eq_envelope_at disk hdisk hpointSource
      (focused_tendsto point)
  have hcombinedCenter : combined.replacementLimit disk disk.center =
      perronEnvelope data centerPoint := by
    rw [← hchartCenter]
    exact combined.replacementLimit_eq_envelope_at disk hdisk hcenterSource
      (sup_tendsto_of_left (focused_tendsto centerPoint))
  have hcenter_le_combined : ∀ w,
      centerSequence.replacementLimit disk w ≤ combined.replacementLimit disk w := by
    intro w
    exact replacementLimit_le_of_le
      (fun n x => centerSequence.le_sup_left pointSequence n x) disk hdisk w
  have hpoint_le_combined : ∀ w,
      pointSequence.replacementLimit disk w ≤ combined.replacementLimit disk w := by
    intro w
    exact replacementLimit_le_of_le
      (fun n x => centerSequence.le_sup_right pointSequence n x) disk hdisk w
  have hcenter_eq_combined : EqOn (centerSequence.replacementLimit disk)
      (combined.replacementLimit disk) (ball disk.center disk.radius) := by
    apply harmonic_eq_of_le_of_eq_center disk.radius_pos
      (centerSequence.harmonic_replacementLimit disk hdisk)
      (combined.harmonic_replacementLimit disk hdisk)
      (fun w _ => hcenter_le_combined w)
    rw [hcenterLimit, hcombinedCenter]
  have hle : centerSequence.replacementLimit disk z ≤ perronEnvelope data point := by
    exact centerSequence.replacementLimit_le_envelope disk hdisk z
  have hge : perronEnvelope data point ≤ centerSequence.replacementLimit disk z := by
    calc
      perronEnvelope data point = pointSequence.replacementLimit disk z := hpointLimit.symm
      _ ≤ combined.replacementLimit disk z := hpoint_le_combined z
      _ = centerSequence.replacementLimit disk z := (hcenter_eq_combined hz).symm
  change centerSequence.replacementLimit disk z = perronEnvelope data point
  exact le_antisymm hle hge

end IncreasingPerronSequence

theorem chartwiseHarmonicOn_perronEnvelope :
    ChartwiseHarmonicOn (perronEnvelope data) data.Y := by
  intro x hx
  let targetInY : Set ℂ :=
    (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' data.Y
  have htargetInYOpen : IsOpen targetInY :=
    (chartAt ℂ x).symm.isOpen_inter_preimage data.isOpen_Y
  have hxTargetInY : chartAt ℂ x x ∈ targetInY := by
    constructor
    · exact (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    · change (chartAt ℂ x).symm (chartAt ℂ x x) ∈ data.Y
      simpa only [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hx
  obtain ⟨ε, hε, hεSubset⟩ :=
    Metric.isOpen_iff.mp htargetInYOpen _ hxTargetInY
  let radius : NNReal := ⟨ε / 2, (half_pos hε).le⟩
  have hradius : 0 < radius := by
    change 0 < ε / 2
    positivity
  have hclosedSubset : closedBall (chartAt ℂ x x) radius ⊆ targetInY := by
    apply Subset.trans (closedBall_subset_ball ?_) hεSubset
    change ε / 2 < ε
    linarith
  let disk : CoordinateDiskData X := {
    base := x
    center := chartAt ℂ x x
    radius := radius
    radius_pos := hradius
    closedBall_subset_target := fun z hz => (hclosedSubset hz).1
  }
  have hdisk : disk.closedDisk ⊆ data.Y := by
    intro y hy
    have hmem := (hclosedSubset hy.2).2
    change (chartAt ℂ x).symm (chartAt ℂ x y) ∈ data.Y at hmem
    simpa only [(chartAt ℂ x).left_inv hy.1] using hmem
  let sequence : IncreasingPerronSequence data :=
    IncreasingPerronSequence.focused ((chartAt ℂ disk.base).symm disk.center)
  have heq := IncreasingPerronSequence.focused_replacementLimit_eq_envelope
    (data := data) disk hdisk
  have hcenterBall : chartAt ℂ x x ∈ ball disk.center disk.radius := by
    exact mem_ball_self hradius
  have heventually : sequence.replacementLimit disk =ᶠ[𝓝 (chartAt ℂ x x)]
      inChart (perronEnvelope data) x := by
    filter_upwards [isOpen_ball.eventually_mem hcenterBall] with z hz
    simpa only [sequence, disk, Function.comp_apply, inChart] using heq hz
  have hharmonic := sequence.harmonic_replacementLimit disk hdisk
      (chartAt ℂ x x) hcenterBall
  exact (harmonicAt_congr_nhds heventually).mp hharmonic

end
end Submission.Rado
