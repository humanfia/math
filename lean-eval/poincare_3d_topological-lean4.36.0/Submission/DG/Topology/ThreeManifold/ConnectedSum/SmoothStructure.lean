-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/InteriorChart.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SeamChart.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SmoothStructure.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Collar
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Defs
import Submission.DG.Topology.Manifold.OpenCoverAtlas
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Atlas

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/InteriorChart.lean ======
section


open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] Classical.propDecidable

namespace DifferentialGeometry.Topology

namespace ConnectedSumQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  {n : ℕ}

variable (c : BallChart n I M) (d : BallChart n J N)
  (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

section DefaultPoint

variable (hn : 0 < n)

def spherePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩

theorem norm_spherePoint : ‖(spherePoint hn : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [spherePoint]

def leftDefault : c.Punctured :=
  c.radialMap (spherePoint hn) (3 / 2) ⟨by norm_num, by norm_num⟩

def rightDefault : d.Punctured :=
  d.radialMap (spherePoint hn) (3 / 2) ⟨by norm_num, by norm_num⟩

theorem leftDefault_val :
    (leftDefault c hn : M) = c.chart ((3 / 2 : ℝ) • (spherePoint hn : EuclideanSpace ℝ (Fin n))) :=
  BallChart.radialMap_val c (spherePoint hn) (3 / 2) _

theorem leftDefault_mem_interior [T2Space M] : (leftDefault c hn : M) ∈ (c.interior : Set M) := by
  change (leftDefault c hn : M) ∉ c.chart '' Metric.closedBall 0 1
  rw [leftDefault_val]
  rintro ⟨y, hy, heq⟩
  have hy1 : ‖y‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hsource : (3 / 2 : ℝ) • (spherePoint hn : EuclideanSpace ℝ (Fin n)) ∈ c.chart.source :=
    c.closedBall_subset_source (by
      rw [Metric.mem_closedBall, dist_zero_right,
        BallChart.norm_radial (spherePoint hn) (by norm_num)]
      norm_num)
  have hyz : y = (3 / 2 : ℝ) • (spherePoint hn : EuclideanSpace ℝ (Fin n)) :=
    c.chart.toPartialEquiv.injOn (c.closedBall_one_subset_source hy) hsource heq
  have hnorm : ‖y‖ = 3 / 2 := by
    rw [hyz, BallChart.norm_radial (spherePoint hn) (by norm_num)]
  linarith

end DefaultPoint

section Left

variable [T2Space M]

def leftRegion (f : OpenPartialHomeomorph M H) : Set c.Punctured :=
  Subtype.val ⁻¹' (f.source ∩ (c.interior : Set M))

@[simp]
theorem mem_leftRegion (f : OpenPartialHomeomorph M H) (p : c.Punctured) :
    p ∈ leftRegion c f ↔ (p : M) ∈ f.source ∧ (p : M) ∈ (c.interior : Set M) :=
  Iff.rfl

theorem isOpen_leftRegion (f : OpenPartialHomeomorph M H) : IsOpen (leftRegion c f) :=
  (f.open_source.inter c.interior.isOpen).preimage continuous_subtype_val

theorem leftRegion_disjoint_seam (f : OpenPartialHomeomorph M H) :
    ∀ z, c.boundaryMap z ∉ leftRegion c f := by
  intro z hp
  have hmem : (c.boundaryMap z : M) ∈ c.chart '' Metric.closedBall 0 1 :=
    ⟨(z : EuclideanSpace ℝ (Fin n)),
      by simp [Metric.mem_closedBall],
      rfl⟩
  exact (BallChart.mem_interior (c := c)).mp hp.2 hmem

def leftTarget (f : OpenPartialHomeomorph M H) : Set (ConnectedSumQuotient c d a) :=
  inl c d a '' leftRegion c f

theorem mem_leftTarget (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a) :
    x ∈ leftTarget c d a f ↔ ∃ p : c.Punctured, p ∈ leftRegion c f ∧ inl c d a p = x :=
  Iff.rfl

theorem isOpen_leftTarget (f : OpenPartialHomeomorph M H) : IsOpen (leftTarget c d a f) :=
  isOpen_image_inl c d a (isOpen_leftRegion c f) (leftRegion_disjoint_seam c f)

def leftChartSource (f : OpenPartialHomeomorph M H) : Set H :=
  f '' (f.source ∩ (c.interior : Set M))

theorem mem_leftChartSource (f : OpenPartialHomeomorph M H) (y : H) :
    y ∈ leftChartSource c f ↔ y ∈ f.target ∧ f.symm y ∈ (c.interior : Set M) := by
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨f.map_source hx1, ?_⟩
    rwa [f.left_inv hx1]
  · rintro ⟨hy, hys⟩
    exact ⟨f.symm y, ⟨f.map_target hy, hys⟩, f.right_inv hy⟩

theorem isOpen_leftChartSource (f : OpenPartialHomeomorph M H) :
    IsOpen (leftChartSource c f) :=
  f.isOpen_image_of_subset_source (f.open_source.inter c.interior.isOpen) Set.inter_subset_left

theorem leftChartSource_subset_target (f : OpenPartialHomeomorph M H) :
    leftChartSource c f ⊆ f.target :=
  fun _ hy => ((mem_leftChartSource c f _).mp hy).1

theorem symm_mem_of_mem_leftChartSource (f : OpenPartialHomeomorph M H) (y : H)
    (hy : y ∈ leftChartSource c f) :
    f.symm y ∈ f.source ∩ (c.interior : Set M) := by
  obtain ⟨x, ⟨hx1, hx2⟩, hxy⟩ := hy
  rw [← hxy, f.left_inv hx1]
  exact ⟨hx1, hx2⟩

def leftCoord (hn : 0 < n) (f : OpenPartialHomeomorph M H) (y : H) : c.Punctured :=
  if h : y ∈ leftChartSource c f then
    ⟨f.symm y, fun hmem =>
      (BallChart.mem_interior (c := c)).mp (symm_mem_of_mem_leftChartSource c f y h).2
        (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
  else leftDefault c hn

theorem leftCoord_val_of_mem (hn : 0 < n) (f : OpenPartialHomeomorph M H) (y : H)
    (hy : y ∈ leftChartSource c f) : (leftCoord c hn f y : M) = f.symm y := by
  rw [leftCoord, dite_eq_left hy]

theorem leftCoord_mem_leftRegion (hn : 0 < n) (f : OpenPartialHomeomorph M H) (y : H)
    (hy : y ∈ leftChartSource c f) : leftCoord c hn f y ∈ leftRegion c f := by
  rw [mem_leftRegion]
  obtain ⟨h1, h2⟩ := symm_mem_of_mem_leftChartSource c f y hy
  exact ⟨by rw [leftCoord_val_of_mem c hn f y hy]; exact h1,
    by rw [leftCoord_val_of_mem c hn f y hy]; exact h2⟩

def leftToFun (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    H → ConnectedSumQuotient c d a :=
  fun y => inl c d a (leftCoord c hn f y)

def leftSubtypeMap (f : OpenPartialHomeomorph M H) :
    ↥(leftChartSource c f) → c.Punctured :=
  fun y => ⟨f.symm (y : H), fun hmem =>
    (BallChart.mem_interior (c := c)).mp
      (symm_mem_of_mem_leftChartSource c f (y : H) y.2).2
      (Set.image_mono Metric.ball_subset_closedBall hmem)⟩

theorem leftSubtypeMap_val (f : OpenPartialHomeomorph M H) (y : ↥(leftChartSource c f)) :
    (leftSubtypeMap c f y : M) = f.symm (y : H) := rfl

theorem leftCoord_eq_leftSubtypeMap (hn : 0 < n) (f : OpenPartialHomeomorph M H)
    (y : ↥(leftChartSource c f)) :
    leftCoord c hn f (y : H) = leftSubtypeMap c f y :=
  Subtype.ext (leftCoord_val_of_mem c hn f (y : H) y.2)

theorem leftToFun_comp_subtype_val (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    leftToFun c d a hn f ∘ (Subtype.val : ↥(leftChartSource c f) → H) =
      inl c d a ∘ leftSubtypeMap c f := by
  funext y
  exact congrArg (inl c d a) (leftCoord_eq_leftSubtypeMap c hn f y)

theorem leftSubtypeMap_continuous (f : OpenPartialHomeomorph M H) :
    Continuous (leftSubtypeMap c f) := by
  have hbase : Continuous fun y : ↥(leftChartSource c f) => f.symm (y : H) :=
    f.continuousOn_symm.comp_continuous continuous_subtype_val
      (fun y => leftChartSource_subset_target c f y.2)
  exact hbase.subtype_mk _

theorem leftToFun_continuousOn (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    ContinuousOn (leftToFun c d a hn f) (leftChartSource c f) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((continuous_inl c d a).comp (leftSubtypeMap_continuous c f)).congr fun y => ?_
  exact congrArg (inl c d a) (leftCoord_eq_leftSubtypeMap c hn f y).symm

theorem leftSubtypeMap_image_subset (f : OpenPartialHomeomorph M H)
    (V : Set ↥(leftChartSource c f)) : leftSubtypeMap c f '' V ⊆ leftRegion c f := by
  rintro p ⟨y, -, rfl⟩
  rw [mem_leftRegion]
  exact symm_mem_of_mem_leftChartSource c f (y : H) y.2

theorem isOpen_leftSubtypeMap_image (f : OpenPartialHomeomorph M H)
    {V : Set ↥(leftChartSource c f)} (hV : IsOpen V) :
    IsOpen (leftSubtypeMap c f '' V) := by
  have hVopen : IsOpen ((Subtype.val : ↥(leftChartSource c f) → H) '' V) :=
    (isOpen_leftChartSource c f).isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hW : IsOpen (f.symm '' ((Subtype.val : ↥(leftChartSource c f) → H) '' V)) :=
    f.isOpen_image_symm_of_subset_target hVopen (by
      rintro z ⟨y, -, rfl⟩
      exact leftChartSource_subset_target c f y.2)
  have heq : leftSubtypeMap c f '' V =
      Subtype.val ⁻¹' (f.symm '' ((Subtype.val : ↥(leftChartSource c f) → H) '' V)) := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y : H), ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, hzy⟩
      exact ⟨y, hy, Subtype.ext hzy⟩
  rw [heq]
  exact hW.preimage continuous_subtype_val

theorem leftToFun_openMap (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    IsOpenMap ((leftChartSource c f).domRestrict (leftToFun c d a hn f)) := by
  intro V hV
  have himg : (leftChartSource c f).domRestrict (leftToFun c d a hn f) '' V =
      leftToFun c d a hn f '' ((Subtype.val : ↥(leftChartSource c f) → H) '' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨(y : H), ⟨y, hy, rfl⟩, hxy⟩
    · rintro ⟨y, ⟨y', hy', hyy'⟩, hxy⟩
      refine ⟨y', hy', ?_⟩
      change leftToFun c d a hn f (y' : H) = x
      rw [hyy']
      exact hxy
  rw [himg]
  rw [← Set.image_comp, leftToFun_comp_subtype_val c d a hn f, Set.image_comp]
  refine isOpen_image_inl c d a (isOpen_leftSubtypeMap_image c f hV) ?_
  exact fun z hz => leftRegion_disjoint_seam c f z (leftSubtypeMap_image_subset c f V hz)

theorem leftTargetExists (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) :
    ∃ p : c.Punctured, p ∈ leftRegion c f ∧ inl c d a p = x :=
  (mem_leftTarget c d a f x).mp hx

def leftWitness (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) : c.Punctured :=
  Classical.choose (leftTargetExists c d a f x hx)

theorem leftWitness_mem (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) : leftWitness c d a f x hx ∈ leftRegion c f :=
  (Classical.choose_spec (leftTargetExists c d a f x hx)).1

theorem inl_leftWitness (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) : inl c d a (leftWitness c d a f x hx) = x :=
  (Classical.choose_spec (leftTargetExists c d a f x hx)).2

variable [Nonempty H]

def leftInvFun (f : OpenPartialHomeomorph M H) :
    ConnectedSumQuotient c d a → H :=
  fun x => if h : x ∈ leftTarget c d a f then
    f ((leftWitness c d a f x h : c.Punctured) : M) else Classical.arbitrary H

theorem leftInvFun_of_mem (f : OpenPartialHomeomorph M H) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ leftTarget c d a f) :
    leftInvFun c d a f x = f ((leftWitness c d a f x hx : c.Punctured) : M) := by
  rw [leftInvFun, dite_eq_left hx]

def leftPartialEquiv (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    PartialEquiv H (ConnectedSumQuotient c d a) where
  toFun := leftToFun c d a hn f
  invFun := leftInvFun c d a f
  source := leftChartSource c f
  target := leftTarget c d a f
  map_source' := by
    intro y hy
    exact ⟨leftCoord c hn f y, leftCoord_mem_leftRegion c hn f y hy, rfl⟩
  map_target' := by
    intro x hx
    rw [leftInvFun_of_mem c d a f x hx]
    exact ⟨(leftWitness c d a f x hx : c.Punctured),
      leftWitness_mem c d a f x hx, rfl⟩
  left_inv' := by
    intro y hy
    have hx : leftToFun c d a hn f y ∈ leftTarget c d a f :=
      ⟨leftCoord c hn f y, leftCoord_mem_leftRegion c hn f y hy, rfl⟩
    rw [leftInvFun_of_mem c d a f _ hx]
    have hchoose : (leftWitness c d a f (leftToFun c d a hn f y) hx : c.Punctured) =
        leftCoord c hn f y :=
      inl_injective c d a (inl_leftWitness c d a f _ hx)
    rw [hchoose, leftCoord_val_of_mem c hn f y hy]
    exact f.right_inv (leftChartSource_subset_target c f hy)
  right_inv' := by
    intro x hx
    rw [leftInvFun_of_mem c d a f x hx]
    set p := leftWitness c d a f x hx
    have hp : p ∈ leftRegion c f := leftWitness_mem c d a f x hx
    have hpx : inl c d a p = x := inl_leftWitness c d a f x hx
    have hsrc : f (p : M) ∈ leftChartSource c f :=
      ⟨(p : M), ⟨hp.1, hp.2⟩, rfl⟩
    have hcoord : leftCoord c hn f (f (p : M)) = p := by
      apply Subtype.ext
      rw [leftCoord_val_of_mem c hn f (f (p : M)) hsrc, f.left_inv hp.1]
    rw [leftToFun, hcoord]
    exact hpx

def leftChart (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph H (ConnectedSumQuotient c d a) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (leftPartialEquiv c d a hn f)
    (leftToFun_continuousOn c d a hn f) (leftToFun_openMap c d a hn f)
    (isOpen_leftChartSource c f)

@[simp]
theorem leftChart_source (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    (leftChart c d a hn f).source = leftChartSource c f := rfl

@[simp]
theorem leftChart_target (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    (leftChart c d a hn f).target = leftTarget c d a f := rfl

@[simp]
theorem leftChart_apply (hn : 0 < n) (f : OpenPartialHomeomorph M H) (y : H) :
    leftChart c d a hn f y = inl c d a (leftCoord c hn f y) := rfl

theorem leftChart_symm_apply_inl (hn : 0 < n) (f : OpenPartialHomeomorph M H)
    {p : c.Punctured} (hp : p ∈ leftRegion c f) :
    (leftChart c d a hn f).symm (inl c d a p) = f (p : M) := by
  have hx : inl c d a p ∈ leftTarget c d a f := ⟨p, hp, rfl⟩
  change leftInvFun c d a f (inl c d a p) = f (p : M)
  rw [leftInvFun_of_mem c d a f (inl c d a p) hx]
  have hchoose : (leftWitness c d a f (inl c d a p) hx : c.Punctured) = p :=
    inl_injective c d a (inl_leftWitness c d a f (inl c d a p) hx)
  rw [hchoose]

theorem mem_leftChart_target_of_mem_source (hn : 0 < n) (f : OpenPartialHomeomorph M H)
    {u : c.interior} (hu : (u : M) ∈ f.source) :
    inl c d a (c.interiorToPunctured u) ∈ (leftChart c d a hn f).target := by
  have hmem : f (u : M) ∈ leftChartSource c f := ⟨(u : M), ⟨hu, u.2⟩, rfl⟩
  rw [leftChart_target]
  refine ⟨leftCoord c hn f (f (u : M)), leftCoord_mem_leftRegion c hn f _ hmem, ?_⟩
  refine congrArg (inl c d a) (Subtype.ext ?_)
  rw [leftCoord_val_of_mem c hn f (f (u : M)) hmem, f.left_inv hu]
  exact (BallChart.interiorToPunctured_val c u).symm

theorem exists_leftChart_mem_target_of_interior (hn : 0 < n) (u : c.interior) :
    ∃ f : OpenPartialHomeomorph M H, f ∈ atlas H M ∧
      inl c d a (c.interiorToPunctured u) ∈ (leftChart c d a hn f).target :=
  ⟨chartAt H (u : M), chart_mem_atlas H _, mem_leftChart_target_of_mem_source c d a hn _
    (mem_chart_source H (u : M))⟩

end Left

section Right

variable [T2Space N]

def rightRegion (g : OpenPartialHomeomorph N K) : Set d.Punctured :=
  Subtype.val ⁻¹' (g.source ∩ (d.interior : Set N))

@[simp]
theorem mem_rightRegion (g : OpenPartialHomeomorph N K) (q : d.Punctured) :
    q ∈ rightRegion d g ↔ (q : N) ∈ g.source ∧ (q : N) ∈ (d.interior : Set N) :=
  Iff.rfl

theorem isOpen_rightRegion (g : OpenPartialHomeomorph N K) : IsOpen (rightRegion d g) :=
  (g.open_source.inter d.interior.isOpen).preimage continuous_subtype_val

theorem rightRegion_disjoint_seam (g : OpenPartialHomeomorph N K) :
    ∀ z, d.boundaryMap z ∉ rightRegion d g := by
  intro z hq
  have hmem : (d.boundaryMap z : N) ∈ d.chart '' Metric.closedBall 0 1 :=
    ⟨(z : EuclideanSpace ℝ (Fin n)),
      by simp [Metric.mem_closedBall],
      rfl⟩
  exact (BallChart.mem_interior (c := d)).mp hq.2 hmem

def rightTarget (g : OpenPartialHomeomorph N K) : Set (ConnectedSumQuotient c d a) :=
  inr c d a '' rightRegion d g

theorem mem_rightTarget (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a) :
    x ∈ rightTarget c d a g ↔ ∃ q : d.Punctured, q ∈ rightRegion d g ∧ inr c d a q = x :=
  Iff.rfl

theorem isOpen_rightTarget (g : OpenPartialHomeomorph N K) : IsOpen (rightTarget c d a g) :=
  isOpen_image_inr c d a (isOpen_rightRegion d g) (rightRegion_disjoint_seam d g)

def rightChartSource (g : OpenPartialHomeomorph N K) : Set K :=
  g '' (g.source ∩ (d.interior : Set N))

theorem mem_rightChartSource (g : OpenPartialHomeomorph N K) (z : K) :
    z ∈ rightChartSource d g ↔ z ∈ g.target ∧ g.symm z ∈ (d.interior : Set N) := by
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨g.map_source hx1, ?_⟩
    rwa [g.left_inv hx1]
  · rintro ⟨hz, hzs⟩
    exact ⟨g.symm z, ⟨g.map_target hz, hzs⟩, g.right_inv hz⟩

theorem isOpen_rightChartSource (g : OpenPartialHomeomorph N K) :
    IsOpen (rightChartSource d g) :=
  g.isOpen_image_of_subset_source (g.open_source.inter d.interior.isOpen) Set.inter_subset_left

theorem rightChartSource_subset_target (g : OpenPartialHomeomorph N K) :
    rightChartSource d g ⊆ g.target :=
  fun _ hz => ((mem_rightChartSource d g _).mp hz).1

theorem symm_mem_of_mem_rightChartSource (g : OpenPartialHomeomorph N K) (z : K)
    (hz : z ∈ rightChartSource d g) :
    g.symm z ∈ g.source ∩ (d.interior : Set N) := by
  obtain ⟨x, ⟨hx1, hx2⟩, hxz⟩ := hz
  rw [← hxz, g.left_inv hx1]
  exact ⟨hx1, hx2⟩

def rightCoord (hn : 0 < n) (g : OpenPartialHomeomorph N K) (z : K) : d.Punctured :=
  if h : z ∈ rightChartSource d g then
    ⟨g.symm z, fun hmem =>
      (BallChart.mem_interior (c := d)).mp (symm_mem_of_mem_rightChartSource d g z h).2
        (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
  else rightDefault d hn

theorem rightCoord_val_of_mem (hn : 0 < n) (g : OpenPartialHomeomorph N K) (z : K)
    (hz : z ∈ rightChartSource d g) : (rightCoord d hn g z : N) = g.symm z := by
  rw [rightCoord, dite_eq_left hz]

theorem rightCoord_mem_rightRegion (hn : 0 < n) (g : OpenPartialHomeomorph N K) (z : K)
    (hz : z ∈ rightChartSource d g) : rightCoord d hn g z ∈ rightRegion d g := by
  rw [mem_rightRegion]
  obtain ⟨h1, h2⟩ := symm_mem_of_mem_rightChartSource d g z hz
  exact ⟨by rw [rightCoord_val_of_mem d hn g z hz]; exact h1,
    by rw [rightCoord_val_of_mem d hn g z hz]; exact h2⟩

def rightToFun (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    K → ConnectedSumQuotient c d a :=
  fun z => inr c d a (rightCoord d hn g z)

def rightSubtypeMap (g : OpenPartialHomeomorph N K) :
    ↥(rightChartSource d g) → d.Punctured :=
  fun z => ⟨g.symm (z : K), fun hmem =>
    (BallChart.mem_interior (c := d)).mp
      (symm_mem_of_mem_rightChartSource d g (z : K) z.2).2
      (Set.image_mono Metric.ball_subset_closedBall hmem)⟩

theorem rightSubtypeMap_val (g : OpenPartialHomeomorph N K) (z : ↥(rightChartSource d g)) :
    (rightSubtypeMap d g z : N) = g.symm (z : K) := rfl

theorem rightCoord_eq_rightSubtypeMap (hn : 0 < n) (g : OpenPartialHomeomorph N K)
    (z : ↥(rightChartSource d g)) :
    rightCoord d hn g (z : K) = rightSubtypeMap d g z :=
  Subtype.ext (rightCoord_val_of_mem d hn g (z : K) z.2)

theorem rightToFun_comp_subtype_val (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    rightToFun c d a hn g ∘ (Subtype.val : ↥(rightChartSource d g) → K) =
      inr c d a ∘ rightSubtypeMap d g := by
  funext z
  exact congrArg (inr c d a) (rightCoord_eq_rightSubtypeMap d hn g z)

theorem rightSubtypeMap_continuous (g : OpenPartialHomeomorph N K) :
    Continuous (rightSubtypeMap d g) := by
  have hbase : Continuous fun z : ↥(rightChartSource d g) => g.symm (z : K) :=
    g.continuousOn_symm.comp_continuous continuous_subtype_val
      (fun z => rightChartSource_subset_target d g z.2)
  exact hbase.subtype_mk _

theorem rightToFun_continuousOn (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    ContinuousOn (rightToFun c d a hn g) (rightChartSource d g) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((continuous_inr c d a).comp (rightSubtypeMap_continuous d g)).congr fun z => ?_
  exact congrArg (inr c d a) (rightCoord_eq_rightSubtypeMap d hn g z).symm

theorem rightSubtypeMap_image_subset (g : OpenPartialHomeomorph N K)
    (V : Set ↥(rightChartSource d g)) : rightSubtypeMap d g '' V ⊆ rightRegion d g := by
  rintro q ⟨z, -, rfl⟩
  rw [mem_rightRegion]
  exact symm_mem_of_mem_rightChartSource d g (z : K) z.2

theorem isOpen_rightSubtypeMap_image (g : OpenPartialHomeomorph N K)
    {V : Set ↥(rightChartSource d g)} (hV : IsOpen V) :
    IsOpen (rightSubtypeMap d g '' V) := by
  have hVopen : IsOpen ((Subtype.val : ↥(rightChartSource d g) → K) '' V) :=
    (isOpen_rightChartSource d g).isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hW : IsOpen (g.symm '' ((Subtype.val : ↥(rightChartSource d g) → K) '' V)) :=
    g.isOpen_image_symm_of_subset_target hVopen (by
      rintro z ⟨y, -, rfl⟩
      exact rightChartSource_subset_target d g y.2)
  have heq : rightSubtypeMap d g '' V =
      Subtype.val ⁻¹' (g.symm '' ((Subtype.val : ↥(rightChartSource d g) → K) '' V)) := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z : K), ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨z, hz, rfl⟩, hwq⟩
      exact ⟨z, hz, Subtype.ext hwq⟩
  rw [heq]
  exact hW.preimage continuous_subtype_val

theorem rightToFun_openMap (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    IsOpenMap ((rightChartSource d g).domRestrict (rightToFun c d a hn g)) := by
  intro V hV
  have himg : (rightChartSource d g).domRestrict (rightToFun c d a hn g) '' V =
      rightToFun c d a hn g '' ((Subtype.val : ↥(rightChartSource d g) → K) '' V) := by
    ext x
    constructor
    · rintro ⟨z, hz, hxz⟩
      exact ⟨(z : K), ⟨z, hz, rfl⟩, hxz⟩
    · rintro ⟨w, ⟨z, hz, hzw⟩, hwx⟩
      refine ⟨z, hz, ?_⟩
      change rightToFun c d a hn g (z : K) = x
      rw [hzw]
      exact hwx
  rw [himg]
  rw [← Set.image_comp, rightToFun_comp_subtype_val c d a hn g, Set.image_comp]
  refine isOpen_image_inr c d a (isOpen_rightSubtypeMap_image d g hV) ?_
  exact fun z hz => rightRegion_disjoint_seam d g z (rightSubtypeMap_image_subset d g V hz)

theorem rightTargetExists (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) :
    ∃ q : d.Punctured, q ∈ rightRegion d g ∧ inr c d a q = x :=
  (mem_rightTarget c d a g x).mp hx

def rightWitness (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) : d.Punctured :=
  Classical.choose (rightTargetExists c d a g x hx)

theorem rightWitness_mem (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) : rightWitness c d a g x hx ∈ rightRegion d g :=
  (Classical.choose_spec (rightTargetExists c d a g x hx)).1

theorem inr_rightWitness (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) : inr c d a (rightWitness c d a g x hx) = x :=
  (Classical.choose_spec (rightTargetExists c d a g x hx)).2

variable [Nonempty K]

def rightInvFun (g : OpenPartialHomeomorph N K) :
    ConnectedSumQuotient c d a → K :=
  fun x => if h : x ∈ rightTarget c d a g then
    g ((rightWitness c d a g x h : d.Punctured) : N) else Classical.arbitrary K

theorem rightInvFun_of_mem (g : OpenPartialHomeomorph N K) (x : ConnectedSumQuotient c d a)
    (hx : x ∈ rightTarget c d a g) :
    rightInvFun c d a g x = g ((rightWitness c d a g x hx : d.Punctured) : N) := by
  rw [rightInvFun, dite_eq_left hx]

def rightPartialEquiv (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    PartialEquiv K (ConnectedSumQuotient c d a) where
  toFun := rightToFun c d a hn g
  invFun := rightInvFun c d a g
  source := rightChartSource d g
  target := rightTarget c d a g
  map_source' := by
    intro z hz
    exact ⟨rightCoord d hn g z, rightCoord_mem_rightRegion d hn g z hz, rfl⟩
  map_target' := by
    intro x hx
    rw [rightInvFun_of_mem c d a g x hx]
    exact ⟨(rightWitness c d a g x hx : d.Punctured),
      rightWitness_mem c d a g x hx, rfl⟩
  left_inv' := by
    intro z hz
    have hx : rightToFun c d a hn g z ∈ rightTarget c d a g :=
      ⟨rightCoord d hn g z, rightCoord_mem_rightRegion d hn g z hz, rfl⟩
    rw [rightInvFun_of_mem c d a g _ hx]
    have hchoose : (rightWitness c d a g (rightToFun c d a hn g z) hx : d.Punctured) =
        rightCoord d hn g z :=
      inr_injective c d a (inr_rightWitness c d a g _ hx)
    rw [hchoose, rightCoord_val_of_mem d hn g z hz]
    exact g.right_inv (rightChartSource_subset_target d g hz)
  right_inv' := by
    intro x hx
    rw [rightInvFun_of_mem c d a g x hx]
    set q := rightWitness c d a g x hx
    have hq : q ∈ rightRegion d g := rightWitness_mem c d a g x hx
    have hqx : inr c d a q = x := inr_rightWitness c d a g x hx
    have hsrc : g (q : N) ∈ rightChartSource d g := ⟨(q : N), ⟨hq.1, hq.2⟩, rfl⟩
    have hcoord : rightCoord d hn g (g (q : N)) = q := by
      apply Subtype.ext
      rw [rightCoord_val_of_mem d hn g (g (q : N)) hsrc, g.left_inv hq.1]
    rw [rightToFun, hcoord]
    exact hqx

def rightChart (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    OpenPartialHomeomorph K (ConnectedSumQuotient c d a) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (rightPartialEquiv c d a hn g)
    (rightToFun_continuousOn c d a hn g) (rightToFun_openMap c d a hn g)
    (isOpen_rightChartSource d g)

@[simp]
theorem rightChart_source (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    (rightChart c d a hn g).source = rightChartSource d g := rfl

@[simp]
theorem rightChart_target (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    (rightChart c d a hn g).target = rightTarget c d a g := rfl

@[simp]
theorem rightChart_apply (hn : 0 < n) (g : OpenPartialHomeomorph N K) (z : K) :
    rightChart c d a hn g z = inr c d a (rightCoord d hn g z) := rfl

theorem rightChart_symm_apply_inr (hn : 0 < n) (g : OpenPartialHomeomorph N K)
    {q : d.Punctured} (hq : q ∈ rightRegion d g) :
    (rightChart c d a hn g).symm (inr c d a q) = g (q : N) := by
  have hx : inr c d a q ∈ rightTarget c d a g := ⟨q, hq, rfl⟩
  change rightInvFun c d a g (inr c d a q) = g (q : N)
  rw [rightInvFun_of_mem c d a g (inr c d a q) hx]
  have hchoose : (rightWitness c d a g (inr c d a q) hx : d.Punctured) = q :=
    inr_injective c d a (inr_rightWitness c d a g (inr c d a q) hx)
  rw [hchoose]

theorem mem_rightChart_target_of_mem_source (hn : 0 < n) (g : OpenPartialHomeomorph N K)
    {v : d.interior} (hv : (v : N) ∈ g.source) :
    inr c d a (d.interiorToPunctured v) ∈ (rightChart c d a hn g).target := by
  have hmem : g (v : N) ∈ rightChartSource d g := ⟨(v : N), ⟨hv, v.2⟩, rfl⟩
  rw [rightChart_target]
  refine ⟨rightCoord d hn g (g (v : N)), rightCoord_mem_rightRegion d hn g _ hmem, ?_⟩
  refine congrArg (inr c d a) (Subtype.ext ?_)
  rw [rightCoord_val_of_mem d hn g (g (v : N)) hmem, g.left_inv hv]
  exact (BallChart.interiorToPunctured_val d v).symm

theorem exists_rightChart_mem_target_of_interior (hn : 0 < n) (v : d.interior) :
    ∃ g : OpenPartialHomeomorph N K, g ∈ atlas K N ∧
      inr c d a (d.interiorToPunctured v) ∈ (rightChart c d a hn g).target :=
  ⟨chartAt K (v : N), chart_mem_atlas K _, mem_rightChart_target_of_mem_source c d a hn _
    (mem_chart_source K (v : N))⟩

end Right

section CoverageAll

variable [T2Space M] [T2Space N] [Nonempty H] [Nonempty K]

theorem exists_chart_mem_target_of_mem_interior (hn : 0 < n) (x : ConnectedSumQuotient c d a)
    (hx : (∃ u : c.interior, inl c d a (c.interiorToPunctured u) = x) ∨
      (∃ v : d.interior, inr c d a (d.interiorToPunctured v) = x)) :
    (∃ f : OpenPartialHomeomorph M H, f ∈ atlas H M ∧ x ∈ (leftChart c d a hn f).target) ∨
      ∃ g : OpenPartialHomeomorph N K, g ∈ atlas K N ∧ x ∈ (rightChart c d a hn g).target := by
  rcases hx with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · exact Or.inl (exists_leftChart_mem_target_of_interior c d a hn u)
  · exact Or.inr (exists_rightChart_mem_target_of_interior c d a hn v)

end CoverageAll

section CoverageLeft

variable [T2Space M] [Nonempty H]

theorem leftChart_target_subset_interiorLeft (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    (leftChart c d a hn f).target ⊆
      inl c d a '' (c.interiorToPunctured '' Set.univ) := by
  intro x hx
  rw [leftChart_target] at hx
  obtain ⟨p, hp, rfl⟩ := (mem_leftTarget c d a f x).mp hx
  refine ⟨c.interiorToPunctured ⟨(p : M), hp.2⟩,
    ⟨⟨(p : M), hp.2⟩, Set.mem_univ _, rfl⟩, ?_⟩
  exact congrArg (inl c d a) (Subtype.ext rfl)

end CoverageLeft

section ChartOnManifold

variable [T2Space M] [Nonempty H]

def leftChartOnManifold (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph M (ConnectedSumQuotient c d a) :=
  f.trans (leftChart c d a hn f)

theorem leftChartOnManifold_source (hn : 0 < n) (f : OpenPartialHomeomorph M H) :
    (leftChartOnManifold c d a hn f).source = f.source ∩ (c.interior : Set M) := by
  rw [leftChartOnManifold, OpenPartialHomeomorph.trans_source]
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    obtain ⟨-, hxs⟩ := (mem_leftChartSource c f (f x)).mp hx2
    simpa [f.left_inv hx1] using hxs
  · rintro ⟨hx1, hx2⟩
    exact ⟨hx1, (mem_leftChartSource c f (f x)).mpr
      ⟨f.map_source hx1, by simpa [f.left_inv hx1] using hx2⟩⟩

theorem leftChartOnManifold_apply (hn : 0 < n) (f : OpenPartialHomeomorph M H) {x : M}
    (hx : x ∈ f.source ∩ (c.interior : Set M)) :
    leftChartOnManifold c d a hn f x =
      inl c d a (c.interiorToPunctured ⟨x, hx.2⟩) := by
  have hsrc : f x ∈ leftChartSource c f := ⟨x, hx, rfl⟩
  rw [leftChartOnManifold, OpenPartialHomeomorph.trans_apply, leftChart_apply]
  refine congrArg (inl c d a) (Subtype.ext ?_)
  rw [leftCoord_val_of_mem c hn f (f x) hsrc, f.left_inv hx.1]
  rfl

end ChartOnManifold

section CoverageRight

variable [T2Space N] [Nonempty K]

theorem rightChart_target_subset_interiorRight (hn : 0 < n) (g : OpenPartialHomeomorph N K) :
    (rightChart c d a hn g).target ⊆
      inr c d a '' (d.interiorToPunctured '' Set.univ) := by
  intro x hx
  rw [rightChart_target] at hx
  obtain ⟨q, hq, rfl⟩ := (mem_rightTarget c d a g x).mp hx
  refine ⟨d.interiorToPunctured ⟨(q : N), hq.2⟩,
    ⟨⟨(q : N), hq.2⟩, Set.mem_univ _, rfl⟩, ?_⟩
  exact congrArg (inr c d a) (Subtype.ext rfl)

end CoverageRight

section DisjointTargets

variable [T2Space M] [T2Space N]

theorem disjoint_leftTarget_rightTarget (f : OpenPartialHomeomorph M H)
    (g : OpenPartialHomeomorph N K) :
    Disjoint (leftTarget c d a f) (rightTarget c d a g) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨p, hp, rfl⟩ := (mem_leftTarget c d a f x).mp hx
  obtain ⟨q, hq, hqeq⟩ := (mem_rightTarget c d a g (inl c d a p)).mp hx'
  obtain ⟨z, hz, -⟩ := (inl_eq_inr_iff c d a p q).mp hqeq.symm
  exact leftRegion_disjoint_seam c f z (hz ▸ hp)

end DisjointTargets

section DisjointTargetsCharts

variable [T2Space M] [T2Space N] [Nonempty H] [Nonempty K]

theorem leftChart_trans_rightChart_source_eq_empty (hn : 0 < n)
    (f : OpenPartialHomeomorph M H) (g : OpenPartialHomeomorph N K) :
    ((leftChart c d a hn f).trans (rightChart c d a hn g).symm).source = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, OpenPartialHomeomorph.trans_source]
  rintro y ⟨hy1, hy2⟩
  exact (Set.disjoint_left.mp (disjoint_leftTarget_rightTarget c d a f g))
    ((leftChart c d a hn f).map_source hy1) (by simpa using hy2)

theorem rightChart_trans_leftChart_source_eq_empty (hn : 0 < n)
    (g : OpenPartialHomeomorph N K) (f : OpenPartialHomeomorph M H) :
    ((rightChart c d a hn g).trans (leftChart c d a hn f).symm).source = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, OpenPartialHomeomorph.trans_source]
  rintro y ⟨hy1, hy2⟩
  exact (Set.disjoint_left.mp (disjoint_leftTarget_rightTarget c d a f g).symm)
    ((rightChart c d a hn g).map_source hy1) (by simpa using hy2)

end DisjointTargetsCharts

section Transition

variable [T2Space M] [Nonempty H]

theorem leftChart_trans_apply_eq (hn : 0 < n) (f g : OpenPartialHomeomorph M H) {y : H}
    (hy : y ∈ ((leftChart c d a hn f).trans (leftChart c d a hn g).symm).source) :
    ((leftChart c d a hn f).trans (leftChart c d a hn g).symm) y = g (f.symm y) := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hy1 : y ∈ (leftChart c d a hn f).source := hy.1
  have hy2 : (leftChart c d a hn f) y ∈ (leftChart c d a hn g).target := by
    simpa using hy.2
  have hcoord : leftCoord c hn f y ∈ leftRegion c g := by
    obtain ⟨q, hq, hqeq⟩ := (mem_leftTarget c d a g ((leftChart c d a hn f) y)).mp hy2
    have hq' : q = leftCoord c hn f y := by
      apply inl_injective c d a
      rw [hqeq, leftChart_apply c d a hn f]
    rwa [hq'] at hq
  rw [OpenPartialHomeomorph.trans_apply, leftChart_apply c d a hn f,
    leftChart_symm_apply_inl c d a hn g hcoord]
  exact congrArg g (leftCoord_val_of_mem c hn f y hy1)

theorem leftChart_trans_source_subset (hn : 0 < n) (f g : OpenPartialHomeomorph M H) :
    ((leftChart c d a hn f).trans (leftChart c d a hn g).symm).source ⊆
      (f.symm.trans g).source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  rintro y ⟨hy1, hy2⟩
  have hy2' : (leftChart c d a hn f) y ∈ (leftChart c d a hn g).target := by
    simpa using hy2
  refine ⟨leftChartSource_subset_target c f hy1, ?_⟩
  obtain ⟨q, hq, hqeq⟩ := (mem_leftTarget c d a g ((leftChart c d a hn f) y)).mp hy2'
  have hq' : q = leftCoord c hn f y := by
    apply inl_injective c d a
    rw [hqeq, leftChart_apply c d a hn f]
  rw [hq'] at hq
  rw [mem_leftRegion] at hq
  rw [leftCoord_val_of_mem c hn f y hy1] at hq
  exact hq.1

end Transition

section TransitionRight

variable [T2Space N] [Nonempty K]

theorem rightChart_trans_apply_eq (hn : 0 < n) (g h : OpenPartialHomeomorph N K) {z : K}
    (hz : z ∈ ((rightChart c d a hn g).trans (rightChart c d a hn h).symm).source) :
    ((rightChart c d a hn g).trans (rightChart c d a hn h).symm) z = h (g.symm z) := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hz1 : z ∈ (rightChart c d a hn g).source := hz.1
  have hz2 : (rightChart c d a hn g) z ∈ (rightChart c d a hn h).target := by
    simpa using hz.2
  have hcoord : rightCoord d hn g z ∈ rightRegion d h := by
    obtain ⟨q, hq, hqeq⟩ := (mem_rightTarget c d a h ((rightChart c d a hn g) z)).mp hz2
    have hq' : q = rightCoord d hn g z := by
      apply inr_injective c d a
      rw [hqeq, rightChart_apply c d a hn g]
    rwa [hq'] at hq
  rw [OpenPartialHomeomorph.trans_apply, rightChart_apply c d a hn g,
    rightChart_symm_apply_inr c d a hn h hcoord]
  exact congrArg h (rightCoord_val_of_mem d hn g z hz1)

theorem rightChart_trans_source_subset (hn : 0 < n) (g h : OpenPartialHomeomorph N K) :
    ((rightChart c d a hn g).trans (rightChart c d a hn h).symm).source ⊆
      (g.symm.trans h).source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  rintro z ⟨hz1, hz2⟩
  have hz2' : (rightChart c d a hn g) z ∈ (rightChart c d a hn h).target := by
    simpa using hz2
  refine ⟨rightChartSource_subset_target d g hz1, ?_⟩
  obtain ⟨q, hq, hqeq⟩ := (mem_rightTarget c d a h ((rightChart c d a hn g) z)).mp hz2'
  have hq' : q = rightCoord d hn g z := by
    apply inr_injective c d a
    rw [hqeq, rightChart_apply c d a hn g]
  rw [hq'] at hq
  rw [mem_rightRegion] at hq
  rw [rightCoord_val_of_mem d hn g z hz1] at hq
  exact hq.1

end TransitionRight

section TransitionSmooth

variable [T2Space M] [Nonempty H] [IsManifold I ∞ M]

theorem contMDiffOn_leftChart_trans_leftChart (hn : 0 < n)
    (f g : OpenPartialHomeomorph M H) (hf : f ∈ atlas H M) (hg : g ∈ atlas H M) :
    ContMDiffOn I I ∞ ((leftChart c d a hn f).trans (leftChart c d a hn g).symm)
      ((leftChart c d a hn f).trans (leftChart c d a hn g).symm).source := by
  have hmem : f.symm.trans g ∈ contDiffGroupoid ∞ I :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ I) hf hg
  have hsmooth : ContMDiffOn I I ∞ (f.symm.trans g) (f.symm.trans g).source :=
    contMDiffOn_of_mem_contDiffGroupoid hmem
  refine (hsmooth.mono (leftChart_trans_source_subset c d a hn f g)).congr ?_
  intro y hy
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply]
  exact leftChart_trans_apply_eq c d a hn f g hy

end TransitionSmooth

section TransitionSmoothRight

variable [T2Space N] [Nonempty K] [IsManifold J ∞ N]

theorem contMDiffOn_rightChart_trans_rightChart (hn : 0 < n)
    (g h : OpenPartialHomeomorph N K) (hg : g ∈ atlas K N) (hh : h ∈ atlas K N) :
    ContMDiffOn J J ∞ ((rightChart c d a hn g).trans (rightChart c d a hn h).symm)
      ((rightChart c d a hn g).trans (rightChart c d a hn h).symm).source := by
  have hmem : g.symm.trans h ∈ contDiffGroupoid ∞ J :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ J) hg hh
  have hsmooth : ContMDiffOn J J ∞ (g.symm.trans h) (g.symm.trans h).source :=
    contMDiffOn_of_mem_contDiffGroupoid hmem
  refine (hsmooth.mono (rightChart_trans_source_subset c d a hn g h)).congr ?_
  intro z hz
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply]
  exact rightChart_trans_apply_eq c d a hn g h hz

end TransitionSmoothRight

end ConnectedSumQuotient

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/InteriorChart.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SeamChart.lean ======
section


noncomputable section

open scoped Manifold ContDiff Topology

open Topology

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

namespace ConnectedSumQuotient

abbrev SeamShell : Set (EuclideanSpace ℝ (Fin 3)) := {x | (1/2 : ℝ) < ‖x‖ ∧ ‖x‖ < 3/2}

abbrev Seam : Type := {x : EuclideanSpace ℝ (Fin 3) // x ∈ SeamShell}

abbrev OuterSeam : Type := {x : EuclideanSpace ℝ (Fin 3) // 1 ≤ ‖x‖ ∧ ‖x‖ < 3/2}

abbrev InnerSeam : Type := {x : EuclideanSpace ℝ (Fin 3) // (1/2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}

theorem isOpen_seamShell : IsOpen SeamShell :=
  (isOpen_lt (continuous_const (y := (1/2 : ℝ))) continuous_norm).inter
    (isOpen_lt continuous_norm (continuous_const (y := (3/2 : ℝ))))

def unitVec (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(‖x‖)⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

@[simp]
theorem unitVec_val (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) = (‖x‖)⁻¹ • x := rfl

theorem norm_unitVec (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    ‖((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [unitVec_val, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem smul_unitVec (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) :
    ‖x‖ • ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) = x := by
  rw [unitVec_val, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem norm_smul_unitVec (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    ‖r • ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    norm_unitVec x hx, mul_one]

theorem unitVec_eq_of_smul_eq {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hy : y ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r • ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) =
      s • ((unitVec y hy : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) :
    (unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      unitVec y hy := by
  have hr' : r = s := by
    have h1 : ‖r • ((unitVec x hx : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))‖ =
        ‖s • ((unitVec y hy : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))‖ := by rw [h]
    rwa [norm_smul_unitVec x hx r hr.le, norm_smul_unitVec y hy s hs.le] at h1
  have h2 := h
  rw [hr'] at h2
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => s⁻¹ • w) h2
  simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at h3
  exact Subtype.ext h3

theorem continuous_radialFamily' {α : Type*} [TopologicalSpace α]
    (c : BallChart 3 I M)
    (z : α → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : α → ℝ)
    (hz : Continuous z) (hr : Continuous r) (h1 : ∀ p, 1 ≤ r p) (h2 : ∀ p, r p ≤ 2) :
    Continuous fun p => c.radialMap (z p) (r p) ⟨h1 p, h2 p⟩ := by
  have hsmul : Continuous fun p : α =>
      r p • ((z p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) :=
    hr.smul (continuous_subtype_val.comp hz)
  have hsrc : ∀ p : α,
      r p • ((z p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) ∈ c.chart.source := by
    intro p
    refine mem_chart_source_of_norm_le_two c ?_
    have hz1 : ‖((z p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (z p).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (h1 p)), hz1, mul_one]
    exact h2 p
  have hchart : Continuous fun p : α =>
      (⟨c.chart (r p • ((z p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))),
        (c.radialMap (z p) (r p) ⟨h1 p, h2 p⟩).2⟩ : c.Punctured) :=
    ((c.chart.contMDiffOn_toFun.continuousOn.comp_continuous hsmul hsrc)).subtype_mk _
  convert hchart using 1
  funext p
  exact Subtype.ext rfl

theorem seam_ne_zero (x : Seam) : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have h1 := x.2.1
  rw [h, norm_zero] at h1
  norm_num at h1

def seamDir (x : Seam) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  unitVec (x : EuclideanSpace ℝ (Fin 3)) (seam_ne_zero x)

theorem continuous_seamDir : Continuous (seamDir : Seam → _) := by
  have hnorm : Continuous fun x : Seam => ‖(x : EuclideanSpace ℝ (Fin 3))‖ :=
    continuous_norm.comp continuous_subtype_val
  have hinv : Continuous fun x : Seam => (‖(x : EuclideanSpace ℝ (Fin 3))‖)⁻¹ :=
    hnorm.inv₀ fun x => norm_ne_zero_iff.mpr (seam_ne_zero x)
  have hval : Continuous fun x : Seam =>
      ((‖(x : EuclideanSpace ℝ (Fin 3))‖)⁻¹ • (x : EuclideanSpace ℝ (Fin 3))) :=
    hinv.smul continuous_subtype_val
  have hmem : ∀ x : Seam, ((‖(x : EuclideanSpace ℝ (Fin 3))‖)⁻¹ •
      (x : EuclideanSpace ℝ (Fin 3))) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro x
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (seam_ne_zero x))]
  have := hval.subtype_mk hmem
  convert this using 1
  funext x
  exact Subtype.ext rfl

theorem continuous_seamDir_comp
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Continuous fun x : Seam => a (seamDir x) :=
  a.continuous.comp continuous_seamDir

variable (c : BallChart 3 I M) (d : BallChart 3 J N)
  (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

def seamLeft : Seam → ConnectedSumQuotient c d a := fun x =>
  inl c d a (c.radialMap (seamDir x) (max 1 ‖(x : EuclideanSpace ℝ (Fin 3))‖) (by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    linarith [x.2.2]))

def seamRight : Seam → ConnectedSumQuotient c d a := fun x =>
  inr c d a (d.radialMap (a (seamDir x)) (max 1 (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)) (by
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    linarith [x.2.1]))

theorem continuous_seamLeft : Continuous (seamLeft c d a) :=
  (continuous_inl c d a).comp
    (continuous_radialFamily' c (fun x : Seam => seamDir x)
      (fun x : Seam => max 1 ‖(x : EuclideanSpace ℝ (Fin 3))‖)
      continuous_seamDir (continuous_const.max (continuous_norm.comp continuous_subtype_val))
      (fun x => le_max_left _ _) (fun x => by
        refine max_le (by norm_num) ?_
        linarith [x.2.2]))

theorem continuous_seamRight : Continuous (seamRight c d a) :=
  (continuous_inr c d a).comp
    (continuous_radialFamily' d (fun x : Seam => a (seamDir x))
      (fun x : Seam => max 1 (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖))
      (continuous_seamDir_comp a)
      (continuous_const.max (continuous_const.sub (continuous_norm.comp continuous_subtype_val)))
      (fun x => le_max_left _ _) (fun x => by
        refine max_le (by norm_num) ?_
        linarith [x.2.1]))

def seamMap : Seam → ConnectedSumQuotient c d a := fun x =>
  if 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖ then seamLeft c d a x else seamRight c d a x

theorem frontier_seam_cut :
    frontier {x : Seam | (1 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖} ⊆
      {x : Seam | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
  have h := frontier_half_le_subset_eq_zero
    (fun x : Seam => ‖(x : EuclideanSpace ℝ (Fin 3))‖ - 1)
    (continuous_norm.comp continuous_subtype_val |>.sub continuous_const)
  simpa [sub_nonneg, sub_eq_zero] using h

theorem seamLeft_eq_of_one_le (x : Seam) (h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖) :
    seamLeft c d a x = inl c d a (c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin 3))‖
      ⟨h, by linarith [x.2.2]⟩) := by
  unfold seamLeft
  congr 1
  apply Subtype.ext
  change c.chart ((max 1 ‖(x : EuclideanSpace ℝ (Fin 3))‖) •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) =
    c.chart (‖(x : EuclideanSpace ℝ (Fin 3))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)))
  rw [max_eq_right h]

theorem seamRight_eq_of_lt_one (x : Seam) (h : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1) :
    seamRight c d a x = inr c d a (d.radialMap (a (seamDir x))
      (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) ⟨by linarith, by linarith [x.2.1]⟩) := by
  unfold seamRight
  congr 1
  apply Subtype.ext
  change d.chart ((max 1 (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) =
    d.chart ((2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)))
  rw [max_eq_right (by linarith : (1 : ℝ) ≤ 2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)]

theorem seamLeft_eq_boundary (x : Seam) (hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    seamLeft c d a x = inl c d a (c.boundaryMap (seamDir x)) := by
  rw [seamLeft_eq_of_one_le c d a x (le_of_eq hx.symm)]
  congr 1
  apply Subtype.ext
  change c.chart (‖(x : EuclideanSpace ℝ (Fin 3))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) =
    c.chart (((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)))
  rw [hx]
  simp

theorem seamRight_eq_boundary (x : Seam) (hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    seamRight c d a x = inr c d a (d.boundaryMap (a (seamDir x))) := by
  unfold seamRight
  congr 1
  apply Subtype.ext
  change d.chart ((max 1 (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) =
    d.chart (((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)))
  rw [hx]
  norm_num

theorem seamLeft_eq_seamRight_of_norm_eq_one (x : Seam)
    (hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    seamLeft c d a x = seamRight c d a x := by
  rw [seamLeft_eq_boundary c d a x hx, seamRight_eq_boundary c d a x hx]
  exact boundary_eq c d a (seamDir x)

theorem seamMap_of_one_le (x : Seam) (h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖) :
    seamMap c d a x = seamLeft c d a x := by
  unfold seamMap
  rw [ite_eq_left h]

theorem seamMap_of_lt_one (x : Seam) (h : ¬ 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖) :
    seamMap c d a x = seamRight c d a x := by
  unfold seamMap
  rw [ite_eq_right h]

theorem continuous_seamMap : Continuous (seamMap c d a) := by
  have h : seamMap c d a = fun x : Seam =>
      if 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖ then seamLeft c d a x else seamRight c d a x := rfl
  rw [h]
  refine continuous_if ?_ ((continuous_seamLeft c d a).continuousOn.mono (Set.subset_univ _))
    ((continuous_seamRight c d a).continuousOn.mono (Set.subset_univ _))
  intro x hx
  exact seamLeft_eq_seamRight_of_norm_eq_one c d a x (frontier_seam_cut hx)

theorem norm_smul_seamDir (x : Seam) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))‖ = r :=
  norm_smul_unitVec _ (seam_ne_zero x) r hr

theorem norm_coe_sphere (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using z.2

theorem coe_sphere_mem_source (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) ∈ c.chart.source :=
  mem_chart_source_of_norm_le_two c (by rw [norm_coe_sphere]; norm_num)

theorem smul_coe_sphere_mem_source (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    r • ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) ∈ c.chart.source :=
  mem_chart_source_of_norm_le_two c (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one h1), norm_coe_sphere,
      mul_one]
    exact h2)

theorem seamDir_eq_of_smul_eq {r s : ℝ} {x y : Seam} (hr : 0 < r) (hs : 0 < s)
    (h : r • ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) =
      s • ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) :
    r = s ∧ ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) =
      ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) := by
  have hrs : r = s := by
    have h1 : ‖r • ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))‖ =
        ‖s • ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))‖ := by rw [h]
    rwa [norm_smul_seamDir x hr.le, norm_smul_seamDir y hs.le] at h1
  refine ⟨hrs, ?_⟩
  have h2 := h
  rw [hrs] at h2
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => s⁻¹ • w) h2
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] using h3

theorem eq_of_norm_eq_of_seamDir_eq {x y : Seam}
    (hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = ‖(y : EuclideanSpace ℝ (Fin 3))‖)
    (h : ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) =
      ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) :
    x = y := by
  refine Subtype.ext ?_
  calc (x : EuclideanSpace ℝ (Fin 3))
      = ‖(x : EuclideanSpace ℝ (Fin 3))‖ •
        ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) := (smul_unitVec _ (seam_ne_zero x)).symm
    _ = ‖(y : EuclideanSpace ℝ (Fin 3))‖ •
        ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) := by rw [hn, h]
    _ = (y : EuclideanSpace ℝ (Fin 3)) := smul_unitVec _ (seam_ne_zero y)

theorem eq_of_smul_sphereMap_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : t • ((a u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) =
      s • ((a v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) :
    t = s ∧ u = v := by
  have hts : t = s := by
    have h1 : ‖t • ((a u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))‖ =
        ‖s • ((a v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))‖ := by rw [h]
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le, norm_coe_sphere, mul_one,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.le, norm_coe_sphere, mul_one] at h1
  refine ⟨hts, ?_⟩
  have h2 := h
  rw [← hts] at h2
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => t⁻¹ • w) h2
  have h4 : ((a u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) =
      ((a v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) := by
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul] using h3
  exact a.injective (Subtype.ext h4)

theorem seamDir_eq_of_radialMap_eq (x y : Seam) (hx : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖)
    (hy : 1 ≤ ‖(y : EuclideanSpace ℝ (Fin 3))‖)
    (h : c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin 3))‖
        ⟨hx, by linarith [x.2.2]⟩ =
      c.radialMap (seamDir y) ‖(y : EuclideanSpace ℝ (Fin 3))‖
        ⟨hy, by linarith [y.2.2]⟩) :
    x = y := by
  have hchart : c.chart (‖(x : EuclideanSpace ℝ (Fin 3))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))) =
      c.chart (‖(y : EuclideanSpace ℝ (Fin 3))‖ •
        ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) := by
    exact congrArg Subtype.val h
  have hv : ‖(x : EuclideanSpace ℝ (Fin 3))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) =
      ‖(y : EuclideanSpace ℝ (Fin 3))‖ •
        ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) :=
    c.chart.toPartialEquiv.injOn
      (smul_coe_sphere_mem_source c (seamDir x) hx (by linarith [x.2.2]))
      (smul_coe_sphere_mem_source c (seamDir y) hy (by linarith [y.2.2]))
      hchart
  obtain ⟨hrs, hd⟩ := seamDir_eq_of_smul_eq (by linarith) (by linarith) hv
  exact eq_of_norm_eq_of_seamDir_eq hrs hd

theorem eq_of_radialMap_eq_of_lt_one (x y : Seam) (hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1)
    (hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1)
    (h : d.radialMap (a (seamDir x)) (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)
        ⟨by linarith, by have h := norm_nonneg (x : EuclideanSpace ℝ (Fin 3)); linarith⟩ =
      d.radialMap (a (seamDir y)) (2 - ‖(y : EuclideanSpace ℝ (Fin 3))‖)
        ⟨by linarith, by have h := norm_nonneg (y : EuclideanSpace ℝ (Fin 3)); linarith⟩) :
    x = y := by
  have hchart : d.chart ((2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) =
      d.chart ((2 - ‖(y : EuclideanSpace ℝ (Fin 3))‖) •
        ((a (seamDir y) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))) := by
    exact congrArg Subtype.val h
  have hv : (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) •
      ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) =
      (2 - ‖(y : EuclideanSpace ℝ (Fin 3))‖) •
        ((a (seamDir y) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) :=
    d.chart.toPartialEquiv.injOn
      (smul_coe_sphere_mem_source d (a (seamDir x)) (by linarith)
        (by have h := norm_nonneg (x : EuclideanSpace ℝ (Fin 3)); linarith))
      (smul_coe_sphere_mem_source d (a (seamDir y)) (by linarith)
        (by have h := norm_nonneg (y : EuclideanSpace ℝ (Fin 3)); linarith))
      hchart
  obtain ⟨hrs, huv⟩ := eq_of_smul_sphereMap_eq a (t := 2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)
    (s := 2 - ‖(y : EuclideanSpace ℝ (Fin 3))‖) (by linarith [x.2.2]) (by linarith [y.2.2]) hv
  exact eq_of_norm_eq_of_seamDir_eq (by linarith) (congrArg Subtype.val huv)

theorem seamMap_injective : Function.Injective (seamMap c d a) := by
  intro x y hxy
  by_cases hx : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖
  · by_cases hy : 1 ≤ ‖(y : EuclideanSpace ℝ (Fin 3))‖
    · rw [seamMap_of_one_le c d a x hx, seamMap_of_one_le c d a y hy,
        seamLeft_eq_of_one_le c d a x hx, seamLeft_eq_of_one_le c d a y hy] at hxy
      exact seamDir_eq_of_radialMap_eq c x y hx hy (inl_injective c d a hxy)
    · have hy' : ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1 := not_le.mp hy
      rw [seamMap_of_one_le c d a x hx, seamMap_of_lt_one c d a y hy,
        seamLeft_eq_of_one_le c d a x hx, seamRight_eq_of_lt_one c d a y hy'] at hxy
      obtain ⟨z, hz, hz'⟩ := (inl_eq_inr_iff c d a _ _).mp hxy
      have hzx : ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) =
          ‖(x : EuclideanSpace ℝ (Fin 3))‖ •
            ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)) :=
        c.chart.toPartialEquiv.injOn (coe_sphere_mem_source c z)
          (smul_coe_sphere_mem_source c (seamDir x) hx (by linarith [x.2.2]))
          (congrArg Subtype.val hz)
      have hzy : ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) =
          (2 - ‖(y : EuclideanSpace ℝ (Fin 3))‖) •
            ((a (seamDir y) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)) :=
        d.chart.toPartialEquiv.injOn (coe_sphere_mem_source d (a z))
          (smul_coe_sphere_mem_source d (a (seamDir y)) (by linarith [hy'])
            (by have h := norm_nonneg (y : EuclideanSpace ℝ (Fin 3)); linarith))
          (congrArg Subtype.val hz')
      have h1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) hzx
        rw [norm_coe_sphere] at hnorm
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_coe_sphere,
          mul_one] at hnorm
        exact hnorm.symm
      have h2 : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) hzy
        rw [norm_coe_sphere, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          norm_coe_sphere, mul_one] at hnorm
        linarith
      linarith
  · have hx' : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 := not_le.mp hx
    by_cases hy : 1 ≤ ‖(y : EuclideanSpace ℝ (Fin 3))‖
    · rw [seamMap_of_lt_one c d a x hx, seamMap_of_one_le c d a y hy,
        seamRight_eq_of_lt_one c d a x hx', seamLeft_eq_of_one_le c d a y hy] at hxy
      obtain ⟨z, hz, hz'⟩ := (inl_eq_inr_iff c d a _ _).mp hxy.symm
      have hzy : ((z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) =
          ‖(y : EuclideanSpace ℝ (Fin 3))‖ •
            ((seamDir y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)) :=
        c.chart.toPartialEquiv.injOn (coe_sphere_mem_source c z)
          (smul_coe_sphere_mem_source c (seamDir y) hy (by linarith [y.2.2]))
          (congrArg Subtype.val hz)
      have hzx : ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) =
          (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) •
            ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)) :=
        d.chart.toPartialEquiv.injOn (coe_sphere_mem_source d (a z))
          (smul_coe_sphere_mem_source d (a (seamDir x)) (by linarith [hx'])
            (by have h := norm_nonneg (x : EuclideanSpace ℝ (Fin 3)); linarith))
          (congrArg Subtype.val hz')
      have h1 : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) hzy
        rw [norm_coe_sphere] at hnorm
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_coe_sphere,
          mul_one] at hnorm
        exact hnorm.symm
      have h2 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) hzx
        rw [norm_coe_sphere, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          norm_coe_sphere, mul_one] at hnorm
        linarith
      linarith
    · have hy' : ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1 := not_le.mp hy
      rw [seamMap_of_lt_one c d a x hx, seamMap_of_lt_one c d a y hy,
        seamRight_eq_of_lt_one c d a x hx', seamRight_eq_of_lt_one c d a y hy'] at hxy
      exact eq_of_radialMap_eq_of_lt_one d a x y hx' hy' (inr_injective c d a hxy)

noncomputable def unitVecFun (x : EuclideanSpace ℝ (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if hx : x = 0 then ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right]
    simp⟩
  else unitVec x hx

theorem unitVecFun_of_ne {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    unitVecFun x = unitVec x hx := by
  simp only [unitVecFun, dite_eq_right hx]

theorem continuous_unitVecFun_subtype :
    Continuous fun x : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} =>
      unitVecFun (x : EuclideanSpace ℝ (Fin 3)) := by
  have hcongr : (fun x : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} =>
      unitVecFun (x : EuclideanSpace ℝ (Fin 3))) =
      fun x : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} =>
        unitVec (x : EuclideanSpace ℝ (Fin 3)) x.2 := by
    funext x
    exact unitVecFun_of_ne x.2
  rw [hcongr]
  have hval : Continuous fun x : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} =>
      ((‖(x : EuclideanSpace ℝ (Fin 3))‖)⁻¹ • (x : EuclideanSpace ℝ (Fin 3))) :=
    ((continuous_norm.comp continuous_subtype_val).inv₀
      (fun x => norm_ne_zero_iff.mpr x.2)).smul continuous_subtype_val
  have hmem : ∀ x : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0},
      ((‖(x : EuclideanSpace ℝ (Fin 3))‖)⁻¹ • (x : EuclideanSpace ℝ (Fin 3))) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro x
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]
  have := hval.subtype_mk hmem
  convert this using 1
  funext x
  exact Subtype.ext rfl

theorem continuousOn_unitVecFun :
    ContinuousOn unitVecFun {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_unitVecFun_subtype

noncomputable def reflectMap
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 - ‖x‖) • ((a (unitVecFun x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3))

noncomputable def reflectMapInv
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 - ‖x‖) • ((a.symm (unitVecFun x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3))

theorem continuousOn_reflectMap
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContinuousOn (reflectMap a) {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} := by
  have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => a (unitVecFun x))
      {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} :=
    a.continuous.comp_continuousOn continuousOn_unitVecFun
  have h2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) =>
      ((a (unitVecFun x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} :=
    continuous_subtype_val.comp_continuousOn h1
  have h3 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) - ‖x‖)
      {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} :=
    (continuous_const.sub continuous_norm).continuousOn
  exact h3.smul h2

theorem continuousOn_reflectMapInv
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContinuousOn (reflectMapInv a) {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} := by
  have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => a.symm (unitVecFun x))
      {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} :=
    a.symm.continuous.comp_continuousOn continuousOn_unitVecFun
  have h2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) =>
      ((a.symm (unitVecFun x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))) {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} :=
    continuous_subtype_val.comp_continuousOn h1
  have h3 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) - ‖x‖)
      {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} :=
    (continuous_const.sub continuous_norm).continuousOn
  exact h3.smul h2

theorem norm_reflectMap {a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 2) : ‖reflectMap a x‖ = 2 - ‖x‖ := by
  rw [reflectMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_coe_sphere,
    mul_one]

theorem norm_reflectMapInv {a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 2) : ‖reflectMapInv a x‖ = 2 - ‖x‖ := by
  rw [reflectMapInv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_coe_sphere,
    mul_one]

theorem unitVecFun_seamDir (x : Seam) : unitVecFun (x : EuclideanSpace ℝ (Fin 3)) = seamDir x := by
  rw [unitVecFun_of_ne (seam_ne_zero x)]
  rfl

theorem reflectMap_seamDir
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : Seam) :
    reflectMap a (x : EuclideanSpace ℝ (Fin 3)) =
      (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) •
        ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) := by
  rw [reflectMap, unitVecFun_seamDir x]

theorem reflectMapInv_reflectMap
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : Seam) :
    reflectMapInv a (reflectMap a (x : EuclideanSpace ℝ (Fin 3))) =
      (x : EuclideanSpace ℝ (Fin 3)) := by
  have hle : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by linarith [x.2.2]
  have hnorm : ‖reflectMap a (x : EuclideanSpace ℝ (Fin 3))‖ =
      2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖ := norm_reflectMap hle
  have hpos : 0 < 2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖ := by linarith [x.2.2]
  have hne : reflectMap a (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    linarith
  have hunit : unitVecFun (reflectMap a (x : EuclideanSpace ℝ (Fin 3))) =
      a (unitVecFun (x : EuclideanSpace ℝ (Fin 3))) := by
    refine Subtype.ext ?_
    rw [unitVecFun_of_ne hne, unitVec_val, hnorm, reflectMap, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
  rw [reflectMapInv, hunit, hnorm]
  rw [show 2 - (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) = ‖(x : EuclideanSpace ℝ (Fin 3))‖ from by
    ring]
  rw [a.symm_apply_apply]
  rw [unitVecFun_of_ne (seam_ne_zero x)]
  exact smul_unitVec _ (seam_ne_zero x)

theorem reflectMap_reflectMapInv
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : Seam) :
    reflectMap a (reflectMapInv a (x : EuclideanSpace ℝ (Fin 3))) =
      (x : EuclideanSpace ℝ (Fin 3)) := by
  have hle : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by linarith [x.2.2]
  have hnorm : ‖reflectMapInv a (x : EuclideanSpace ℝ (Fin 3))‖ =
      2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖ := norm_reflectMapInv hle
  have hpos : 0 < 2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖ := by linarith [x.2.2]
  have hne : reflectMapInv a (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    linarith
  have hunit : unitVecFun (reflectMapInv a (x : EuclideanSpace ℝ (Fin 3))) =
      a.symm (unitVecFun (x : EuclideanSpace ℝ (Fin 3))) := by
    refine Subtype.ext ?_
    rw [unitVecFun_of_ne hne, unitVec_val, hnorm, reflectMapInv, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
  rw [reflectMap, hunit, hnorm,
    show 2 - (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) = ‖(x : EuclideanSpace ℝ (Fin 3))‖ from by
      ring]
  rw [a.apply_symm_apply, unitVecFun_of_ne (seam_ne_zero x)]
  exact smul_unitVec _ (seam_ne_zero x)

theorem smul_seamDir (x : Seam) :
    ‖(x : EuclideanSpace ℝ (Fin 3))‖ •
      ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) = (x : EuclideanSpace ℝ (Fin 3)) :=
  smul_unitVec _ (seam_ne_zero x)

theorem chart_mem_punctured (c : BallChart 3 I M) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ c.chart.source) (hx1 : 1 ≤ ‖x‖) :
    c.chart x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rintro ⟨y, hy, h⟩
  have hyx : y = x := c.chart.toPartialEquiv.injOn (c.ball_subset_source hy) hx h
  rw [hyx] at hy
  have := Metric.mem_ball.mp hy
  rw [dist_zero_right] at this
  linarith

theorem coe_seamDir_eq (x : Seam) :
    ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) = (‖(x : EuclideanSpace ℝ (Fin 3))‖)⁻¹ •
        (x : EuclideanSpace ℝ (Fin 3)) := by
  simp only [seamDir, unitVec_val]

theorem unitVecFun_coe_sphere (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    unitVecFun (z : EuclideanSpace ℝ (Fin 3)) = z := by
  have hz : (z : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have := norm_coe_sphere z
    rw [h, norm_zero] at this
    norm_num at this
  rw [unitVecFun_of_ne hz]
  apply Subtype.ext
  rw [unitVec_val, norm_coe_sphere, inv_one, one_smul]

theorem reflectMap_coe_sphere
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    reflectMap a (z : EuclideanSpace ℝ (Fin 3)) =
      ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) := by
  rw [reflectMap, unitVecFun_coe_sphere, norm_coe_sphere]
  norm_num

theorem reflectMapInv_coe_sphere
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    reflectMapInv a (z : EuclideanSpace ℝ (Fin 3)) =
      ((a.symm z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) := by
  rw [reflectMapInv, unitVecFun_coe_sphere, norm_coe_sphere]
  norm_num

theorem reflectMap_mem_source (d : BallChart 3 J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : Seam) :
    reflectMap a (x : EuclideanSpace ℝ (Fin 3)) ∈ d.chart.source := by
  refine mem_chart_source_of_norm_le_two d ?_
  rw [norm_reflectMap (by linarith [x.2.2])]
  have h := norm_nonneg (x : EuclideanSpace ℝ (Fin 3))
  linarith [x.2.2]

theorem radialMap_seamDir_eq (c : BallChart 3 I M) (x : Seam)
    (h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖) :
    c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin 3))‖
        ⟨h, by linarith [x.2.2]⟩ =
      ⟨c.chart (x : EuclideanSpace ℝ (Fin 3)), chart_mem_punctured c
        (mem_chart_source_of_norm_le_two c (by linarith [x.2.2])) h⟩ := by
  apply Subtype.ext
  change c.chart (‖(x : EuclideanSpace ℝ (Fin 3))‖ •
    ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))) = c.chart (x : EuclideanSpace ℝ (Fin 3))
  rw [smul_seamDir x]

theorem radialMap_a_seamDir_eq (d : BallChart 3 J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : Seam)
    (h : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1) :
    d.radialMap (a (seamDir x)) (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)
        ⟨by linarith, by linarith [x.2.1]⟩ =
      ⟨d.chart (reflectMap a (x : EuclideanSpace ℝ (Fin 3))),
        chart_mem_punctured d (reflectMap_mem_source d a x) (by
          rw [norm_reflectMap (by linarith [x.2.2])]; linarith)⟩ := by
  apply Subtype.ext
  change d.chart ((2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) •
    ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))) = d.chart (reflectMap a (x : EuclideanSpace ℝ (Fin 3)))
  rw [reflectMap_seamDir a x]

theorem radialMap_seamDir_coe (c : BallChart 3 I M) (x : Seam)
    (h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖) :
    (c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin 3))‖
      ⟨h, by linarith [x.2.2]⟩ : M) = c.chart (x : EuclideanSpace ℝ (Fin 3)) :=
  congrArg Subtype.val (radialMap_seamDir_eq c x h)

theorem radialMap_a_seamDir_coe (d : BallChart 3 J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : Seam)
    (h : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1) :
    (d.radialMap (a (seamDir x)) (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)
      ⟨by linarith, by linarith [x.2.1]⟩ : N) =
      d.chart (reflectMap a (x : EuclideanSpace ℝ (Fin 3))) :=
  congrArg Subtype.val (radialMap_a_seamDir_eq d a x h)

def outerSeamImage (c : BallChart 3 I M) (W : Set Seam) : Set c.Punctured :=
  {p | (p : M) ∈ c.chart.toOpenPartialHomeomorph '' (Subtype.val '' W)}

theorem isOpen_image_union_of_boundary_iff {n : ℕ} (c : BallChart n I M) (d : BallChart n J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {U : Set c.Punctured} {V : Set d.Punctured} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ z, c.boundaryMap z ∈ U ↔ d.boundaryMap (a z) ∈ V) :
    IsOpen (inl c d a '' U ∪ inr c d a '' V) := by
  have hcoe : (adjunctionMk c.boundaryMap (d.boundaryMap ∘ a)) ⁻¹'
      (inl c d a '' U ∪ inr c d a '' V) = Sum.inl '' U ∪ Sum.inr '' V := by
    ext s
    constructor
    · rintro (⟨p, hpU, hp⟩ | ⟨q, hqV, hq⟩)
      · cases s with
        | inl x =>
            refine Or.inl ⟨x, ?_, rfl⟩
            rwa [← (inl_injective c d a hp)]
        | inr y =>
            obtain ⟨z, hz, hz'⟩ := (inl_eq_inr_iff c d a p y).mp hp
            refine Or.inr ⟨y, ?_, rfl⟩
            have hpU' : c.boundaryMap z ∈ U := by rwa [hz]
            have hV' : d.boundaryMap (a z) ∈ V := (hUV z).mp hpU'
            rwa [hz'] at hV'
      · cases s with
        | inl x =>
            obtain ⟨z, hz, hz'⟩ := (inl_eq_inr_iff c d a x q).mp hq.symm
            refine Or.inl ⟨x, ?_, rfl⟩
            have hV' : d.boundaryMap (a z) ∈ V := by rwa [hz']
            have hU' : c.boundaryMap z ∈ U := (hUV z).mpr hV'
            rwa [hz] at hU'
        | inr y =>
            refine Or.inr ⟨y, ?_, rfl⟩
            rwa [← (inr_injective c d a hq)]
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
  change IsOpen[TopologicalSpace.coinduced
    (adjunctionMk c.boundaryMap (d.boundaryMap ∘ a)) inferInstance]
    (inl c d a '' U ∪ inr c d a '' V)
  rw [isOpen_coinduced, hcoe]
  exact (isOpenMap_inl U hU).union (isOpenMap_inr V hV)

def innerSeamImage (d : BallChart 3 J N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (W : Set Seam) :
    Set d.Punctured :=
  {q | (q : N) ∈ d.chart.toOpenPartialHomeomorph ''
    (reflectMap a '' (Subtype.val '' W))}

theorem one_le_norm_of_chart_eq (c : BallChart 3 I M)
    {x : EuclideanSpace ℝ (Fin 3)} {p : c.Punctured}
    (hp : c.chart x = (p : M)) : 1 ≤ ‖x‖ := by
  by_contra h
  exact p.2 ⟨x, by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_not_ge h, hp⟩

theorem continuousOn_reflectMapInv_shell
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContinuousOn (reflectMapInv a) SeamShell :=
  (continuousOn_reflectMapInv a).mono fun x hx => by
    intro h0
    have hx1 : (1 / 2 : ℝ) < ‖x‖ := hx.1
    rw [h0, norm_zero] at hx1
    linarith

theorem isOpen_outerSeamImage (c : BallChart 3 I M) (W : Set Seam) (hW : IsOpen W) :
    IsOpen (outerSeamImage c W) := by
  have hWz : IsOpen (Subtype.val '' W) := isOpen_seamShell.isOpenMap_subtype_val W hW
  have hsub : Subtype.val '' W ⊆ c.chart.toOpenPartialHomeomorph.source := by
    rintro y ⟨x, -, rfl⟩
    exact mem_chart_source_of_norm_le_two c (by linarith [x.2.2])
  have himg : IsOpen (c.chart.toOpenPartialHomeomorph '' (Subtype.val '' W)) :=
    c.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWz hsub
  exact himg.preimage continuous_subtype_val

theorem isOpen_reflectMap_image (W : Set Seam) (hW : IsOpen W) :
    IsOpen (reflectMap a '' (Subtype.val '' W)) := by
  have hWz : IsOpen (Subtype.val '' W) := isOpen_seamShell.isOpenMap_subtype_val W hW
  have hshell : Subtype.val '' W ⊆ SeamShell := by
    rintro y ⟨x, -, rfl⟩
    exact x.2
  have hpre : IsOpen ({x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} ∩
      (reflectMapInv a) ⁻¹' (Subtype.val '' W)) :=
    (continuousOn_reflectMapInv a).isOpen_inter_preimage isOpen_ne hWz
  have hpre' : IsOpen (SeamShell ∩ (reflectMapInv a) ⁻¹' (Subtype.val '' W)) :=
    (continuousOn_reflectMapInv_shell a).isOpen_inter_preimage isOpen_seamShell hWz
  have hset : reflectMap a '' (Subtype.val '' W) =
      SeamShell ∩ (reflectMapInv a) ⁻¹' (Subtype.val '' W) := by
    ext y
    constructor
    · rintro ⟨x, hxW, rfl⟩
      have hx := hshell hxW
      refine ⟨?_, ?_⟩
      · change (1 / 2 : ℝ) < ‖reflectMap a x‖ ∧ ‖reflectMap a x‖ < 3 / 2
        rw [norm_reflectMap (by linarith [hx.2])]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      · have h := reflectMapInv_reflectMap a ⟨x, hx⟩
        change reflectMapInv a (reflectMap a x) ∈ Subtype.val '' W
        rw [show reflectMapInv a (reflectMap a x) = x from h]
        exact hxW
    · rintro ⟨hyshell, hyW⟩
      refine ⟨reflectMapInv a y, hyW, ?_⟩
      exact reflectMap_reflectMapInv a ⟨y, hyshell⟩
  rw [hset]
  exact hpre'

theorem isOpen_innerSeamImage (W : Set Seam) (hW : IsOpen W) :
    IsOpen (innerSeamImage d a W) := by
  have himg : IsOpen (reflectMap a '' (Subtype.val '' W)) := isOpen_reflectMap_image a W hW
  have hsub : reflectMap a '' (Subtype.val '' W) ⊆
      d.chart.toOpenPartialHomeomorph.source := by
    rintro y ⟨z, ⟨x, hxW, rfl⟩, rfl⟩
    have hx' : (x : EuclideanSpace ℝ (Fin 3)) ∈ SeamShell := x.2
    refine mem_chart_source_of_norm_le_two d ?_
    rw [norm_reflectMap (by linarith [hx'.2])]
    have h := norm_nonneg (x : EuclideanSpace ℝ (Fin 3))
    linarith [hx'.2]
  have hchart : IsOpen (d.chart.toOpenPartialHomeomorph ''
      (reflectMap a '' (Subtype.val '' W))) :=
    d.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source himg hsub
  exact hchart.preimage continuous_subtype_val

theorem seamMap_image_eq (W : Set Seam) :
    seamMap c d a '' W =
      inl c d a '' (outerSeamImage c W) ∪ inr c d a '' (innerSeamImage d a W) := by
  ext y
  constructor
  · rintro ⟨x, hxW, rfl⟩
    by_cases h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖
    · refine Or.inl ⟨c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin 3))‖
        ⟨h, by linarith [x.2.2]⟩, ?_, ?_⟩
      · refine ⟨(x : EuclideanSpace ℝ (Fin 3)), ⟨x, hxW, rfl⟩, ?_⟩
        exact (radialMap_seamDir_coe c x h).symm
      · rw [seamMap_of_one_le c d a x h, seamLeft_eq_of_one_le c d a x h]
    · have hlt : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 := not_le.mp h
      refine Or.inr ⟨d.radialMap (a (seamDir x)) (2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖)
        ⟨by linarith, by linarith [x.2.1]⟩, ?_, ?_⟩
      · refine ⟨reflectMap a (x : EuclideanSpace ℝ (Fin 3)),
          ⟨(x : EuclideanSpace ℝ (Fin 3)), ⟨x, hxW, rfl⟩, rfl⟩, ?_⟩
        exact (radialMap_a_seamDir_coe d a x hlt).symm
      · rw [seamMap_of_lt_one c d a x h, seamRight_eq_of_lt_one c d a x hlt]
  · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨z, ⟨x, hxW, hxz⟩, hpz⟩ := hp
      subst hxz
      have h1 : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖ := one_le_norm_of_chart_eq c hpz
      refine ⟨x, hxW, ?_⟩
      rw [seamMap_of_one_le c d a x h1, seamLeft_eq_of_one_le c d a x h1]
      congr 1
      apply Subtype.ext
      change c.chart (‖(x : EuclideanSpace ℝ (Fin 3))‖ •
        ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))) = (p : M)
      rw [smul_seamDir x]
      exact hpz
    · obtain ⟨z, hzmem, hqz⟩ := hq
      obtain ⟨u, humem, hzu⟩ := hzmem
      obtain ⟨x, hxW, hxu⟩ := humem
      subst hxu
      subst hzu
      have h1 : 1 ≤ ‖reflectMap a (x : EuclideanSpace ℝ (Fin 3))‖ :=
        one_le_norm_of_chart_eq d hqz
      have hnorm : ‖reflectMap a (x : EuclideanSpace ℝ (Fin 3))‖ =
          2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖ := norm_reflectMap (by linarith [x.2.2])
      have hxle : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by linarith
      have hchart : d.chart (reflectMap a (x : EuclideanSpace ℝ (Fin 3))) = (q : N) := hqz
      rcases lt_or_eq_of_le hxle with hlt | heq
      · refine ⟨x, hxW, ?_⟩
        rw [seamMap_of_lt_one c d a x (not_le.mpr hlt),
          seamRight_eq_of_lt_one c d a x hlt]
        congr 1
        apply Subtype.ext
        change d.chart ((2 - ‖(x : EuclideanSpace ℝ (Fin 3))‖) •
          ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3))) = (q : N)
        rw [← reflectMap_seamDir a x]
        exact hchart
      · refine ⟨x, hxW, ?_⟩
        rw [seamMap_of_one_le c d a x (le_of_eq heq.symm),
          seamLeft_eq_of_one_le c d a x (le_of_eq heq.symm)]
        have hbound : c.radialMap (seamDir x) ‖(x : EuclideanSpace ℝ (Fin 3))‖
            ⟨le_of_eq heq.symm, by linarith [x.2.2]⟩ = c.boundaryMap (seamDir x) := by
          apply Subtype.ext
          change c.chart (‖(x : EuclideanSpace ℝ (Fin 3))‖ •
            ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3))) = c.chart
            (((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)))
          rw [heq, one_smul]
        rw [hbound, boundary_eq c d a (seamDir x)]
        congr 1
        apply Subtype.ext
        change d.chart (((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))) = (q : N)
        rw [← hchart, reflectMap_seamDir a x, heq]
        norm_num

theorem boundary_compat (W : Set Seam)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    c.boundaryMap z ∈ outerSeamImage c W ↔
      d.boundaryMap (a z) ∈ innerSeamImage d a W := by
  constructor
  · intro hz
    obtain ⟨y, hymem, hzy⟩ := hz
    obtain ⟨x, hxW, hxu⟩ := hymem
    subst hxu
    have hchart : c.chart.toPartialEquiv (x : EuclideanSpace ℝ (Fin 3)) =
        c.chart.toPartialEquiv (z : EuclideanSpace ℝ (Fin 3)) := hzy
    have hx : (x : EuclideanSpace ℝ (Fin 3)) = (z : EuclideanSpace ℝ (Fin 3)) :=
      c.chart.toPartialEquiv.injOn
        (mem_chart_source_of_norm_le_two c (by linarith [x.2.2]))
        (coe_sphere_mem_source c z) hchart
    refine ⟨reflectMap a (z : EuclideanSpace ℝ (Fin 3)),
      ⟨(z : EuclideanSpace ℝ (Fin 3)), ⟨x, hxW, hx⟩, rfl⟩, ?_⟩
    rw [reflectMap_coe_sphere a z]
    simp only [BallChart.boundaryMap_val]
    rfl
  · intro hz
    obtain ⟨z', hz'mem, hqz'⟩ := hz
    obtain ⟨u, humem, hzu⟩ := hz'mem
    obtain ⟨x, hxW, hxu⟩ := humem
    subst hxu
    subst hzu
    have hchart : d.chart.toPartialEquiv (reflectMap a (x : EuclideanSpace ℝ (Fin 3))) =
        d.chart.toPartialEquiv ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) := hqz'
    have hux : reflectMap a (x : EuclideanSpace ℝ (Fin 3)) =
        ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) :=
      d.chart.toPartialEquiv.injOn (reflectMap_mem_source d a x)
        (coe_sphere_mem_source d (a z)) hchart
    have heq : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      have hnorm := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) hux
      rw [norm_reflectMap (by linarith [x.2.2]), norm_coe_sphere] at hnorm
      linarith
    have hdir : ((seamDir x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) = (z : EuclideanSpace ℝ (Fin 3)) := by
      have h1 : ((a (seamDir x) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) =
          ((a z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3)) := by
        rw [← hux, reflectMap_seamDir a x, heq]
        norm_num
      rw [a.injective (Subtype.ext h1)]
    refine ⟨(x : EuclideanSpace ℝ (Fin 3)), ⟨x, hxW, rfl⟩, ?_⟩
    simp only [BallChart.boundaryMap_val]
    rw [← hdir, coe_seamDir_eq x, heq, inv_one, one_smul]
    rfl

theorem seamMap_isOpenMap : IsOpenMap (seamMap c d a) := by
  intro W hW
  rw [seamMap_image_eq c d a W]
  exact isOpen_image_union_of_boundary_iff c d a
    (isOpen_outerSeamImage c W hW) (isOpen_innerSeamImage d a W hW) (boundary_compat c d a W)

theorem seamMap_eq_inl_chart (x : Seam) (h : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖) :
    seamMap c d a x = inl c d a
      ⟨c.chart (x : EuclideanSpace ℝ (Fin 3)), chart_mem_punctured c
        (mem_chart_source_of_norm_le_two c (by linarith [x.2.2])) h⟩ := by
  rw [seamMap_of_one_le c d a x h, seamLeft_eq_of_one_le c d a x h]
  congr 1
  exact radialMap_seamDir_eq c x h

theorem seamMap_eq_inr_chart (x : Seam) (h : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1) :
    seamMap c d a x = inr c d a
      ⟨d.chart (reflectMap a (x : EuclideanSpace ℝ (Fin 3))),
        chart_mem_punctured d (reflectMap_mem_source d a x) (by
          rw [norm_reflectMap (by linarith [x.2.2])]; linarith)⟩ := by
  rw [seamMap_of_lt_one c d a x (not_le.mpr h), seamRight_eq_of_lt_one c d a x h]
  congr 1
  exact radialMap_a_seamDir_eq d a x h

theorem isOpenEmbedding_seamMap : IsOpenEmbedding (seamMap c d a) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_seamMap c d a)
    (seamMap_injective c d a) (seamMap_isOpenMap c d a)

end ConnectedSumQuotient

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SeamChart.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SmoothStructure.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Topology

universe u v w

namespace DifferentialGeometry.Topology
namespace ConnectedSumQuotient

abbrev csModel : Type := EuclideanSpace ℝ (Fin 3)
abbrev csSphere : Type := Metric.sphere (0 : csModel) 1

instance instNonemptySeam : Nonempty Seam := by
  have hnorm : ‖(spherePoint (n := 3) (by norm_num) : csModel)‖ = 1 :=
    norm_spherePoint (n := 3) (by norm_num)
  exact ⟨⟨(spherePoint (n := 3) (by norm_num) : csModel), by
    rw [SeamShell]
    exact ⟨by linarith, by linarith⟩⟩⟩

theorem isOpenEmbedding_subtype_val_seam : IsOpenEmbedding (Subtype.val : Seam → csModel) :=
  isOpen_seamShell.isOpenEmbedding_subtypeVal

def seamShellChart : OpenPartialHomeomorph Seam csModel :=
  isOpenEmbedding_subtype_val_seam.toOpenPartialHomeomorph Subtype.val

theorem seamShellChart_apply (x : Seam) : seamShellChart x = (x : csModel) :=
  congrFun (IsOpenEmbedding.toOpenPartialHomeomorph_apply Subtype.val
    isOpenEmbedding_subtype_val_seam) x

theorem seamShellChart_source : seamShellChart.source = univ :=
  IsOpenEmbedding.toOpenPartialHomeomorph_source Subtype.val isOpenEmbedding_subtype_val_seam

theorem seamShellChart_target : seamShellChart.target = SeamShell := by
  rw [seamShellChart, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩


private local instance : Fact (Module.finrank ℝ csModel = 2 + 1) := ⟨by simp⟩

theorem contMDiffAt_unitVecFun_self (x : csModel) (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, csModel) (𝓡 2) ∞ (fun y : csModel => unitVecFun y) x := by
  set U : TopologicalSpace.Opens csModel := ⟨{y | y ≠ 0}, isOpen_ne⟩ with hU
  have hbase : ContMDiff 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞
      (fun y : U => (‖(y : csModel)‖)⁻¹ • (y : csModel)) := by
    intro y
    exact (contMDiffAt_subtype_iff (U := U) (f := fun z : csModel => (‖z‖)⁻¹ • z)
      (x := y)).mpr (contMDiffAt_iff_contDiffAt.mpr
      (((contDiffAt_norm ℝ y.2).inv (norm_ne_zero_iff.mpr y.2)).smul
        (contDiffAt_id (x := (y : csModel)))))
  have hmem : ∀ y : U, (‖(y : csModel)‖)⁻¹ • (y : csModel) ∈ Metric.sphere (0 : csModel) 1 := by
    intro y
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]
  have hsphere := hbase.codRestrict_sphere (n := 2) hmem
  have heq : (Set.codRestrict (fun y : U => (‖(y : csModel)‖)⁻¹ • (y : csModel))
        (Metric.sphere (0 : csModel) 1) hmem :
        U → csSphere) = fun y : U => unitVecFun (y : csModel) := by
    funext y
    rw [unitVecFun_of_ne y.2]
    rfl
  have h1 : ContMDiff 𝓘(ℝ, csModel) (𝓡 2) ∞ (fun y : U => unitVecFun (y : csModel)) := by
    rw [← heq]
    exact hsphere
  exact contMDiffAt_subtype_iff.mp (h1.contMDiffAt (x := (⟨x, hx⟩ : U)))

theorem contMDiffOn_sphereReflectCoe (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere) :
    ContMDiffOn 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞
      (fun x : csModel => ((a (unitVecFun x) : csSphere) : csModel)) {x | x ≠ 0} := by
  intro x hx
  have h1 : ContMDiffAt 𝓘(ℝ, csModel) (𝓡 2) ∞ (fun y : csModel => a (unitVecFun y)) x :=
    ContMDiffAt.comp x a.contMDiff.contMDiffAt (contMDiffAt_unitVecFun_self x hx)
  have h2 : ContMDiffAt 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞
      (fun y : csModel => ((a (unitVecFun y) : csSphere) : csModel)) x :=
    ContMDiffAt.comp x (contMDiff_coe_sphere (n := 2)).contMDiffAt h1
  exact h2.contMDiffWithinAt

theorem contDiffOn_reflectMap (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere) :
    ContDiffOn ℝ ∞ (reflectMap (a.toHomeomorph)) {x : csModel | x ≠ 0} := by
  refine contMDiffOn_iff_contDiffOn.mp ?_
  intro x hx
  have hcoeff : ContMDiffWithinAt 𝓘(ℝ, csModel) 𝓘(ℝ, ℝ) ∞ (fun y : csModel => 2 - ‖y‖)
      {x : csModel | x ≠ 0} x :=
    (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.sub (contDiffAt_norm ℝ hx))).contMDiffWithinAt
  have hbody := contMDiffOn_sphereReflectCoe a x hx
  exact hcoeff.smul hbody

theorem contDiffOn_reflectMapInv (a : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere) :
    ContDiffOn ℝ ∞ (reflectMapInv (a.toHomeomorph)) {x : csModel | x ≠ 0} := by
  have h := contDiffOn_reflectMap a.symm
  have heq : reflectMapInv (a.toHomeomorph) = reflectMap (a.symm.toHomeomorph) := by
    funext x
    simp [reflectMap, reflectMapInv]
  rw [heq]
  exact h


variable {M : Type*} [TopologicalSpace M] [ChartedSpace csModel M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace csModel N] [IsManifold (𝓡 3) ∞ N]
  [T2Space M] [T2Space N]
  (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N)
  (a : csSphere ≃ₜ csSphere)

abbrev CSIndex := {f : OpenPartialHomeomorph M csModel // f ∈ atlas csModel M} ⊕
  ({g : OpenPartialHomeomorph N csModel // g ∈ atlas csModel N} ⊕ Unit)

def seamChartX : OpenPartialHomeomorph (ConnectedSumQuotient c d a) csModel :=
  ((isOpenEmbedding_seamMap c d a).toOpenPartialHomeomorph
    (seamMap c d a)).symm.trans seamShellChart

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamChartX_source :
    (seamChartX c d a).source = Set.range (seamMap c d a) := by
  rw [seamChartX, OpenPartialHomeomorph.trans_source, seamShellChart_source, preimage_univ,
    inter_univ, OpenPartialHomeomorph.symm_source]
  exact IsOpenEmbedding.toOpenPartialHomeomorph_target (seamMap c d a)
    (isOpenEmbedding_seamMap c d a)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamShellChart_inv (x : Seam) :
    ((isOpenEmbedding_seamMap c d a).toOpenPartialHomeomorph (seamMap c d a)).symm
      (seamMap c d a x) = x := by
  rw [← congrFun (IsOpenEmbedding.toOpenPartialHomeomorph_apply (seamMap c d a)
    (isOpenEmbedding_seamMap c d a)) x]
  exact OpenPartialHomeomorph.left_inv _ (Set.mem_univ x)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamChartX_apply_seamMap (x : Seam) :
    seamChartX c d a (seamMap c d a x) = (x : csModel) := by
  simp only [seamChartX, OpenPartialHomeomorph.trans_apply]
  rw [seamShellChart_inv c d a x, seamShellChart_apply]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamChartX_symm_apply (x : Seam) :
    (seamChartX c d a).symm (x : csModel) = seamMap c d a x := by
  rw [← seamChartX_apply_seamMap c d a x]
  exact OpenPartialHomeomorph.left_inv _ (by
    rw [seamChartX_source]
    exact Set.mem_range_self x)

def csChart (k : CSIndex (M := M) (N := N)) :
    OpenPartialHomeomorph (ConnectedSumQuotient c d a) csModel :=
  match k with
  | .inl f => (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f.1).symm
  | .inr (.inl g) => (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g.1).symm
  | .inr (.inr _) => seamChartX c d a

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem csChart_inr_inr : csChart c d a (.inr (.inr ())) = seamChartX c d a := rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem csChart_inl (f : {f : OpenPartialHomeomorph M csModel // f ∈ atlas csModel M}) :
    csChart c d a (.inl f) =
      (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f.1).symm := rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem csChart_inr_inl (g : {g : OpenPartialHomeomorph N csModel // g ∈ atlas csModel N}) :
    csChart c d a (.inr (.inl g)) =
      (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g.1).symm := rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem csChart_covers (x : ConnectedSumQuotient c d a) :
    ∃ k : CSIndex (M := M) (N := N), x ∈ (csChart c d a k).source := by
  rcases jointly_surjective c d a x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rcases BallChart.interior_boundary_cover c p with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · refine ⟨Sum.inl ⟨chartAt csModel (y : M), chart_mem_atlas csModel (y : M)⟩, ?_⟩
      simpa only [csChart, OpenPartialHomeomorph.symm_source] using
        mem_leftChart_target_of_mem_source c d a (by norm_num : 0 < (3 : ℕ))
          (chartAt csModel (y : M)) (mem_chart_source csModel (y : M))
    · refine ⟨Sum.inr (Sum.inr ()), ?_⟩
      rw [csChart_inr_inr, seamChartX_source]
      have hz : (z : csModel) ∈ SeamShell := by
        rw [SeamShell]
        have h1 : ‖(z : csModel)‖ = 1 := norm_coe_sphere z
        exact ⟨by linarith, by linarith⟩
      refine ⟨⟨(z : csModel), hz⟩, ?_⟩
      rw [seamMap_eq_inl_chart c d a ⟨(z : csModel), hz⟩ (by
        rw [norm_coe_sphere z])]
      refine congrArg (inl c d a) (Subtype.ext ?_)
      rw [BallChart.boundaryMap_val]
  · rcases BallChart.interior_boundary_cover d q with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · refine ⟨Sum.inr (Sum.inl ⟨chartAt csModel (y : N), chart_mem_atlas csModel (y : N)⟩), ?_⟩
      simpa only [csChart, OpenPartialHomeomorph.symm_source] using
        mem_rightChart_target_of_mem_source c d a (by norm_num : 0 < (3 : ℕ))
          (chartAt csModel (y : N)) (mem_chart_source csModel (y : N))
    · refine ⟨Sum.inr (Sum.inr ()), ?_⟩
      rw [csChart_inr_inr, seamChartX_source]
      have hz : (a.symm z : csModel) ∈ SeamShell := by
        rw [SeamShell]
        have h1 : ‖(a.symm z : csModel)‖ = 1 := norm_coe_sphere (a.symm z)
        exact ⟨by linarith, by linarith⟩
      refine ⟨⟨(a.symm z : csModel), hz⟩, ?_⟩
      have hnorm : ‖((⟨(a.symm z : csModel), hz⟩ : Seam) : csModel)‖ = 1 :=
        norm_coe_sphere (a.symm z)
      have hdir : seamDir (⟨(a.symm z : csModel), hz⟩ : Seam) = a.symm z := by
        apply Subtype.ext
        rw [coe_seamDir_eq, norm_coe_sphere (a.symm z)]
        simp
      rw [seamMap_of_one_le c d a _ (le_of_eq hnorm.symm),
        seamLeft_eq_boundary c d a _ hnorm, boundary_eq]
      exact congrArg (inr c d a) (congrArg d.boundaryMap (by rw [hdir, a.apply_symm_apply]))


theorem radialMap_mem_interior {M : Type*} [TopologicalSpace M] [ChartedSpace csModel M] [T2Space M]
    (c : BallChart 3 (𝓡 3) M) {z : csSphere} {r : ℝ}
    (hr : r ∈ Set.Icc 1 2) (h1 : 1 < r) :
    (c.radialMap z r hr : M) ∈ (c.interior : Set M) := by
  change (c.radialMap z r hr : M) ∉ c.chart '' Metric.closedBall 0 1
  rintro ⟨y, hy, heq⟩
  rw [BallChart.radialMap_val] at heq
  have hr0 : 0 ≤ r := le_trans zero_le_one hr.1
  have hsource : r • (z : csModel) ∈ c.chart.source := by
    apply c.closedBall_subset_source
    rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial z hr0]
    exact hr.2
  have hyz : y = r • (z : csModel) :=
    c.chart.toPartialEquiv.injOn (c.closedBall_one_subset_source hy) hsource heq
  have hnorm : ‖y‖ = r := by rw [hyz, BallChart.norm_radial z hr0]
  have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  linarith

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem one_le_norm_of_seamMap_mem_leftTarget
    {f : OpenPartialHomeomorph M csModel} {x : Seam}
    (hx : seamMap c d a x ∈ leftTarget c d a f) :
    1 ≤ ‖(x : csModel)‖ := by
  by_contra h
  have hlt : ‖(x : csModel)‖ < 1 := not_le.mp h
  have hr : (2 - ‖(x : csModel)‖) ∈ Set.Icc 1 2 :=
    ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
  have htarget : seamMap c d a x ∈ rightTarget c d a
      (chartAt csModel (d.radialMap (a (seamDir x)) (2 - ‖(x : csModel)‖) hr : N)) := by
    rw [seamMap_of_lt_one c d a x h, seamRight_eq_of_lt_one c d a x hlt]
    refine ⟨_, ⟨mem_chart_source csModel _,
      radialMap_mem_interior d hr (by linarith [x.2.2])⟩, ?_⟩
    exact congrArg (inr c d a) (Subtype.ext rfl)
  exact Set.disjoint_left.mp (disjoint_leftTarget_rightTarget c d a f _) hx htarget

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem norm_lt_one_of_seamMap_mem_rightTarget
    {g : OpenPartialHomeomorph N csModel} {x : Seam}
    (hx : seamMap c d a x ∈ rightTarget c d a g) :
    ‖(x : csModel)‖ < 1 := by
  by_contra h
  have h1 : 1 ≤ ‖(x : csModel)‖ := not_lt.mp h
  rcases lt_or_eq_of_le h1 with hgt | heq
  · have hr : ‖(x : csModel)‖ ∈ Set.Icc 1 2 := ⟨h1, by linarith [x.2.2]⟩
    have htarget : seamMap c d a x ∈ leftTarget c d a
        (chartAt csModel (c.radialMap (seamDir x) ‖(x : csModel)‖ hr : M)) := by
      rw [seamMap_of_one_le c d a x h1, seamLeft_eq_of_one_le c d a x h1]
      refine ⟨_, ⟨mem_chart_source csModel _, radialMap_mem_interior c hr hgt⟩, ?_⟩
      exact congrArg (inl c d a) (Subtype.ext rfl)
    exact Set.disjoint_left.mp (disjoint_leftTarget_rightTarget c d a _ g) htarget hx
  · obtain ⟨q, hq, hqx⟩ := (mem_rightTarget c d a g _).mp hx
    have hbound : seamMap c d a x = inl c d a (c.boundaryMap (seamDir x)) := by
      rw [seamMap_of_one_le c d a x h1, seamLeft_eq_boundary c d a x heq.symm]
    rw [hbound] at hqx
    obtain ⟨z, hz, hz'⟩ := (inl_eq_inr_iff c d a _ q).mp hqx.symm
    refine (hq.2) ?_
    rw [← hz']
    exact ⟨(a z : csModel), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_coe_sphere]
      norm_num⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem leftChart_symm_seamMap {f : OpenPartialHomeomorph M csModel} {x : Seam}
    (hx : seamMap c d a x ∈ leftTarget c d a f) :
    (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).symm (seamMap c d a x)
      = f (c.chart (x : csModel)) := by
  obtain ⟨p, hp, hpx⟩ := (mem_leftTarget c d a f _).mp hx
  have h1 : 1 ≤ ‖(x : csModel)‖ := one_le_norm_of_seamMap_mem_leftTarget c d a hx
  have hval : (p : M) = c.chart (x : csModel) := by
    have hp' : p = c.radialMap (seamDir x) ‖(x : csModel)‖ ⟨h1, by linarith [x.2.2]⟩ := by
      rw [seamMap_of_one_le c d a x h1, seamLeft_eq_of_one_le c d a x h1] at hpx
      exact (inl_injective c d a hpx).trans (Subtype.ext rfl)
    rw [hp']
    exact radialMap_seamDir_coe c x h1
  rw [← hpx, leftChart_symm_apply_inl c d a (by norm_num : 0 < (3 : ℕ)) f hp]
  exact congrArg f hval

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem rightChart_symm_seamMap {g : OpenPartialHomeomorph N csModel} {x : Seam}
    (hx : seamMap c d a x ∈ rightTarget c d a g) :
    (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).symm (seamMap c d a x)
      = g (d.chart (reflectMap a (x : csModel))) := by
  obtain ⟨q, hq, hqx⟩ := (mem_rightTarget c d a g _).mp hx
  have hlt : ‖(x : csModel)‖ < 1 := norm_lt_one_of_seamMap_mem_rightTarget c d a hx
  have hval : (q : N) = d.chart (reflectMap a (x : csModel)) := by
    have hq' : q = d.radialMap (a (seamDir x)) (2 - ‖(x : csModel)‖)
        ⟨by linarith [x.2.2], by linarith [x.2.1]⟩ := by
      rw [seamMap_of_lt_one c d a x (not_le.mpr hlt), seamRight_eq_of_lt_one c d a x hlt] at hqx
      exact (inr_injective c d a hqx).trans (Subtype.ext rfl)
    rw [hq']
    exact radialMap_a_seamDir_coe d a x hlt
  rw [← hqx, rightChart_symm_apply_inr c d a (by norm_num : 0 < (3 : ℕ)) g hq]
  exact congrArg g hval


omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamChartX_target : (seamChartX c d a).target = SeamShell := by
  rw [seamChartX, OpenPartialHomeomorph.trans_target, seamShellChart_target,
    OpenPartialHomeomorph.symm_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    Set.preimage_univ, Set.inter_univ]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamChartX_symm_apply_of_mem {x : csModel} (hx : x ∈ SeamShell) :
    (seamChartX c d a).symm x = seamMap c d a ⟨x, hx⟩ := by
  have h1 : seamMap c d a ⟨x, hx⟩ ∈ (seamChartX c d a).source := by
    rw [seamChartX_source]
    exact Set.mem_range_self _
  have h2 := OpenPartialHomeomorph.left_inv (seamChartX c d a) h1
  rwa [seamChartX_apply_seamMap c d a ⟨x, hx⟩] at h2

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem chart_mem_of_seamMap_mem_leftTarget {f : OpenPartialHomeomorph M csModel} {x : Seam}
    (hx : seamMap c d a x ∈ leftTarget c d a f) : c.chart (x : csModel) ∈ f.source := by
  obtain ⟨p, hp, hpx⟩ := (mem_leftTarget c d a f _).mp hx
  have h1 : 1 ≤ ‖(x : csModel)‖ := one_le_norm_of_seamMap_mem_leftTarget c d a hx
  have hpeq : p = c.radialMap (seamDir x) ‖(x : csModel)‖ ⟨h1, by linarith [x.2.2]⟩ := by
    rw [seamMap_of_one_le c d a x h1, seamLeft_eq_of_one_le c d a x h1] at hpx
    exact (inl_injective c d a hpx).trans (Subtype.ext rfl)
  rw [hpeq] at hp
  simpa only [radialMap_seamDir_coe c x h1] using hp.1

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem chart_mem_of_seamMap_mem_rightTarget {g : OpenPartialHomeomorph N csModel} {x : Seam}
    (hx : seamMap c d a x ∈ rightTarget c d a g) :
    d.chart (reflectMap a (x : csModel)) ∈ g.source := by
  obtain ⟨q, hq, hqx⟩ := (mem_rightTarget c d a g _).mp hx
  have hlt : ‖(x : csModel)‖ < 1 := norm_lt_one_of_seamMap_mem_rightTarget c d a hx
  have hqeq : q = d.radialMap (a (seamDir x)) (2 - ‖(x : csModel)‖)
      ⟨by linarith [x.2.2], by linarith [x.2.1]⟩ := by
    rw [seamMap_of_lt_one c d a x (not_le.mpr hlt), seamRight_eq_of_lt_one c d a x hlt] at hqx
    exact (inr_injective c d a hqx).trans (Subtype.ext rfl)
  rw [hqeq] at hq
  simpa only [radialMap_a_seamDir_coe d a x hlt] using hq.1

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
theorem contDiffOn_leftChart_trans_leftChart' (f g : OpenPartialHomeomorph M csModel)
    (hf : f ∈ atlas csModel M) (hg : g ∈ atlas csModel M) :
    ContDiffOn ℝ ∞ ((leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).trans
        (leftChart c d a (by norm_num : 0 < (3 : ℕ)) g).symm)
      ((leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).trans
        (leftChart c d a (by norm_num : 0 < (3 : ℕ)) g).symm).source :=
  contMDiffOn_iff_contDiffOn.mp
    (contMDiffOn_leftChart_trans_leftChart c d a (by norm_num : 0 < (3 : ℕ)) f g hf hg)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem contDiffOn_rightChart_trans_rightChart' (g h : OpenPartialHomeomorph N csModel)
    (hg : g ∈ atlas csModel N) (hh : h ∈ atlas csModel N) :
    ContDiffOn ℝ ∞ ((rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).trans
        (rightChart c d a (by norm_num : 0 < (3 : ℕ)) h).symm)
      ((rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).trans
        (rightChart c d a (by norm_num : 0 < (3 : ℕ)) h).symm).source :=
  contMDiffOn_iff_contDiffOn.mp
    (contMDiffOn_rightChart_trans_rightChart c d a (by norm_num : 0 < (3 : ℕ)) g h hg hh)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem contDiffOn_leftChart_trans_rightChart' (f : OpenPartialHomeomorph M csModel)
    (g : OpenPartialHomeomorph N csModel) :
    ContDiffOn ℝ ∞ ((leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).trans
        (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).symm)
      ((leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).trans
        (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).symm).source := by
  rw [leftChart_trans_rightChart_source_eq_empty c d a (by norm_num : 0 < (3 : ℕ)) f g]
  exact contDiffOn_empty

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem contDiffOn_rightChart_trans_leftChart' (g : OpenPartialHomeomorph N csModel)
    (f : OpenPartialHomeomorph M csModel) :
    ContDiffOn ℝ ∞ ((rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).trans
        (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).symm)
      ((rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).trans
        (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).symm).source := by
  rw [rightChart_trans_leftChart_source_eq_empty c d a (by norm_num : 0 < (3 : ℕ)) g f]
  exact contDiffOn_empty

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem contDiffOn_seamChart_trans_seamChart :
    ContDiffOn ℝ ∞ ((seamChartX c d a).symm.trans (seamChartX c d a))
      ((seamChartX c d a).symm.trans (seamChartX c d a)).source := by
  refine contDiffOn_id.congr ?_
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  exact OpenPartialHomeomorph.right_inv _ hx.1


omit [IsManifold (𝓡 3) ∞ N] in
theorem contDiffOn_seamChart_trans_leftChart (f : OpenPartialHomeomorph M csModel)
    (hf : f ∈ atlas csModel M) :
    ContDiffOn ℝ ∞ ((seamChartX c d a).symm.trans
        (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).symm)
      ((seamChartX c d a).symm.trans
        (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).symm).source := by
  have hmodel : ContDiffOn ℝ ∞ (fun x : csModel => f (c.chart x))
      (SeamShell ∩ (fun x : csModel => c.chart x) ⁻¹' f.source) := by
    have h1 : ContMDiffOn 𝓘(ℝ, csModel) (𝓡 3) ∞ (fun x : csModel => c.chart x)
        (SeamShell ∩ (fun x : csModel => c.chart x) ⁻¹' f.source) :=
      c.chart.contMDiffOn_toFun.mono (fun x hx => mem_chart_source_of_norm_le_two c (by
        have := hx.1.2
        linarith))
    have h2 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f f.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 (fun x hx => hx.2))
  refine (hmodel.mono ?_).congr ?_
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      seamChartX_target] at hx
    refine ⟨hx.1, ?_⟩
    have hx2 : seamMap c d a ⟨x, hx.1⟩ ∈ leftTarget c d a f := by
      have h3 := hx.2
      rw [OpenPartialHomeomorph.symm_source, leftChart_target] at h3
      simp only [Set.mem_preimage] at h3
      rwa [seamChartX_symm_apply_of_mem c d a hx.1] at h3
    exact chart_mem_of_seamMap_mem_leftTarget c d a hx2
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      seamChartX_target, OpenPartialHomeomorph.symm_source, leftChart_target] at hx
    simp only [Set.mem_inter_iff, Set.mem_preimage] at hx
    have hx2 : seamMap c d a ⟨x, hx.1⟩ ∈ leftTarget c d a f := by
      rw [seamChartX_symm_apply_of_mem c d a hx.1] at hx
      exact hx.2
    rw [OpenPartialHomeomorph.trans_apply, seamChartX_symm_apply_of_mem c d a hx.1,
      leftChart_symm_seamMap c d a hx2]


omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem symm_mem_chart_target_of_leftChart_mem_range {f : OpenPartialHomeomorph M csModel}
    {x : csModel} (hx : x ∈ (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).source)
    (h : leftChart c d a (by norm_num : 0 < (3 : ℕ)) f x ∈ Set.range (seamMap c d a)) :
    f.symm x ∈ c.chart.target := by
  have hs : x ∈ f.target := leftChartSource_subset_target c f hx
  have hu : f.symm x ∈ f.source ∩ (c.interior : Set M) :=
    symm_mem_of_mem_leftChartSource c f x hx
  obtain ⟨z, hz⟩ := h
  set p : c.Punctured := c.interiorToPunctured ⟨f.symm x, hu.2⟩ with hp
  have hpv : (p : M) = f.symm x := rfl
  have h1 : leftChart c d a (by norm_num : 0 < (3 : ℕ)) f x = inl c d a p := by
    rw [leftChart_apply]
    exact congrArg (inl c d a) (Subtype.ext
      ((leftCoord_val_of_mem c (by norm_num : 0 < (3 : ℕ)) f x hx).trans hpv.symm))
  have h2 : seamMap c d a z = inl c d a p := hz ▸ h1
  have hmem : seamMap c d a z ∈ leftTarget c d a f := ⟨p, hu, h2.symm⟩
  have h3 : f (c.chart (z : csModel)) = x := by
    have h4 : (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).symm (seamMap c d a z) = x := by
      rw [h2, ← h1]
      exact (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).left_inv hx
    rw [leftChart_symm_seamMap c d a hmem] at h4
    exact h4
  have harg : c.chart (z : csModel) = f.symm x := by
    have ha : c.chart (z : csModel) ∈ f.source := chart_mem_of_seamMap_mem_leftTarget c d a hmem
    have hb : f.symm x ∈ f.source := hu.1
    rw [← f.left_inv ha, ← f.left_inv hb, h3, f.right_inv hs]
  rw [← harg]
  exact c.chart.toPartialEquiv.map_source (mem_chart_source_of_norm_le_two c (by
    have := z.2.2
    linarith))

omit [IsManifold (𝓡 3) ∞ N] in
theorem contDiffOn_leftChart_trans_seamChart (f : OpenPartialHomeomorph M csModel)
    (hf : f ∈ atlas csModel M) :
    ContDiffOn ℝ ∞ ((leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).trans (seamChartX c d a))
      ((leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).trans (seamChartX c d a)).source := by
  have hcm_mem : ((c.chart.symm).toOpenPartialHomeomorph) ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    DifferentialGeometry.PartialDiffeomorph.toOpenPartialHomeomorph_mem_maximalAtlas
      (I := 𝓡 3) (c.chart.symm)
  have htrans : f.symm.trans ((c.chart.symm).toOpenPartialHomeomorph) ∈
      contDiffGroupoid ∞ (𝓡 3) :=
    StructureGroupoid.compatible_of_mem_maximalAtlas (G := contDiffGroupoid ∞ (𝓡 3))
      (IsManifold.subset_maximalAtlas hf) hcm_mem
  have hmodel : ContDiffOn ℝ ∞
      (fun x : csModel => (f.symm.trans ((c.chart.symm).toOpenPartialHomeomorph)) x)
      (f.symm.trans ((c.chart.symm).toOpenPartialHomeomorph)).source :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid htrans)
  refine (hmodel.mono ?_).congr ?_
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    simp only [Set.mem_inter_iff, Set.mem_preimage] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [seamChartX_source] at hx2
    rw [OpenPartialHomeomorph.trans_source]
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨leftChartSource_subset_target c f hx1,
      symm_mem_chart_target_of_leftChart_mem_range c d a hx1 hx2⟩
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    simp only [Set.mem_inter_iff, Set.mem_preimage] at hx
    obtain ⟨hx1, hx2⟩ := hx
    set p : c.Punctured := c.interiorToPunctured
      ⟨f.symm x, (symm_mem_of_mem_leftChartSource c f x hx1).2⟩ with hp
    have hpv : (p : M) = f.symm x := rfl
    have hpreg : p ∈ leftRegion c f :=
      ⟨(symm_mem_of_mem_leftChartSource c f x hx1).1,
        (symm_mem_of_mem_leftChartSource c f x hx1).2⟩
    have h1 : leftChart c d a (by norm_num : 0 < (3 : ℕ)) f x = inl c d a p := by
      rw [leftChart_apply]
      exact congrArg (inl c d a) (Subtype.ext
        ((leftCoord_val_of_mem c (by norm_num : 0 < (3 : ℕ)) f x hx1).trans hpv.symm))
    rw [seamChartX_source] at hx2
    obtain ⟨z, hz⟩ := hx2
    have h2 : seamMap c d a z = inl c d a p := hz ▸ h1
    have hmem : seamMap c d a z ∈ leftTarget c d a f := ⟨p, hpreg, h2.symm⟩
    have hsz : seamChartX c d a (inl c d a p) = (z : csModel) := by
      rw [← h2, seamChartX_apply_seamMap c d a z]
    have hzchart : c.chart (z : csModel) = f.symm x := by
      have h4 : (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).symm (seamMap c d a z) = x := by
        rw [h2, ← h1]
        exact (leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).left_inv hx1
      rw [leftChart_symm_seamMap c d a hmem] at h4
      have ha : c.chart (z : csModel) ∈ f.source := chart_mem_of_seamMap_mem_leftTarget c d a hmem
      have hb : f.symm x ∈ f.source := (symm_mem_of_mem_leftChartSource c f x hx1).1
      rw [← f.left_inv ha, ← f.left_inv hb, h4,
        f.right_inv (leftChartSource_subset_target c f hx1)]
    change ((leftChart c d a (by norm_num : 0 < (3 : ℕ)) f).trans (seamChartX c d a)) x
      = (f.symm.trans ((c.chart.symm).toOpenPartialHomeomorph)) x
    rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply, h1, hsz]
    change (z : csModel) = c.chart.toPartialEquiv.symm (f.symm x)
    rw [← hzchart]
    exact (c.chart.toPartialEquiv.left_inv (mem_chart_source_of_norm_le_two c (by
      have := z.2.2
      linarith))).symm


omit [IsManifold (𝓡 3) ∞ M] in
theorem contDiffOn_seamChart_trans_rightChart (g : OpenPartialHomeomorph N csModel)
    (hg : g ∈ atlas csModel N)
    (hrefl : ContDiffOn ℝ ∞ (reflectMap a) {x : csModel | x ≠ 0}) :
    ContDiffOn ℝ ∞ ((seamChartX c d a).symm.trans
        (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).symm)
      ((seamChartX c d a).symm.trans
        (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).symm).source := by
  have hrefl' : ContMDiffOn 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞ (fun x : csModel => reflectMap a x)
      ({x : csModel | x ≠ 0} ∩ (fun x : csModel => reflectMap a x) ⁻¹' d.chart.source) :=
    (contMDiffOn_iff_contDiffOn.mpr hrefl).mono Set.inter_subset_left
  have h2 : ContMDiffOn 𝓘(ℝ, csModel) (𝓡 3) ∞ (fun y : csModel => d.chart y) d.chart.source :=
    d.chart.contMDiffOn_toFun
  have h3 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hg)
  have h23 : ContMDiffOn 𝓘(ℝ, csModel) (𝓡 3) ∞ (fun x : csModel => d.chart (reflectMap a x))
      (({x : csModel | x ≠ 0} ∩ (fun x : csModel => reflectMap a x) ⁻¹' d.chart.source) ∩
        (fun x : csModel => d.chart (reflectMap a x)) ⁻¹' g.source) :=
    (h2.comp hrefl' (fun x hx => hx.2)).mono Set.inter_subset_left
  have hmodel : ContDiffOn ℝ ∞ (fun x : csModel => g (d.chart (reflectMap a x)))
      (({x : csModel | x ≠ 0} ∩ (fun x : csModel => reflectMap a x) ⁻¹' d.chart.source) ∩
        (fun x : csModel => d.chart (reflectMap a x)) ⁻¹' g.source) :=
    contMDiffOn_iff_contDiffOn.mp (h3.comp h23 (fun x hx => hx.2))
  refine (hmodel.mono ?_).congr ?_
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      seamChartX_target] at hx
    simp only [Set.mem_inter_iff, Set.mem_preimage] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [SeamShell] at hx1
    have hx2' : seamMap c d a ⟨x, hx1⟩ ∈ rightTarget c d a g := by
      rw [seamChartX_symm_apply_of_mem c d a hx1] at hx2
      rw [OpenPartialHomeomorph.symm_source, rightChart_target] at hx2
      exact hx2
    have hg1 : d.chart (reflectMap a (⟨x, hx1⟩ : Seam)) ∈ g.source :=
      chart_mem_of_seamMap_mem_rightTarget c d a hx2'
    have hsrc : reflectMap a x ∈ d.chart.source := by
      apply mem_chart_source_of_norm_le_two
      rw [norm_reflectMap (by linarith [hx1.2])]
      linarith [hx1.1]
    refine ⟨⟨?_, hsrc⟩, hg1⟩
    intro h0
    rw [h0] at hx1
    norm_num at hx1
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      seamChartX_target] at hx
    simp only [Set.mem_inter_iff, Set.mem_preimage] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx2' : seamMap c d a ⟨x, hx1⟩ ∈ rightTarget c d a g := by
      rw [seamChartX_symm_apply_of_mem c d a hx1] at hx2
      rw [OpenPartialHomeomorph.symm_source, rightChart_target] at hx2
      exact hx2
    change ((seamChartX c d a).symm.trans
        (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).symm) x
      = g (d.chart (reflectMap a x))
    rw [OpenPartialHomeomorph.trans_apply,
      seamChartX_symm_apply_of_mem c d a hx1, rightChart_symm_seamMap c d a hx2']



omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] in
theorem mem_inter_of_rightChart_trans_mem {g : OpenPartialHomeomorph N csModel} {x : csModel}
    (hx : x ∈ ((rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).trans (seamChartX c d a)).source) :
    x ∈ (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).source ∧
      (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g) x ∈ Set.range (seamMap c d a) := by
  rw [OpenPartialHomeomorph.trans_source] at hx
  simp only [Set.mem_inter_iff, Set.mem_preimage] at hx
  refine ⟨hx.1, ?_⟩
  rw [seamChartX_source] at hx
  exact hx.2

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
theorem exists_seamMap_rightChart {g : OpenPartialHomeomorph N csModel} {x : csModel}
    (hx1 : x ∈ (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).source)
    (hx2 : (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g) x ∈ Set.range (seamMap c d a)) :
    ∃ z : Seam, (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g) x = seamMap c d a z ∧
      ‖(z : csModel)‖ < 1 ∧ g.symm x = d.chart (reflectMap a (z : csModel)) ∧
      d.chart.toPartialEquiv.symm (g.symm x) = reflectMap a (z : csModel) := by
  obtain ⟨z, hz⟩ := hx2
  have hreg : g.symm x ∈ g.source ∩ (d.interior : Set N) :=
    symm_mem_of_mem_rightChartSource d g x hx1
  have hq : g.symm x ∉ d.chart '' Metric.ball (0 : csModel) 1 :=
    fun hm => hreg.2 (Set.image_mono Metric.ball_subset_closedBall hm)
  let q : d.Punctured := ⟨g.symm x, hq⟩
  have hqx : (rightChart c d a (by norm_num : 0 < (3 : ℕ)) g) x = inr c d a q := by
    rw [rightChart_apply]
    exact congrArg (inr c d a)
      (Subtype.ext (rightCoord_val_of_mem d (by norm_num : 0 < (3 : ℕ)) g x hx1))
  have hmem : seamMap c d a z ∈ rightTarget c d a g := ⟨q, hreg, (hqx ▸ hz).symm⟩
  have hlt : ‖(z : csModel)‖ < 1 := norm_lt_one_of_seamMap_mem_rightTarget c d a hmem
  have hzsrc : reflectMap a (z : csModel) ∈ d.chart.source := by
    apply mem_chart_source_of_norm_le_two
    rw [norm_reflectMap (by linarith [z.2.2])]
    linarith [z.2.1]
  have hq' : d.chart (reflectMap a (z : csModel)) ∉ d.chart '' Metric.ball (0 : csModel) 1 :=
    chart_mem_punctured d hzsrc (by rw [norm_reflectMap (by linarith [z.2.2])]; linarith [z.2.2])
  let q' : d.Punctured := ⟨d.chart (reflectMap a (z : csModel)), hq'⟩
  have hz1 : seamMap c d a z = inr c d a q' := by
    rw [seamMap_of_lt_one c d a z (not_le.mpr hlt), seamRight_eq_of_lt_one c d a z hlt]
    refine congrArg (inr c d a) (Subtype.ext ?_)
    change (d.radialMap (a (seamDir z)) (2 - ‖(z : csModel)‖) _ : N) =
      d.chart (reflectMap a (z : csModel))
    exact radialMap_a_seamDir_coe d a z hlt
  have hqq : q = q' := inr_injective c d a (hqx.symm.trans (hz.symm.trans hz1))
  have hqqv : g.symm x = d.chart (reflectMap a (z : csModel)) := congrArg Subtype.val hqq
  refine ⟨z, hz.symm, hlt, hqqv, ?_⟩
  rw [hqqv]
  exact d.chart.toPartialEquiv.left_inv hzsrc

omit [IsManifold (𝓡 3) ∞ M] in
theorem contDiffOn_rightChart_trans_seamChart (g : OpenPartialHomeomorph N csModel)
    (hg : g ∈ atlas csModel N)
    (hreflInv : ContDiffOn ℝ ∞ (reflectMapInv a) {x : csModel | x ≠ 0}) :
    ContDiffOn ℝ ∞ ((rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).trans (seamChartX c d a))
      ((rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).trans (seamChartX c d a)).source := by
  have hcm_mem : ((d.chart.symm).toOpenPartialHomeomorph) ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ N :=
    DifferentialGeometry.PartialDiffeomorph.toOpenPartialHomeomorph_mem_maximalAtlas
      (I := 𝓡 3) (d.chart.symm)
  have htrans : g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph) ∈
      contDiffGroupoid ∞ (𝓡 3) :=
    StructureGroupoid.compatible_of_mem_maximalAtlas (G := contDiffGroupoid ∞ (𝓡 3))
      (IsManifold.subset_maximalAtlas hg) hcm_mem
  have hbase : ContDiffOn ℝ ∞
      (fun x : csModel => (g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)) x)
      (g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)).source :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid htrans)
  have hmodel : ContDiffOn ℝ ∞
      (fun x : csModel => reflectMapInv a
        ((g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)) x))
      ((g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)).source ∩
        (fun x : csModel => (g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)) x) ⁻¹'
          {y : csModel | y ≠ 0}) := by
    have hri : ContMDiffOn 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞ (fun y : csModel => reflectMapInv a y)
        {y : csModel | y ≠ 0} := contMDiffOn_iff_contDiffOn.mpr hreflInv
    have hm0 : ContMDiffOn 𝓘(ℝ, csModel) 𝓘(ℝ, csModel) ∞
        (fun x : csModel => (g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)) x)
        ((g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)).source ∩
          (fun x : csModel => (g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)) x) ⁻¹'
            {y : csModel | y ≠ 0}) :=
      (contMDiffOn_iff_contDiffOn.mpr hbase).mono Set.inter_subset_left
    exact contMDiffOn_iff_contDiffOn.mp (hri.comp hm0 (fun x hx => hx.2))
  refine (hmodel.mono ?_).congr ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter_of_rightChart_trans_mem c d a hx
    obtain ⟨z, hz, hlt, hqv, hz3⟩ := exists_seamMap_rightChart c d a hx1 hx2
    have hzsrc : reflectMap a (z : csModel) ∈ d.chart.source := by
      apply mem_chart_source_of_norm_le_two
      rw [norm_reflectMap (by linarith [z.2.2])]
      linarith [z.2.1]
    refine ⟨⟨rightChartSource_subset_target d g hx1, ?_⟩, ?_⟩
    · change g.symm x ∈ d.chart.target
      rw [hqv]
      exact d.chart.toPartialEquiv.map_source hzsrc
    · change (g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)) x ≠ 0
      change d.chart.toPartialEquiv.symm (g.symm x) ≠ 0
      rw [hz3]
      intro h0
      have hnorm := norm_reflectMap (a := a) (x := (z : csModel)) (by linarith [z.2.2])
      rw [h0, norm_zero] at hnorm
      linarith [hlt]
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter_of_rightChart_trans_mem c d a hx
    obtain ⟨z, hz, hlt, hqv, hz3⟩ := exists_seamMap_rightChart c d a hx1 hx2
    change ((rightChart c d a (by norm_num : 0 < (3 : ℕ)) g).trans (seamChartX c d a)) x
      = reflectMapInv a ((g.symm.trans ((d.chart.symm).toOpenPartialHomeomorph)) x)
    rw [OpenPartialHomeomorph.trans_apply, hz, seamChartX_apply_seamMap c d a z]
    change (z : csModel) = reflectMapInv a (d.chart.toPartialEquiv.symm (g.symm x))
    rw [hz3]
    exact (reflectMapInv_reflectMap a z).symm


/-- The chart family of the connected-sum atlas, as a bundled function. -/
def csChartFamily : CSIndex (M := M) (N := N) →
    OpenPartialHomeomorph (ConnectedSumQuotient c d a) csModel :=
  fun k => csChart c d a k

def csAtlas : Set (OpenPartialHomeomorph (ConnectedSumQuotient c d a) csModel) :=
  Set.range (csChartFamily c d a)

@[reducible] noncomputable def csChartedSpace :
    ChartedSpace csModel (ConnectedSumQuotient c d a) where
  atlas := csAtlas c d a
  chartAt x := csChartFamily c d a (Classical.choose (csChart_covers c d a x))
  mem_chart_source x := Classical.choose_spec (csChart_covers c d a x)
  chart_mem_atlas x := ⟨Classical.choose (csChart_covers c d a x), rfl⟩

theorem csIsManifold (hrefl : ContDiffOn ℝ ∞ (reflectMap a) {x : csModel | x ≠ 0})
    (hreflInv : ContDiffOn ℝ ∞ (reflectMapInv a) {x : csModel | x ≠ 0}) :
    let _ := csChartedSpace c d a
    IsManifold (𝓡 3) ∞ (ConnectedSumQuotient c d a) := by
  let _ := csChartedSpace c d a
  apply isManifold_of_contDiffOn (𝓡 3) ∞
  intro e e' he he'
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  rcases i with f | (g | u) <;> rcases j with f' | (g' | u') <;>
    simp only [csChartFamily, csChart,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  · exact contDiffOn_leftChart_trans_leftChart' c d a f.1 f'.1 f.2 f'.2
  · exact contDiffOn_leftChart_trans_rightChart' c d a f.1 g'.1
  · exact contDiffOn_leftChart_trans_seamChart c d a f.1 f.2
  · exact contDiffOn_rightChart_trans_leftChart' c d a g.1 f'.1
  · exact contDiffOn_rightChart_trans_rightChart' c d a g.1 g'.1 g.2 g'.2
  · exact contDiffOn_rightChart_trans_seamChart c d a g.1 g.2 hreflInv
  · exact contDiffOn_seamChart_trans_leftChart c d a f'.1 f'.2
  · exact contDiffOn_seamChart_trans_rightChart c d a g'.1 g'.2 hrefl
  · exact contDiffOn_seamChart_trans_seamChart c d a

theorem exists_chartedSpace_isManifold_of_diffeomorph
    (aD : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere) :
    ∃ C : ChartedSpace csModel (ConnectedSumQuotient c d aD.toHomeomorph),
      letI := C; IsManifold (𝓡 3) ∞ (ConnectedSumQuotient c d aD.toHomeomorph) :=
  ⟨csChartedSpace c d aD.toHomeomorph,
    csIsManifold c d aD.toHomeomorph (contDiffOn_reflectMap aD) (contDiffOn_reflectMapInv aD)⟩

end ConnectedSumQuotient

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SmoothStructure.lean ======
