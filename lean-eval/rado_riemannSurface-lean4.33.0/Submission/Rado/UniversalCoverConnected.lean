import Mathlib.Analysis.Convex.MetricSpace
import Mathlib.Topology.Subpath
import Submission.Rado.UniversalCover

namespace Submission.Rado

open Bundle CategoryTheory Complex Filter Metric Set TopologicalSpace Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoDisksData.UniversalCoverSpace

variable {data : TwoDisksData X}

def prefixPath (q : data.UniversalCoverSpace) {y : data.Y} (path : Path q.proj y)
    (t : unitInterval) : Path q.proj (path t) :=
  (path.subpath 0 t).cast path.source.symm rfl

def prefixClass (q : data.UniversalCoverSpace) {y : data.Y} (path : Path q.proj y)
    (t : unitInterval) : Path.Homotopic.Quotient q.proj (path t) :=
  Path.Homotopic.Quotient.mk (prefixPath q path t)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem prefixPath_trans_subpath_homotopic (q : data.UniversalCoverSpace)
    {y : data.Y} (path : Path q.proj y) (t s : unitInterval) :
    Path.Homotopic ((prefixPath q path t).trans (path.subpath t s))
      (prefixPath q path s) := by
  refine ⟨?_⟩
  simpa only [prefixPath, Path.cast_trans, Path.cast_rfl_rfl] using
    (Path.Homotopy.subpathTransSubpath path 0 t s).pathCast path.source.symm rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem prefixClass_trans_subpath (q : data.UniversalCoverSpace)
    {y : data.Y} (path : Path q.proj y) (t s : unitInterval) :
    (prefixClass q path t).trans (Path.Homotopic.Quotient.mk (path.subpath t s)) =
      prefixClass q path s := by
  unfold prefixClass
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  exact prefixPath_trans_subpath_homotopic q path t s

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem convexComb_mem_ball {t s : unitInterval} {ε : ℝ}
    (hs : s ∈ ball t ε) (r : unitInterval) :
    Set.Icc.convexComb t s r ∈ ball t ε := by
  rw [mem_ball] at hs ⊢
  change dist (s : ℝ) (t : ℝ) < ε at hs
  change dist (Set.Icc.convexComb t s r : ℝ) (t : ℝ) < ε
  rw [Real.dist_eq] at hs
  rw [Real.dist_eq, Set.Icc.coe_convexComb]
  calc
    |(1 - (r : ℝ)) * (t : ℝ) + r * s - t| = r * |(s : ℝ) - t| := by
      rw [show (1 - (r : ℝ)) * (t : ℝ) + r * s - t = r * (s - t) by ring,
        abs_mul, abs_of_nonneg r.2.1]
    _ ≤ 1 * |(s : ℝ) - t| :=
      mul_le_mul_of_nonneg_right r.2.2 (abs_nonneg _)
    _ = |(t : ℝ) - s| := by rw [one_mul, abs_sub_comm]
    _ < ε := by simpa only [abs_sub_comm] using hs

def pathLiftPoint (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) (t : unitInterval) : data.UniversalCoverSpace :=
  ⟨path t, q.2.trans (prefixClass q path t)⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem proj_pathLiftPoint (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) (t : unitInterval) :
    (pathLiftPoint q path t).proj = path t :=
  rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem pathLiftPoint_mem_local_sheet (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) (t s : unitInterval)
    (hsegment : ∀ r, path.subpath t s r ∈ (pathLiftPoint q path t).diskAt.chart.source) :
    pathLiftPoint q path s ∈ (pathLiftPoint q path t).pathChartSource := by
  let center := pathLiftPoint q path t
  have hsSource : path s ∈ center.diskAt.chart.source := by
    have h := hsegment 1
    change path (Set.Icc.convexComb t s 1) ∈
      (pathLiftPoint q path t).diskAt.chart.source at h
    simpa only [center, Set.Icc.convexComb_one] using h
  refine ⟨hsSource, ?_⟩
  change q.2.trans (prefixClass q path s) =
    (q.2.trans (prefixClass q path t)).trans
      (center.diskAt.localClass center.diskAt.mem_source hsSource)
  have hlocal : center.diskAt.localClass center.diskAt.mem_source hsSource =
      Path.Homotopic.Quotient.mk (path.subpath t s) :=
    center.diskAt.localClass_eq center.diskAt.mem_source hsSource (path.subpath t s) hsegment
  have hinner : (prefixClass q path t).trans
      (center.diskAt.localClass center.diskAt.mem_source hsSource) = prefixClass q path s := by
    calc
      _ = (prefixClass q path t).trans
          (Path.Homotopic.Quotient.mk (path.subpath t s)) := congrArg _ hlocal
      _ = prefixClass q path s := prefixClass_trans_subpath q path t s
  calc
    q.2.trans (prefixClass q path s) =
        q.2.trans ((prefixClass q path t).trans
          (center.diskAt.localClass center.diskAt.mem_source hsSource)) :=
      congrArg q.2.trans hinner.symm
    _ = (q.2.trans (prefixClass q path t)).trans
        (center.diskAt.localClass center.diskAt.mem_source hsSource) :=
      (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem eventually_pathLiftPoint_mem_local_sheet (q : data.UniversalCoverSpace)
    {y : data.Y} (path : Path q.proj y) (t : unitInterval) :
    ∀ᶠ s in 𝓝 t, pathLiftPoint q path s ∈ (pathLiftPoint q path t).pathChartSource := by
  let center := pathLiftPoint q path t
  have hopen : IsOpen (path ⁻¹' center.diskAt.chart.source) :=
    center.diskAt.chart.open_source.preimage path.continuous
  have ht : t ∈ path ⁻¹' center.diskAt.chart.source := by
    change path t ∈ center.diskAt.chart.source
    exact center.diskAt.mem_source
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ht
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  apply pathLiftPoint_mem_local_sheet q path t s
  intro r
  apply hball
  exact convexComb_mem_ball hs r

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous_pathLiftPoint (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) : Continuous (pathLiftPoint q path) := by
  rw [continuous_iff_continuousAt]
  intro t
  let center := pathLiftPoint q path t
  have hsource : pathLiftPoint q path ⁻¹' center.coverChart.source ∈ 𝓝 t := by
    change ∀ᶠ s in 𝓝 t, pathLiftPoint q path s ∈ center.coverChart.source
    simpa only [coverChart_source, center] using eventually_pathLiftPoint_mem_local_sheet q path t
  rw [center.coverChart.continuousAt_iff_continuousAt_comp_left hsource]
  change ContinuousAt (fun s => center.diskAt.chart (path s)) t
  exact ContinuousAt.comp_of_eq (f := fun s : unitInterval => path s)
    (center.diskAt.chart.continuousAt center.diskAt.mem_source)
    path.continuous.continuousAt rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem prefixClass_zero (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) :
    (prefixClass q path 0).cast rfl path.source.symm =
      Path.Homotopic.Quotient.refl q.proj := by
  unfold prefixClass
  rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_refl]
  congr 1
  ext t
  simp [prefixPath, Path.subpath, path.source]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem prefixClass_one (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) :
    (prefixClass q path 1).cast rfl path.target.symm =
      Path.Homotopic.Quotient.mk path := by
  unfold prefixClass
  rw [← Path.Homotopic.Quotient.mk_cast]
  congr 1
  ext t
  simp [prefixPath, Path.subpath]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem pathLiftPoint_zero (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) : pathLiftPoint q path 0 = q := by
  apply Sigma.ext path.source
  have hprefix : prefixClass q path 0 ≍ Path.Homotopic.Quotient.refl q.proj := by
    exact (Path.Homotopic.Quotient.cast_heq rfl path.source.symm).symm.trans
      (heq_of_eq (prefixClass_zero q path))
  have htrans : q.2.trans (prefixClass q path 0) ≍
      q.2.trans (Path.Homotopic.Quotient.refl q.proj) := by
    congr
    exact path.source
  exact htrans.trans (heq_of_eq (Path.Homotopic.Quotient.trans_refl q.2))

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
def pathLift (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) : Path q (pathLiftPoint q path 1) where
  toFun := pathLiftPoint q path
  continuous_toFun := continuous_pathLiftPoint q path
  source' := pathLiftPoint_zero q path
  target' := rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem pathLiftPoint_one (q : data.UniversalCoverSpace) {y : data.Y}
    (path : Path q.proj y) :
    pathLiftPoint q path 1 =
      ⟨y, q.2.trans (Path.Homotopic.Quotient.mk path)⟩ := by
  unfold pathLiftPoint
  refine Sigma.ext path.target ?_
  have hprefix : prefixClass q path 1 ≍ Path.Homotopic.Quotient.mk path := by
    exact (Path.Homotopic.Quotient.cast_heq rfl path.target.symm).symm.trans
      (heq_of_eq (prefixClass_one q path))
  congr
  all_goals exact path.target

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem pathLiftPoint_root_one {y : data.Y}
    (path : Path data.universalCoverBase y) :
    pathLiftPoint (root (data := data)) path 1 =
      ⟨y, Path.Homotopic.Quotient.mk path⟩ := by
  rw [pathLiftPoint_one]
  exact congrArg (fun pathClass => (⟨y, pathClass⟩ : data.UniversalCoverSpace))
    (Path.Homotopic.Quotient.refl_trans _)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem root_joined (q : data.UniversalCoverSpace) :
    Nonempty (Path (root (data := data)) q) := by
  rcases q with ⟨y, pathClass⟩
  induction pathClass using Path.Homotopic.Quotient.ind with
  | mk path =>
      exact ⟨(pathLift (root (data := data)) path).cast rfl
        (pathLiftPoint_root_one path).symm⟩

instance universalCoverSpacePathConnectedSpace :
    PathConnectedSpace data.UniversalCoverSpace where
  nonempty := ⟨root (data := data)⟩
  joined := fun q r => by
    obtain ⟨qPath⟩ := root_joined q
    obtain ⟨rPath⟩ := root_joined r
    exact ⟨qPath.symm.trans rPath⟩

instance universalCoverSpaceConnectedSpace : ConnectedSpace data.UniversalCoverSpace :=
  PathConnectedSpace.connectedSpace

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem path_endpoint_relation {q r : data.UniversalCoverSpace} (path : Path q r) :
    q.2.trans (Path.Homotopic.Quotient.mk (path.map continuous_proj)) = r.2 := by
  let basePath : Path q.proj r.proj := path.map continuous_proj
  have hliftSource : basePath 0 = q.proj := basePath.source
  have hpathLift : (fun t => path t) =
      isCoveringMap_proj.liftPath basePath q hliftSource := by
    apply (isCoveringMap_proj.eq_liftPath_iff hliftSource).mpr
    refine ⟨path.continuous, ?_, path.source⟩
    funext t
    rfl
  have hexplicitLift : pathLiftPoint q basePath =
      isCoveringMap_proj.liftPath basePath q hliftSource := by
    apply (isCoveringMap_proj.eq_liftPath_iff hliftSource).mpr
    refine ⟨continuous_pathLiftPoint q basePath, ?_, pathLiftPoint_zero q basePath⟩
    funext t
    rfl
  have hpoint : r = pathLiftPoint q basePath 1 :=
    path.target.symm.trans (congrFun (hpathLift.trans hexplicitLift.symm) 1)
  have hobj : (⟨r.proj,
      q.2.trans (Path.Homotopic.Quotient.mk basePath)⟩ : data.UniversalCoverSpace) = r :=
    (pathLiftPoint_one q basePath).symm.trans hpoint.symm
  exact eq_of_heq (Sigma.mk.inj_iff.mp hobj).2

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
set_option backward.isDefEq.respectTransparency false in
theorem quotient_endpoint_relation {q r : data.UniversalCoverSpace}
    (pathClass : Path.Homotopic.Quotient q r) :
    q.2.trans (pathClass.map ⟨proj, continuous_proj⟩) = r.2 := by
  induction pathClass using Path.Homotopic.Quotient.ind with
  | mk path =>
      simpa only [← Path.Homotopic.Quotient.mk_map] using path_endpoint_relation path

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem trans_left_injective {a b : data.Y}
    (initial : Path.Homotopic.Quotient a b) {c : data.Y} :
    Function.Injective (initial.trans : Path.Homotopic.Quotient b c →
      Path.Homotopic.Quotient a c) := by
  intro first second heq
  calc
    first = (Path.Homotopic.Quotient.refl b).trans first :=
      (Path.Homotopic.Quotient.refl_trans first).symm
    _ = (initial.symm.trans initial).trans first :=
      congrArg (fun start => start.trans first)
        (Path.Homotopic.Quotient.symm_trans initial).symm
    _ = initial.symm.trans (initial.trans first) :=
      Path.Homotopic.Quotient.trans_assoc _ _ _
    _ = initial.symm.trans (initial.trans second) := congrArg initial.symm.trans heq
    _ = (initial.symm.trans initial).trans second :=
      (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    _ = (Path.Homotopic.Quotient.refl b).trans second :=
      congrArg (fun start => start.trans second)
        (Path.Homotopic.Quotient.symm_trans initial)
    _ = second := Path.Homotopic.Quotient.refl_trans second

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem projection_pathClass_eq {q r : data.UniversalCoverSpace}
    (first second : Path.Homotopic.Quotient q r) :
    first.map ⟨proj, continuous_proj⟩ = second.map ⟨proj, continuous_proj⟩ := by
  let firstBase := first.map ⟨proj, continuous_proj⟩
  let secondBase := second.map ⟨proj, continuous_proj⟩
  have hfirst : q.2.trans firstBase = r.2 := quotient_endpoint_relation first
  have hsecond : q.2.trans secondBase = r.2 := quotient_endpoint_relation second
  exact trans_left_injective q.2 (hfirst.trans hsecond.symm)

instance universalCoverSpaceSimplyConnectedSpace :
    SimplyConnectedSpace data.UniversalCoverSpace := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, ?_⟩
  intro q r
  constructor
  intro first second
  apply isCoveringMap_proj.injective_path_homotopic_map q r
  exact projection_pathClass_eq first second

end TwoDisksData.UniversalCoverSpace

end
end Submission.Rado
