-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/MetricAgreement.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ControlledDomains.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/IncompleteLocal.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.QuadraticBounds
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseCapture
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Exhaustion
import Submission.DG.Analysis.Calculus.Compactness.DiagonalSubsequence
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricExtension
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalCurvatureInjectivity
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Local
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.LocalProperness
import Submission.DG.Geometry.Metric.Distance.LocalCompletion
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Defs
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Restriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/MetricAgreement.lean ======
section


noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private def changeSourceMetric
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (g : ∀ n, SmoothRiemannianMetric I (X.obj n).M) : PointedRiemannianSeq.{u, uE, uH} I :=
  { obj := fun n => { X.obj n with metric := g n } }

private def PointedRiemannianConvergenceMaps.changeSourceMetric
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {L : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X L f)
    (g : ∀ n, SmoothRiemannianMetric I (X.obj n).M) :
    PointedRiemannianConvergenceMaps (CheegerGromovCompactness.changeSourceMetric X g) L f where
  partialDiffeomorph := F.partialDiffeomorph
  source_exhausts := F.source_exhausts
  base_mem := F.base_mem
  basepoint_map := F.basepoint_map

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem canonicalSourceData_derivNormSupOn_eq_of_source_metric_eqOn
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {L : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X L f)
    (g : ∀ n, SmoothRiemannianMetric I (X.obj n).M) (k : ℕ)
    (U : TopologicalSpace.Opens L.M) (hUsrc : (U : Set L.M) ⊆ F.source k)
    (K : Set L.M) (hKU : K ⊆ U) (p : ℕ)
    (heq : ∀ x ∈ U, (g (f k)).inner (F.map k x) = (X.obj (f k)).metric.inner (F.map k x)) :
    (CanonicalMetricCompactness.canonicalSourceData (F.changeSourceMetric g) k).derivNormSupOn K p =
      (CanonicalMetricCompactness.canonicalSourceData F k).derivNormSupOn K p := by
  let D := CanonicalMetricCompactness.canonicalSourceData F k
  let V : TopologicalSpace.Opens L.M := metricSourceOpenSubset F k
  let A := D.pullbackMetric.restrictOpenOfSubset hUsrc
  have hA : ∀ (x : U) (v w : TangentSpace I x),
      A.inner x v w = (X.obj (f k)).metric.inner (F.map k x)
        (mfderiv I I (F.map k) x v) (mfderiv I I (F.map k) x w) := by
    intro x v w
    have hpull := D.pullback_inner (⟨x, hUsrc x.property⟩ : V) v w
    have hval := (hasMFDerivAt_subtype_val (I := I) V (⟨x, hUsrc x.property⟩ : V)).mdifferentiableAt
    have hF := (F.partialDiffeomorph k).mdifferentiableAt (by simp) (hUsrc x.property)
    have hderiv (v : TangentSpace I x) :
        mfderiv I I (fun y : V => F.map k (y : L.M)) (⟨x, hUsrc x.property⟩ : V) v =
          mfderiv I I (F.map k) (x : L.M) v := by
      exact (mfderiv_comp_apply (⟨x, hUsrc x.property⟩ : V) hF hval v).trans
        (congrArg (mfderiv I I (F.map k) (x : L.M)) (mfderiv_subtype_val_apply V _ v))
    exact hpull.trans (congrArg₂ (fun a b => (X.obj (f k)).metric.inner (F.map k x) a b)
      (hderiv v) (hderiv w))
  rw [canonicalSourceData_derivNormSupOn_eq_of_open_pullback (F.changeSourceMetric g) k U hUsrc A K hKU p
    (fun x v w => by
      change A.inner x v w = (g (f k)).inner (F.map k x)
        (mfderiv I I (F.map k) x v) (mfderiv I I (F.map k) x w)
      rw [heq x x.property]
      exact hA x v w),
    canonicalSourceData_derivNormSupOn_eq_of_open_pullback F k U hUsrc A K hKU p hA]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem PointedRiemannianConvergenceMaps.exists_canonical_convergence_of_inner_ball_metric_agreement
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {L : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X L f)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData F k)
    (g : ∀ n, SmoothRiemannianMetric I (X.obj n).M)
    {rho : ℝ} (hrho : 0 < rho)
    (hradial : ∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf L.metric L.basepoint R))
    (hagree : ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ k in atTop,
      ∀ y ∈ riemannianBallOf (X.obj (f k)).metric (X.obj (f k)).basepoint R,
        (g (f k)).inner y = (X.obj (f k)).metric.inner y) :
    ∃ F' : PointedRiemannianConvergenceMaps
      ({ obj := fun n => { X.obj n with metric := g n } } : PointedRiemannianSeq I) L f,
      (∀ k, F'.partialDiffeomorph k = F.partialDiffeomorph k) ∧
      ∃ C' : MetricConvergenceData F',
        ∀ k, C'.domain k = CanonicalMetricCompactness.canonicalSourceData F' k := by
  have hupper : ∀ K : Set L.M, IsCompact K → ∀ B : ℝ, 1 < B → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ v : TangentSpace I x,
        (X.obj (f i)).metric.inner (F.map i x)
          (mfderiv I I (F.map i) x v) (mfderiv I I (F.map i) x v) ≤
            B ^ 2 * L.metric.inner x v v := by
    intro K hK B hB
    have hconv : metricSourceConvergesOn F (CanonicalMetricCompactness.canonicalSourceData F) K 0 := by
      have heq : C.domain = CanonicalMetricCompactness.canonicalSourceData F := funext hcanonical
      rw [← heq]
      exact C.converges K hK 0
    filter_upwards [pointed_metric_eventually_quadratic_bounds hK hconv (by nlinarith : 0 < B ^ 2 - 1)] with i hi
    intro x hx v
    simpa only [add_sub_cancel] using (hi.2 x hx v).2
  let F' := F.changeSourceMetric g
  refine ⟨F', fun _ => rfl, ?_⟩
  obtain ⟨C', hC', _⟩ := exists_metricConvergenceData_canonicalSourceData F' (by
    intro K hK p eps heps
    obtain ⟨R, hR, hRrho, himage⟩ :=
      F.exists_eventually_image_compact_subset_inner_ball hrho hradial hcompact hupper hK
    obtain ⟨N, hN⟩ := C.converges K hK p eps heps
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (himage.and (hagree R hR hRrho))
    refine ⟨max N J, fun k hk => ?_⟩
    have hkN := hN k ((le_max_left N J).trans hk)
    have hkJ := hJ k ((le_max_right N J).trans hk)
    let V : Set (X.obj (f k)).M := riemannianBallOf (X.obj (f k)).metric (X.obj (f k)).basepoint R
    have hV : IsOpen V := isOpen_lt (by
      unfold riemannianEDistOf
      exact Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const
    let U : TopologicalSpace.Opens L.M := ⟨F.source k ∩ F.map k ⁻¹' V,
      (F.partialDiffeomorph k).contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
        (F.partialDiffeomorph k).open_source hV⟩
    have hUsrc : (U : Set L.M) ⊆ F.source k := inter_subset_left
    have hKU : K ⊆ U := fun x hx => ⟨hkJ.1.1 hx, hkJ.1.2 ⟨x, hx, rfl⟩⟩
    rw [canonicalSourceData_derivNormSupOn_eq_of_source_metric_eqOn F g k U hUsrc K hKU p
      (fun x hx => hkJ.2 _ hx.2)]
    simpa only [hcanonical k] using hkN.2)
  exact ⟨C', hC'⟩


end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/MetricAgreement.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ControlledDomains.lean ======
section


noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
private theorem radial_balls_exhaust
    (L : PointedRiemannianManifold.{u, uE, uH} I) {rho : ℝ}
    (hradial : ∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal rho)
    (r : ℕ → ℝ) (hr : Monotone r) (hrlim : Tendsto r atTop (𝓝 rho)) :
    ExhaustsByOpen (fun n => riemannianBallOf L.metric L.basepoint (r n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact isOpen_lt (by
      unfold riemannianEDistOf
      exact Geometry.Riemannian.continuous_riemannianEDist L.metric L.basepoint) continuous_const
  · intro n x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (hr (Nat.le_succ n)))
  · intro K hK
    have hcover : K ⊆ ⋃ n, riemannianBallOf L.metric L.basepoint (r n) := by
      intro x _
      have hfinite := ne_top_of_lt (hradial x)
      have hx := ENNReal.toReal_lt_of_lt_ofReal (hradial x)
      obtain ⟨n, hn⟩ := (hrlim.eventually (eventually_gt_nhds hx)).exists
      exact mem_iUnion.mpr ⟨n, (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr hn⟩
    have hopen : ∀ n, IsOpen (riemannianBallOf L.metric L.basepoint (r n)) := by
      intro n
      exact isOpen_lt (by unfold riemannianEDistOf; exact Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const
    have hmono : Monotone (fun n => riemannianBallOf L.metric L.basepoint (r n)) := by
      intro n m hnm x hx
      exact hx.trans_le (ENNReal.ofReal_le_ofReal (hr hnm))
    obtain ⟨n, hn⟩ := hK.elim_directed_cover _ hopen hcover hmono.directed_le
    exact ⟨n, fun m hm => hn.trans (hmono hm)⟩



omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem canonicalSourceData_derivNormSupOn_eq_of_same_map
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {L : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F G : PointedRiemannianConvergenceMaps X L f) (k : ℕ)
    (hmap : G.map k = F.map k)
    (U : TopologicalSpace.Opens L.M) (hUsrc : (U : Set L.M) ⊆ F.source k)
    (hUG : (U : Set L.M) ⊆ G.source k) (K : Set L.M) (hKU : K ⊆ U) (p : ℕ) :
    (CanonicalMetricCompactness.canonicalSourceData G k).derivNormSupOn K p =
      (CanonicalMetricCompactness.canonicalSourceData F k).derivNormSupOn K p := by
  let D := CanonicalMetricCompactness.canonicalSourceData F k
  let V : TopologicalSpace.Opens L.M := metricSourceOpenSubset F k
  let A := D.pullbackMetric.restrictOpenOfSubset hUsrc
  have hA : ∀ (x : U) (v w : TangentSpace I x),
      A.inner x v w = (X.obj (f k)).metric.inner (F.map k x)
        (mfderiv I I (F.map k) x v) (mfderiv I I (F.map k) x w) := by
    intro x v w
    have hpull := D.pullback_inner (⟨x, hUsrc x.property⟩ : V) v w
    have hval := (hasMFDerivAt_subtype_val (I := I) V (⟨x, hUsrc x.property⟩ : V)).mdifferentiableAt
    have hF := (F.partialDiffeomorph k).mdifferentiableAt (by simp) (hUsrc x.property)
    have hderiv (v : TangentSpace I x) :
        mfderiv I I (fun y : V => F.map k (y : L.M)) (⟨x, hUsrc x.property⟩ : V) v =
          mfderiv I I (F.map k) (x : L.M) v := by
      exact (mfderiv_comp_apply (⟨x, hUsrc x.property⟩ : V) hF hval v).trans
        (congrArg (mfderiv I I (F.map k) (x : L.M)) (mfderiv_subtype_val_apply V _ v))
    exact hpull.trans (congrArg₂ (fun a b => (X.obj (f k)).metric.inner (F.map k x) a b)
      (hderiv v) (hderiv w))
  rw [canonicalSourceData_derivNormSupOn_eq_of_open_pullback G k U hUG A K hKU p
    (fun x v w => by rw [hmap]; exact hA x v w),
    canonicalSourceData_derivNormSupOn_eq_of_open_pullback F k U hUsrc A K hKU p hA]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem PointedRiemannianConvergenceMaps.exists_restriction_with_uniform_metric_bounds
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {L : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X L f) (C : MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {rho : ℝ} (hrho : 0 < rho)
    (hradial : ∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) :
    ∃ (phi : ℕ → ℕ), StrictMono phi ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ F' : PointedRiemannianConvergenceMaps X L (f ∘ phi),
        (∀ n, F'.map n = F.map (phi n)) ∧
        (∀ n, (F'.partialDiffeomorph n).symm.toFun = (F.partialDiffeomorph (phi n)).symm.toFun) ∧
        (∀ n, F'.source n ⊆ F.source (phi n)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f (phi n))).metric (X.obj (f (phi n))).basepoint (r n) ⊆ F'.target n) ∧
        (∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ x ∈ F'.source n, ∀ v : TangentSpace I x,
          (1 - eps) * L.metric.inner x v v ≤
            (X.obj (f (phi n))).metric.inner (F'.map n x)
              (mfderiv I I (F'.map n) x v) (mfderiv I I (F'.map n) x v) ∧
          (X.obj (f (phi n))).metric.inner (F'.map n x)
              (mfderiv I I (F'.map n) x v) (mfderiv I I (F'.map n) x v) ≤
            (1 + eps) * L.metric.inner x v v) ∧
        ∃ C' : MetricConvergenceData F',
          ∀ n, C'.domain n = CanonicalMetricCompactness.canonicalSourceData F' n := by
  classical
  let r : ℕ → ℝ := fun n => rho - rho / ((n : ℝ) + 2)
  let R : ℕ → ℝ := fun n => (r n + rho) / 2
  let B : ℕ → ℝ := fun n => (r n + R n) / 2
  let factor : ℕ → ℝ := fun n => B n / r n
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n) : 0 < r n ∧ r n < rho := by
    constructor
    · apply sub_pos.mpr
      exact div_lt_self hrho (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · exact sub_lt_self _ (by positivity)
  have hR (n) : r n < R n ∧ R n < rho := by dsimp [R]; constructor <;> linarith [(hr n).2]
  have hB (n) : r n < B n ∧ B n < R n := by dsimp [B]; constructor <;> linarith [(hR n).1]
  have hfactor (n) : 1 < factor n := (one_lt_div (hr n).1).mpr (hB n).1
  have hbuffer (n) : factor n * r n < R n := by
    dsimp [factor]
    rw [div_mul_cancel₀ _ (hr n).1.ne']
    exact (hB n).2
  have heps (n) : 0 < eps n := by dsimp [eps]; positivity
  have hrlim : Tendsto r atTop (𝓝 rho) := by
    have hd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hd)
  have hRlim : Tendsto R atTop (𝓝 rho) := by
    have hh := (hrlim.add (tendsto_const_nhds (x := rho))).div_const (2 : ℝ)
    convert hh using 1; congr 1; ring
  have hRmono : Monotone R := by
    intro n m hnm
    have hd : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hnm 2
    have hdiv := div_le_div_of_nonneg_left hrho.le (by positivity : (0 : ℝ) < (n : ℝ) + 2) hd
    dsimp [R, r]
    linarith
  have hexhaust := radial_balls_exhaust L hradial R hRmono hRlim
  have hconv (n) : metricSourceConvergesOn F (CanonicalMetricCompactness.canonicalSourceData F)
      (riemannianClosedBallOf L.metric L.basepoint (R n)) 0 := by
    have hc := C.converges _ (hcompact _ ((hr n).1.trans (hR n).1).le (hR n).2) 0
    have heq : C.domain = CanonicalMetricCompactness.canonicalSourceData F := funext hcanonical
    simpa only [heq] using hc
  have hready (n) : ∀ᶠ k in atTop,
      riemannianClosedBallOf L.metric L.basepoint (R n) ⊆ F.source k ∧
      (∀ x ∈ riemannianClosedBallOf L.metric L.basepoint (R n), ∀ v : TangentSpace I x,
        (1 - eps n) * L.metric.inner x v v ≤
          (X.obj (f k)).metric.inner (F.map k x) (mfderiv I I (F.map k) x v) (mfderiv I I (F.map k) x v) ∧
        (X.obj (f k)).metric.inner (F.map k x) (mfderiv I I (F.map k) x v) (mfderiv I I (F.map k) x v) ≤
          (1 + eps n) * L.metric.inner x v v) ∧
      ∀ y ∈ riemannianClosedBallOf (X.obj (f k)).metric (X.obj (f k)).basepoint (r n),
        y ∈ (F.partialDiffeomorph k).target ∧
        (F.partialDiffeomorph k).symm y ∈ riemannianClosedBallOf L.metric L.basepoint (B n) := by
    have hcpt := hcompact _ ((hr n).1.trans (hR n).1).le (hR n).2
    filter_upwards [pointed_metric_eventually_quadratic_bounds hcpt (hconv n) (heps n),
      pointed_metric_eventually_inverse_ball_capture L.basepoint (hr n).1.le (hfactor n) (hbuffer n) hcpt (hconv n)]
      with k hk hcap
    refine ⟨hk.1, hk.2, ?_⟩
    intro y hy
    have hpoint := hcap.2 y (by
      change y ∈ riemannianClosedBallOf (X.obj (f k)).metric ((F.partialDiffeomorph k) L.basepoint) (r n)
      rw [F.basepoint_map]; exact hy)
    refine ⟨hpoint.1, ?_⟩
    simpa only [factor, div_mul_cancel₀ _ (hr n).1.ne'] using hpoint.2.2.1
  choose N hN using fun n => eventually_atTop.mp (hready n)
  obtain ⟨phi, hphi, hphiN⟩ := exists_strictMono_ge N
  let Ψ := fun n => Topology.PartialDiffeomorph.restrict (F.partialDiffeomorph (phi n))
    (riemannianBallOf L.metric L.basepoint (R n)) (hexhaust.isOpen n)
  have hsource (n) : (Ψ n).source = riemannianBallOf L.metric L.basepoint (R n) := by
    apply inter_eq_right.mpr
    exact (fun x hx => (hN n (phi n) (hphiN n)).1 (show riemannianEDistOf L.metric L.basepoint x ≤ ENNReal.ofReal (R n) from le_of_lt hx))
  let F' : PointedRiemannianConvergenceMaps X L (f ∘ phi) := {
    partialDiffeomorph := Ψ
    source_exhausts := by simpa only [hsource] using hexhaust
    base_mem := fun n => by
      rw [hsource]
      change riemannianEDistOf L.metric L.basepoint L.basepoint < ENNReal.ofReal (R n)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr ((hr n).1.trans (hR n).1)
    basepoint_map := fun n => F.basepoint_map (phi n) }
  have hmap (n) : F'.map n = F.map (phi n) := rfl
  have hcapture (n) : riemannianClosedBallOf (X.obj (f (phi n))).metric
      (X.obj (f (phi n))).basepoint (r n) ⊆ F'.target n := by
    intro y hy
    have hpoint := (hN n (phi n) (hphiN n)).2.2 y hy
    change y ∈ (F.partialDiffeomorph (phi n)).target ∩
      (F.partialDiffeomorph (phi n)).symm ⁻¹' riemannianBallOf L.metric L.basepoint (R n)
    exact ⟨hpoint.1, hpoint.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      ((hr n).1.trans (hR n).1)).mpr (hB n).2)⟩
  have hbounds : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop, ∀ x ∈ F'.source n, ∀ v : TangentSpace I x,
      (1 - eta) * L.metric.inner x v v ≤
        (X.obj (f (phi n))).metric.inner (F'.map n x) (mfderiv I I (F'.map n) x v) (mfderiv I I (F'.map n) x v) ∧
      (X.obj (f (phi n))).metric.inner (F'.map n x) (mfderiv I I (F'.map n) x v) (mfderiv I I (F'.map n) x v) ≤
        (1 + eta) * L.metric.inner x v v := by
    intro eta heta
    have hepslim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hepslim.eventually_lt_const heta] with n hn x hx v
    have hxR : x ∈ riemannianClosedBallOf L.metric L.basepoint (R n) := by
      change x ∈ (Ψ n).source at hx
      rw [hsource] at hx
      exact (show riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal (R n) from hx).le
    have hb := (hN n (phi n) (hphiN n)).2.1 x hxR v
    have hv := DifferentialGeometry.metric_inner_self_nonneg L.metric x v
    rw [hmap n]
    constructor <;> nlinarith [hb.1, hb.2]
  let hCseq := C.compSubseq phi hphi
  obtain ⟨C', hC', _⟩ := exists_metricConvergenceData_canonicalSourceData F' (by
    intro K hK p epsilon hepsilon
    obtain ⟨N, hN⟩ := hCseq.converges K hK p epsilon hepsilon
    obtain ⟨J, hJ⟩ := F'.source_exhausts.subset K hK
    refine ⟨max N J, fun n hn => ?_⟩
    have hsourceK := hJ n ((le_max_right N J).trans hn)
    have hold := hN n ((le_max_left N J).trans hn)
    let V : TopologicalSpace.Opens L.M := ⟨F'.source n, (F'.partialDiffeomorph n).open_source⟩
    have hsrcOld : (V : Set L.M) ⊆ (F.compSubseq phi hphi).source n := by
      exact inter_subset_left
    have hmapSame : F'.map n = (F.compSubseq phi hphi).map n := hmap n
    rw [canonicalSourceData_derivNormSupOn_eq_of_same_map (F.compSubseq phi hphi) F' n
      hmapSame V hsrcOld Subset.rfl K hsourceK p]
    have hcan : hCseq.domain n = CanonicalMetricCompactness.canonicalSourceData (F.compSubseq phi hphi) n := by
      change MetricSourceData.compSubseq phi hphi n (C.domain (phi n)) = _
      rw [hcanonical (phi n)]
      rfl
    simpa only [hcan] using hold.2)
  exact ⟨phi, hphi, r, hr, hrlim, F', hmap, fun _ => rfl, fun _ => inter_subset_left,
    hcapture, hbounds, C', hC'⟩

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ControlledDomains.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/IncompleteLocal.lean ======
section


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem exists_growing_complete_extensions
    (X : PointedRiemannianSeq.{u, uE, uH} I) {rho : ℝ} (hrho : 0 < rho)
    (hcompact : ∀ R : ℝ, 0 < R → R < rho →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R)) :
    ∃ (sigma : ℕ → ℕ), StrictMono sigma ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
        ∃ (g : ∀ n, SmoothRiemannianMetric I (X.obj (sigma n)).M)
          (U : ∀ n, Set (X.obj (sigma n)).M),
          (∀ n, RiemannianMetricComplete (g n)) ∧
          (∀ n, IsOpen (U n)) ∧
          (∀ n, riemannianClosedBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint (r n) ⊆ U n) ∧
          (∀ n, ∀ y ∈ U n, (g n).inner y = (X.obj (sigma n)).metric.inner y) ∧
          (∀ n, ∀ y (v : TangentSpace I y), (X.obj (sigma n)).metric.inner y v v ≤ (g n).inner y v v) ∧
          (∀ n, ∀ R : ℝ, R ≤ r n →
            riemannianBallOf (g n) (X.obj (sigma n)).basepoint R =
              riemannianBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint R) ∧
          (∀ n, ∀ R : ℝ, 0 ≤ R → R < r n →
            riemannianClosedBallOf (g n) (X.obj (sigma n)).basepoint R =
              riemannianClosedBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint R) ∧
          ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
            riemannianClosedBallOf (g n) (X.obj (sigma n)).basepoint R =
              riemannianClosedBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint R ∧
            (∀ y ∈ riemannianBallOf (g n) (X.obj (sigma n)).basepoint R,
              (g n).inner y = (X.obj (sigma n)).metric.inner y) := by
  classical
  let r : ℕ → ℝ := fun n => rho - rho / ((n : ℝ) + 2)
  have hr (n) : 0 < r n ∧ r n < rho := by
    constructor
    · apply sub_pos.mpr
      exact div_lt_self hrho (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · exact sub_lt_self _ (by positivity)
  have hrlim : Tendsto r atTop (𝓝 rho) := by
    have hd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
        tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hd)
  choose N hN using fun n => eventually_atTop.mp (hcompact (r n) (hr n).1 (hr n).2)
  obtain ⟨sigma, hsigma, hsigN⟩ := exists_strictMono_ge N
  choose g U hcomplete hU hKU hsame hmono hd hopen hclosed hpairs using fun n =>
    Geometry.exists_complete_metric_extension_of_riemannianClosedBall
      (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint (hN n (sigma n) (hsigN n))
  refine ⟨sigma, hsigma, r, hr, hrlim, g, U, hcomplete, hU, hKU, hsame, hmono,
    hopen, hclosed, ?_⟩
  intro R hR hRrho
  filter_upwards [hrlim.eventually (eventually_gt_nhds hRrho)] with n hn
  refine ⟨hclosed n R hR.le hn, ?_⟩
  intro y hy
  rw [hopen n R hn.le] at hy
  exact hsame n y (hKU n (hy.le.trans (ENNReal.ofReal_le_ofReal hn.le)))


end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open private exists_uniform_injectivity_of_complete_metric_extension from
  Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricExtension


private theorem exists_complete_extensions_with_inner_bounds
    (X : PointedRiemannianSeq.{u, uE, uH} I) {rho : ℝ} (hrho : 0 < rho)
    (hcompact : ∀ R : ℝ, 0 < R → R < rho →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p C)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a)) :
    ∃ (sigma : ℕ → ℕ), StrictMono sigma ∧
      ∃ g : ∀ n, SmoothRiemannianMetric I (X.obj (sigma n)).M,
        let Y : PointedRiemannianSeq I := { obj := fun n => { X.obj (sigma n) with metric := g n } }
        SeqMetricComplete Y ∧
        (∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ᶠ n in atTop, HasLocalCurvDerivBound (Y.obj n) (Y.obj n).basepoint R p C) ∧
        (∀ r : ℝ, 0 < r → r < rho → ∃ η : ℝ, 0 < η ∧
          ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (Y.obj n).metric (Y.obj n).basepoint r,
            HasInjRadiusAt (I := I) (Y.obj n) x η) ∧
        ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
          riemannianClosedBallOf (g n) (X.obj (sigma n)).basepoint R =
            riemannianClosedBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint R ∧
          ∀ y ∈ riemannianBallOf (g n) (X.obj (sigma n)).basepoint R,
            (g n).inner y = (X.obj (sigma n)).metric.inner y := by
  obtain ⟨sigma, hsigma, radius, hradius, hradlim, g, U, hc, hU, hKU, heq, hmono, hopen, hclosed, hagree⟩ :=
    exists_growing_complete_extensions X hrho hcompact
  refine ⟨sigma, hsigma, g, ⟨fun n => (hc n).complete⟩, ?_, ?_, hagree⟩
  · intro R hR hRrho p
    obtain ⟨C, hC, hCbound⟩ := hjets R hR hRrho p
    refine ⟨C, hC, ?_⟩
    filter_upwards [hsigma.tendsto_atTop.eventually hCbound,
      hradlim.eventually (eventually_gt_nhds hRrho)] with n hn hRn
    intro x hx
    have hxg : x ∈ riemannianClosedBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint R := by
      change x ∈ riemannianClosedBallOf (g n) (X.obj (sigma n)).basepoint R at hx
      rwa [hclosed n R hR.le hRn] at hx
    have hxU := hKU n (riemannianClosedBallOf_mono _ _ hRn.le hxg)
    change curvDerivNorm p (g n) x ≤ C
    rw [curvDerivNorm_eq_of_metric_eventuallyEq (g n) (X.obj (sigma n)).metric x
      (by
        filter_upwards [(hU n).mem_nhds hxU] with y hy
        intro v w
        exact congrArg (fun B => B v w) (heq n y hy)) p]
    exact hn x hxg
  · intro r hr hrrho
    let R := (r + rho) / 2
    have hrR : r < R := by dsimp [R]; linarith
    have hRrho : R < rho := by dsimp [R]; linarith
    obtain ⟨C, hC, hCbound⟩ := hjets R (hr.trans hrR) hRrho 0
    obtain ⟨a, κ, ha, hκ, hra, hac, hv⟩ := hvol r R hr hrR hRrho C hC
    obtain ⟨iota, hiota, hinj⟩ := exists_uniform_injectivity_of_complete_metric_extension.{u} (I := I) hκ
    refine ⟨iota * a, mul_pos hiota ha, ?_⟩
    filter_upwards [hsigma.tendsto_atTop.eventually hCbound, hsigma.tendsto_atTop.eventually hv,
      hradlim.eventually (eventually_gt_nhds hRrho)] with n hn hvn hRn
    intro x hx
    have hxg : x ∈ riemannianClosedBallOf (X.obj (sigma n)).metric (X.obj (sigma n)).basepoint r := by
      change x ∈ riemannianClosedBallOf (g n) (X.obj (sigma n)).basepoint r at hx
      rwa [hclosed n r hr.le (hrR.trans hRn)] at hx
    exact hinj (X.obj (sigma n)) (g n) (U n) (hc n) (hU n) hr.le ha hra hac
      (fun z hz => hKU n (riemannianClosedBallOf_mono _ _ hRn.le hz)) (heq n) (hmono n)
      hn hvn x hxg


private theorem exists_pointed_limit_for_complete_extensions
    (X : PointedRiemannianSeq.{u, uE, uH} I) (hconn : ∀ n, ConnectedSpace (X.obj n).M)
    {rho : ℝ} (hrho : 0 < rho)
    (hcompact : ∀ R : ℝ, 0 < R → R < rho →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p C)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a)) :
    ∃ (sigma : ℕ → ℕ), StrictMono sigma ∧
      ∃ g : ∀ n, SmoothRiemannianMetric I (X.obj (sigma n)).M,
        let Y : PointedRiemannianSeq I := { obj := fun n => { X.obj (sigma n) with metric := g n } }
        ∃ (f : ℕ → ℕ), StrictMono f ∧ ∃ (r : ℕ → ℝ),
          (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
          ∃ (L : PointedRiemannianManifold.{u, uE, uH} I)
            (F : PointedRiemannianConvergenceMaps Y L f) (C : MetricConvergenceData F),
            (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
            (∀ n, F.target n = riemannianBallOf (g (f n)) (X.obj (sigma (f n))).basepoint (r n)) ∧
            (∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal rho) ∧
            (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) ∧
            ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
              riemannianClosedBallOf (g (f n)) (X.obj (sigma (f n))).basepoint R =
                riemannianClosedBallOf (X.obj (sigma (f n))).metric (X.obj (sigma (f n))).basepoint R ∧
              ∀ y ∈ riemannianBallOf (g (f n)) (X.obj (sigma (f n))).basepoint R,
                (g (f n)).inner y = (X.obj (sigma (f n))).metric.inner y := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨sigma, hsigma, g, hc, hgjets, hginj, hagree⟩ :=
    exists_complete_extensions_with_inner_bounds X hrho hcompact hjets hvol
  let Y : PointedRiemannianSeq.{u, uE, uH} I :=
    { obj := fun n => { X.obj (sigma n) with metric := g n } }
  have hYconn (n) : ConnectedSpace (Y.obj n).M := hconn (sigma n)
  obtain ⟨phi, hphi, hpair⟩ :=
    exists_subsequence_pairwise_metric_approximation_within_radius Y hc hYconn hrho hgjets hginj
  let P : ∀ n, ProperMetricOn ((Y.subseq phi).obj n) :=
    fun n => properMetricOn (Y.obj (phi n)) (hc.complete (phi n)) (hYconn (phi n))
  have hB : ∀ r : ℝ, 0 < r → r < rho → ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
      ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
        letI : MetricSpace (Y.obj (phi k)).M := (P k).ms
        letI : MetricSpace (Y.obj (phi l)).M := (P l).ms
        ∃ Ψ : PartialDiffeomorph I I (Y.obj (phi k)).M (Y.obj (phi l)).M ∞,
          Ψ (Y.obj (phi k)).basepoint = (Y.obj (phi l)).basepoint ∧
          Nonempty (PartialDiffeomorphMetricApproximation
            (Metric.closedBall (Y.obj (phi k)).basepoint r) eps p Ψ
              (Y.obj (phi k)).metric (Y.obj (phi l)).metric) := by
    intro r hr hrrho eps heps heps1 p
    obtain ⟨N, hN⟩ := hpair r hr hrrho eps heps heps1 p
    refine ⟨N, fun k l hk hl => ?_⟩
    obtain ⟨Ψ, hbase, hmetric⟩ := hN k l hk hl
    refine ⟨Ψ, hbase, ?_⟩
    let _ : MetricSpace (Y.obj (phi k)).M := (P k).ms
    have heq : Metric.closedBall (Y.obj (phi k)).basepoint r =
        riemannianClosedBallOf (Y.obj (phi k)).metric (Y.obj (phi k)).basepoint r := by
      ext y
      have hreal := (P k).realizes (Y.obj (phi k)).basepoint y
      change riemannianEDistOf (Y.obj (phi k)).metric (Y.obj (phi k)).basepoint y =
        ENNReal.ofReal (dist (Y.obj (phi k)).basepoint y) at hreal
      change dist y (Y.obj (phi k)).basepoint ≤ r ↔
        riemannianEDistOf (Y.obj (phi k)).metric (Y.obj (phi k)).basepoint y ≤ ENNReal.ofReal r
      rw [hreal, ENNReal.ofReal_le_ofReal_iff hr.le, dist_comm]
    rw [heq]
    exact hmetric
  obtain ⟨psi, hpsi, r, hr, hrlim, L, F, C, hcanonical, htarget, hradial, hbound⟩ :=
    exists_pointed_convergence_within_radius_and_radial_bound P hrho hB
  let f := phi ∘ psi
  let F' := F.ofSeqSubseq phi
  have hf : StrictMono f := hphi.comp hpsi
  have htarg (n) : F'.target n = riemannianBallOf (g (f n)) (X.obj (sigma (f n))).basepoint (r n) := by
    change F.target n = _
    rw [htarget n]
    ext y
    let metricn := (P (psi n)).ms
    let _ : MetricSpace ((Y.subseq phi).obj (psi n)).M := metricn
    have hreal := (P (psi n)).realizes ((Y.subseq phi).obj (psi n)).basepoint y
    change riemannianEDistOf (g (f n)) ((Y.subseq phi).obj (psi n)).basepoint y =
      ENNReal.ofReal (dist ((Y.subseq phi).obj (psi n)).basepoint y) at hreal
    change dist y ((Y.subseq phi).obj (psi n)).basepoint < r n ↔
      riemannianEDistOf (g (f n)) ((Y.subseq phi).obj (psi n)).basepoint y < ENNReal.ofReal (r n)
    rw [hreal, ENNReal.ofReal_lt_ofReal_iff (hr n).1, dist_comm]
  have hcpt : ∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf L.metric L.basepoint R) := by
    intro R hR hRrho
    apply F.isCompact_closed_ball_of_target_coverage (fun n => P (psi n))
      (rho := rho) ?_ ?_ hR hRrho
    · intro S hS hSrho
      filter_upwards [hrlim.eventually (eventually_gt_nhds hSrho)] with n hn
      rw [htarget n]
      intro y hy
      let metricn := (P (psi n)).ms
      let _ : MetricSpace ((Y.subseq phi).obj (psi n)).M := metricn
      have hreal := (P (psi n)).realizes ((Y.subseq phi).obj (psi n)).basepoint y
      change riemannianEDistOf (g (f n)) ((Y.subseq phi).obj (psi n)).basepoint y =
        ENNReal.ofReal (dist ((Y.subseq phi).obj (psi n)).basepoint y) at hreal
      change riemannianEDistOf (g (f n)) ((Y.subseq phi).obj (psi n)).basepoint y ≤ ENNReal.ofReal S at hy
      rw [hreal] at hy
      change dist y ((Y.subseq phi).obj (psi n)).basepoint < r n
      rw [dist_comm]
      exact ((ENNReal.ofReal_le_ofReal_iff hS.le).mp hy).trans_lt hn
    · intro eps heps
      obtain ⟨N, hN⟩ := hbound eps heps
      exact (eventually_ge_atTop N).mono fun n hn x hx v => (hN n hn x hx v).2
  refine ⟨sigma, hsigma, g, f, hf, r, hr, hrlim, L, F', C.metrics.ofSeqSubseq phi,
    ?_, htarg, hradial, hcpt, ?_⟩
  · intro n
    change MetricSourceData.ofSeqSubseq phi n (C.metrics.domain n) = _
    rw [hcanonical n]
    rfl
  · intro R hR hRrho
    exact hf.tendsto_atTop.eventually (hagree R hR hRrho)


theorem exists_pointed_convergence_of_eventually_compact_inner_balls
    (X : PointedRiemannianSeq.{u, uE, uH} I) (hconn : ∀ n, ConnectedSpace (X.obj n).M)
    {rho : ℝ} (hrho : 0 < rho)
    (hcompact : ∀ R : ℝ, 0 < R → R < rho →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p C)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (L : PointedRiemannianManifold.{u, uE, uH} I)
        (F : PointedRiemannianConvergenceMaps X L f) (C : MetricConvergenceData F),
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        (∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) ∧
        ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
          riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint R ⊆ F.target n := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨sigma, hsigma, g, f, hf, r, hr, hrlim, L, F, C, hcanonical, htarget, hradial, hcpt, hagree⟩ :=
    exists_pointed_limit_for_complete_extensions X hconn hrho hcompact hjets hvol
  let Y : PointedRiemannianSeq.{u, uE, uH} I :=
    { obj := fun n => { X.obj (sigma n) with metric := g n } }
  obtain ⟨F0, hF0, C0, hC0⟩ :=
    F.exists_canonical_convergence_of_inner_ball_metric_agreement C hcanonical
      (fun n => (X.obj (sigma n)).metric) hrho hradial hcpt (by
        intro R hR hRrho
        filter_upwards [hagree R hR hRrho] with n hn
        exact fun y hy => (hn.2 y hy).symm)
  let hF : PointedRiemannianConvergenceMaps (X.subseq sigma) L f := F0
  let Fo := hF.ofSeqSubseq sigma
  let hCo : MetricConvergenceData Fo := C0.ofSeqSubseq sigma
  refine ⟨sigma ∘ f, hsigma.comp hf, L, Fo, hCo, ?_, hradial, hcpt, ?_⟩
  · intro n
    change MetricSourceData.ofSeqSubseq sigma n (C0.domain n) = _
    rw [hC0 n]
    rfl
  · intro R hR hRrho
    filter_upwards [hagree R hR hRrho, hrlim.eventually (eventually_gt_nhds hRrho)] with n hn hrn
    have htarg : Fo.target n = riemannianBallOf (g (f n)) (X.obj (sigma (f n))).basepoint (r n) := by
      change (F0.partialDiffeomorph n).target = _
      rw [hF0 n]
      exact htarget n
    rw [htarg]
    change riemannianClosedBallOf (X.obj (sigma (f n))).metric (X.obj (sigma (f n))).basepoint R ⊆ _
    rw [← hn.1]
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr n).1).mpr hrn)


theorem exists_pointed_convergence_with_uniform_metric_bounds_of_compact_inner_balls
    (X : PointedRiemannianSeq.{u, uE, uH} I) (hconn : ∀ n, ConnectedSpace (X.obj n).M)
    {rho : ℝ} (hrho : 0 < rho)
    (hcompact : ∀ R : ℝ, 0 < R → R < rho →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p C)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (L : PointedRiemannianManifold.{u, uE, uH} I)
        (F : PointedRiemannianConvergenceMaps X L f) (C : MetricConvergenceData F),
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) ∧
        (∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ x ∈ F.source n, ∀ v : TangentSpace I x,
          (1 - eps) * L.metric.inner x v v ≤
            (X.obj (f n)).metric.inner (F.map n x) (mfderiv I I (F.map n) x v) (mfderiv I I (F.map n) x v) ∧
          (X.obj (f n)).metric.inner (F.map n x) (mfderiv I I (F.map n) x v) (mfderiv I I (F.map n) x v) ≤
            (1 + eps) * L.metric.inner x v v := by
  obtain ⟨f, hf, L, F, C, hcanonical, hradial, hcompactL, _⟩ :=
    exists_pointed_convergence_of_eventually_compact_inner_balls X hconn hrho hcompact hjets hvol
  obtain ⟨phi, hphi, r, hr, hrlim, F', hmap, hinverse, hsource, hcapture, hbounds, C', hC'⟩ :=
    F.exists_restriction_with_uniform_metric_bounds C hcanonical hrho hradial hcompactL
  exact ⟨f ∘ phi, hf.comp hphi, r, hr, hrlim, L, F', C', hC', hradial, hcompactL, hcapture, hbounds⟩

end DifferentialGeometry.CheegerGromovCompactness

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_pointed_convergence_with_uniform_metric_bounds_on_base_components
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    {rho : ℝ} (hrho : 0 < rho)
    (hcompact : ∀ R : ℝ, 0 < R → R < rho →
      ∀ᶠ n in atTop, IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p C)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
          Integral.Measure.riemannianVolumeMeasure I (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric x a)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (L : PointedRiemannianManifold.{u, uE, uH} I)
        (F : PointedRiemannianConvergenceMaps X.connectedComponent L f),
        let U := fun i => connectedComponentOpen (I := I) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ C : MetricConvergenceData F',
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ x ∈ F'.source n, ∀ v : TangentSpace I x,
          (1 - eps) * L.metric.inner x v v ≤
            (X.obj (f n)).metric.inner (F'.map n x) (mfderiv I I (F'.map n) x v) (mfderiv I I (F'.map n) x v) ∧
          (X.obj (f n)).metric.inner (F'.map n x) (mfderiv I I (F'.map n) x v) (mfderiv I I (F'.map n) x v) ≤
            (1 + eps) * L.metric.inner x v v := by
  have hcompactC : ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.connectedComponent.obj n).metric
        (X.connectedComponent.obj n).basepoint R) := by
    intro R hR hRrho
    filter_upwards [hcompact R hR hRrho] with n hn
    exact (X.obj n).isCompact_closedBall_connectedComponent R hn
  have hjetsC : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, HasLocalCurvDerivBound (X.connectedComponent.obj n)
        (X.connectedComponent.obj n).basepoint R p C := by
    intro R hR hRrho p
    obtain ⟨C, hC, hCn⟩ := hjets R hR hRrho p
    refine ⟨C, hC, hCn.mono fun n hn => ?_⟩
    exact hn.connectedComponent
  obtain ⟨f, hf, r, hr, hrlim, L, F, C, hC, hradial, hcompactL, hcapture, hbounds⟩ :=
    exists_pointed_convergence_with_uniform_metric_bounds_of_compact_inner_balls
      X.connectedComponent (fun n => (X.obj n).connectedComponent_connected)
      hrho hcompactC hjetsC (X.inner_ball_volume_lower_bound_connectedComponent rho hvol)
  let U := fun i => connectedComponentOpen (I := I) (X.obj i).basepoint
  let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
  let F' := F.liftTargetOpen U hp
  obtain ⟨C', hC'⟩ := F.exists_canonical_metric_convergence_liftTargetOpen U hp C hC
  refine ⟨f, hf, r, hr, hrlim, L, F, C', hC', hradial, hcompactL, ?_, ?_⟩
  · exact F.liftTargetOpen_closedBall_subset_target r hcapture
  · intro eps heps
    filter_upwards [hbounds eps heps] with n hn
    intro x hx v
    have hd := DifferentialGeometry.mfderiv_subtypeVal_comp (I := I) (J := I)
      (F.map n : L.M → U (f n)) x
    change (1 - eps) * L.metric.inner x v v ≤
        (X.obj (f n)).metric.inner (F.map n x).val
          (mfderiv I I (fun z => (F.map n z).val) x v)
          (mfderiv I I (fun z => (F.map n z).val) x v) ∧
      (X.obj (f n)).metric.inner (F.map n x).val
          (mfderiv I I (fun z => (F.map n z).val) x v)
          (mfderiv I I (fun z => (F.map n z).val) x v) ≤
        (1 + eps) * L.metric.inner x v v
    rw [hd]
    exact hn x hx v

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Compactness/IncompleteLocal.lean ======
