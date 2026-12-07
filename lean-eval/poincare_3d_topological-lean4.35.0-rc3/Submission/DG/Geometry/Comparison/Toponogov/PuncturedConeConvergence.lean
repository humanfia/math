-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/MetricSpace/CompactApproximation.lean, DifferentialGeometry/Topology/MetricSpace/ContinuousDistance.lean, DifferentialGeometry/Geometry/Metric/ConeAnnulus.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeMetric.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Metric.ConeDistance
import Submission.DG.Geometry.Comparison.Toponogov.PuncturedConeApproximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/MetricSpace/CompactApproximation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Metric

theorem exists_isometry_mapClusterPt_of_compact_approximation
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    {ι : Type*} {l : Filter ι} [l.NeBot] (f : ι → X → Y)
    {eps : ι → ℝ} (heps : Tendsto eps l (𝓝 0))
    (hdist : ∀ᶠ i in l, ∀ x y, |dist (f i x) (f i y) - dist x y| ≤ eps i)
    (p : X) (R : ℝ)
    (hcover : ∀ᶠ i in l, ∀ y ∈ ball (f i p) R, ∃ x, dist y (f i x) ≤ eps i) :
    ∃ F : X → Y, Isometry F ∧ MapClusterPt F l f ∧ ball (F p) R ⊆ range F := by
  classical
  obtain ⟨F, _, hF⟩ := (isCompact_univ : IsCompact (univ : Set (X → Y))).exists_mapClusterPt
    (u := f) (f := l) (by simp)
  obtain ⟨U, hUl, hFU⟩ := mapClusterPt_iff_ultrafilter.mp hF
  have hconv (x : X) : Tendsto (fun i => f i x) U (𝓝 (F x)) :=
    (continuous_apply x).tendsto F |>.comp hFU
  have hFiso : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    have hh : |dist (F x) (F y) - dist x y| ≤ 0 :=
      le_of_tendsto_of_tendsto (((hconv x).dist (hconv y)).sub tendsto_const_nhds).abs
        (heps.mono_left hUl) (Filter.Eventually.mono (hUl hdist) fun i hi => hi x y)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  refine ⟨F, hFiso, hF, ?_⟩
  intro y hy
  change dist y (F p) < R at hy
  have hyU : ∀ᶠ i in (U : Filter ι), dist y (f i p) < R :=
    ((tendsto_const_nhds.dist (hconv p)).eventually (eventually_lt_nhds hy))
  let z (i : ι) : X := if h : ∃ x, dist y (f i x) ≤ eps i then h.choose else p
  have hz : ∀ᶠ i in (U : Filter ι), dist y (f i (z i)) ≤ eps i := by
    filter_upwards [hUl hcover, hyU] with i hi hiy
    have hex : ∃ x, dist y (f i x) ≤ eps i := hi y hiy
    simpa only [z, dite_eq_left hex] using hex.choose_spec
  obtain ⟨x, _, hx⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_mapClusterPt
    (u := z) (f := (U : Filter ι)) (by simp)
  obtain ⟨V, hVU, hxV⟩ := mapClusterPt_iff_ultrafilter.mp hx
  have heV := heps.mono_left (hVU.trans hUl)
  have hfxV := (hconv x).mono_left hVU
  have hzV := tendsto_iff_dist_tendsto_zero.mp hxV
  have hsum : Tendsto (fun i => eps i + (dist (z i) x + eps i) + dist (f i x) (F x))
      V (𝓝 (0 : ℝ)) := by
    simpa only [zero_add, add_zero] using
      (heV.add (hzV.add heV)).add (tendsto_iff_dist_tendsto_zero.mp hfxV)
  have hle : ∀ᶠ i in (V : Filter ι),
      dist y (F x) ≤ eps i + (dist (z i) x + eps i) + dist (f i x) (F x) := by
    filter_upwards [hVU hz, hVU (hUl hdist)] with i hi hdi
    have hd := (abs_le.mp (hdi (z i) x)).2
    have ht := dist_triangle4 y (f i (z i)) (f i x) (F x)
    linarith only [hi, hd, ht]
  have heq : y = F x := dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hsum hle)
  exact ⟨x, heq.symm⟩

theorem exists_isometry_of_compact_approximation
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    {ι : Type*} {l : Filter ι} [l.NeBot] (f : ι → X → Y)
    {eps : ι → ℝ} (heps : Tendsto eps l (𝓝 0))
    (hdist : ∀ᶠ i in l, ∀ x y, |dist (f i x) (f i y) - dist x y| ≤ eps i)
    (p : X) (R : ℝ)
    (hcover : ∀ᶠ i in l, ∀ y ∈ ball (f i p) R, ∃ x, dist y (f i x) ≤ eps i) :
    ∃ F : X → Y, Isometry F ∧ ball (F p) R ⊆ range F := by
  obtain ⟨F, hF, _, hcoverF⟩ := exists_isometry_mapClusterPt_of_compact_approximation
    f heps hdist p R hcover
  exact ⟨F, hF, hcoverF⟩

variable {A B : Type*} [MetricSpace A] [CompactSpace A]
  [MetricSpace B] [CompactSpace B]

theorem exists_isometryEquiv_mapClusterPt_of_approx_relations
    {ι : Type*} {l : Filter ι} [NeBot l]
    (R : ι → Set (A × B)) (f : ι → A → B) (p : A) (q : B)
    (leftError distortion rightError : ι → ℝ)
    (hleftZero : Tendsto leftError l (𝓝 0))
    (hdistZero : Tendsto distortion l (𝓝 0))
    (hrightZero : Tendsto rightError l (𝓝 0))
    (hbase : Tendsto (fun i => f i p) l (𝓝 q))
    (hrelations : ∀ᶠ i in l,
      (∀ x : A, ∃ a, (a, f i x) ∈ R i ∧ dist x a ≤ leftError i) ∧
      (∀ y : B, ∃ a b, (a, b) ∈ R i ∧ dist y b ≤ rightError i) ∧
      ∀ a b a' b', (a, b) ∈ R i → (a', b') ∈ R i →
        |dist a a' - dist b b'| ≤ distortion i) :
    ∃ e : A ≃ᵢ B, MapClusterPt (e : A → B) l f ∧ e p = q := by
  classical
  let eps : ι → ℝ := fun i =>
    max (2 * leftError i + distortion i) (rightError i + (leftError i + distortion i))
  have heps : Tendsto eps l (𝓝 0) := by
    simpa only [eps, mul_zero, zero_add, max_self] using
      ((tendsto_const_nhds.mul hleftZero).add hdistZero).max
        (hrightZero.add (hleftZero.add hdistZero))
  have hdist : ∀ᶠ i in l, ∀ x y,
      |dist (f i x) (f i y) - dist x y| ≤ eps i := by
    filter_upwards [hrelations] with i hi x y
    obtain ⟨a, ha, hxa⟩ := hi.1 x
    obtain ⟨b, hb, hyb⟩ := hi.1 y
    have hxy := abs_le.mp (hi.2.2 a (f i x) b (f i y) ha hb)
    have hupper := dist_triangle4 a x y b
    have hlower := dist_triangle4 x a b y
    rw [dist_comm a x] at hupper
    rw [dist_comm b y] at hlower
    have hxy' : |dist (f i x) (f i y) - dist x y| ≤
        2 * leftError i + distortion i := by
      apply abs_le.mpr
      constructor <;> linarith only [hxy.1, hxy.2, hxa, hyb, hupper, hlower]
    exact hxy'.trans (le_max_left _ _)
  let Rdiam : ℝ := diam (univ : Set B) + 1
  have hcover : ∀ᶠ i in l, ∀ y ∈ ball (f i p) Rdiam,
      ∃ x, dist y (f i x) ≤ eps i := by
    filter_upwards [hrelations] with i hi y _
    obtain ⟨a, b, hab, hyb⟩ := hi.2.1 y
    obtain ⟨a', ha', haa'⟩ := hi.1 a
    have hba' := (abs_le.mp (hi.2.2 a b a' (f i a) hab ha')).1
    have hba : dist b (f i a) ≤ leftError i + distortion i := by
      linarith only [hba', haa']
    refine ⟨a, ?_⟩
    exact (dist_triangle y b (f i a)).trans
      ((add_le_add hyb hba).trans (le_max_right _ _))
  obtain ⟨F, hF, hcluster, hcoverF⟩ :=
    exists_isometry_mapClusterPt_of_compact_approximation f heps hdist p Rdiam hcover
  obtain ⟨U, hUl, hFU⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hFp : Tendsto (fun i => f i p) U (𝓝 (F p)) :=
    (continuous_apply p).tendsto F |>.comp hFU
  have hqp : Tendsto (fun i => f i p) U (𝓝 q) := hbase.mono_left hUl
  have hpq : F p = q := tendsto_nhds_unique hFp hqp
  have hsurj : Function.Surjective F := by
    intro y
    have hy : dist y q < Rdiam := by
      exact (dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _)).trans_lt
        (lt_add_one _)
    have hyball : y ∈ ball (F p) Rdiam := by
      rw [hpq]
      exact hy
    exact hcoverF hyball
  let e : A ≃ᵢ B := {
    toEquiv := Equiv.ofBijective F ⟨hF.injective, hsurj⟩
    isometry_toFun := hF
  }
  refine ⟨e, ?_, ?_⟩
  · change MapClusterPt F l f
    exact hcluster
  · exact hpq


end Metric
end
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/CompactApproximation.lean ======

-- ====== begin DifferentialGeometry/Topology/MetricSpace/ContinuousDistance.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

@[instance_reducible]
def MetricSpace.ofContinuousDistOfCompact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (d : X → X → ℝ) (hself : ∀ x, d x x = 0) (hcomm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsep : ∀ x y, d x y = 0 → x = y)
    (hcont : Continuous fun p : X × X => d p.1 p.2) : MetricSpace X := by
  refine MetricSpace.ofDistTopology d hself hcomm htri ?_ hsep
  have hnonneg (x y : X) : 0 ≤ d x y := by
    have h := htri x y x
    rw [hself, hcomm y x] at h
    linarith
  intro s
  constructor
  · intro hs x hx
    by_cases hne : sᶜ.Nonempty
    · have hc : Continuous (d x) := hcont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨y, hy, hmin⟩ := hs.isClosed_compl.isCompact.exists_isMinOn hne hc.continuousOn
      have hpos : 0 < d x y := lt_of_le_of_ne (hnonneg x y) (by
        intro hz
        have heq := hsep x y hz.symm
        exact hy (heq ▸ hx))
      refine ⟨d x y, hpos, fun z hz => ?_⟩
      by_contra hzs
      exact (not_lt_of_ge (hmin hzs)) hz
    · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
      by_contra hy
      exact hne ⟨y, hy⟩
  · intro hs
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨epsilon, hepsilon, hball⟩ := hs x hx
    have hc : Continuous (d x) := hcont.comp (continuous_const.prodMk continuous_id)
    apply Filter.mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds ?_) hball
    simpa only [mem_ofPred_eq, hself] using hepsilon
end
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/ContinuousDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ConeAnnulus.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace Metric

def ConeAnnulus (a b : ℝ) (Y : Type*) := Icc a b × Y

instance ConeAnnulus.instTopologicalSpace (a b : ℝ) (Y : Type*) [TopologicalSpace Y] :
    TopologicalSpace (ConeAnnulus a b Y) := inferInstanceAs (TopologicalSpace (Icc a b × Y))

instance ConeAnnulus.instCompactSpace (a b : ℝ) (Y : Type*) [TopologicalSpace Y]
    [CompactSpace Y] : CompactSpace (ConeAnnulus a b Y) :=
  inferInstanceAs (CompactSpace (Icc a b × Y))

end Metric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConeAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeMetric.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Toponogov
universe u
variable {M : Type u} [MetricSpace M]
  {q : UniformSpace.Completion M} {r : ℝ}

private theorem coneDistance_triangle_of_approximation
    (C : PuncturedConeApproximation q r)
    (i j k : {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)})
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let _ := C.angles.metricSpace
    Metric.coneDistance (a, (C.angles.classOf i : UniformSpace.Completion (Quotient C.angles.setoid)))
        (c, (C.angles.classOf k : UniformSpace.Completion (Quotient C.angles.setoid))) ≤
      Metric.coneDistance (a, (C.angles.classOf i : UniformSpace.Completion (Quotient C.angles.setoid)))
        (b, (C.angles.classOf j : UniformSpace.Completion (Quotient C.angles.setoid))) +
      Metric.coneDistance (b, (C.angles.classOf j : UniformSpace.Completion (Quotient C.angles.setoid)))
        (c, (C.angles.classOf k : UniformSpace.Completion (Quotient C.angles.setoid))) := by
  classical
  let _ := C.angles.metricSpace
  dsimp only
  let A := min a (min b c)
  let B := max a (max b c)
  have hA : 0 < A := lt_min ha (lt_min hb hc)
  have haAB : a ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have hbAB : b ∈ Icc A B := ⟨(min_le_right _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_right _ _)⟩
  have hcAB : c ∈ Icc A B := ⟨(min_le_right _ _).trans (min_le_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  by_contra h
  let D := Metric.coneDistance (a, (C.angles.classOf i : UniformSpace.Completion (Quotient C.angles.setoid)))
    (c, (C.angles.classOf k : UniformSpace.Completion (Quotient C.angles.setoid))) -
    (Metric.coneDistance (a, (C.angles.classOf i : UniformSpace.Completion (Quotient C.angles.setoid)))
      (b, (C.angles.classOf j : UniformSpace.Completion (Quotient C.angles.setoid))) +
    Metric.coneDistance (b, (C.angles.classOf j : UniformSpace.Completion (Quotient C.angles.setoid)))
      (c, (C.angles.classOf k : UniformSpace.Completion (Quotient C.angles.setoid))))
  have hD : 0 < D := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨S, hFS, _, _, happrox⟩ := C.approximation A B (D / 4) hA
    (haAB.1.trans haAB.2) (by positivity) {(i, a), (j, b), (k, c)} (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact haAB
      · exact hbAB
      · exact hcAB)
  have hi : (i, a) ∈ S := hFS (by simp)
  have hj : (j, b) ∈ S := hFS (by simp)
  have hk : (k, c) ∈ S := hFS (by simp)
  have hpositive : ∀ᶠ rho : ℝ in 𝓝[>] 0, 0 < rho := self_mem_nhdsWithin
  obtain ⟨rho, hpos, _, _, _, hpair⟩ := (hpositive.and happrox).exists
  have htri := div_le_div_of_nonneg_right
    (dist_triangle (C.ray i (rho * a)) (C.ray j (rho * b)) (C.ray k (rho * c))) hpos.le
  rw [add_div] at htri
  have hac := abs_lt.mp (hpair (i, a) hi (k, c) hk)
  have hab := abs_lt.mp (hpair (i, a) hi (j, b) hj)
  have hbc := abs_lt.mp (hpair (j, b) hj (k, c) hk)
  dsimp only [Prod.fst, Prod.snd] at hac hab hbc
  dsimp only [D] at hD
  dsimp only [D] at hac hab hbc
  linarith only [hD, htri, hac.2, hab.1, hbc.1]

private theorem coneDistance_triangle_on_completed_directions
    (C : PuncturedConeApproximation q r) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let _ := C.angles.metricSpace
    ∀ x y z : UniformSpace.Completion (Quotient C.angles.setoid),
      Metric.coneDistance (a, x) (c, z) ≤
        Metric.coneDistance (a, x) (b, y) + Metric.coneDistance (b, y) (c, z) := by
  let _ := C.angles.metricSpace
  dsimp only
  intro x y z
  refine UniformSpace.Completion.induction_on₃
    (p := fun x y z => Metric.coneDistance (a, x) (c, z) ≤
      Metric.coneDistance (a, x) (b, y) + Metric.coneDistance (b, y) (c, z)) x y z ?_ ?_
  · unfold Metric.coneDistance
    apply isClosed_le <;> fun_prop
  · intro x y z
    obtain ⟨i, rfl⟩ := C.angles.classOf_surjective x
    obtain ⟨j, rfl⟩ := C.angles.classOf_surjective y
    obtain ⟨k, rfl⟩ := C.angles.classOf_surjective z
    exact coneDistance_triangle_of_approximation C i j k ha hb hc


@[instance_reducible]
def PuncturedConeApproximation.annulusMetricSpace
    (C : PuncturedConeApproximation q r) {a b : ℝ} (ha : 0 < a) :
    let _ := C.angles.metricSpace
    MetricSpace (Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid))) := by
  let _ := C.angles.metricSpace
  let _ : CompactSpace (UniformSpace.Completion (Quotient C.angles.setoid)) := C.compact_directions
  exact MetricSpace.ofContinuousDistOfCompact
    (fun x y => Metric.coneDistance ((x.1 : ℝ), x.2) ((y.1 : ℝ), y.2))
    (fun x => Metric.coneDistance_self _)
    (fun x y => Metric.coneDistance_comm _ _)
    (fun x y z => coneDistance_triangle_on_completed_directions C
      (ha.trans_le x.1.property.1) (ha.trans_le y.1.property.1) (ha.trans_le z.1.property.1) _ _ _)
    (fun x y h => by
      have heq := (Metric.coneDistance_eq_zero_iff
        (ha.trans_le x.1.property.1) (ha.trans_le y.1.property.1)).mp h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst heq))
        (congrArg (fun z : ℝ × UniformSpace.Completion (Quotient C.angles.setoid) => z.2) heq))
    (by
      change Continuous (fun p : (Icc a b × UniformSpace.Completion (Quotient C.angles.setoid)) ×
        (Icc a b × UniformSpace.Completion (Quotient C.angles.setoid)) =>
          Metric.coneDistance ((p.1.1 : ℝ), p.1.2) ((p.2.1 : ℝ), p.2.2))
      unfold Metric.coneDistance
      fun_prop)

@[simp] theorem PuncturedConeApproximation.annulusMetricSpace_dist
    (C : PuncturedConeApproximation q r) {a b : ℝ} (ha : 0 < a) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace ha
    ∀ x y : Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid)),
      dist x y = Metric.coneDistance ((x.1 : ℝ), x.2) ((y.1 : ℝ), y.2) := by
  intros
  rfl

theorem PuncturedConeApproximation.exists_annulus_approximation
    (C : PuncturedConeApproximation q r) {a b eps : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (heps : 0 < eps) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace ha
    ∀ᶠ rho in 𝓝[>] (0 : ℝ),
      ∃ F : {x : M // dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b} →
        Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid)),
        (∀ x y, |dist (F x) (F y) - dist (x : M) (y : M) / rho| < eps) ∧
        (∀ z, ∃ x, dist z (F x) < eps) ∧
        (∀ x, |((F x).1 : ℝ) - dist (x.val : UniformSpace.Completion M) q / rho| < eps) := by
  classical
  let _ := C.angles.metricSpace
  let _ : MetricSpace (Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid))) :=
    C.annulusMetricSpace ha
  dsimp only
  obtain ⟨S, _, hS, hnet, happrox⟩ := C.approximation a b (eps / 4) ha hab
    (by positivity) ∅ (by simp)
  let z (p : S) : Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid)) :=
    (⟨p.val.2, hS p.val p.property⟩, C.angles.classOf p.val.1)
  filter_upwards [happrox, self_mem_nhdsWithin] with rho hrho hpos
  change 0 < rho at hpos
  obtain ⟨_, hsource, hcover, hpair⟩ := hrho
  let A := {x : M // dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b}
  have hnear (x : A) : ∃ p : S,
      dist (x.val : UniformSpace.Completion M) (C.ray p.val.1 (rho * p.val.2)) / rho < eps / 4 := by
    obtain ⟨p, hp, hx⟩ := hcover x.val x.property
    exact ⟨⟨p, hp⟩, hx⟩
  choose p hp using hnear
  let F : A → Metric.ConeAnnulus a b (UniformSpace.Completion (Quotient C.angles.setoid)) := fun x => z (p x)
  have hdist (v w : S) :
      |dist (z v) (z w) -
        dist (C.ray v.val.1 (rho * v.val.2)) (C.ray w.val.1 (rho * w.val.2)) / rho| < eps / 4 :=
    hpair v.val v.property w.val w.property
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y
    have hxy := hp x
    have hyx := hp y
    have hh := abs_lt.mp (hdist (p x) (p y))
    have htri₁ := dist_triangle4 (x.val : UniformSpace.Completion M)
      (C.ray (p x).val.1 (rho * (p x).val.2))
      (C.ray (p y).val.1 (rho * (p y).val.2)) (y.val : UniformSpace.Completion M)
    have htri₂ := dist_triangle4
      (C.ray (p x).val.1 (rho * (p x).val.2)) (x.val : UniformSpace.Completion M)
      (y.val : UniformSpace.Completion M) (C.ray (p y).val.1 (rho * (p y).val.2))
    have htri₁' := div_le_div_of_nonneg_right htri₁ hpos.le
    have htri₂' := div_le_div_of_nonneg_right htri₂ hpos.le
    rw [add_div, add_div, dist_comm (C.ray (p y).val.1 (rho * (p y).val.2)) (y.val : UniformSpace.Completion M),
      UniformSpace.Completion.dist_eq] at htri₁'
    rw [add_div, add_div, dist_comm (C.ray (p x).val.1 (rho * (p x).val.2)) (x.val : UniformSpace.Completion M),
      UniformSpace.Completion.dist_eq] at htri₂'
    change |dist (z (p x)) (z (p y)) - dist (x.val : M) (y.val : M) / rho| < eps
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro y
    obtain ⟨v, hv, hy⟩ := hnet y.1 y.1.property y.2
    obtain ⟨x, hx⟩ := (hsource v hv).1
    change (x : UniformSpace.Completion M) = C.ray v.1 (rho * v.2) at hx
    have hxA : x ∈ {x : M | dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b} := by
      change dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b
      rw [dist_comm, hx, (hsource v hv).2]
      exact hS v hv
    let xA : A := ⟨x, hxA⟩
    have hpnear := hp xA
    change dist (x : UniformSpace.Completion M)
      (C.ray (p xA).val.1 (rho * (p xA).val.2)) / rho < eps / 4 at hpnear
    rw [hx] at hpnear
    have hdist' := (abs_lt.mp (hdist ⟨v, hv⟩ (p xA))).2
    have hy' : dist y (z ⟨v, hv⟩) < eps / 4 := hy
    refine ⟨xA, ?_⟩
    have htri := dist_triangle y (z ⟨v, hv⟩) (z (p xA))
    change dist y (z (p xA)) < eps
    linarith only [htri, hdist', hy', hpnear, heps]
  · intro x
    have hrad : dist (C.ray (p x).val.1 (rho * (p x).val.2)) q / rho = (p x).val.2 := by
      rw [dist_comm]
      exact (hsource (p x).val (p x).property).2
    have hh : |dist (C.ray (p x).val.1 (rho * (p x).val.2)) q / rho -
        dist (x.val : UniformSpace.Completion M) q / rho| ≤
        dist (x.val : UniformSpace.Completion M) (C.ray (p x).val.1 (rho * (p x).val.2)) / rho := by
      rw [← sub_div, abs_div, abs_of_pos hpos]
      have ht := abs_dist_sub_le (C.ray (p x).val.1 (rho * (p x).val.2))
        (x.val : UniformSpace.Completion M) q
      rw [dist_comm (C.ray (p x).val.1 (rho * (p x).val.2))
        (x.val : UniformSpace.Completion M)] at ht
      exact div_le_div_of_nonneg_right ht hpos.le
    rw [hrad] at hh
    exact (hh.trans_lt (hp x)).trans (by linarith)

theorem PuncturedConeApproximation.exists_ball_approximation
    (C : PuncturedConeApproximation q r) {delta eps : ℝ}
    (hdelta : 0 < delta) (hsmall : delta < 1 / 2) (heps : 0 < eps) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (Metric.ConeAnnulus (1 / 2) (3 / 2)
      (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace (by norm_num : 0 < (1 / 2 : ℝ))
    ∀ᶠ rho in 𝓝[>] (0 : ℝ), ∃ hpos : 0 < rho,
      ∀ p : M, dist (p : UniformSpace.Completion M) q = rho →
        ∃ F : Metric.closedBall p (delta * rho) →
          Metric.ConeAnnulus (1 / 2) (3 / 2)
            (UniformSpace.Completion (Quotient C.angles.setoid)),
          (∀ x y, |dist (F x) (F y) - dist (x : M) (y : M) / rho| < eps) ∧
          (∀ z ∈ Metric.ball (F ⟨p, Metric.mem_closedBall_self (mul_pos hdelta hpos).le⟩)
            (delta / 2), ∃ x, dist z (F x) < eps) ∧
          (∀ x, |((F x).1 : ℝ) - dist (x.val : UniformSpace.Completion M) q / rho| < eps) := by
  let _ := C.angles.metricSpace
  let _ : MetricSpace (Metric.ConeAnnulus (1 / 2) (3 / 2)
    (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace (by norm_num : 0 < (1 / 2 : ℝ))
  dsimp only
  let eta := min eps (delta / 8)
  have heta : 0 < eta := lt_min heps (by positivity)
  have hetaE : eta ≤ eps := min_le_left _ _
  have hetaD : eta ≤ delta / 8 := min_le_right _ _
  filter_upwards [C.exists_annulus_approximation
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) heta,
    self_mem_nhdsWithin] with rho hrho hpos
  change 0 < rho at hpos
  refine ⟨hpos, ?_⟩
  intro p hp
  obtain ⟨A, hA, hcover, hrad⟩ := hrho
  have hin (x : Metric.closedBall p (delta * rho)) :
      dist (x.val : UniformSpace.Completion M) q / rho ∈ Icc (1 / 2) (3 / 2) := by
    have hx : dist (x : M) p ≤ delta * rho := x.property
    have ht := abs_dist_sub_le (x.val : UniformSpace.Completion M)
      (p : UniformSpace.Completion M) q
    rw [hp, UniformSpace.Completion.dist_eq] at ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    constructor
    · apply (le_div_iff₀ hpos).mpr
      nlinarith only [hl, hx, mul_pos (sub_pos.mpr hsmall) hpos]
    · apply (div_le_iff₀ hpos).mpr
      nlinarith only [hu, hx, mul_pos (sub_pos.mpr hsmall) hpos]
  let j (x : Metric.closedBall p (delta * rho)) :
      {x : M // dist (x : UniformSpace.Completion M) q / rho ∈ Icc (1 / 2) (3 / 2)} :=
    ⟨x, hin x⟩
  let F := A ∘ j
  let p0 : Metric.closedBall p (delta * rho) :=
    ⟨p, Metric.mem_closedBall_self (mul_pos hdelta hpos).le⟩
  refine ⟨F, fun x y => (hA (j x) (j y)).trans_le hetaE, ?_,
    fun x => (hrad (j x)).trans_le hetaE⟩
  intro z hz
  have hz' : dist z (A (j p0)) < delta / 2 := hz
  obtain ⟨x, hx⟩ := hcover z
  have hpair := (abs_lt.mp (hA x (j p0))).1
  have htri := dist_triangle (A x) z (A (j p0))
  rw [dist_comm (A x) z] at htri
  have hdist : dist (x : M) p / rho < delta := by
    change -eta < dist (A x) (A (j p0)) - dist (x : M) p / rho at hpair
    linarith only [hpair, htri, hx, hz', hetaD, hdelta]
  have hxb : (x : M) ∈ Metric.closedBall p (delta * rho) :=
    ((div_lt_iff₀ hpos).mp hdist).le
  refine ⟨⟨x, hxb⟩, ?_⟩
  have hj : j ⟨x, hxb⟩ = x := Subtype.ext rfl
  change dist z (A (j ⟨x, hxb⟩)) < eps
  rw [hj]
  exact hx.trans_le hetaE

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeConvergence.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace DifferentialGeometry.Toponogov

variable {M X : Type*} [MetricSpace M] [MetricSpace X]
  {q : UniformSpace.Completion M} {d : ℝ}

theorem PuncturedConeApproximation.exists_local_isometry_of_rescaled_convergence
    (C : PuncturedConeApproximation q d)
    (p : X) (x : ℕ → M) (f : ℕ → X → M) (rho : ℕ → ℝ)
    (hrho : ∀ i, 0 < rho i) (hrho0 : Tendsto rho atTop (𝓝 0))
    (hbase : ∀ i, f i p = x i)
    {R lower B : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hcompact : IsCompact (closedBall p R))
    (hcenter : ∀ᶠ i in atTop, dist (x i : UniformSpace.Completion M) q / rho i ∈ Icc lower B)
    (hcover : ∀ᶠ i in atTop, closedBall (x i) (R / 4 * rho i) ⊆ f i '' closedBall p R)
    (hdist : ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      ∀ a ∈ closedBall p R, ∀ b ∈ closedBall p R,
        |dist (f i a) (f i b) / rho i - dist a b| < eps) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
      (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace (by positivity : 0 < lower / 2)
    ∃ r : ℝ, ∃ hr : 0 < r, r < R ∧
      ∃ F : closedBall p r → ConeAnnulus (lower / 2) (B + lower)
        (UniformSpace.Completion (Quotient C.angles.setoid)),
        Isometry F ∧
        ((F ⟨p, mem_closedBall_self hr.le⟩).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4) ∧
        ball (F ⟨p, mem_closedBall_self hr.le⟩) (r / 16) ⊆ range F := by
  let _ := C.angles.metricSpace
  let _ : CompactSpace (UniformSpace.Completion (Quotient C.angles.setoid)) := C.compact_directions
  let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
    (UniformSpace.Completion (Quotient C.angles.setoid))) :=
    C.annulusMetricSpace (by positivity : 0 < lower / 2)
  dsimp only
  let Y := ConeAnnulus (lower / 2) (B + lower) (UniformSpace.Completion (Quotient C.angles.setoid))
  let r := min (R / 8) (lower / 8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r ≤ R / 8 := min_le_left _ _
  have hr8 : r ≤ lower / 8 := min_le_right _ _
  have hsmall : r < R := by linarith
  let K := closedBall p r
  have hK : IsCompact K := hcompact.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall hsmall.le)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p0 : K := ⟨p, mem_closedBall_self hr.le⟩
  have hKR : K ⊆ closedBall p R := closedBall_subset_closedBall hsmall.le
  have hpR : p ∈ closedBall p R := mem_closedBall_self hR.le
  have hwithin : Tendsto rho atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrho0, Eventually.of_forall hrho⟩
  have hB : lower ≤ B := by
    obtain ⟨i, hi⟩ := hcenter.exists
    exact hi.1.trans hi.2
  have happrox (eps : ℝ) (heps : 0 < eps) (hepsr : eps ≤ r / 100) :
      ∃ A : K → Y,
        (∀ a b, |dist (A a) (A b) - dist a b| < 2 * eps) ∧
        (∀ z ∈ ball (A p0) (r / 16), ∃ a, dist z (A a) < eps) ∧
        ((A p0).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4) := by
    obtain ⟨i, ⟨hci, hcovi⟩, hdi, A, hA, hAcov, hArad⟩ :=
      ((hcenter.and hcover).and ((hdist eps heps).and
        (hwithin (C.exists_annulus_approximation (by positivity : 0 < lower / 2)
          (by linarith : lower / 2 ≤ B + lower) heps)))).exists
    have hin (a : K) : dist (f i a : UniformSpace.Completion M) q / rho i ∈ Icc (lower / 2) (B + lower) := by
      have hpair := (abs_lt.mp (hdi a (hKR a.property) p hpR)).2
      rw [hbase] at hpair
      have ha : dist (a : X) p ≤ r := a.property
      have hrad := div_le_div_of_nonneg_right
        (abs_dist_sub_le (f i a : UniformSpace.Completion M) (x i : UniformSpace.Completion M) q)
        (hrho i).le
      have hrad' : |dist (f i a : UniformSpace.Completion M) q / rho i -
          dist (x i : UniformSpace.Completion M) q / rho i| ≤ dist (f i a) (x i) / rho i := by
        simpa only [← sub_div, abs_div, abs_of_pos (hrho i), UniformSpace.Completion.dist_eq] using hrad
      have habs := abs_le.mp hrad'
      exact ⟨by linarith only [hpair, ha, habs.1, hci.1, hepsr, hr8, hlower],
        by linarith only [hpair, ha, habs.2, hci.2, hepsr, hr8, hlower]⟩
    let j : K → {a : M // dist (a : UniformSpace.Completion M) q / rho i ∈ Icc (lower / 2) (B + lower)} :=
      fun a => ⟨f i a, hin a⟩
    let F := A ∘ j
    refine ⟨F, ?_, ?_, ?_⟩
    · intro a b
      have h1 := abs_lt.mp (hA (j a) (j b))
      have h2 := abs_lt.mp (hdi a (hKR a.property) b (hKR b.property))
      change |dist (A (j a)) (A (j b)) - dist (a : X) (b : X)| < 2 * eps
      exact abs_lt.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
    · intro z hz
      obtain ⟨y, hy⟩ := hAcov z
      have hz' : dist z (A (j p0)) < r / 16 := hz
      have hpair := (abs_lt.mp (hA y (j p0))).1
      change -eps < dist (A y) (A (j p0)) - dist (y : M) (f i p) / rho i at hpair
      rw [hbase] at hpair
      have htri := dist_triangle (A y) z (A (j p0))
      rw [dist_comm (A y) z] at htri
      have hnear : dist (y : M) (x i) / rho i < r / 8 := by
        linarith only [hpair, htri, hy, hz', hepsr, hr]
      have hyball : (y : M) ∈ closedBall (x i) (R / 4 * rho i) :=
        ((div_lt_iff₀ (hrho i)).mp (hnear.trans_le (by linarith))).le
      obtain ⟨a, ha, hay⟩ := hcovi hyball
      have hpair' := (abs_lt.mp (hdi a ha p hpR)).1
      rw [hay, hbase] at hpair'
      have har : a ∈ K := by
        change dist a p ≤ r
        linarith only [hpair', hnear, hepsr, hr]
      refine ⟨⟨a, har⟩, ?_⟩
      have hj : j ⟨a, har⟩ = y := Subtype.ext hay
      change dist z (A (j ⟨a, har⟩)) < eps
      rw [hj]
      exact hy
    · change ((A (j p0)).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4)
      have hrad := abs_lt.mp (hArad (j p0))
      change -eps < ((A (j p0)).1 : ℝ) - dist (f i p : UniformSpace.Completion M) q / rho i ∧
        ((A (j p0)).1 : ℝ) - dist (f i p : UniformSpace.Completion M) q / rho i < eps at hrad
      rw [hbase] at hrad
      exact ⟨by linarith only [hrad.1, hci.1, hepsr, hr8, hlower],
        by linarith only [hrad.2, hci.2, hepsr, hr8, hlower]⟩
  let eps := fun n : ℕ => min (1 / ((n : ℝ) + 1)) (r / 100)
  have heps (n : ℕ) : 0 < eps n := lt_min (by positivity) (by positivity)
  have hepsr (n : ℕ) : eps n ≤ r / 100 := min_le_right _ _
  have heps0 : Tendsto eps atTop (𝓝 0) :=
    squeeze_zero (fun n => (heps n).le) (fun n => min_le_left _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA hcoverA hcenterA using fun n => happrox (eps n) (heps n) (hepsr n)
  obtain ⟨F, hF, hcluster, hcoverF⟩ := Metric.exists_isometry_mapClusterPt_of_compact_approximation
    A (by simpa using heps0.const_mul 2)
    (Eventually.of_forall fun n a b => (hA n a b).le) p0 (r / 16)
    (Eventually.of_forall fun n z hz => by
      obtain ⟨a, ha⟩ := hcoverA n z hz
      exact ⟨a, ha.le.trans (by linarith only [heps n])⟩)
  have hclosed : IsClosed {F : K → Y | ((F p0).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4)} :=
    isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply p0)))
  exact ⟨r, hr, hsmall, F, hF,
    hclosed.mem_of_mapClusterPt hcluster (Eventually.of_forall hcenterA), hcoverF⟩

private theorem exists_cone_coordinates_of_local_isometry
    (C : PuncturedConeApproximation q d) (p : X) {r lower B : ℝ} (hr : 0 < r) (hlower : 0 < lower) :
    let _ := C.angles.metricSpace
    let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
      (UniformSpace.Completion (Quotient C.angles.setoid))) :=
      C.annulusMetricSpace (by positivity : 0 < lower / 2)
    ∀ F : closedBall p r → ConeAnnulus (lower / 2) (B + lower)
      (UniformSpace.Completion (Quotient C.angles.setoid)),
      Isometry F →
      ((F ⟨p, mem_closedBall_self hr.le⟩).1 : ℝ) ∈ Icc (3 * lower / 4) (B + lower / 4) →
      ball (F ⟨p, mem_closedBall_self hr.le⟩) (r / 16) ⊆ range F →
      ∃ e : OpenPartialHomeomorph X (ℝ × UniformSpace.Completion (Quotient C.angles.setoid)),
        p ∈ e.source ∧ (∀ z ∈ e.target, 0 < z.1) ∧
        ∀ a ∈ e.source, ∀ b ∈ e.source, dist a b = Metric.coneDistance (e a) (e b) := by
  let _ := C.angles.metricSpace
  let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
    (UniformSpace.Completion (Quotient C.angles.setoid))) :=
    C.annulusMetricSpace (by positivity : 0 < lower / 2)
  dsimp only
  intro F hF hcenter hcover
  let Y := UniformSpace.Completion (Quotient C.angles.setoid)
  let A := ConeAnnulus (lower / 2) (B + lower) Y
  let p0 : closedBall p r := ⟨p, mem_closedBall_self hr.le⟩
  let delta := min (r / 32) (lower / 16)
  have hd : 0 < delta := lt_min (by positivity) (by positivity)
  have hdr : delta < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd16 : delta < r / 16 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdsmall : delta ≤ lower / 16 := min_le_right _ _
  let U : TopologicalSpace.Opens X := ⟨ball p delta, isOpen_ball⟩
  have hp : p ∈ U := mem_ball_self hd
  let j : U → closedBall p r := fun a => ⟨a, a.property.le.trans hdr.le⟩
  have hj : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  let G := F ∘ j
  have hG : Isometry G := hF.comp hj
  have hGp (a : U) : dist (G a) (F p0) = dist (a : X) p := hF.dist_eq (j a) p0
  have hGrange : range G = ball (F p0) delta := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      change dist (G a) (F p0) < delta
      rw [hGp]
      exact a.property
    · intro hz
      obtain ⟨a, ha⟩ := hcover ((ball_subset_ball hd16.le) hz)
      have haU : (a : X) ∈ U := by
        change dist a p0 < delta
        rw [← hF.dist_eq a p0, ha]
        exact hz
      refine ⟨⟨a, haU⟩, ?_⟩
      change F (j ⟨a, haU⟩) = z
      have hja : j ⟨a, haU⟩ = a := Subtype.ext rfl
      rw [hja]
      exact ha
  let J : A → ℝ × Y := fun z => ((z.1 : ℝ), z.2)
  have hJ : Topology.IsEmbedding J := Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
  have hinterior (z : A) (hz : z ∈ ball (F p0) delta) : (J z).1 ∈ Ioo (lower / 2) (B + lower) := by
    have hrad := Metric.abs_radius_sub_le_coneDistance
      (x := J z) (y := J (F p0))
      (show 0 ≤ (J z).1 from le_trans (by positivity) z.1.property.1)
      (show 0 ≤ (J (F p0)).1 from le_trans (by positivity) (F p0).1.property.1)
    change |(z.1 : ℝ) - ((F p0).1 : ℝ)| ≤ dist z (F p0) at hrad
    have hz' : dist z (F p0) < delta := hz
    have hh := abs_le.mp hrad
    exact ⟨by linarith only [hh.1, hz', hdsmall, hcenter.1, hlower],
      by linarith only [hh.2, hz', hdsmall, hcenter.2, hlower]⟩
  have hopen : IsOpen (J '' ball (F p0) delta) := by
    obtain ⟨V, hV, hpre⟩ := (hJ.isInducing.isOpen_iff (s := ball (F p0) delta)).mp isOpen_ball
    have heq : J '' ball (F p0) delta = V ∩ (Ioo (lower / 2) (B + lower) ×ˢ univ) := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨show J a ∈ V from (show a ∈ J ⁻¹' V by rwa [hpre]), hinterior a ha, mem_univ _⟩
      · rintro ⟨hzV, hzrad, _⟩
        let a : A := (⟨z.1, hzrad.1.le, hzrad.2.le⟩, z.2)
        have ha : a ∈ ball (F p0) delta := by
          rw [← hpre]
          exact hzV
        exact ⟨a, ha, rfl⟩
    rw [heq]
    exact hV.inter (isOpen_Ioo.prod isOpen_univ)
  let H := J ∘ G
  have hH : Topology.IsOpenEmbedding H := by
    refine ⟨hJ.comp hG.isEmbedding, ?_⟩
    change IsOpen (range (J ∘ G))
    rw [range_comp, hGrange]
    exact hopen
  let _ : Nonempty U := ⟨⟨p, hp⟩⟩
  let inc := U.openPartialHomeomorphSubtypeCoe ⟨⟨p, hp⟩⟩
  let E := hH.toOpenPartialHomeomorph H
  let e := inc.symm.trans E
  have hsource : e.source = (U : Set X) := by
    simp [e, inc, E]
  have hinv (a : X) (ha : a ∈ (U : Set X)) : ((inc.symm a : U) : X) = a :=
    inc.right_inv (by simpa only [inc, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using ha)
  have heval (a : X) : e a = J (G (inc.symm a)) := rfl
  refine ⟨e, by rwa [hsource], ?_, ?_⟩
  · intro z hz
    rw [← e.right_inv hz, heval]
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < lower / 2) (G (inc.symm (e.symm z))).1.property.1
  · intro a ha b hb
    rw [heval, heval]
    change dist a b = dist (G (inc.symm a)) (G (inc.symm b))
    rw [hG.dist_eq]
    change dist a b = dist ((inc.symm a : U) : X) ((inc.symm b : U) : X)
    rw [hinv a (hsource ▸ ha), hinv b (hsource ▸ hb)]

theorem PuncturedConeApproximation.exists_cone_coordinates_of_rescaled_convergence
    (C : PuncturedConeApproximation q d)
    (p : X) (x : ℕ → M) (f : ℕ → X → M) (rho : ℕ → ℝ)
    (hrho : ∀ i, 0 < rho i) (hrho0 : Tendsto rho atTop (𝓝 0))
    (hbase : ∀ i, f i p = x i)
    {R lower B : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hcompact : IsCompact (closedBall p R))
    (hcenter : ∀ᶠ i in atTop, dist (x i : UniformSpace.Completion M) q / rho i ∈ Icc lower B)
    (hcover : ∀ᶠ i in atTop, closedBall (x i) (R / 4 * rho i) ⊆ f i '' closedBall p R)
    (hdist : ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      ∀ a ∈ closedBall p R, ∀ b ∈ closedBall p R,
        |dist (f i a) (f i b) / rho i - dist a b| < eps) :
    let _ := C.angles.metricSpace
    ∃ e : OpenPartialHomeomorph X (ℝ × UniformSpace.Completion (Quotient C.angles.setoid)),
      p ∈ e.source ∧ (∀ z ∈ e.target, 0 < z.1) ∧
      ∀ a ∈ e.source, ∀ b ∈ e.source, dist a b = Metric.coneDistance (e a) (e b) := by
  let _ := C.angles.metricSpace
  dsimp only
  let _ : MetricSpace (ConeAnnulus (lower / 2) (B + lower)
    (UniformSpace.Completion (Quotient C.angles.setoid))) :=
    C.annulusMetricSpace (by positivity : 0 < lower / 2)
  obtain ⟨r, hr, _, F, hF, hcenterF, hcoverF⟩ :=
    C.exists_local_isometry_of_rescaled_convergence p x f rho hrho hrho0 hbase
      hR hlower hcompact hcenter hcover hdist
  exact exists_cone_coordinates_of_local_isometry C p hr hlower F hF hcenterF hcoverF

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeConvergence.lean ======
