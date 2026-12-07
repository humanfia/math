-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialMetricDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/LifetimeInterval.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardSolution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Mathlib.Basic.ENNReal.Real
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Metric
import Submission.DG.Geometry.Metric.Completeness
import Submission.DG.Geometry.Curvature.Metric.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialMetricDerivative.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

theorem metric_right_derivative_of_interior
    {a b : ℝ} (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (v w : TangentSpace I x),
      ContinuousOn (fun t => (g t).inner x v w) (Ico a b))
    (hRic : ∀ (x : M) (v w : TangentSpace I x),
      ContinuousOn (fun t => ricciTensor (g t) x v w) (Ico a b))
    (hRF : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (g t).inner x v w)
      (-2 * ricciTensor (g a) x v w) (Ici a) a := by
  have ha : a ∈ Ico a b := ⟨le_rfl, hab⟩
  have hlim := ((hRic x v w) a ha).mono Ioo_subset_Ico_self
  change Tendsto (fun t => ricciTensor (g t) x v w)
    (𝓝[Ioo a b] a) (𝓝 (ricciTensor (g a) x v w)) at hlim
  rw [nhdsWithin_Ioo_eq_nhdsGT hab] at hlim
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht => (hRF t ht x v w).differentiableAt.differentiableWithinAt)
    (((hg x v w) a ha).mono Ioo_subset_Ico_self) (Ioo_mem_nhdsGT hab)
  apply (tendsto_const_nhds.mul hlim).congr'
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  exact (hRF t ht x v w).deriv.symm

variable [CompleteSpace E]

theorem initial_metric_derivative
    {a b : ℝ} (hab : a < b)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab))
    (hS : IsSolutionOn S) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (S.base.metric t).inner x v w)
      (-2 * ricciTensor (S.base.metric a) x v w) (Ici a) a := by
  apply metric_right_derivative_of_interior hab S.base.metric
  · exact hS.smoothMetric.coeff_cont
  · intro y u z
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : Ico a b => ricciTensor (S.base.metric t.val) y u z)
    have h := hS.ricciCont.eval_continuous
      (P := Ico a b) (τ := Subtype.val) (b := fun _ => y)
      continuous_subtype_val (fun t => t.property) continuous_const
      (v := fun i _ => vec2 u z i) (fun _ => continuous_const)
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using h
  · intro t ht y u z
    have h := metricDerivAt S hS ⟨t, ht⟩ y u z
    change HasDerivAt (fun s => (S.base.metric s).inner y u z)
      (-2 * metricRicciAt (S.base.metric t) y (vec2 u z)) t at h
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    exact h
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/InitialMetricDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/LifetimeInterval.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow

def lifetimeInterval (T : ℝ≥0∞) (hT : 0 < T) : RealTimeInterval :=
  if htop : T = ⊤ then RealTimeInterval.closedInfinite 0
  else RealTimeInterval.closedOpen 0 T.toReal (ENNReal.toReal_pos hT.ne' htop)

theorem lifetimeInterval_top :
    lifetimeInterval ⊤ (by simp) = RealTimeInterval.closedInfinite 0 := by
  simp only [lifetimeInterval, dite_true]

theorem lifetimeInterval_ofReal (T : ℝ) (hT : 0 < T) :
    lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT) =
      RealTimeInterval.closedOpen 0 T hT := by
  simp only [lifetimeInterval, ENNReal.ofReal_ne_top, dite_false,
    ENNReal.toReal_ofReal hT.le]

theorem lifetimeInterval_initial (T : ℝ≥0∞) (hT : 0 < T) :
    (lifetimeInterval T hT).initial = 0 := by
  by_cases htop : T = ⊤ <;> simp only [lifetimeInterval, htop, ↓reduceDIte,
    RealTimeInterval.closedInfinite, RealTimeInterval.closedOpen]

theorem mem_lifetimeInterval_carrier (T : ℝ≥0∞) (hT : 0 < T) (t : ℝ) :
    t ∈ (lifetimeInterval T hT).carrier ↔ 0 ≤ t ∧ ENNReal.ofReal t < T := by
  by_cases htop : T = ⊤
  · subst T
    simp [lifetimeInterval_top, RealTimeInterval.closedInfinite]
  · simp only [lifetimeInterval, htop, dite_false, RealTimeInterval.closedOpen, mem_Ico]
    constructor
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1 htop).mpr ht.2⟩
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1 htop).mp ht.2⟩

theorem mem_lifetimeInterval_regular (T : ℝ≥0∞) (hT : 0 < T) (t : ℝ) :
    t ∈ (lifetimeInterval T hT).regular ↔ 0 < t ∧ ENNReal.ofReal t < T := by
  by_cases htop : T = ⊤
  · subst T
    simp [lifetimeInterval_top, RealTimeInterval.closedInfinite]
  · simp only [lifetimeInterval, htop, dite_false, RealTimeInterval.closedOpen, mem_Ioo]
    constructor
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le htop).mpr ht.2⟩
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le htop).mp ht.2⟩

theorem lifetimeInterval_carrier_mono {T T' : ℝ≥0∞} (hT : 0 < T) (hT' : 0 < T')
    (h : T ≤ T') : (lifetimeInterval T hT).carrier ⊆ (lifetimeInterval T' hT').carrier := by
  intro t ht
  rw [mem_lifetimeInterval_carrier] at ht ⊢
  exact ⟨ht.1, ht.2.trans_le h⟩

theorem lifetimeInterval_regular_mono {T T' : ℝ≥0∞} (hT : 0 < T) (hT' : 0 < T')
    (h : T ≤ T') : (lifetimeInterval T hT).regular ⊆ (lifetimeInterval T' hT').regular := by
  intro t ht
  rw [mem_lifetimeInterval_regular] at ht ⊢
  exact ⟨ht.1, ht.2.trans_le h⟩

theorem Icc_subset_lifetimeInterval_iff (T : ℝ≥0∞) (hT : 0 < T)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    Icc 0 θ ⊆ (lifetimeInterval T hT).carrier ↔ ENNReal.ofReal θ < T := by
  constructor
  · intro h
    exact ((mem_lifetimeInterval_carrier T hT θ).mp (h ⟨hθ, le_rfl⟩)).2
  · intro h t ht
    exact (mem_lifetimeInterval_carrier T hT t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt h⟩

theorem exists_finite_lifetime_window (T : ℝ≥0∞) (hT : 0 < T) :
    ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal b < T := by
  obtain ⟨b, _, hb, hbT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT
  exact ⟨b, ENNReal.ofReal_pos.mp hb, hbT⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompleteSpace E]

theorem isSolutionOn_lifetime_restrict {T T' : ℝ≥0∞} (hT : 0 < T) (hT' : 0 < T')
    (h : T ≤ T') (S : SolutionOn (I := I) (M := M) (lifetimeInterval T' hT'))
    (hS : IsSolutionOn S) :
    IsSolutionOn (S.timeRestrict (lifetimeInterval T hT)) ∧
      (S.timeRestrict (lifetimeInterval T hT)).base.metric = S.base.metric := by
  exact ⟨isSolutionOn_timeRestrict hS (lifetimeInterval_carrier_mono hT hT' h)
    (lifetimeInterval_regular_mono hT hT' h), rfl⟩

variable [BoundarylessManifold I M]

theorem initial_metric_derivative_lifetime (T : ℝ≥0∞) (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (lifetimeInterval T hT)) (hS : IsSolutionOn S)
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (S.base.metric t).inner x v w)
      (-2 * ricciTensor (S.base.metric 0) x v w) (Ici 0) 0 := by
  obtain ⟨b, hb, hbT⟩ := exists_finite_lifetime_window T hT
  have hcar : Ico 0 b ⊆ (lifetimeInterval T hT).carrier := by
    intro t ht
    exact (mem_lifetimeInterval_carrier T hT t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hbT⟩
  have hreg : Ioo 0 b ⊆ (lifetimeInterval T hT).regular := by
    intro t ht
    exact (mem_lifetimeInterval_regular T hT t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hbT⟩
  exact initial_metric_derivative hb (S.timeRestrict (RealTimeInterval.closedOpen 0 b hb))
    (isSolutionOn_timeRestrict hS hcar hreg) x v w
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/LifetimeInterval.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardSolution.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

structure PartialStandardSolution where
  lifetime : ℝ≥0∞
  lifetime_pos : 0 < lifetime
  metric : ℝ → SmoothRiemannianMetric (𝓡 3) E3
  smooth : ContDiffOn ℝ ∞ (F := E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (fun p : ℝ × E3 => by exact (metric p.1).inner p.2)
    ((lifetimeInterval lifetime lifetime_pos).carrier ×ˢ (univ : Set E3))
  equation : ∀ t ∈ (lifetimeInterval lifetime lifetime_pos).carrier,
    ∀ (x : E3) (v w : TangentSpace (𝓡 3) x),
      HasDerivWithinAt (fun s => (metric s).inner x v w)
        (-2 * ricciTensor (metric t) x v w) (Ici 0) t
  initial : metric 0 = DifferentialGeometry.PDE.RicciFlow.StandardCap.metric
  complete : ∀ t ∈ (lifetimeInterval lifetime lifetime_pos).carrier,
    RiemannianMetricComplete (metric t)
  curvature_bound : ∀ θ : ℝ, 0 ≤ θ → ENNReal.ofReal θ < lifetime →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 θ, ∀ x : E3,
      Real.sqrt (normSq0S (metric t) x 4 (metricRm04 (metric t) x)) ≤ K

namespace PartialStandardSolution

abbrev domain (S : PartialStandardSolution) : Set ℝ :=
  (lifetimeInterval S.lifetime S.lifetime_pos).carrier

def IsExtendedBy (S S' : PartialStandardSolution) : Prop :=
  S.lifetime ≤ S'.lifetime ∧ ∀ t ∈ S.domain, S'.metric t = S.metric t

theorem isExtendedBy_refl (S : PartialStandardSolution) : S.IsExtendedBy S :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem isExtendedBy_trans {S S' S'' : PartialStandardSolution}
    (h : S.IsExtendedBy S') (h' : S'.IsExtendedBy S'') : S.IsExtendedBy S'' := by
  refine ⟨h.1.trans h'.1, ?_⟩
  intro t ht
  exact (h'.2 t (lifetimeInterval_carrier_mono S.lifetime_pos S'.lifetime_pos h.1 ht)).trans
    (h.2 t ht)

theorem lifetime_eq_and_metric_eq_of_mutual_extension {S S' : PartialStandardSolution}
    (h : S.IsExtendedBy S') (h' : S'.IsExtendedBy S) :
    S.lifetime = S'.lifetime ∧ ∀ t ∈ S.domain, S'.metric t = S.metric t :=
  ⟨le_antisymm h.1 h'.1, h.2⟩

def IsMaximal (S : PartialStandardSolution) : Prop :=
  ∀ S' : PartialStandardSolution, S.IsExtendedBy S' → S'.IsExtendedBy S

theorem isMaximal_iff_no_strict_extension (S : PartialStandardSolution) :
    S.IsMaximal ↔ ¬ ∃ S' : PartialStandardSolution,
      S.IsExtendedBy S' ∧ S.lifetime < S'.lifetime := by
  constructor
  · intro h ⟨S', he, hlt⟩
    exact (not_le_of_gt hlt) (h S' he).1
  · intro h S' he
    have hle : S'.lifetime ≤ S.lifetime := by
      by_contra hn
      exact h ⟨S', he, lt_of_not_ge hn⟩
    refine ⟨hle, ?_⟩
    intro t ht
    exact (he.2 t (lifetimeInterval_carrier_mono S'.lifetime_pos S.lifetime_pos hle ht)).symm

def restrict (S : PartialStandardSolution) (T : ℝ≥0∞) (hT : 0 < T)
    (hTS : T ≤ S.lifetime) : PartialStandardSolution where
  lifetime := T
  lifetime_pos := hT
  metric := S.metric
  smooth := S.smooth.mono (prod_mono
    (lifetimeInterval_carrier_mono hT S.lifetime_pos hTS) Subset.rfl)
  equation := fun t ht => S.equation t
    (lifetimeInterval_carrier_mono hT S.lifetime_pos hTS ht)
  initial := S.initial
  complete := fun t ht => S.complete t
    (lifetimeInterval_carrier_mono hT S.lifetime_pos hTS ht)
  curvature_bound := fun θ hθ hθT => S.curvature_bound θ hθ (hθT.trans_le hTS)

theorem restrict_metric (S : PartialStandardSolution) (T : ℝ≥0∞) (hT : 0 < T)
    (hTS : T ≤ S.lifetime) : (S.restrict T hT hTS).metric = S.metric := rfl

theorem restrict_isExtendedBy (S : PartialStandardSolution) (T : ℝ≥0∞) (hT : 0 < T)
    (hTS : T ≤ S.lifetime) : (S.restrict T hT hTS).IsExtendedBy S :=
  ⟨hTS, fun _ _ => rfl⟩

theorem not_isMaximal_restrict (S : PartialStandardSolution) (T : ℝ≥0∞) (hT : 0 < T)
    (hTS : T < S.lifetime) : ¬ (S.restrict T hT hTS.le).IsMaximal := by
  intro hmax
  exact (not_le_of_gt hTS) (hmax S (S.restrict_isExtendedBy T hT hTS.le)).1

theorem initial_equation (S : PartialStandardSolution) (x : E3)
    (v w : TangentSpace (𝓡 3) x) :
    HasDerivWithinAt (fun t => (S.metric t).inner x v w)
      (-2 * ricciTensor DifferentialGeometry.PDE.RicciFlow.StandardCap.metric x v w) (Ici 0) 0 := by
  have h := S.equation 0 ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos 0).mpr
    ⟨le_rfl, by simpa using S.lifetime_pos⟩) x v w
  simpa only [S.initial] using h
end PartialStandardSolution

def StandardSolution := {S : PartialStandardSolution // S.IsMaximal}
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardSolution.lean ======
