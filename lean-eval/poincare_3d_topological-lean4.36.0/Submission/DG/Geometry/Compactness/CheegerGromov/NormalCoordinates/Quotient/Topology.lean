-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/CenterClassification.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/LimitIdentities.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/LimitDomains.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Quotient/Topology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Order.Filter.Basic
import Submission.DG.Geometry.Exponential.NormalBall.Chart
import Submission.DG.Analysis.Calculus.MapConvergence.LimitIdentities
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition.IntrinsicOverlap
import Submission.DG.Analysis.Calculus.MapConvergence.Basic
import Submission.DG.Topology.Attachment.TransitionGluing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/CenterClassification.lean ======
section


section

set_option autoImplicit false

namespace EMetric

open Filter

theorem eq_true_self_of_eventually_edist_lt_or_ge
    {ι α : Type*} {M : α → Type*} [∀ k, PseudoEMetricSpace (M k)]
    (x : ι → ∀ k, M k) {l : Filter α} [l.NeBot]
    {r : ENNReal} (hr : 0 < r) (near : ι → ι → Bool)
    (hclass : ∀ i j, ∀ᶠ k in l,
      (near i j = true → edist (x i k) (x j k) < r) ∧
      (near i j = false → r ≤ edist (x i k) (x j k)))
    (i : ι) : near i i = true := by
  cases h : near i i
  · obtain ⟨k, hk⟩ := (hclass i i).exists
    have hzero := hk.2 h
    rw [edist_self] at hzero
    exact False.elim (not_le_of_gt hr hzero)
  · rfl

theorem eq_swap_of_eventually_edist_lt_or_ge
    {ι α : Type*} {M : α → Type*} [∀ k, PseudoEMetricSpace (M k)]
    (x : ι → ∀ k, M k) {l : Filter α} [l.NeBot]
    {r : ENNReal} (near : ι → ι → Bool)
    (hclass : ∀ i j, ∀ᶠ k in l,
      (near i j = true → edist (x i k) (x j k) < r) ∧
      (near i j = false → r ≤ edist (x i k) (x j k)))
    (i j : ι) : near i j = near j i := by
  obtain ⟨k, hk, hk'⟩ := ((hclass i j).and (hclass j i)).exists
  cases hij : near i j <;> cases hji : near j i
  · rfl
  · have h := hk'.1 hji
    rw [edist_comm] at h
    exact False.elim (not_le_of_gt h (hk.2 hij))
  · have h := hk'.2 hji
    rw [edist_comm] at h
    exact False.elim (not_le_of_gt (hk.1 hij) h)
  · rfl

end EMetric


end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/CenterClassification.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/LimitIdentities.lean ======
section


section

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open scoped Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

theorem transition_comp {p q r : M}
    (c : NormalBallChart (I := I) p) (d : NormalBallChart (I := I) q)
    (e : NormalBallChart (I := I) r) {U : Set E}
    (hovl : c.OverlapOn d U) {z : E} (hz : z ∈ U) :
    d.transition e (c.transition d z) = c.transition e z := by
  change e.inv (d.hom (c.transition d z)) = e.inv (c.hom z)
  rw [hovl.map_eq hz]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart


end

section

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Filter Topology
open scoped Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]

theorem transition_limit_comp
    {p q r : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k))
    (d : ∀ k, NormalBallChart (I := I) (q k))
    (e : ∀ k, NormalBallChart (I := I) (r k))
    {U V : Set E} (hV : IsOpen V)
    {Jcd Jde Jce : E → E}
    (hcd : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c k).transition (d k)) Jcd)
    (hde : CheegerGromovCompactness.MapCInfConvergenceOnCompacts V
      (fun k => (d k).transition (e k)) Jde)
    (hce : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c k).transition (e k)) Jce)
    (hcont : ContinuousOn Jde V)
    (hovl : ∀ᶠ k in atTop, (c k).OverlapOn (d k) U)
    {z : E} (hz : z ∈ U) (hJcd : Jcd z ∈ V) :
    Jde (Jcd z) = Jce z := by
  apply CheegerGromovCompactness.comp_eq_of_mapCInfConvergenceOnCompacts_on
    hV hde hcont hcd hce ?_ hz hJcd
  filter_upwards [hovl] with k hk
  exact fun x hx => (c k).transition_comp (d k) (e k) hk hx

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart


end

section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Filter
open scoped Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]

theorem eventually_not_disjoint_image_of_transition_limits
    {p q r : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k))
    (d : ∀ k, NormalBallChart (I := I) (q k))
    (e : ∀ k, NormalBallChart (I := I) (r k))
    {U V A B : Set E} (hV : IsOpen V) (hB : IsOpen B)
    {Jcd Jde : E → E}
    (hcd : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c k).transition (d k)) Jcd)
    (hde : CheegerGromovCompactness.MapCInfConvergenceOnCompacts V
      (fun k => (d k).transition (e k)) Jde)
    (hcont : ContinuousOn Jde V)
    (hovl : ∀ᶠ k in atTop, (c k).OverlapOn (d k) U)
    (hovl' : ∀ᶠ k in atTop, (d k).OverlapOn (e k) V)
    {z : E} (hz : z ∈ U) (hzA : z ∈ A)
    (hJcd : Jcd z ∈ V) (hcomp : Jde (Jcd z) ∈ B) :
    ∀ᶠ k in atTop, ¬ Disjoint ((c k).hom '' A) ((e k).hom '' B) := by
  have hlimcd := CheegerGromovCompactness.tendsto_of_cInf hcd hz
  have hlim := hde.tendsto_comp hV hlimcd hJcd (hcont _ hJcd)
  filter_upwards [hovl, hovl', hlimcd.eventually_mem (hV.mem_nhds hJcd),
    hlim.eventually_mem (hB.mem_nhds hcomp)] with k hk hk' hmem hcompmem
  intro hdisj
  apply hdisj.notMem_of_mem_left (Set.mem_image_of_mem (c k).hom hzA)
  refine ⟨(d k).transition (e k) ((c k).transition (d k) z), hcompmem, ?_⟩
  rw [hk'.map_eq hmem, hk.map_eq hz]

theorem near_of_composable_transition_limits
    {ι : Type*} (p : ι → ∀ k, M k)
    (c : ∀ i k, NormalBallChart (I := I) (p i k))
    (near : ι → ι → Bool) {U A : Set E} (hU : IsOpen U) (hA : IsOpen A)
    (hAU : A ⊆ U)
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c a.1.1 k).transition (c a.1.2 k)) (J a))
    (hcont : ∀ a, ContinuousOn (J a) U)
    (hovl : ∀ a : {a : ι × ι // near a.1 a.2 = true},
      ∀ᶠ k in atTop, (c a.1.1 k).OverlapOn (c a.1.2 k) U)
    (hfar : ∀ i j, near i j = false →
      ∀ᶠ k in atTop, Disjoint ((c i k).hom '' A) ((c j k).hom '' A))
    {i j l : ι} (hij : near i j = true) (hjl : near j l = true)
    {z : E} (hz : z ∈ A)
    (hJij : J ⟨(i, j), hij⟩ z ∈ U)
    (hJjl : J ⟨(j, l), hjl⟩ (J ⟨(i, j), hij⟩ z) ∈ A) :
    near i l = true := by
  have hn := eventually_not_disjoint_image_of_transition_limits
    (c i) (c j) (c l) hU hA (hconv ⟨(i, j), hij⟩) (hconv ⟨(j, l), hjl⟩)
    (hcont ⟨(j, l), hjl⟩) (hovl ⟨(i, j), hij⟩) (hovl ⟨(j, l), hjl⟩)
    (hAU hz) hz hJij hJjl
  cases h : near i l
  · have hfalse : ∀ᶠ k : ℕ in atTop, False := by
      filter_upwards [hn, hfar i l h] with k hk hk'
      exact hk hk'
    exact False.elim (Filter.Eventually.exists hfalse).choose_spec
  · rfl

theorem transition_limit_comp_of_near
    {ι : Type*} (p : ι → ∀ k, M k)
    (c : ∀ i k, NormalBallChart (I := I) (p i k))
    (near : ι → ι → Bool) {U : Set E} (hU : IsOpen U)
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c a.1.1 k).transition (c a.1.2 k)) (J a))
    (hcont : ∀ a, ContinuousOn (J a) U)
    (hovl : ∀ a : {a : ι × ι // near a.1 a.2 = true},
      ∀ᶠ k in atTop, (c a.1.1 k).OverlapOn (c a.1.2 k) U)
    {i j l : ι} (hij : near i j = true) (hjl : near j l = true)
    (hil : near i l = true) {z : E} (hz : z ∈ U)
    (hJij : J ⟨(i, j), hij⟩ z ∈ U) :
    J ⟨(j, l), hjl⟩ (J ⟨(i, j), hij⟩ z) = J ⟨(i, l), hil⟩ z := by
  exact transition_limit_comp (c i) (c j) (c l) hU
    (hconv ⟨(i, j), hij⟩) (hconv ⟨(j, l), hjl⟩) (hconv ⟨(i, l), hil⟩)
    (hcont ⟨(j, l), hjl⟩) (hovl ⟨(i, j), hij⟩) hz hJij

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart


end

section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart

open Filter
open scoped Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Nat → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]

theorem transition_limit_self
    {p : ∀ k, M k} (c : ∀ k, NormalBallChart (I := I) (p k))
    {U : Set E} {J : E → E}
    (hconv : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c k).transition (c k)) J)
    (hsource : ∀ z ∈ U, ∀ᶠ k in atTop, z ∈ (c k).hom.source) :
    Set.EqOn J id U := by
  intro z hz
  apply tendsto_nhds_unique (CheegerGromovCompactness.tendsto_of_cInf hconv hz)
  apply tendsto_const_nhds.congr'
  filter_upwards [hsource z hz] with k hk
  exact ((c k).hom.left_inv hk).symm

theorem transition_limit_inverse_eq_reverse
    {ι : Type*} (p : ι → ∀ k, M k)
    (c : ∀ i k, NormalBallChart (I := I) (p i k))
    (near : ι → ι → Bool) (hsymm : ∀ i j, near i j = near j i)
    {U : Set E} {J Jbar : {a : ι × ι // near a.1 a.2 = true} → E → E}
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c a.1.1 k).transition (c a.1.2 k)) (J a))
    (hconvbar : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c a.1.2 k).transition (c a.1.1 k)) (Jbar a)) :
    ∀ i j (hij : near i j = true),
      Set.EqOn (Jbar ⟨(i,j),hij⟩) (J ⟨(j,i),hsymm i j ▸ hij⟩) U := by
  intro i j hij z hz
  exact (hconvbar ⟨(i,j),hij⟩).unique
    (hconv ⟨(j,i),hsymm i j ▸ hij⟩) ⟨hz,hz⟩

theorem transition_limit_cancel
    {p q : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k))
    (d : ∀ k, NormalBallChart (I := I) (q k))
    {U V : Set E} (hV : IsOpen V) {J K : E → E}
    (hJ : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c k).transition (d k)) J)
    (hK : CheegerGromovCompactness.MapCInfConvergenceOnCompacts V
      (fun k => (d k).transition (c k)) K)
    (hcont : ContinuousOn K V)
    (hovl : ∀ᶠ k in atTop, (c k).OverlapOn (d k) U)
    {z : E} (hz : z ∈ U) (hJz : J z ∈ V) : K (J z) = z := by
  have hlim := hK.tendsto_comp hV
    (CheegerGromovCompactness.tendsto_of_cInf hJ hz) hJz (hcont _ hJz)
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [hovl] with k hk
  exact ((c k).transition_cancel (d k) hk hz).symm

theorem transition_limit_invOn
    {p q : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k))
    (d : ∀ k, NormalBallChart (I := I) (q k))
    {U V A B : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hAU : A ⊆ U) (hBV : B ⊆ V) {J K : E → E}
    (hJ : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c k).transition (d k)) J)
    (hK : CheegerGromovCompactness.MapCInfConvergenceOnCompacts V
      (fun k => (d k).transition (c k)) K)
    (hcontJ : ContinuousOn J U) (hcontK : ContinuousOn K V)
    (hovl : ∀ᶠ k in atTop, (c k).OverlapOn (d k) U)
    (hovlrev : ∀ᶠ k in atTop, (d k).OverlapOn (c k) V) :
    Set.InvOn K J (A ∩ J ⁻¹' B) (B ∩ K ⁻¹' A) := by
  constructor
  · intro z hz
    exact transition_limit_cancel c d hV hJ hK hcontK hovl (hAU hz.1) (hBV hz.2)
  · intro z hz
    exact transition_limit_cancel d c hU hK hJ hcontJ hovlrev (hBV hz.1) (hAU hz.2)

theorem transition_limit_image_inter_preimage
    {p q : ∀ k, M k}
    (c : ∀ k, NormalBallChart (I := I) (p k))
    (d : ∀ k, NormalBallChart (I := I) (q k))
    {U V A B : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hAU : A ⊆ U) (hBV : B ⊆ V) {J K : E → E}
    (hJ : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => (c k).transition (d k)) J)
    (hK : CheegerGromovCompactness.MapCInfConvergenceOnCompacts V
      (fun k => (d k).transition (c k)) K)
    (hcontJ : ContinuousOn J U) (hcontK : ContinuousOn K V)
    (hovl : ∀ᶠ k in atTop, (c k).OverlapOn (d k) U)
    (hovlrev : ∀ᶠ k in atTop, (d k).OverlapOn (c k) V) :
    J '' (A ∩ J ⁻¹' B) = B ∩ K ⁻¹' A := by
  have hinv := transition_limit_invOn c d hU hV hAU hBV
    hJ hK hcontJ hcontK hovl hovlrev
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.2, by change K (J z) ∈ A; rw [hinv.1 hz]; exact hz.1⟩
  · intro hy
    refine ⟨K y, ⟨hy.2, ?_⟩, hinv.2 hy⟩
    change J (K y) ∈ B
    rw [hinv.2 hy]
    exact hy.1

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.NormalBallChart


end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/LimitIdentities.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/LimitDomains.lean ======
section


section

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Bundle Filter Topology
open scoped Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem IntrinsicBallChart.norm_transition_limit_le_of_edist_add_le
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (p q : ∀ k, M k) {r r' a b : Real}
    (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) r)
    (d : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (q k) r')
    (hr : 0 < r) (hr' : 0 < r') (har : a ≤ r) (hbr : b ≤ r')
    {U : Set E} {J : E → E}
    (hconv : CheegerGromovCompactness.MapCInfConvergenceOnCompacts U
      (fun k => ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hr).transition
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hr')) J)
    (hmargin : ∀ᶠ k in atTop, edist (p k) (q k) + ENNReal.ofReal a ≤ ENNReal.ofReal b)
    {z : E} (hzU : z ∈ U) (hz : z ∈ Metric.ball (0 : E) a) :
    ‖J z‖ ≤ b := by
  have htail : ∀ᶠ k in atTop,
      ‖((c k).toNormalBallChart (g k) (hEnorm k) (p k) hr).transition
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hr') z‖ ≤ b := by
    filter_upwards [hmargin] with k hk
    have hm := (c k).transition_maps_to_ball_of_edist_add_le (g k) (hEnorm k)
      (p k) (q k) (d k) hr hr' har hbr hk hz
    exact (show ‖_‖ < b by simpa only [Metric.mem_ball, dist_zero_right] using hm).le
  exact le_of_tendsto (CheegerGromovCompactness.tendsto_of_cInf hconv hzU).norm htail

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates


end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)]
  [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

variable (g : ∀ k, SmoothRiemannianMetric I (M k))
  (hEnorm : ∀ k (x : M k) (v : TangentSpace I x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
  (p q : ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
  (c : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (p k) ρ)
  (d : ∀ k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (q k) ρ)

private theorem eventually_overlap_on_half_ball
    (hnear : ∀ᶠ k in atTop, edist (p k) (q k) < ENNReal.ofReal (ρ / 4)) :
    ∀ᶠ k in atTop,
      ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ).OverlapOn
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hρ)
        (Metric.ball (0 : E) (ρ / 2)) := by
  filter_upwards [hnear] with k hk
  apply (c k).overlap_on_ball_of_edist_add_le
    (g k) (hEnorm k) (p k) (q k) (d k) hρ hρ (by linarith)
  calc
    edist (p k) (q k) + ENNReal.ofReal (ρ / 2)
        ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 2) :=
      add_le_add hk.le le_rfl
    _ = ENNReal.ofReal (ρ / 4 + ρ / 2) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (by linarith)

theorem IntrinsicBallChart.transition_limit_mapsTo_ball_of_lt
    {s : Real} (hs : 0 ≤ s) (hsρ : s < ρ / 4)
    {J : E → E}
    (hconv : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ).transition
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hρ)) J)
    (hnear : ∀ᶠ k in atTop, edist (p k) (q k) < ENNReal.ofReal (ρ / 4)) :
    Set.MapsTo J (Metric.ball (0 : E) s) (Metric.ball (0 : E) (ρ / 2)) := by
  intro z hz
  have hnorm : ‖J z‖ ≤ (ρ / 4 + s) := by
    apply IntrinsicBallChart.norm_transition_limit_le_of_edist_add_le
      g hEnorm p q c d hρ hρ (by linarith) (by linarith) hconv
      (a := s) (b := (ρ / 4 + s)) ?_
      (Metric.ball_subset_ball (by linarith) hz) hz
    filter_upwards [hnear] with k hk
    calc
      edist (p k) (q k) + ENNReal.ofReal s
          ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal s := add_le_add hk.le le_rfl
      _ = ENNReal.ofReal (ρ / 4 + s) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  simpa only [Metric.mem_ball, dist_zero_right] using
    hnorm.trans_lt (show (ρ / 4 + s) < ρ / 2 by linarith)

theorem IntrinsicBallChart.transition_limit_inverse_on_ball_of_lt
    {s : Real} (hs : 0 ≤ s) (hsρ : s < ρ / 4)
    {J K : E → E}
    (hJ : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ).transition
        ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hρ)) J)
    (hK : CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((d k).toNormalBallChart (g k) (hEnorm k) (q k) hρ).transition
        ((c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ)) K)
    (hcontJ : ContinuousOn J (Metric.ball (0 : E) (ρ / 2)))
    (hcontK : ContinuousOn K (Metric.ball (0 : E) (ρ / 2)))
    (hnear : ∀ᶠ k in atTop, edist (p k) (q k) < ENNReal.ofReal (ρ / 4)) :
    Set.InvOn K J (Metric.ball (0 : E) s) (Metric.ball (0 : E) s) := by
  have hrev : ∀ᶠ k in atTop, edist (q k) (p k) < ENNReal.ofReal (ρ / 4) := by
    simpa only [edist_comm] using hnear
  have hsub : Metric.ball (0 : E) s ⊆ Metric.ball (0 : E) (ρ / 2) :=
    Metric.ball_subset_ball (by linarith)
  constructor
  · intro z hz
    exact NormalBallChart.transition_limit_cancel
      (fun k => (c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ)
      (fun k => (d k).toNormalBallChart (g k) (hEnorm k) (q k) hρ)
      Metric.isOpen_ball hJ hK hcontK
      (eventually_overlap_on_half_ball g hEnorm p q hρ c d hnear)
      (hsub hz) (IntrinsicBallChart.transition_limit_mapsTo_ball_of_lt g hEnorm p q hρ c d hs hsρ hJ hnear hz)
  · intro z hz
    exact NormalBallChart.transition_limit_cancel
      (fun k => (d k).toNormalBallChart (g k) (hEnorm k) (q k) hρ)
      (fun k => (c k).toNormalBallChart (g k) (hEnorm k) (p k) hρ)
      Metric.isOpen_ball hK hJ hcontJ
      (eventually_overlap_on_half_ball g hEnorm q p hρ d c hrev)
      (hsub hz) (IntrinsicBallChart.transition_limit_mapsTo_ball_of_lt g hEnorm q p hρ d c hs hsρ hK hrev hz)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)]
  [∀ k, SigmaCompactSpace (M k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [∀ k, PseudoEMetricSpace (M k)]
  [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

theorem IntrinsicBallChart.transition_limit_trans_on_ball
    {ι : Type*}
    (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : ι → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : ι → ι → Bool)
    (hnear : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts
      (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a))
    {s : Real} (hs : 0 ≤ s) (hsρ : s ≤ ρ / 8)
    {i j l : ι} (hij : near i j = true) (hjl : near j l = true)
    {z : E} (hz : z ∈ Metric.ball (0 : E) s)
    (hJij : J ⟨(i, j), hij⟩ z ∈ Metric.ball (0 : E) s)
    (hJjl : J ⟨(j, l), hjl⟩ (J ⟨(i, j), hij⟩ z) ∈ Metric.ball (0 : E) s) :
    ∃ hil : near i l = true,
      J ⟨(i, l), hil⟩ z = J ⟨(j, l), hjl⟩ (J ⟨(i, j), hij⟩ z) := by
  let nc : ∀ i k, NormalBallChart (I := I) (x i k) := fun i k =>
    (c i k).toNormalBallChart (g k) (hEnorm k) (x i k) hρ
  have hovl : ∀ a : {a : ι × ι // near a.1 a.2 = true},
      ∀ᶠ k in atTop, (nc a.1.1 k).OverlapOn (nc a.1.2 k)
        (Metric.ball (0 : E) (ρ / 2)) := by
    intro a
    filter_upwards [hnear a.1.1 a.1.2] with k hk
    apply (c a.1.1 k).overlap_on_ball_of_edist_add_le
      (g k) (hEnorm k) (x a.1.1 k) (x a.1.2 k) (c a.1.2 k) hρ hρ
      (by linarith)
    calc
      edist (x a.1.1 k) (x a.1.2 k) + ENNReal.ofReal (ρ / 2)
          ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 2) :=
        add_le_add (hk.1 a.2).le le_rfl
      _ = ENNReal.ofReal (ρ / 4 + ρ / 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (by linarith)
  have hfar : ∀ i j, near i j = false →
      ∀ᶠ k in atTop, Disjoint ((nc i k).hom '' Metric.ball (0 : E) s)
        ((nc j k).hom '' Metric.ball (0 : E) s) := by
    intro i j hij
    filter_upwards [hnear i j] with k hk
    apply (c i k).disjoint_image_ball_of_add_le_edist
      (g k) (hEnorm k) (x i k) (x j k) (c j k) (by linarith) (by linarith)
    apply le_trans _ (hk.2 hij)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hsub : Metric.ball (0 : E) s ⊆ Metric.ball (0 : E) (ρ / 2) :=
    Metric.ball_subset_ball (by linarith)
  have hil : near i l = true :=
    NormalBallChart.near_of_composable_transition_limits x nc near
      Metric.isOpen_ball Metric.isOpen_ball hsub J hconv hcont hovl hfar
      hij hjl hz (hsub hJij) hJjl
  refine ⟨hil, ?_⟩
  exact (NormalBallChart.transition_limit_comp_of_near x nc near
    Metric.isOpen_ball J hconv hcont hovl hij hjl hil (hsub hz) (hsub hJij)).symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/LimitDomains.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Quotient/Topology.lean ======
section


section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [∀ k, PseudoEMetricSpace (M k)] [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

def IntrinsicBallChart.bufferedTransitionGlueData
    {ι : Type uE} (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : ι → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : ι → ι → Bool)
    (hclass : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a)) :
    TopCat.GlueData.{uE} := by
  have hrefl : ∀ i, near i i = true := by
    intro i
    apply EMetric.eq_true_self_of_eventually_edist_lt_or_ge x (l := atTop)
      (by positivity : 0 < ENNReal.ofReal (ρ / 4)) near hclass i
  have hsymm : ∀ i j, near i j = true → near j i = true := by
    intro i j hij
    have hs := EMetric.eq_swap_of_eventually_edist_lt_or_ge x (l := atTop) near hclass i j
    rw [← hs]
    exact hij
  let U : Set E := Metric.ball (0 : E) (ρ / 8)
  have hU : IsOpen U := Metric.isOpen_ball
  have hsub : U ⊆ Metric.ball (0 : E) (ρ / 2) := Metric.ball_subset_ball (by linarith)
  have hself : ∀ i z, z ∈ U → J ⟨(i,i),hrefl i⟩ z = z := by
    intro i z hz
    have heq := NormalBallChart.transition_limit_self
      (fun k => (c i k).toNormalBallChart (g k) (hEnorm k) (x i k) hρ)
      (hconv ⟨(i,i),hrefl i⟩) (fun z hz => Filter.Eventually.of_forall (fun k => by
        change z ∈ (c i k).hom.source
        rw [(c i k).source_eq]
        exact Metric.ball_subset_ball (by linarith) hz))
    exact heq (hsub hz)
  have hinv : ∀ i j (h : near i j = true) z, z ∈ U → J ⟨(i,j),h⟩ z ∈ U →
      J ⟨(j,i),hsymm i j h⟩ (J ⟨(i,j),h⟩ z) = z := by
    intro i j hij z hz _
    have hnear : ∀ᶠ k in atTop, edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4) :=
      (hclass i j).mono fun k hk => hk.1 hij
    have hi := IntrinsicBallChart.transition_limit_inverse_on_ball_of_lt g hEnorm (x i) (x j) hρ
      (c i) (c j) (s := ρ / 8) (by positivity) (by linarith) (hconv ⟨(i,j),hij⟩) (hconv ⟨(j,i),hsymm i j hij⟩)
      (hcont ⟨(i,j),hij⟩) (hcont ⟨(j,i),hsymm i j hij⟩) hnear
    exact hi.1 hz
  have htrans : ∀ i j k (hij : near i j = true) (hjk : near j k = true) z,
      z ∈ U → J ⟨(i,j),hij⟩ z ∈ U → J ⟨(j,k),hjk⟩ (J ⟨(i,j),hij⟩ z) ∈ U →
      ∃ hik : near i k = true,
        J ⟨(i,k),hik⟩ z = J ⟨(j,k),hjk⟩ (J ⟨(i,j),hij⟩ z) := by
    intro i j k hij hjk z hz h1 h2
    exact IntrinsicBallChart.transition_limit_trans_on_ball g hEnorm x hρ c near hclass J hcont hconv (s := ρ / 8) (by positivity) le_rfl hij hjk hz h1 h2
  exact TopCat.GlueData.ofTransitionMaps (U := U) (hU := hU) (near := near) (J := J)
    (hJ := fun a => (hcont a).mono hsub) (hrefl := hrefl) (hsymm := hsymm)
    (hself := hself) (hinv := hinv) (htrans := htrans)
variable
    {ι : Type uE} (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : ι → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : ι → ι → Bool)
    (hclass : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a))

theorem IntrinsicBallChart.bufferedTransitionGlueData_index :
    (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).J = ι := rfl

theorem IntrinsicBallChart.bufferedTransitionGlueData_patch (i : ι) :
    (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).U i =
      TopCat.of (Metric.ball (0 : E) (ρ / 8)) := rfl

theorem IntrinsicBallChart.bufferedTransitionGlueData_overlap (i j : ι) :
    (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).V (i,j) =
      TopCat.of {z : Metric.ball (0 : E) (ρ / 8) |
        ∃ h : near i j = true, J ⟨(i,j),h⟩ z ∈ Metric.ball (0 : E) (ρ / 8)} := rfl

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end

section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [∀ k, PseudoEMetricSpace (M k)] [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

variable
    {N : ℕ} (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : (Fin (N + 1)) → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : (Fin (N + 1)) → (Fin (N + 1)) → Bool)
    (hclass : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : (Fin (N + 1)) × (Fin (N + 1)) // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a))


def IntrinsicBallChart.finiteBufferedTransitionGlueData : TopCat.GlueData.{uE} :=
  IntrinsicBallChart.bufferedTransitionGlueData g hEnorm
    (fun i : ULift.{uE} (Fin (N + 1)) => x i.down) hρ
    (fun i k => c i.down k) (fun i j => near i.down j.down)
    (fun i j => hclass i.down j.down)
    (fun a => J ⟨(a.1.1.down, a.1.2.down), a.2⟩)
    (fun a => hcont ⟨(a.1.1.down, a.1.2.down), a.2⟩)
    (fun a => hconv ⟨(a.1.1.down, a.1.2.down), a.2⟩)

theorem IntrinsicBallChart.finiteBufferedTransitionGlueData_index :
    (IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).J =
      ULift.{uE} (Fin (N + 1)) := rfl

theorem IntrinsicBallChart.finiteBufferedTransitionGlueData_patch (i : ULift.{uE} (Fin (N + 1))) :
    (IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).U i =
      TopCat.of (Metric.ball (0 : E) (ρ / 8)) := rfl

theorem IntrinsicBallChart.finiteBufferedTransitionGlueData_overlap (i j : ULift.{uE} (Fin (N + 1))) :
    (IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).V (i,j) =
      TopCat.of {z : Metric.ball (0 : E) (ρ / 8) |
        ∃ h : near i.down j.down = true,
          J ⟨(i.down,j.down),h⟩ z ∈ Metric.ball (0 : E) (ρ / 8)} := rfl

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end

section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [∀ k, PseudoEMetricSpace (M k)] [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

variable
    {ι : Type uE} (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : ι → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : ι → ι → Bool)
    (hclass : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a))

theorem IntrinsicBallChart.bufferedTransitionGlueData_t2Space :
    T2Space (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued := by
  unfold IntrinsicBallChart.bufferedTransitionGlueData
  exact TopCat.GlueData.t2Space_ofTransitionMaps _ _ _ _ _ _ _ _ _ _

def IntrinsicBallChart.transitionGlueCore :
    Set (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued :=
  ⋃ i, (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i ''
    {z : Metric.ball (0 : E) (ρ / 8) | (z : E) ∈ Metric.ball 0 (ρ / 10)}

def IntrinsicBallChart.transitionGlueCompactCore :
    Set (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued :=
  ⋃ i, Set.range (fun z : Metric.closedBall (0 : E) (ρ / 10) =>
    (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i
      ⟨z, lt_of_le_of_lt z.property (by linarith : ρ / 10 < ρ / 8)⟩)

theorem IntrinsicBallChart.isOpen_transitionGlueCore :
    IsOpen (IntrinsicBallChart.transitionGlueCore g hEnorm x hρ c near hclass J hcont hconv) := by
  apply isOpen_iUnion
  intro i
  apply (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).ι_isOpenEmbedding i |>.isOpenMap
  exact Metric.isOpen_ball.preimage continuous_subtype_val

theorem IntrinsicBallChart.zero_mem_transitionGlueCore (i : ι) :
    (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i
      ⟨0, Metric.mem_ball_self (by positivity)⟩ ∈
      IntrinsicBallChart.transitionGlueCore g hEnorm x hρ c near hclass J hcont hconv := by
  exact mem_iUnion.mpr ⟨i, ⟨⟨0, Metric.mem_ball_self (by positivity)⟩,
    Metric.mem_ball_self (ε := ρ / 10) (by positivity), rfl⟩⟩

theorem IntrinsicBallChart.isCompact_transitionGlueCompactCore [Finite ι] :
    IsCompact (IntrinsicBallChart.transitionGlueCompactCore g hEnorm x hρ c near hclass J hcont hconv) := by
  let : Finite (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).J := by
    change Finite ι
    infer_instance
  apply isCompact_iUnion
  intro i
  apply isCompact_range
  apply ((IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i).hom.continuous.comp
  exact continuous_subtype_val.subtype_mk _

theorem IntrinsicBallChart.transitionGlueCore_subset_compactCore :
    IntrinsicBallChart.transitionGlueCore g hEnorm x hρ c near hclass J hcont hconv ⊆
      IntrinsicBallChart.transitionGlueCompactCore g hEnorm x hρ c near hclass J hcont hconv := by
  rintro z ⟨_, ⟨i, rfl⟩, ⟨w, hw, rfl⟩⟩
  exact mem_iUnion.mpr ⟨i, ⟨⟨(w : Metric.ball (0 : E) (ρ / 8)).val, Metric.ball_subset_closedBall hw⟩, rfl⟩⟩

theorem IntrinsicBallChart.isCompact_closure_transitionGlueCore [Finite ι] :
    IsCompact (closure (IntrinsicBallChart.transitionGlueCore g hEnorm x hρ c near hclass J hcont hconv)) := by
  let : T2Space (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued :=
    IntrinsicBallChart.bufferedTransitionGlueData_t2Space _ _ _ _ _ _ _ _ _ _
  have hK := IntrinsicBallChart.isCompact_transitionGlueCompactCore g hEnorm x hρ c near hclass J hcont hconv
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (IntrinsicBallChart.transitionGlueCore_subset_compactCore g hEnorm x hρ c near hclass J hcont hconv) hK.isClosed)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end

section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [∀ k, PseudoEMetricSpace (M k)] [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]

variable
    {N : ℕ} (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : (Fin (N + 1)) → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : (Fin (N + 1)) → (Fin (N + 1)) → Bool)
    (hclass : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : (Fin (N + 1)) × (Fin (N + 1)) // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a))


theorem IntrinsicBallChart.finiteBufferedTransitionGlueData_t2Space :
    T2Space (IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued := by
  unfold IntrinsicBallChart.finiteBufferedTransitionGlueData
  exact IntrinsicBallChart.bufferedTransitionGlueData_t2Space _ _ _ _ _ _ _ _ _ _

theorem IntrinsicBallChart.finiteBufferedTransitionGlueData_secondCountableTopology :
    SecondCountableTopology (IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued := by
  let D := IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv
  let : Countable D.J := by
    change Countable (ULift.{uE} (Fin (N + 1)))
    infer_instance
  let : ∀ i : D.J, SecondCountableTopology (D.U i) := by
    intro i
    change SecondCountableTopology (Metric.ball (0 : E) (ρ / 8))
    infer_instance
  exact TopCat.GlueData.secondCountableTopology D

def IntrinsicBallChart.bufferedTransitionGlueBasepoint :
    (IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued :=
  (IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι
    (ULift.up 0) ⟨0, Metric.mem_ball_self (by positivity)⟩

theorem IntrinsicBallChart.bufferedTransitionGlueBasepoint_mem_range :
    IntrinsicBallChart.bufferedTransitionGlueBasepoint g hEnorm x hρ c near hclass J hcont hconv ∈
      Set.range ((IntrinsicBallChart.finiteBufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι (ULift.up 0)) :=
  ⟨⟨0, Metric.mem_ball_self (by positivity)⟩, rfl⟩

include hρ in
theorem IntrinsicBallChart.pointed_intrinsic_chart_zero
    (p : ∀ k, M k) (hbase : ∀ k, x 0 k = p k) (k : ℕ) :
    (c 0 k).hom 0 = p k := by
  calc
    (c 0 k).hom 0 = x 0 k := ((c 0 k).toNormalBallChart (g k) (hEnorm k) (x 0 k) hρ).map_zero
    _ = p k := hbase k

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Quotient/Topology.lean ======
