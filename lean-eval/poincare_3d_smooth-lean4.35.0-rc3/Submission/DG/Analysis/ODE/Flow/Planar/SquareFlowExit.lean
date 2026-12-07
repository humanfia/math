-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantHalfSpaceFlow.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarFlowBox.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/TrappedPlanarOrbit.lean, DifferentialGeometry/Topology/Flow/ForwardInvariant.lean, DifferentialGeometry/Topology/Flow/ReturnBoundary.lean, DifferentialGeometry/Topology/Flow/ReturnArc.lean, DifferentialGeometry/Topology/PlanarJordan/ArcAndSegment.lean, DifferentialGeometry/Topology/PlanarJordan/ReturnDisk.lean, DifferentialGeometry/Topology/Flow/FirstReturn.lean, DifferentialGeometry/Topology/PlanarJordan/InvariantDisk.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/NonvanishingPlanarFlow.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarTransverseNonreturn.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarEscape.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowExit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Add
import Submission.DG.Analysis.ODE.Flow.GlobalSliceSmoothness
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Dynamics.Flow
import Submission.DG.Analysis.ODE.Flow.Planar.SmoothGlobalFlow
import Submission.DG.Analysis.Calculus.Inverse.TransverseImmersion
import Submission.DG.Topology.Flow.TransverseReturns
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.External.Schoenflies.Concatenate
import Submission.DG.External.Schoenflies.Polygonal
import Submission.DG.Topology.PlanarJordan.Regions
import Submission.DG.Topology.PlanarJordan.ClosedInterior
import Submission.DG.Topology.PlanarJordan.LocalSides
import Mathlib.Topology.Order.Compact
import Submission.DG.Topology.PlanarJordan.PeriodicOrbit
import Submission.DG.Analysis.ODE.Flow.Planar.InvariantDiskFlow
import Submission.DG.Analysis.ODE.Flow.Planar.ConstantHyperplaneFlow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantHalfSpaceFlow.lean ======
section


noncomputable section
open Set Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem integralCurve_eq_translation_in_constant_halfSpace
    {v : E → E} (hv : ContDiff ℝ ∞ v) (ℓ : E →L[ℝ] ℝ) (c : E) {b : ℝ}
    (hc : 0 ≤ ℓ c) (hfixed : ∀ x, b ≤ ℓ x → v x = c)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t)
    {t : ℝ} (ht : b ≤ ℓ (γ t)) {s : ℝ} (hs : 0 ≤ s) :
    γ (t + s) = γ t + s • c := by
  let η : ℝ → E := fun r ↦ γ t + r • c
  have hηmem (r : ℝ) (hr : 0 ≤ r) : b ≤ ℓ (η r) := by
    have he : ℓ (η r) = ℓ (γ t) + r * ℓ c := by simp [η]
    rw [he]
    exact ht.trans (le_add_of_nonneg_right (mul_nonneg hr hc))
  have hηd (r : ℝ) (hr : 0 ≤ r) : HasDerivAt η (v (η r)) r := by
    rw [hfixed _ (hηmem r hr)]
    simpa only [η, one_smul, id_eq] using ((hasDerivAt_id r).smul_const c).const_add (γ t)
  have hshift (r : ℝ) : HasDerivAt (fun r ↦ γ (t + r)) (v (γ (t + r))) r := by
    simpa only [one_smul, zero_add, Pi.add_apply, id_eq, Function.comp_def] using
      (hγ (t + r)).scomp r ((hasDerivAt_const r t).add (hasDerivAt_id r))
  have he := DifferentialGeometry.Analysis.ODE.Flow.orbit_unique_Icc hv
    (a := 0) (b := s) (fun r _ ↦ (hshift r).hasDerivWithinAt)
    (fun r hr ↦ (hηd r hr.1).hasDerivWithinAt) (by simp [η])
  exact he ⟨hs, le_rfl⟩

theorem eq_of_integralCurve_constant_halfSpace_crossings
    {v : E → E} (hv : ContDiff ℝ ∞ v) (ℓ : E →L[ℝ] ℝ) (c : E) {b : ℝ}
    (hc : 0 < ℓ c) (hfixed : ∀ x, b ≤ ℓ x → v x = c)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t)
    {s t : ℝ} (hs : ℓ (γ s) = b) (ht : ℓ (γ t) = b) : s = t := by
  have hle (s t : ℝ) (hs : ℓ (γ s) = b) (ht : ℓ (γ t) = b) (hst : s ≤ t) : s = t := by
    have he := integralCurve_eq_translation_in_constant_halfSpace hv ℓ c hc.le hfixed hγ
      hs.ge (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at he
    have hlevel := congrArg ℓ he
    simp only [map_add, map_smul, smul_eq_mul, hs, ht] at hlevel
    have hz : (t - s) * ℓ c = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc.ne')).symm
  rcases le_total s t with hst | hts
  · exact hle s t hs ht hst
  · exact (hle t s ht hs hts).symm

theorem pos_of_integralCurve_constant_halfSpace_crossing
    {v : E → E} (hv : ContDiff ℝ ∞ v) (ℓ : E →L[ℝ] ℝ) (c : E) {b : ℝ}
    (hc : 0 ≤ ℓ c) (hfixed : ∀ x, b ≤ ℓ x → v x = c)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t)
    (hzero : ℓ (γ 0) < b) {t : ℝ} (ht : ℓ (γ t) = b) : 0 < t := by
  by_contra h
  have hn : 0 ≤ -t := neg_nonneg.mpr (not_lt.mp h)
  have he := integralCurve_eq_translation_in_constant_halfSpace hv ℓ c hc hfixed hγ ht.ge hn
  rw [add_neg_cancel] at he
  have hlevel := congrArg ℓ he
  simp only [map_add, map_smul, smul_eq_mul, ht] at hlevel
  have : 0 ≤ -t * ℓ c := mul_nonneg hn hc
  linarith

theorem le_of_integralCurve_constant_incoming_halfSpace
    {v : E → E} (hv : ContDiff ℝ ∞ v) (ℓ : E →L[ℝ] ℝ) (c : E) {b : ℝ}
    (hc : 0 ≤ ℓ c) (hfixed : ∀ x, ℓ x ≤ b → v x = c)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t)
    (hzero : b ≤ ℓ (γ 0)) {t : ℝ} (ht : 0 ≤ t) : b ≤ ℓ (γ t) := by
  by_contra h
  have hlt : ℓ (γ t) < b := lt_of_not_ge h
  let η : ℝ → E := fun s ↦ γ (-s)
  have hη (s : ℝ) : HasDerivAt η (-v (η s)) s := by
    simpa only [η, Function.comp_def, neg_one_smul] using
      (hγ (-s)).scomp s (hasDerivAt_neg s)
  have hfixed' (x : E) (hx : -b ≤ (-ℓ) x) : -v x = -c := by
    rw [hfixed x (by simpa only [neg_apply, neg_le_neg_iff] using hx)]
  have he := integralCurve_eq_translation_in_constant_halfSpace hv.neg (-ℓ) (-c)
    (b := -b) (by simpa only [map_neg, neg_apply, neg_neg] using hc)
    hfixed' hη (t := -t)
    (by simpa only [η, neg_neg, neg_apply, neg_le_neg_iff] using hlt.le) ht
  have he0 : γ 0 = γ t + t • (-c) := by
    simpa only [η, neg_add_cancel, neg_neg, neg_zero] using he
  have hlevel := congrArg ℓ he0
  simp only [map_add, map_smul, map_neg, smul_eq_mul, mul_neg] at hlevel
  linarith [mul_nonneg ht hc]

theorem eq_of_integralCurve_constant_incoming_halfSpace_crossings
    {v : E → E} (hv : ContDiff ℝ ∞ v) (ℓ : E →L[ℝ] ℝ) (c : E) {b : ℝ}
    (hc : 0 < ℓ c) (hfixed : ∀ x, ℓ x ≤ b → v x = c)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t)
    {s t : ℝ} (hs : ℓ (γ s) = b) (ht : ℓ (γ t) = b) : s = t := by
  let η : ℝ → E := fun r ↦ γ (-r)
  have hη (r : ℝ) : HasDerivAt η (-v (η r)) r := by
    simpa only [η, Function.comp_def, neg_one_smul] using
      (hγ (-r)).scomp r (hasDerivAt_neg r)
  have hfixed' (x : E) (hx : -b ≤ (-ℓ) x) : -v x = -c := by
    rw [hfixed x (by simpa only [neg_apply, neg_le_neg_iff] using hx)]
  have he := eq_of_integralCurve_constant_halfSpace_crossings hv.neg (-ℓ) (-c)
    (b := -b) (by simpa only [map_neg, neg_apply, neg_neg] using hc) hfixed' hη
    (s := -s) (t := -t)
    (by simpa only [η, neg_neg, neg_apply, neg_inj] using hs)
    (by simpa only [η, neg_neg, neg_apply, neg_inj] using ht)
  exact neg_injective he

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantHalfSpaceFlow.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarFlowBox.lean ======
section


noncomputable section
open Set Metric
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_smooth_planar_flowBox
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ φ s x) (v (φ t x)) t)
    {x : ℂ} (hx : v x ≠ 0) :
    ∃ ε > 0, ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ p, e p = φ p.2 (x + p.1 • (Complex.I * v x)) := by
  let w := Complex.I * v x
  have hw : w ≠ 0 := mul_ne_zero Complex.I_ne_zero hx
  let ι : ℝ → ℂ := fun u ↦ x + u • w
  have hι : ContDiff ℝ ∞ ι := by fun_prop
  have hιd : HasDerivAt ι w 0 := by
    change HasDerivAt (fun u : ℝ ↦ x + u • w) w 0
    convert ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x using 1 <;>
      first | rfl | simp only [one_smul]
  have hL : fderiv ℝ ι 0 = ContinuousLinearMap.toSpanSingleton ℝ w := hιd.hasFDerivAt.fderiv
  have hinj : Function.Injective (fderiv ℝ ι 0) := by
    rw [hL]
    exact smul_left_injective ℝ hw
  have htrans : v x ∉ range (fderiv ℝ ι 0) := by
    rw [hL]
    rintro ⟨a, ha⟩
    have he : (a : ℂ) * Complex.I = 1 := mul_right_cancel₀ hx (by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, w, Complex.real_smul,
        mul_assoc, one_mul] using ha)
    have hre := congrArg Complex.re he
    norm_num at hre
  have hflow : ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ φ q.2 q.1) :=
    contDiff_globalIntegralCurveFamily hv (fun y ↦ φ.map_zero_apply y) hderiv
  let f : ℝ × ℝ → ℂ := fun p ↦ φ p.2 (ι p.1)
  have hf : ContDiff ℝ ∞ f := hflow.comp ((hι.comp contDiff_fst).prodMk contDiff_snd)
  have htime : deriv (fun t ↦ f (0, t)) 0 = v x := by
    simpa only [f, ι, zero_smul, add_zero, φ.map_zero_apply] using (hderiv x 0).deriv
  obtain ⟨e, hzero, _, he, heinv, heq⟩ := exists_localInverse_of_transverse_family
    (ι := ι) hf.contDiffOn isOpen_univ (mem_univ _)
    (fun y _ ↦ φ.map_zero_apply (ι y)) hinj (by simp [Complex.finrank_real_complex])
    (by rwa [htime])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hzero)
  let R : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo (-ε) ε
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hsub : R ⊆ e.source := by
    intro p hp
    apply hball
    simpa only [R, mem_prod, mem_Ioo, mem_ball, Prod.dist_eq, Real.dist_eq,
      sub_zero, max_lt_iff, abs_lt] using hp
  let d := e.restrOpen R hR
  refine ⟨ε, hε, d, ?_, he.mono inter_subset_left, heinv.mono inter_subset_left, heq⟩
  change e.source ∩ R = R
  exact inter_eq_right.mpr hsub

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarFlowBox.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/TrappedPlanarOrbit.lean ======
section


open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_transverse_returns_of_frequent_visits
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ φ s x) (v (φ t x)) t)
    {K : Set ℂ} (hK : IsCompact K) (hnz : ∀ x ∈ K, v x ≠ 0)
    {z : ℂ} (hfreq : ∃ᶠ t in atTop, φ t z ∈ K) :
    ∃ x ∈ K, ∃ ε > 0, ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = φ p.2 (x + p.1 • (Complex.I * v x))) ∧
      ∀ T : ℝ, ∃ t ≥ T, ∃ u ∈ Ioo (-ε) ε,
        φ t z = x + u • (Complex.I * v x) := by
  obtain ⟨x, hx, hcluster⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  obtain ⟨ε, hε, e, hsource, he, heinv, heq⟩ :=
    exists_smooth_planar_flowBox φ hv hderiv (hnz x hx)
  have hzero : e (0, 0) = x := by
    rw [heq]
    simp only [zero_smul, add_zero, φ.map_zero_apply]
  have hxTarget : x ∈ e.target := hzero ▸ e.map_source (by
    rw [hsource]
    exact ⟨⟨neg_neg_of_pos hε, hε⟩, ⟨neg_neg_of_pos hε, hε⟩⟩)
  have hvisits : ∀ T : ℝ, ∃ t ≥ T, φ t z ∈ e.target :=
    frequently_atTop.mp (mapClusterPt_iff_frequently.mp hcluster e.target
      (e.open_target.mem_nhds hxTarget))
  exact ⟨x, hx, ε, hε, e, hsource, he, heinv, heq,
    DifferentialGeometry.Topology.Flow.exists_transverse_hit_after φ e hsource heq hvisits⟩

theorem exists_transverse_returns_of_trapped_orbit
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ φ s x) (v (φ t x)) t)
    {K : Set ℂ} (hK : IsCompact K) (hnz : ∀ x ∈ K, v x ≠ 0)
    {z : ℂ} (hstay : ∀ t ≥ 0, φ t z ∈ K) :
    ∃ x ∈ K, ∃ ε > 0, ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = φ p.2 (x + p.1 • (Complex.I * v x))) ∧
      ∀ T : ℝ, ∃ t ≥ T, ∃ u ∈ Ioo (-ε) ε,
        φ t z = x + u • (Complex.I * v x) := by
  exact exists_transverse_returns_of_frequent_visits φ hv hderiv hK hnz
    (((eventually_ge_atTop (0 : ℝ)).mono (fun t ht ↦ hstay t ht)).frequently)

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/TrappedPlanarOrbit.lean ======

-- ====== begin DifferentialGeometry/Topology/Flow/ForwardInvariant.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.Flow

theorem isForwardInvariant_of_frontier
    {X : Type*} [TopologicalSpace X] (φ : _root_.Flow ℝ X)
    {K : Set X} (hK : IsClosed K)
    (hboundary : ∀ x ∈ frontier K, ∃ ε > 0, ∀ t ∈ Icc 0 ε, φ t x ∈ K) :
    IsForwardInvariant φ K := by
  have hlocal (x : X) (hx : x ∈ K) :
      ∃ ε > 0, ∀ t ∈ Icc 0 ε, φ t x ∈ K := by
    by_cases hfr : x ∈ frontier K
    · exact hboundary x hfr
    have hi : x ∈ interior K := (mem_interior_iff_notMem_frontier hx).mpr hfr
    have hnear : (fun t ↦ φ t x) ⁻¹' K ∈ nhds (0 : ℝ) :=
      (φ.continuous continuous_id continuous_const).continuousAt.preimage_mem_nhds
        (by simpa only [id_eq, φ.map_zero_apply] using mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨ε / 2, half_pos hε, fun t ht ↦ hball ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  intro t ht x hx
  let S : Set ℝ := {s | φ s x ∈ K}
  have hS : IsClosed S := hK.preimage (φ.continuous continuous_id continuous_const)
  apply (hS.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt
    (a := 0) (b := t) (by simpa only [S, mem_ofPred_eq, φ.map_zero_apply] using hx) ht
  intro s hs
  obtain ⟨ε, hε, hstay⟩ := hlocal (φ s x) hs.1
  let δ := min ε (t - s) / 2
  have hδ : 0 < δ := half_pos (lt_min hε (sub_pos.mpr hs.2.2))
  have hδε : δ ≤ ε := by dsimp [δ]; linarith [min_le_left ε (t - s)]
  have hδt : δ ≤ t - s := by dsimp [δ]; linarith [min_le_right ε (t - s), hs.2.2]
  refine ⟨δ + s, ?_, by linarith, by linarith⟩
  change φ (δ + s) x ∈ K
  rw [φ.map_add]
  exact hstay δ ⟨hδ.le, hδε⟩

end DifferentialGeometry.Topology.Flow
end
-- ====== end DifferentialGeometry/Topology/Flow/ForwardInvariant.lean ======

-- ====== begin DifferentialGeometry/Topology/Flow/ReturnBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.Flow

theorem isForwardInvariant_of_returnArc_and_side
    {X : Type*} [TopologicalSpace X] (φ : _root_.Flow ℝ X)
    {σ : ℝ → X} (hσ : Continuous σ) {U : Set X} {a b T ε : ℝ}
    (hab : a ≠ b) (hε : 0 < ε) (hreturn : φ T (σ a) = σ b)
    (hfrontier : frontier U = (fun t ↦ φ t (σ a)) '' Icc 0 T ∪ σ '' uIcc a b)
    (hside : ∀ u ∈ uIoo a b, ∀ t ∈ Ioo 0 ε, φ t (σ u) ∈ U) :
    IsForwardInvariant φ (closure U) := by
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ φ p.2 (σ p.1))
      (uIoo a b ×ˢ Ioo 0 ε) U := fun p hp ↦ hside p.1 hp.1 p.2 hp.2
  have hclosed := hmaps.closure (φ.continuous continuous_snd (hσ.comp continuous_fst))
  rw [closure_prod_eq, closure_uIoo hab, closure_Ioo hε.ne] at hclosed
  have hchord (u : ℝ) (hu : u ∈ uIcc a b) :
      ∀ t ∈ Icc 0 ε, φ t (σ u) ∈ closure U :=
    fun t ht ↦ hclosed (show (u, t) ∈ uIcc a b ×ˢ Icc 0 ε from ⟨hu, ht⟩)
  apply isForwardInvariant_of_frontier φ isClosed_closure
  intro x hx
  have hxfr := frontier_closure_subset hx
  rw [hfrontier] at hxfr
  rcases hxfr with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
  · rcases lt_or_eq_of_le hs.2 with hsT | rfl
    · refine ⟨T - s, sub_pos.mpr hsT, fun t ht ↦ ?_⟩
      rw [← φ.map_add]
      apply frontier_subset_closure
      rw [hfrontier]
      exact Or.inl ⟨t + s, ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩, rfl⟩
    · refine ⟨ε, hε, fun t ht ↦ ?_⟩
      simpa only [hreturn] using hchord b right_mem_uIcc t ht
  · exact ⟨ε, hε, hchord u hu⟩

end DifferentialGeometry.Topology.Flow
end
-- ====== end DifferentialGeometry/Topology/Flow/ReturnBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/Flow/ReturnArc.lean ======
section


open Set

namespace DifferentialGeometry.Topology.Flow

theorem disjoint_returnArc_flowBox_strip
    {X : Type*} [TopologicalSpace X] (φ : _root_.Flow ℝ X)
    {σ : ℝ → X} {ε a b T : ℝ} (e : OpenPartialHomeomorph (ℝ × ℝ) X)
    (hsource : e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (he : ∀ p, e p = φ p.2 (σ p.1))
    (ha : a ∈ Ioo (-ε) ε) (hb : b ∈ Ioo (-ε) ε)
    (hreturn : φ T (σ a) = σ b)
    (havoid : ∀ t ∈ Ioo 0 T, φ t (σ a) ∉ σ '' uIcc a b) :
    Disjoint (e '' (Ioo (min a b) (max a b) ×ˢ Ioo (-ε) ε))
      ((fun t ↦ φ t (σ a)) '' Icc 0 T) := by
  apply disjoint_left.mpr
  rintro z ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩ ⟨t, ht, hte⟩
  change φ t (σ a) = e (u, r) at hte
  have huε : u ∈ Ioo (-ε) ε :=
    ⟨(lt_min ha.1 hb.1).trans hu.1, hu.2.trans (max_lt ha.2 hb.2)⟩
  have hua : u ≠ a := by
    rcases le_total a b with hab | hba
    · exact (show a < u by simpa only [min_eq_left hab] using hu.1).ne'
    · exact (show u < a by simpa only [max_eq_left hba] using hu.2).ne
  have hub : u ≠ b := by
    rcases le_total a b with hab | hba
    · exact (show u < b by simpa only [max_eq_right hab] using hu.2).ne
    · exact (show b < u by simpa only [min_eq_right hba] using hu.1).ne'
  have hpair {v s : ℝ} (hv : v ∈ Ioo (-ε) ε) (hs : s ∈ Ioo (-ε) ε) :
      (v, s) ∈ e.source := by rw [hsource]; exact ⟨hv, hs⟩
  have hε : 0 < ε := by linarith [ha.1, ha.2]
  have hhit : φ (t - r) (σ a) = σ u := by
    calc
      φ (t - r) (σ a) = φ (-r) (φ t (σ a)) := by
        rw [← φ.map_add]; congr 1; ring
      _ = φ (-r) (φ r (σ u)) := by rw [hte, he]
      _ = σ u := by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  by_cases hleft : t - r ≤ 0
  · have htε : t ∈ Ioo (-ε) ε := by constructor <;> linarith [ht.1, hr.2]
    have hp := e.injOn (hpair ha htε) (hpair huε hr)
      ((he (a, t)).trans hte)
    exact hua (congrArg Prod.fst hp).symm
  by_cases hright : T ≤ t - r
  · have htε : t - T ∈ Ioo (-ε) ε := by
      constructor <;> linarith [ht.2, hr.1]
    have hbe : e (b, t - T) = e (u, r) := by
      rw [he, ← hreturn, ← φ.map_add, sub_add_cancel]
      exact hte
    have hp := e.injOn (hpair hb htε) (hpair huε hr) hbe
    exact hub (congrArg Prod.fst hp).symm
  apply havoid (t - r) ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩
  exact ⟨u, ⟨hu.1.le, hu.2.le⟩, hhit.symm⟩

end DifferentialGeometry.Topology.Flow
end
-- ====== end DifferentialGeometry/Topology/Flow/ReturnArc.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcAndSegment.lean ======
section


noncomputable section
open Set

namespace DifferentialGeometry.Topology.PlanarJordan

theorem exists_simple_closed_curve_of_arc_and_segment
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b))
    (havoid : ∀ t ∈ Ioo a b, γ t ∉ segment ℝ (γ a) (γ b)) :
    ∃ α : ℝ → ℂ, ContinuousOn α (Icc 0 1) ∧ α 0 = α 1 ∧
      InjOn α (Ico 0 1) ∧ α '' Icc 0 1 = γ '' Icc a b ∪ segment ℝ (γ a) (γ b) := by
  let l := Complex.orthonormalBasisOneI.repr
  let ρ : ℝ → ℝ := fun t ↦ a + (b - a) * t
  have hρ : MapsTo ρ (Icc 0 1) (Icc a b) := by
    intro t ht
    constructor <;> dsimp [ρ] <;> nlinarith [ht.1, ht.2]
  have hρimage : ρ '' Icc 0 1 = Icc a b := by
    apply Subset.antisymm hρ.image_subset
    intro t ht
    refine ⟨(t - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩, ?_⟩
    dsimp [ρ]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  let δ : ℝ → Schoenflies.Plane := fun t ↦ l (γ (ρ t))
  have hδ : ContinuousOn δ (Icc 0 1) :=
    l.continuous.comp_continuousOn (hγ.comp (by fun_prop) hρ)
  have hδinj : InjOn δ (Icc 0 1) := by
    intro s hs t ht he
    have hp := hinj (hρ hs) (hρ ht) (l.injective he)
    dsimp [ρ] at hp
    nlinarith [hab]
  have hδimage : δ '' Icc 0 1 = l '' (γ '' Icc a b) := by
    rw [← hρimage, image_image, image_image]
  have hend : γ a ≠ γ b := fun h ↦ hab.ne (hinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h)
  have hA : Schoenflies.IsArcBetween (δ '' Icc 0 1) (l (γ a)) (l (γ b)) :=
    ⟨δ, hδ, hδinj, rfl, by simp [δ, ρ], by simp [δ, ρ]⟩
  have hB := Schoenflies.isArcBetween_segment (l.injective.ne hend.symm)
  have hseg : l '' segment ℝ (γ a) (γ b) = segment ℝ (l (γ b)) (l (γ a)) := by
    rw [show l '' segment ℝ (γ a) (γ b) = segment ℝ (l (γ a)) (l (γ b)) from
      image_segment ℝ l.toContinuousLinearEquiv.toLinearEquiv.toLinearMap.toAffineMap _ _]
    exact segment_symm _ _ _
  have hmeet : ∀ z ∈ δ '' Icc 0 1,
      z ∈ segment ℝ (l (γ b)) (l (γ a)) → z = l (γ a) ∨ z = l (γ b) := by
    rintro z ⟨t, ht, rfl⟩ hz
    by_cases ha : ρ t = a
    · exact Or.inl (by simp only [δ, ha])
    by_cases hb : ρ t = b
    · exact Or.inr (by simp only [δ, hb])
    have ht' : ρ t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne (hρ ht).1 (Ne.symm ha), lt_of_le_of_ne (hρ ht).2 hb⟩
    exfalso
    apply havoid (ρ t) ht'
    rw [← hseg] at hz
    obtain ⟨q, hq, heq⟩ := hz
    exact l.injective heq ▸ hq
  obtain ⟨β, hβ, hβimage⟩ := Schoenflies.IsJordanCurve.of_two_arcs hA hB hmeet
  refine ⟨fun t ↦ l.symm (β t), l.symm.continuous.comp_continuousOn hβ.continuousOn,
    congrArg l.symm hβ.closes, fun _ hs _ ht he ↦ hβ.injOn hs ht (l.symm.injective he), ?_⟩
  rw [← image_image l.symm β (Icc 0 1), hβimage, image_union, hδimage,
    ← hseg]
  simp only [image_image, l.symm_apply_apply, image_id']

end DifferentialGeometry.Topology.PlanarJordan
end
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcAndSegment.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ReturnDisk.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan

theorem exists_trapped_disk_of_transverse_return
    (φ : _root_.Flow ℝ ℂ) (σ : ℝ →ᵃ[ℝ] ℂ) {ε a b T : ℝ}
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ)
    (hsource : e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (he : ∀ p, e p = φ p.2 (σ p.1))
    (ha : a ∈ Ioo (-ε) ε) (hb : b ∈ Ioo (-ε) ε) (hT : 0 < T)
    (hreturn : φ T (σ a) = σ b)
    (hinj : InjOn (fun t ↦ φ t (σ a)) (Icc 0 T))
    (havoid : ∀ t ∈ Ioo 0 T, φ t (σ a) ∉ σ '' uIcc a b) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧
      frontier U = (fun t ↦ φ t (σ a)) '' Icc 0 T ∪ segment ℝ (σ a) (σ b) ∧
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ closure U) ∧
      (IsForwardInvariant φ (closure U) ∨ IsForwardInvariant φ.reverse (closure U)) := by
  have hab : a ≠ b := by
    intro hab
    apply hT.ne
    apply hinj ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
    simpa only [φ.map_zero_apply, hab] using hreturn.symm
  have hε : 0 < ε := by linarith [ha.1, ha.2]
  have hσ : Continuous σ := σ.continuous_of_finiteDimensional
  have hseg : σ '' uIcc a b = segment ℝ (σ a) (σ b) := by
    rw [← segment_eq_uIcc]
    exact image_segment ℝ σ a b
  obtain ⟨α, hα, hclose, hsimple, himage⟩ :=
    exists_simple_closed_curve_of_arc_and_segment (γ := fun t ↦ φ t (σ a)) hT
      (φ.continuous continuous_id continuous_const).continuousOn hinj (by
        simpa only [φ.map_zero_apply, hreturn, ← hseg] using havoid)
  simp only [φ.map_zero_apply, hreturn] at himage
  let C := (fun t ↦ φ t (σ a)) '' Icc 0 T ∪ σ '' uIcc a b
  have himageC : α '' Icc 0 1 = C := by rw [himage, ← hseg]
  obtain ⟨U, V, hU, hV, hconn, _, hUV, hcover, hfrU, hfrV, hcompact, _⟩ :=
    exists_regions_of_simple_closed_curve hα hclose hsimple
  have hdisk := nonempty_homeomorph_closedBall_closure
    hU hconn hcompact hα hclose hsimple hfrU
  rw [himageC] at hcover hfrU hfrV
  have hminmax : min a b < max a b := by
    rcases lt_or_gt_of_ne hab with hab | hba
    · simpa only [min_eq_left hab.le, max_eq_right hab.le] using hab
    · simpa only [min_eq_right hba.le, max_eq_left hba.le] using hba
  have hsmall {u : ℝ} (hu : u ∈ uIcc a b) : u ∈ Ioo (-ε) ε :=
    ⟨(lt_min ha.1 hb.1).trans_le hu.1, hu.2.trans_lt (max_lt ha.2 hb.2)⟩
  have hsrc : Ioo (min a b) (max a b) ×ˢ Ioo (-ε) ε ⊆ e.source := by
    intro p hp
    rw [hsource]
    exact ⟨hsmall ⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  have hdisj := DifferentialGeometry.Topology.Flow.disjoint_returnArc_flowBox_strip
    φ e hsource he ha hb hreturn havoid
  have hcurve (p : ℝ × ℝ) (hp : p ∈ Ioo (min a b) (max a b) ×ˢ Ioo (-ε) ε) :
      e p ∈ C ↔ p.2 = 0 := by
    constructor
    · rintro (harc | ⟨u, hu, heq⟩)
      · exact (disjoint_left.mp hdisj ⟨p, hp, rfl⟩ harc).elim
      · have hpu : (u, (0 : ℝ)) ∈ e.source := by
          rw [hsource]
          exact ⟨hsmall hu, neg_neg_of_pos hε, hε⟩
        have hequ : e p = e (u, 0) := by rw [he (u, 0), φ.map_zero_apply]; exact heq.symm
        exact congrArg Prod.snd (e.injOn (hsrc hp) hpu hequ)
    · intro hpzero
      apply Or.inr
      refine ⟨p.1, ⟨hp.1.1.le, hp.1.2.le⟩, ?_⟩
      rw [he, hpzero, φ.map_zero_apply]
  have hsides := flowBox_halves_in_opposite_regions hU hV hUV hcover hfrU hfrV
    e hminmax hε hsrc hcurve
  refine ⟨U, hU, hconn, ?_, hdisk, ?_⟩
  · simpa only [C, hseg] using hfrU
  rcases hsides with ⟨hpos, _⟩ | ⟨_, hneg⟩
  · apply Or.inl
    apply DifferentialGeometry.Topology.Flow.isForwardInvariant_of_returnArc_and_side
      φ hσ hab hε hreturn hfrU
    intro u hu t ht
    rw [← he (u, t)]
    exact hpos ⟨(u, t), ⟨hu, ht⟩, rfl⟩
  · apply Or.inr
    have hrev (t : ℝ) : φ.reverse t (σ b) = φ (T - t) (σ a) := by
      rw [φ.reverse_apply, ← hreturn, ← φ.map_add]
      congr 1
      ring
    have hrevreturn : φ.reverse T (σ b) = σ a := by
      rw [hrev, sub_self, φ.map_zero_apply]
    have hrevimage : (fun t ↦ φ.reverse t (σ b)) '' Icc 0 T =
        (fun t ↦ φ t (σ a)) '' Icc 0 T := by
      ext z
      constructor <;> rintro ⟨t, ht, rfl⟩
      · exact ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (hrev t).symm⟩
      · refine ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        simpa only [sub_sub_cancel] using hrev (T - t)
    apply DifferentialGeometry.Topology.Flow.isForwardInvariant_of_returnArc_and_side
      φ.reverse hσ hab.symm hε hrevreturn
      (by rw [hrevimage, uIcc_comm]; exact hfrU)
    intro u hu t ht
    rw [uIoo_comm] at hu
    rw [φ.reverse_apply, ← he (u, -t)]
    exact hneg ⟨(u, -t), ⟨hu, by constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ReturnDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/Flow/FirstReturn.lean ======
section


open Set

namespace DifferentialGeometry.Topology.Flow

private theorem first_return_to_closedSet
    {X : Type*} [TopologicalSpace X] {γ : ℝ → X} (hγ : Continuous γ)
    {K : Set X} (hK : IsClosed K) {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∀ t ∈ Ioo 0 δ, γ t ∉ K) (hreturn : ∃ t > 0, γ t ∈ K) :
    ∃ T > 0, γ T ∈ K ∧ ∀ t ∈ Ioo 0 T, γ t ∉ K := by
  obtain ⟨b, hb, hbK⟩ := hreturn
  have hδb : δ ≤ b := le_of_not_gt (fun h ↦ hshort b ⟨hb, h⟩ hbK)
  let S := Icc δ b ∩ γ ⁻¹' K
  have hS : IsCompact S := isCompact_Icc.inter_right (hK.preimage hγ)
  obtain ⟨T, hT, hmin⟩ := hS.exists_isLeast ⟨b, ⟨hδb, le_rfl⟩, hbK⟩
  refine ⟨T, hδ.trans_le hT.1.1, hT.2, fun t ht hmem ↦ ?_⟩
  by_cases htδ : t < δ
  · exact hshort t ⟨ht.1, htδ⟩ hmem
  have hle := hmin (show t ∈ S from ⟨⟨le_of_not_gt htδ, ht.2.le.trans hT.1.2⟩, hmem⟩)
  exact ht.2.not_ge hle

theorem exists_first_return_to_transverse_segment
    {X : Type*} [TopologicalSpace X] [T2Space X] (φ : _root_.Flow ℝ X)
    {σ : ℝ → X} {ε r a : ℝ} (e : OpenPartialHomeomorph (ℝ × ℝ) X)
    (hsource : e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (he : ∀ p, e p = φ p.2 (σ p.1))
    (hr : r < ε) (ha : a ∈ Icc (-r) r)
    (hreturn : ∃ t > 0, φ t (σ a) ∈ σ '' Icc (-r) r) :
    ∃ T > 0, φ T (σ a) ∈ σ '' Icc (-r) r ∧
      ∀ t ∈ Ioo 0 T, φ t (σ a) ∉ σ '' Icc (-r) r := by
  have hε : 0 < ε := by linarith [ha.1, ha.2]
  have hsmall {u : ℝ} (hu : u ∈ Icc (-r) r) : u ∈ Ioo (-ε) ε := by
    constructor <;> linarith [hu.1, hu.2]
  have hpair {u : ℝ} (hu : u ∈ Icc (-r) r) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
      (u, t) ∈ e.source := by rw [hsource]; exact ⟨hsmall hu, ht⟩
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hσ : ContinuousOn σ (Icc (-r) r) := by
    have hcont := e.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu ↦ hpair hu hzero)
    simpa only [Function.comp_def, id_eq, he, φ.map_zero_apply] using hcont
  have hclosed : IsClosed (σ '' Icc (-r) r) :=
    (isCompact_Icc.image_of_continuousOn hσ).isClosed
  apply first_return_to_closedSet (φ.continuous continuous_id continuous_const) hclosed hε
    (hreturn := hreturn)
  intro t ht hmem
  obtain ⟨b, hb, hbe⟩ := hmem
  have heq : e (a, t) = e (b, 0) := by
    rw [he, he, φ.map_zero_apply]
    exact hbe.symm
  have hp := e.injOn (hpair ha ⟨by linarith [ht.1], ht.2⟩) (hpair hb hzero) heq
  exact ht.1.ne' (congrArg Prod.snd hp)

end DifferentialGeometry.Topology.Flow
end
-- ====== end DifferentialGeometry/Topology/Flow/FirstReturn.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/InvariantDisk.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan

theorem exists_invariant_disk_of_periodic_orbit
    (φ : _root_.Flow ℝ ℂ) {x : ℂ}
    (hnon : ∃ s : ℝ, φ s x ≠ x) (hreturn : ∃ t > 0, φ t x = x) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ frontier U = φ.orbit x ∧
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ closure U) ∧ IsInvariant φ (closure U) := by
  obtain ⟨U, _, hU, _, hconn, _, _, _, hfrontier, _, hcompact, _, hinv, _⟩ :=
    exists_invariant_regions_of_periodic_orbit φ hnon hreturn
  obtain ⟨γ, hγ, hclose, hinj, himage⟩ :=
    DifferentialGeometry.Topology.Flow.exists_simple_closed_curve_of_periodic_orbit φ hnon hreturn
  refine ⟨U, hU, hconn, hfrontier,
    nonempty_homeomorph_closedBall_closure hU hconn hcompact hγ.continuousOn
      hclose hinj (hfrontier.trans himage.symm), ?_⟩
  intro t
  exact (hinv t).closure (φ.continuous continuous_const continuous_id)

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/InvariantDisk.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/NonvanishingPlanarFlow.lean ======
section


open Set

namespace DifferentialGeometry.Analysis

theorem injective_orbit_of_nonvanishing
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hnz : ∀ x, v x ≠ 0)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ φ s x) (v (φ t x)) t)
    (x : ℂ) : Function.Injective (fun t ↦ φ t x) := by
  have hnon : ∃ s : ℝ, φ s x ≠ x := by
    by_contra h
    push Not at h
    have hd : HasDerivAt (fun s ↦ φ s x) (v x) 0 := by
      simpa only [φ.map_zero_apply] using hderiv x 0
    rw [show (fun s ↦ φ s x) = (fun _ ↦ x) from funext h] at hd
    exact hnz x (hd.unique (hasDerivAt_const 0 x))
  have hno (t : ℝ) (ht : 0 < t) (hret : φ t x = x) : False := by
    obtain ⟨U, _, _, _, ⟨e⟩, hinv⟩ :=
      DifferentialGeometry.Topology.PlanarJordan.exists_invariant_disk_of_periodic_orbit
        φ hnon ⟨t, ht, hret⟩
    obtain ⟨y, _, hy⟩ := exists_zero_of_forward_invariant_disk e φ hv.continuousOn
      (fun {s} _ ↦ hinv s) (fun y _ s _ ↦ (hderiv y s).hasDerivWithinAt)
    exact hnz y hy
  have horder (s t : ℝ) (hst : s < t) (he : φ s x = φ t x) : False := by
    apply hno (t - s) (sub_pos.mpr hst)
    calc
      φ (t - s) x = φ (-s) (φ t x) := by rw [← φ.map_add]; congr 1; ring
      _ = φ (-s) (φ s x) := congrArg (φ (-s)) he.symm
      _ = x := by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  intro s t he
  rcases lt_trichotomy s t with h | h | h
  · exact (horder s t h he).elim
  · exact h
  · exact (horder t s h he.symm).elim

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/NonvanishingPlanarFlow.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarTransverseNonreturn.lean ======
section


open Set

namespace DifferentialGeometry.Analysis

theorem not_mem_transverse_segment_of_pos
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (σ : ℝ →ᵃ[ℝ] ℂ) {ε a t : ℝ} (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ)
    (hsource : e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (he : ∀ p, e p = φ p.2 (σ p.1)) (ha : a ∈ Ioo (-ε) ε) (ht : 0 < t) :
    φ t (σ a) ∉ σ '' Ioo (-ε) ε := by
  rintro ⟨b, hb, hbe⟩
  let r := max |a| |b|
  have hr : r < ε := max_lt (abs_lt.mpr ha) (abs_lt.mpr hb)
  have haK : a ∈ Icc (-r) r := abs_le.mp (le_max_left |a| |b|)
  have hbK : b ∈ Icc (-r) r := abs_le.mp (le_max_right |a| |b|)
  obtain ⟨T, hT, ⟨c, hc, hce⟩, havoid⟩ :=
    DifferentialGeometry.Topology.Flow.exists_first_return_to_transverse_segment φ e hsource he hr haK
      ⟨t, ht, b, hbK, hbe⟩
  have hcε : c ∈ Ioo (-ε) ε := by constructor <;> linarith [hc.1, hc.2]
  have havoid' (s : ℝ) (hs : s ∈ Ioo 0 T) : φ s (σ a) ∉ σ '' uIcc a c := by
    intro hm
    apply havoid s hs
    apply image_mono (t := Icc (-r) r) ?_ hm
    intro u hu
    exact ⟨(le_min haK.1 hc.1).trans hu.1, hu.2.trans (max_le haK.2 hc.2)⟩
  obtain ⟨U, _, _, _, ⟨d⟩, hforward | hbackward⟩ :=
    DifferentialGeometry.Topology.PlanarJordan.exists_trapped_disk_of_transverse_return
      φ σ e hsource he ha hcε hT hce.symm
      (injective_orbit_of_nonvanishing φ hv hnz hderiv (σ a)).injOn havoid'
  · obtain ⟨z, _, hz⟩ := exists_zero_of_forward_invariant_disk d φ hv.continuousOn
      hforward (fun z _ s _ ↦ (hderiv z s).hasDerivWithinAt)
    exact hnz z hz
  · have hrev (z : ℂ) (s : ℝ) :
        HasDerivAt (fun t ↦ φ.reverse t z) (-v (φ.reverse s z)) s := by
      simpa only [Function.comp_def, neg_one_smul, φ.reverse_apply] using
        (hderiv z (-s)).scomp s (hasDerivAt_neg s)
    obtain ⟨z, _, hz⟩ := exists_zero_of_forward_invariant_disk d φ.reverse
      (v := fun z ↦ -v z) hv.neg.continuousOn hbackward
      (fun z _ s _ ↦ (hrev z s).hasDerivWithinAt)
    exact hnz z (neg_eq_zero.mp hz)

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarTransverseNonreturn.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarEscape.lean ======
section


open Set Filter
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem eventually_not_mem_isCompact
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) :
    ∀ᶠ t in atTop, φ t z ∉ K := by
  by_contra h
  obtain ⟨x, _, ε, _, e, hsource, _, _, he, hreturns⟩ :=
    exists_transverse_returns_of_frequent_visits φ hv hderiv hK (fun x _ ↦ hnz x) h
  let σ : ℝ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℝ x +
    (LinearMap.toSpanSingleton ℝ ℂ (Complex.I * v x)).toAffineMap
  obtain ⟨s, _, a, ha, hsa⟩ := hreturns 0
  obtain ⟨t, ht, b, hb, htb⟩ := hreturns (s + 1)
  have hhit : φ (t - s) (σ a) = σ b := by
    change φ (t - s) (x + a • (Complex.I * v x)) = x + b • (Complex.I * v x)
    rw [← hsa, ← φ.map_add, sub_add_cancel]
    exact htb
  apply not_mem_transverse_segment_of_pos φ hv.continuous hnz hderiv σ e hsource he ha
    (by linarith : 0 < t - s)
  exact ⟨b, hb, hhit.symm⟩

theorem exists_time_ge_not_mem_isCompact
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) (T : ℝ) :
    ∃ t ≥ T, φ t z ∉ K :=
  frequently_atTop.mp (eventually_not_mem_isCompact φ hv hnz hderiv hK z).frequently T

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarEscape.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowExit.lean ======
section


open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_pos_rightEdge_crossing
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1)
    {z : ℂ} (hzre : z.re ∈ Ico 0 1) (hzim : z.im ∈ Icc 0 1) :
    ∃ t > 0, (φ t z).re = 1 := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hlo (w : ℂ) (hw : w.im = 0) : v w = 1 := hfixed w (Or.inr (Or.inr (Or.inl hw.le)))
  have hhi (w : ℂ) (hw : w.im = 1) : v w = 1 := hfixed w (Or.inr (Or.inr (Or.inr hw.ge)))
  have hboundary (b : ℝ) (hline : ∀ w : ℂ, w.im = b → v w = 1) (hb : z.im = b) :
      ∃ t > 0, (φ t z).re = 1 := by
    have he := integralCurve_eq_translation_on_constant_hyperplane hv1 Complex.imCLM
      (1 : ℂ) (by simp) hline (hderiv z) (t := 0)
      (by simpa only [φ.map_zero_apply, Complex.imCLM_apply] using hb) (1 - z.re)
    rw [φ.map_zero_apply] at he
    refine ⟨1 - z.re, sub_pos.mpr hzre.2, ?_⟩
    rw [he]
    simp [Complex.real_smul]
  rcases eq_or_lt_of_le hzim.1 with hzero | hzero
  · exact hboundary 0 hlo hzero.symm
  rcases lt_or_eq_of_le hzim.2 with hone | hone
  · have hstrip (t : ℝ) : 0 < (φ t z).im ∧ (φ t z).im < 1 := by
      have lower := lt_iff_of_integralCurve_constant_hyperplane
        hv1 (-Complex.imCLM) 1 (by simp) (b := 0)
        (fun w hw ↦ hlo w (by simpa using hw)) (hderiv z) t 0
      have upper := lt_iff_of_integralCurve_constant_hyperplane
        hv1 Complex.imCLM 1 (by simp) hhi (hderiv z) t 0
      exact ⟨by simpa only [φ.map_zero_apply, neg_apply, Complex.imCLM_apply, neg_lt_zero]
        using lower.mpr (by simpa using hzero),
        upper.mpr (by simpa only [φ.map_zero_apply, Complex.imCLM_apply] using hone)⟩
    obtain ⟨t, ht, hout⟩ := exists_time_ge_not_mem_isCompact φ hv hnz hderiv
      (isCompact_closedBall (0 : ℂ) 2) z 0
    have hleft : 0 ≤ (φ t z).re :=
      le_of_integralCurve_constant_incoming_halfSpace hv Complex.reCLM (1 : ℂ)
        (by simp) (fun w hw ↦ hfixed w (Or.inl hw)) (hderiv z)
        (by simpa only [φ.map_zero_apply, Complex.reCLM_apply] using hzre.1) ht
    have hright : 1 < (φ t z).re := by
      by_contra h
      apply hout
      rw [mem_closedBall, dist_zero_right]
      calc
        ‖φ t z‖ ≤ |(φ t z).re| + |(φ t z).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 := by
          rw [abs_of_nonneg hleft, abs_of_nonneg (hstrip t).1.le]
          linarith [(hstrip t).2, le_of_not_gt h]
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t
      (Complex.continuous_re.comp (φ.continuous continuous_id continuous_const))
      (show (1 : ℝ) ∈ Icc (φ 0 z).re (φ t z).re from
        ⟨by simpa only [φ.map_zero_apply] using hzre.2.le, hright.le⟩)
    refine ⟨s, pos_of_integralCurve_constant_halfSpace_crossing hv Complex.reCLM
      (1 : ℂ) (by simp) (fun w hw ↦ hfixed w (Or.inr (Or.inl hw)))
      (hderiv z) (by simpa only [φ.map_zero_apply, Complex.reCLM_apply] using hzre.2) hs, hs⟩
  · exact hboundary 1 hhi hone

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowExit.lean ======
