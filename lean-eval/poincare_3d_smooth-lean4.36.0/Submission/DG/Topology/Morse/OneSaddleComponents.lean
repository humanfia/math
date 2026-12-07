-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/MFDeriv/Affine.lean, DifferentialGeometry/Topology/Morse/Affine.lean, DifferentialGeometry/Topology/Morse/ExtremumChart.lean, DifferentialGeometry/Topology/Compactness/SublevelComponents.lean, DifferentialGeometry/Topology/Morse/ExtremumComponents.lean, DifferentialGeometry/Topology/Morse/SublevelComponents.lean, DifferentialGeometry/Topology/Morse/OneSaddleComponents.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Submission.DG.Topology.Morse.RelativePerturbationMorse
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.Morse.ExtremumIndex
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.LocallyPathConnected
import Submission.DG.Topology.Connected.ComponentIn
import Submission.DG.Topology.Morse.QuadraticComponent
import Submission.DG.Topology.Morse.RegularLevel.Components
import Submission.DG.Topology.Morse.CriticalExtrema
import Submission.DG.Topology.Morse.SurfaceEulerCharacteristic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/MFDeriv/Affine.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold
namespace DifferentialGeometry.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}


theorem mfderiv_const_sub_real {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (b : ℝ) :
    (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => b - f y) x) =
      -(show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x) := by
  change (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) ((fun _ : M => b) - f) x) = _
  erw [mfderiv_sub mdifferentiableAt_const hf,mfderiv_const,zero_sub]
  rfl

end DifferentialGeometry.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/MFDeriv/Affine.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/Affine.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Morse
namespace DifferentialGeometry.Morse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


private theorem fderiv_fderiv_const_sub (f : E → ℝ) (b : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => b - f y)) x = -fderiv ℝ (fderiv ℝ f) x := by
  have heq : fderiv ℝ (fun y => b - f y) = -fderiv ℝ f := funext fun y => fderiv_const_sub b
  rw [heq,fderiv_neg]

theorem chartHessianAt_const_sub (f : E → ℝ) (b : ℝ) (x : E) :
    chartHessianAt (fun y => b - f y) x = -chartHessianAt f x := by
  ext v
  change (fderiv ℝ (fderiv ℝ (fun y => b - f y)) x v) v =
    -((fderiv ℝ (fderiv ℝ f) x v) v)
  rw [fderiv_fderiv_const_sub]
  rfl

theorem chartHessianAt_neg (f : E → ℝ) (x : E) :
    chartHessianAt (fun y => -f y) x = -chartHessianAt f x := by
  simpa only [zero_sub] using chartHessianAt_const_sub f 0 x

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}


theorem isCriticalPointAt_const_sub_iff {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (b : ℝ) :
    IsCriticalPointAt I (fun y => b - f y) x ↔ IsCriticalPointAt I f x := by
  change (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => b - f y) x) = 0 ↔
    (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x) = 0
  rw [DifferentialGeometry.Manifold.mfderiv_const_sub_real hf b,neg_eq_zero]

variable [IsManifold I ∞ M]


theorem isNondegenerateCriticalPointAt_const_sub_iff {f : M → ℝ} {x : M}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hx : I.IsInteriorPoint x) (b : ℝ) :
    IsNondegenerateCriticalPointAt I (fun y => b - f y) x ↔
      IsNondegenerateCriticalPointAt I f x := by
  let c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  let g : E → ℝ := fun z => f (c.symm z)
  have hxc : x ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hx
  have hg : ContDiffAt ℝ 2 g (c x) :=
    (((hf.comp_contMDiffOn c.symm.contMDiffOn).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hxc))).contDiffAt).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hbg : ContDiffAt ℝ 2 (fun z => b - g z) (c x) := contDiffAt_const.sub hg
  change (IsCriticalPointAt I (fun y => b - f y) x ∧
      (QuadraticMap.associated (R := ℝ) (chartHessianAt (fun z => b - g z) (c x))).SeparatingLeft) ↔
    (IsCriticalPointAt I f x ∧
      (QuadraticMap.associated (R := ℝ) (chartHessianAt g (c x))).SeparatingLeft)
  rw [isCriticalPointAt_const_sub_iff (hf.mdifferentiableAt (by simp)) b,
    separatingLeft_chartHessianAt_iff hbg, separatingLeft_chartHessianAt_iff hg,
    fderiv_fderiv_const_sub]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun v w hvw => ?_⟩
    exact h (congrArg Neg.neg hvw)
  · rintro ⟨hc,h⟩
    refine ⟨hc,fun v w hvw => ?_⟩
    exact h (neg_injective hvw)

end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/Affine.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/ExtremumChart.lean ======
section


open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Morse

open Set CellAttachment

section

variable {n : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
  [IsManifold I ∞ M] {f : M → ℝ} {p : M}

private theorem exists_quadratic_chart_of_isLocalMin_model (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmin : IsLocalMin f p) :
    ∃ R : ℝ, 0 < R ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 R ∧ Φ 0 = p ∧
          ∀ y ∈ Φ.source, f (Φ y) = f p + ‖y‖ ^ 2 / 2 := by
  obtain ⟨R, hR, Φ, _, _, hΦ0, hsource, hnormal, _, _, R', hR', hΦ, hΦinv⟩ :=
    morse_lemma I f hf p 0 (Nat.zero_le n) hnd
      (minimum_morse_index_eq_zero hf hnd hmin)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let e := L.toHomeomorph.toOpenPartialHomeomorph.trans Φ
  let r := min R R'
  have hr : 0 < r := lt_min hR hR'
  have hLnorm (y : EuclideanSpace ℝ (Fin n)) : morseNorm n (L y) = ‖y‖ := rfl
  have hball (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Metric.ball 0 r) :
      morseNorm n (L y) < r := by simpa only [hLnorm, Metric.mem_ball, dist_zero_right] using hy
  have hsub : Metric.ball 0 r ⊆ e.source := by
    intro y hy
    exact ⟨mem_univ _, hsource (L y) ((hball y hy).le.trans (min_le_left _ _))⟩
  let e' := e.restrOpen (Metric.ball 0 r) Metric.isOpen_ball
  have he'S : e'.source = Metric.ball 0 r := inter_eq_right.mpr hsub
  have hLball : MapsTo L (Metric.ball 0 r) (Metric.ball 0 R') := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    exact (morseNorm_piNorm_le (L y)).trans_lt ((hball y hy).trans_le (min_le_right _ _))
  have hforward : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ e' e'.source := by
    rw [he'S]
    exact hΦ.comp L.contDiff.contMDiff.contMDiffOn hLball
  have hinvsub : e'.target ⊆ Φ '' Metric.ball 0 R' := by
    intro x hx
    have hy : e'.symm x ∈ Metric.ball 0 r := he'S ▸ e'.map_target hx
    exact ⟨L (e'.symm x), hLball hy, e'.right_inv hx⟩
  have hinverse : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e'.symm e'.target := by
    exact L.symm.contDiff.contMDiff.comp_contMDiffOn (hΦinv.mono hinvsub)
  refine ⟨r, hr, ⟨e'.toPartialEquiv, e'.open_source, e'.open_target, hforward, hinverse⟩,
    he'S, ?_, ?_⟩
  · change Φ (L 0) = p
    simpa only [map_zero] using hΦ0
  · intro y hy
    change f (Φ (L y)) = f p + ‖y‖ ^ 2 / 2
    have heq := hnormal (L y) ((hball y (he'S ▸ hy)).le.trans (min_le_left _ _))
    rw [morseNormalForm] at heq
    have hsum : (∑ j : Fin (n - 0), (L y (posIdx (Nat.zero_le n) j)) ^ 2) = ‖y‖ ^ 2 := by
      simpa [posIdx, L] using (EuclideanSpace.real_norm_sq_eq y).symm
    rw [hsum] at heq
    simpa [div_eq_mul_inv, mul_comm] using heq

end

theorem exists_quadratic_chart_of_isLocalMin
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmin : IsLocalMin f p) :
    ∃ R : ℝ, 0 < R ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M ∞,
        Φ.source = Metric.ball 0 R ∧ Φ 0 = p ∧
          ∀ y ∈ Φ.source, f (Φ y) = f p + ‖y‖ ^ 2 / 2 := by
  let n := Module.finrank ℝ E
  let L : E ≃L[ℝ] MorseModel n := ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel, n])
  let J := I.transContinuousLinearEquiv L
  have hfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ f :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left L).mpr hf
  have hndJ : IsNondegenerateCriticalPointAt J f p :=
    (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      I L hf BoundarylessManifold.isInteriorPoint).mpr hnd
  obtain ⟨R, hR, Φ, hsource, hΦ0, hnormal⟩ :=
    exists_quadratic_chart_of_isLocalMin_model hfJ hndJ hmin
  let χ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (EuclideanSpace ℝ (Fin n)) M ∞ := {
    toPartialEquiv := Φ.toPartialEquiv
    open_source := Φ.open_source
    open_target := Φ.open_target
    contMDiffOn_toFun :=
      (ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right L).mp Φ.contMDiffOn
    contMDiffOn_invFun :=
      (ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left L).mp Φ.symm.contMDiffOn }
  exact ⟨R, hR, χ, hsource, hΦ0, hnormal⟩

theorem exists_quadratic_chart_of_isLocalMax
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmax : IsLocalMax f p) :
    ∃ R : ℝ, 0 < R ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M ∞,
        Φ.source = Metric.ball 0 R ∧ Φ 0 = p ∧
          ∀ y ∈ Φ.source, f (Φ y) = f p - ‖y‖ ^ 2 / 2 := by
  have hnd' : IsNondegenerateCriticalPointAt I (fun x => -f x) p := by
    simpa only [zero_sub] using
      (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_const_sub_iff hf
        BoundarylessManifold.isInteriorPoint 0).mpr hnd
  obtain ⟨R, hR, Φ, hsource, hΦ0, hnormal⟩ :=
    exists_quadratic_chart_of_isLocalMin hf.neg hnd' hmax.neg
  refine ⟨R, hR, Φ, hsource, hΦ0, fun y hy => ?_⟩
  have h := hnormal y hy
  linarith

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/ExtremumChart.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/SublevelComponents.lean ======
section


open Set

variable {X α : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
  [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]

theorem Continuous.exists_isLocalMin_mem_connectedComponentIn_lt
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | f x ≤ a})
    {x : X} (hx : f x < a) :
    ∃ p ∈ connectedComponentIn {y | f y < a} x,
      IsMinOn f (closure (connectedComponentIn {y | f y < a} x)) p ∧ IsLocalMin f p := by
  let U := {y | f y < a}
  let C := connectedComponentIn U x
  have hU : IsOpen U := isOpen_lt hf continuous_const
  have hC : IsOpen C := hU.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hcompact : IsCompact (closure C) := ha.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => (show f y < a from connectedComponentIn_subset U x hy).le)
      (isClosed_le hf continuous_const))
  have hboundary (y : X) (hy : y ∈ closure C \ C) : f x < f y := by
    have hynot : ¬ f y < a := by
      intro hyU
      exact hy.2 ((closure_connectedComponentIn_inter U x).subset ⟨hy.1, hyU⟩)
    exact hx.trans_le (le_of_not_gt hynot)
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn_mem_subset hf.continuousOn
    (subset_closure hxC) hboundary
  exact ⟨p, hp, hmin, hmin.isLocalMin (Filter.mem_of_superset (hC.mem_nhds hp) subset_closure)⟩

theorem Continuous.isPreconnected_lt_of_subsingleton_localMin
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | f x ≤ a})
    (hmin : {p | f p < a ∧ IsLocalMin f p}.Subsingleton) :
    IsPreconnected {x | f x < a} := by
  by_cases hne : ({x | f x < a} : Set X).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp, _, hpmin⟩ := hf.exists_isLocalMin_mem_connectedComponentIn_lt ha hx
    have hpeq : connectedComponentIn {y | f y < a} x = {y | f y < a} := by
      apply Subset.antisymm (connectedComponentIn_subset _ _)
      intro y hy
      obtain ⟨q, hq, _, hqmin⟩ := hf.exists_isLocalMin_mem_connectedComponentIn_lt ha hy
      have hqp : q = p := hmin ⟨connectedComponentIn_subset {z | f z < a} y hq, hqmin⟩
        ⟨connectedComponentIn_subset {z | f z < a} x hp, hpmin⟩
      rw [hqp] at hq
      have heq := (connectedComponentIn_eq hp).trans ((connectedComponentIn_eq hq).symm)
      rw [heq]
      exact mem_connectedComponentIn hy
    rw [← hpeq]
    exact isPreconnected_connectedComponentIn
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

theorem Continuous.exists_isLocalMax_mem_connectedComponentIn_gt
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | a ≤ f x})
    {x : X} (hx : a < f x) :
    ∃ p ∈ connectedComponentIn {y | a < f y} x,
      IsMaxOn f (closure (connectedComponentIn {y | a < f y} x)) p ∧ IsLocalMax f p := by
  exact Continuous.exists_isLocalMin_mem_connectedComponentIn_lt (α := OrderDual α) hf ha hx

theorem Continuous.isPreconnected_gt_of_subsingleton_localMax
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | a ≤ f x})
    (hmax : {p | a < f p ∧ IsLocalMax f p}.Subsingleton) :
    IsPreconnected {x | a < f x} := by
  exact Continuous.isPreconnected_lt_of_subsingleton_localMin (α := OrderDual α) hf ha hmax

theorem Continuous.exists_embedding_connectedComponents_lt_localMin
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | f x ≤ a}) :
    ∃ ι : ConnectedComponents {x : X // f x < a} ↪ {p : X // f p < a ∧ IsLocalMin f p},
      ∀ C, ConnectedComponents.mk (⟨(ι C).val, (ι C).property.1⟩ : {x : X // f x < a}) = C := by
  classical
  have hex (C : ConnectedComponents {x : X // f x < a}) :
      ∃ p : {p : X // f p < a ∧ IsLocalMin f p},
        ConnectedComponents.mk (⟨p.val, p.property.1⟩ : {x : X // f x < a}) = C := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨p, hp, _, hmin⟩ := hf.exists_isLocalMin_mem_connectedComponentIn_lt ha x.property
    have hpU : f p < a := connectedComponentIn_subset {y | f y < a} x.val hp
    refine ⟨⟨p, hpU, hmin⟩, ?_⟩
    rw [connectedComponentIn_eq_image (F := {y | f y < a}) (x := x.val) x.property] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    have hqeq : q = (⟨p, hpU⟩ : {y : X // f y < a}) := Subtype.ext hqp
    rw [hqeq] at hq
    exact ConnectedComponents.coe_eq_coe'.mpr hq
  choose ι hι using hex
  refine ⟨⟨ι, ?_⟩, hι⟩
  intro C D hCD
  have hp : (⟨(ι C).val, (ι C).property.1⟩ : {x : X // f x < a}) =
      ⟨(ι D).val, (ι D).property.1⟩ :=
    Subtype.ext (congrArg (fun p : {p : X // f p < a ∧ IsLocalMin f p} => p.val) hCD)
  exact (hι C).symm.trans ((congrArg ConnectedComponents.mk hp).trans (hι D))

theorem Continuous.exists_lt_mem_connectedComponentIn_gt
    {X α : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderClosedTopology α]
    {f : X → α} (hf : Continuous f) {a : α} {x y : X}
    (hy : y ∈ connectedComponentIn {z | a < f z} x) :
    ∃ b : α, a < b ∧ y ∈ connectedComponentIn {z | b < f z} x := by
  have hx : x ∈ {z | a < f z} := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
  have hCopen : IsOpen (connectedComponentIn {z | a < f z} x) :=
    (isOpen_lt continuous_const hf).connectedComponentIn
  have hCpath : IsPathConnected (connectedComponentIn {z | a < f z} x) :=
    hCopen.isConnected_iff_isPathConnected.mp
      ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hCpath.joinedIn x (mem_connectedComponentIn hx) y hy
  obtain ⟨z, hz, hmin⟩ := (isCompact_range γ.continuous).exists_isMinOn
    (range_nonempty γ) hf.continuousOn
  have haz : a < f z := by
    obtain ⟨t, rfl⟩ := hz
    exact connectedComponentIn_subset {z | a < f z} x (hγ t)
  obtain ⟨b, hab, hbz⟩ := exists_between haz
  refine ⟨b, hab, ?_⟩
  have hsub : range γ ⊆ {z | b < f z} := fun z hz => hbz.trans_le (hmin hz)
  exact (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
    ⟨0, γ.source⟩ hsub ⟨1, γ.target⟩

theorem Continuous.exists_lt_mem_connectedComponentIn_lt
    {X α : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderClosedTopology α]
    {f : X → α} (hf : Continuous f) {a : α} {x y : X}
    (hy : y ∈ connectedComponentIn {z | f z < a} x) :
    ∃ b : α, b < a ∧ y ∈ connectedComponentIn {z | f z < b} x :=
  Continuous.exists_lt_mem_connectedComponentIn_gt (α := OrderDual α) hf hy
end
-- ====== end DifferentialGeometry/Topology/Compactness/SublevelComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/ExtremumComponents.lean ======
section


open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

theorem isMinOn_univ_of_isPreconnected_lt
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmin : IsLocalMin f p)
    (hconn : ∀ a, IsPreconnected {x | f x < a}) : IsMinOn f univ p := by
  obtain ⟨R, hR, χ, hsource, hχ0, hnormal⟩ :=
    exists_quadratic_chart_of_isLocalMin hf hnd hmin
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hclosed : closedBall 0 r ⊆ χ.source := by
    rw [hsource]
    exact closedBall_subset_ball (half_lt_self hR)
  have hcomp := χ.toOpenPartialHomeomorph.closedBall_image_eq_connectedComponentIn_sublevel
    hr.le (isCompact_closedBall 0 r) hclosed (by norm_num : (0 : ℝ) < 1)
    (f := f) (fun y hy => by
      change f (χ y) = f (χ 0) + 1 / 2 * ‖y‖ ^ 2
      rw [hχ0, hnormal y hy]
      ring)
  simp only [show χ.toOpenPartialHomeomorph 0 = p from hχ0] at hcomp
  have hp : p ∈ {x | f x < f p + 1 / 2 * r ^ 2} := by
    change f p < f p + 1 / 2 * r ^ 2
    nlinarith [sq_pos_of_pos hr]
  have hsub := (hconn (f p + 1 / 2 * r ^ 2)).subset_connectedComponentIn hp
    (show {x | f x < f p + 1 / 2 * r ^ 2} ⊆ f ⁻¹' Iic (f p + 1 / 2 * r ^ 2) from by
      intro x hx
      change f x ≤ f p + 1 / 2 * r ^ 2
      exact hx.le)
  intro x _
  by_contra hx
  have hxlt : f x < f p := lt_of_not_ge hx
  have hxmem := hsub (show x ∈ {x | f x < f p + 1 / 2 * r ^ 2} from hxlt.trans hp)
  rw [← hcomp] at hxmem
  obtain ⟨y, hy, rfl⟩ := hxmem
  change f (χ y) < f p at hxlt
  rw [hnormal y (hclosed hy)] at hxlt
  nlinarith [sq_nonneg ‖y‖]

theorem isMaxOn_univ_of_isPreconnected_gt
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmax : IsLocalMax f p)
    (hconn : ∀ a, IsPreconnected {x | a < f x}) : IsMaxOn f univ p := by
  have hnd' : IsNondegenerateCriticalPointAt I (fun x => -f x) p := by
    simpa only [zero_sub] using
      (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_const_sub_iff hf
        BoundarylessManifold.isInteriorPoint 0).mpr hnd
  have hconn' (a : ℝ) : IsPreconnected {x | -f x < a} := by
    convert hconn (-a) using 1
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  have hmin := isMinOn_univ_of_isPreconnected_lt hf.neg hnd' hmax.neg hconn'
  intro x hx
  exact neg_le_neg_iff.mp (show -f p ≤ -f x from hmin hx)

theorem isMaxOn_connectedComponentIn_superlevel_of_no_critical_values
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmax : IsLocalMax f p)
    {a : ℝ} (ha : a < f p) (hcompact : IsCompact (f ⁻¹' Icc a (f p)))
    (hregular : ∀ x, f x ∈ Ico a (f p) → ¬ IsCriticalPointAt I f x) :
    IsMaxOn f (connectedComponentIn {x | a ≤ f x} p) p := by
  obtain ⟨R, hR, χ, hsource, hχ0, hnormal⟩ := exists_quadratic_chart_of_isLocalMax hf hnd hmax
  obtain ⟨r, hr, hrsmall⟩ := exists_between (lt_min hR (Real.sqrt_pos.mpr (sub_pos.mpr ha)))
  have hrsq : r ^ 2 < f p - a := by
    have h := sq_lt_sq₀ hr.le (Real.sqrt_nonneg (f p - a)) |>.mpr
      (hrsmall.trans_le (min_le_right _ _))
    rwa [Real.sq_sqrt (sub_pos.mpr ha).le] at h
  let b := f p + (-1) / 2 * r ^ 2
  have hab : a < b := by dsimp [b]; nlinarith [sq_nonneg r]
  have hbp : b < f p := by dsimp [b]; nlinarith [sq_pos_of_pos hr]
  have hrsource : closedBall 0 r ⊆ χ.source := by
    rw [hsource]
    exact closedBall_subset_ball (hrsmall.trans_le (min_le_left _ _))
  have hcap := χ.toOpenPartialHomeomorph.closedBall_image_eq_connectedComponentIn_superlevel
    hr.le (isCompact_closedBall 0 r) hrsource (by norm_num : (-1 : ℝ) < 0)
    (f := f) (fun y hy => by
      change f (χ y) = f (χ 0) + (-1) / 2 * ‖y‖ ^ 2
      rw [hχ0, hnormal y hy]
      ring)
  simp only [show χ.toOpenPartialHomeomorph 0 = p from hχ0] at hcap
  change χ '' closedBall 0 r = connectedComponentIn {x | b ≤ f x} p at hcap
  obtain ⟨Φ, _, _, hcomponents, _⟩ := exists_diffeomorph_superlevel_components_of_no_critical_values
    hf hab.le (hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (fun _ hx => ⟨hx.1, hx.2.trans hbp.le⟩))
    (fun x hx => hregular x ⟨hx.1, hx.2.trans_lt hbp⟩)
  intro q hq
  by_contra hnot
  have hpq : f p < f q := lt_of_not_ge hnot
  have hpqcomp : connectedComponentIn {x | b ≤ f x} p =
      connectedComponentIn {x | b ≤ f x} q := by
    rw [← hcomponents p hbp.le, ← hcomponents q (hbp.trans hpq).le,
      connectedComponentIn_eq hq]
  have hqcap : q ∈ χ '' closedBall 0 r := by
    rw [hcap, hpqcomp]
    exact mem_connectedComponentIn (hbp.trans hpq).le
  obtain ⟨y, hy, rfl⟩ := hqcap
  rw [hnormal y (hrsource hy)] at hpq
  nlinarith [sq_nonneg ‖y‖]

theorem isMinOn_connectedComponentIn_sublevel_of_no_critical_values
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmin : IsLocalMin f p)
    {a : ℝ} (ha : f p < a) (hcompact : IsCompact (f ⁻¹' Icc (f p) a))
    (hregular : ∀ x, f x ∈ Ioc (f p) a → ¬ IsCriticalPointAt I f x) :
    IsMinOn f (connectedComponentIn {x | f x ≤ a} p) p := by
  have hnd' : IsNondegenerateCriticalPointAt I (fun x => -f x) p := by
    simpa only [zero_sub] using
      (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_const_sub_iff hf
        BoundarylessManifold.isInteriorPoint 0).mpr hnd
  have hcompact' : IsCompact ((fun x => -f x) ⁻¹' Icc (-a) (-f p)) := by
    convert hcompact using 1
    ext x
    change (-a ≤ -f x ∧ -f x ≤ -f p) ↔ (f p ≤ f x ∧ f x ≤ a)
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have hregular' (x : M) (hx : -f x ∈ Ico (-a) (-f p)) :
      ¬ IsCriticalPointAt I (fun x => -f x) x := by
    intro hc
    have hc' : IsCriticalPointAt I f x :=
      (DifferentialGeometry.Morse.isCriticalPointAt_const_sub_iff
        (hf.mdifferentiableAt (by simp)) 0).mp (by simpa only [zero_sub] using hc)
    exact hregular x ⟨by linarith [hx.2], by linarith [hx.1]⟩ hc'
  have hmax := isMaxOn_connectedComponentIn_superlevel_of_no_critical_values
    hf.neg hnd' hmin.neg (neg_lt_neg ha) hcompact' hregular'
  have hset : {x | -a ≤ -f x} = {x | f x ≤ a} := by
    ext x
    change -a ≤ -f x ↔ f x ≤ a
    exact neg_le_neg_iff
  rw [hset] at hmax
  intro x hx
  exact neg_le_neg_iff.mp (show -f x ≤ -f p from hmax hx)

theorem isMaxOn_connectedComponentIn_gt_of_no_critical_values
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmax : IsLocalMax f p)
    {a : ℝ} (hcompact : IsCompact (f ⁻¹' Icc a (f p)))
    (hregular : ∀ x, f x ∈ Ioo a (f p) → ¬ IsCriticalPointAt I f x) :
    IsMaxOn f (connectedComponentIn {x | a < f x} p) p := by
  let : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  intro q hq
  obtain ⟨b, hab, hqb⟩ := hf.continuous.exists_lt_mem_connectedComponentIn_gt hq
  have hbp : p ∈ {x : M | b < f x} := connectedComponentIn_nonempty_iff.mp ⟨q, hqb⟩
  have hcompact' : IsCompact (f ⁻¹' Icc b (f p)) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (fun _ hx => ⟨hab.le.trans hx.1, hx.2⟩)
  exact isMaxOn_connectedComponentIn_superlevel_of_no_critical_values hf hnd hmax hbp hcompact'
    (fun x hx => hregular x ⟨hab.trans_le hx.1, hx.2⟩)
    (connectedComponentIn_mono p (show {x : M | b < f x} ⊆ {x : M | b ≤ f x} from
      fun z hz => (show b < f z from hz).le) hqb)

theorem isMinOn_connectedComponentIn_lt_of_no_critical_values
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p) (hmin : IsLocalMin f p)
    {a : ℝ} (hcompact : IsCompact (f ⁻¹' Icc (f p) a))
    (hregular : ∀ x, f x ∈ Ioo (f p) a → ¬ IsCriticalPointAt I f x) :
    IsMinOn f (connectedComponentIn {x | f x < a} p) p := by
  have hnd' : IsNondegenerateCriticalPointAt I (fun x => -f x) p := by
    simpa only [zero_sub] using
      (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_const_sub_iff hf
        BoundarylessManifold.isInteriorPoint 0).mpr hnd
  have hcompact' : IsCompact ((fun x => -f x) ⁻¹' Icc (-a) (-f p)) := by
    convert hcompact using 1
    ext x
    change (-a ≤ -f x ∧ -f x ≤ -f p) ↔ (f p ≤ f x ∧ f x ≤ a)
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have hregular' (x : M) (hx : -f x ∈ Ioo (-a) (-f p)) :
      ¬ IsCriticalPointAt I (fun x => -f x) x := by
    intro hc
    have hc' : IsCriticalPointAt I f x :=
      (DifferentialGeometry.Morse.isCriticalPointAt_const_sub_iff
        (hf.mdifferentiableAt (by simp)) 0).mp (by simpa only [zero_sub] using hc)
    exact hregular x ⟨by linarith [hx.2], by linarith [hx.1]⟩ hc'
  have hmax := isMaxOn_connectedComponentIn_gt_of_no_critical_values
    hf.neg hnd' hmin.neg hcompact' hregular'
  have hset : {x | -a < -f x} = {x | f x < a} := by
    ext x
    change -a < -f x ↔ f x < a
    exact neg_lt_neg_iff
  rw [hset] at hmax
  intro x hx
  exact neg_le_neg_iff.mp (show -f x ≤ -f p from hmax hx)

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/ExtremumComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/SublevelComponents.lean ======
section


open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

theorem exists_index_zero_mem_connectedComponentIn_lt
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | f x ≤ a})
    (hnd : ∀ p, f p < a → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    {x : M} (hx : f x < a) :
    ∃ p ∈ connectedComponentIn {y | f y < a} x,
      IsLocalMin f p ∧ IsCriticalPointAt I f p ∧
        sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0 := by
  let : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨p, hp, _, hmin⟩ := hf.continuous.exists_isLocalMin_mem_connectedComponentIn_lt ha hx
  have hpc := isCriticalPointAt_of_isLocalMin (I := I) hmin BoundarylessManifold.isInteriorPoint
  have hpa : f p < a := connectedComponentIn_subset {y | f y < a} x hp
  exact ⟨p, hp, hmin, hpc, minimum_morse_index_eq_zero hf (hnd p hpa hpc) hmin⟩

theorem exists_embedding_connectedComponents_lt_index_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | f x ≤ a})
    (hnd : ∀ p, f p < a → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p) :
    ∃ ι : ConnectedComponents {x : M // f x < a} ↪
        {p : M // f p < a ∧ IsCriticalPointAt I f p ∧
          sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0},
      ∀ C, ConnectedComponents.mk (⟨(ι C).val, (ι C).property.1⟩ : {x : M // f x < a}) = C := by
  let : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨j, hj⟩ := hf.continuous.exists_embedding_connectedComponents_lt_localMin ha
  have hlocal (p : {p : M // f p < a ∧ IsLocalMin f p}) :
      IsCriticalPointAt I f p.val ∧ sigNeg (chartHessianAt
        (fun y => f ((extChartAt I p.val).symm y)) (extChartAt I p.val p.val)) = 0 := by
    have hc := isCriticalPointAt_of_isLocalMin (I := I) p.property.2
      BoundarylessManifold.isInteriorPoint
    exact ⟨hc, minimum_morse_index_eq_zero hf (hnd p.val p.property.1 hc) p.property.2⟩
  refine ⟨⟨fun C => ⟨(j C).val, (j C).property.1, hlocal (j C)⟩, ?_⟩, hj⟩
  intro C D hCD
  apply j.injective
  apply Subtype.ext
  exact congrArg (fun p : {p : M // f p < a ∧ IsCriticalPointAt I f p ∧
    sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0} =>
      p.val) hCD

theorem isPreconnected_lt_of_subsingleton_index_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | f x ≤ a})
    (hnd : ∀ p, f p < a → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    (hzero : {p | f p < a ∧ IsCriticalPointAt I f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) = 0}.Subsingleton) :
    IsPreconnected {x | f x < a} := by
  let : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  apply hf.continuous.isPreconnected_lt_of_subsingleton_localMin ha
  intro p hp q hq
  have hpc := isCriticalPointAt_of_isLocalMin (I := I) hp.2 BoundarylessManifold.isInteriorPoint
  have hqc := isCriticalPointAt_of_isLocalMin (I := I) hq.2 BoundarylessManifold.isInteriorPoint
  exact hzero ⟨hp.1, hpc, minimum_morse_index_eq_zero hf (hnd p hp.1 hpc) hp.2⟩
    ⟨hq.1, hqc, minimum_morse_index_eq_zero hf (hnd q hq.1 hqc) hq.2⟩

theorem exists_index_finrank_mem_connectedComponentIn_gt
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | a ≤ f x})
    (hnd : ∀ p, a < f p → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    {x : M} (hx : a < f x) :
    ∃ p ∈ connectedComponentIn {y | a < f y} x,
      IsLocalMax f p ∧ IsCriticalPointAt I f p ∧
        sigNeg (chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) =
          Module.finrank ℝ E := by
  let : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨p, hp, _, hmax⟩ := hf.continuous.exists_isLocalMax_mem_connectedComponentIn_gt ha hx
  have hpc := isCriticalPointAt_of_isLocalMax (I := I) hmax BoundarylessManifold.isInteriorPoint
  have hpa : a < f p := connectedComponentIn_subset {y | a < f y} x hp
  exact ⟨p, hp, hmax, hpc, maximum_morse_index_eq_finrank hf (hnd p hpa hpc) hmax⟩

theorem isPreconnected_gt_of_subsingleton_index_finrank
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : IsCompact {x | a ≤ f x})
    (hnd : ∀ p, a < f p → IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p)
    (hmax : {p | a < f p ∧ IsCriticalPointAt I f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)) =
        Module.finrank ℝ E}.Subsingleton) :
    IsPreconnected {x | a < f x} := by
  let : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  apply hf.continuous.isPreconnected_gt_of_subsingleton_localMax ha
  intro p hp q hq
  have hpc := isCriticalPointAt_of_isLocalMax (I := I) hp.2 BoundarylessManifold.isInteriorPoint
  have hqc := isCriticalPointAt_of_isLocalMax (I := I) hq.2 BoundarylessManifold.isInteriorPoint
  exact hmax ⟨hp.1, hpc, maximum_morse_index_eq_finrank hf (hnd p hp.1 hpc) hp.2⟩
    ⟨hq.1, hqc, maximum_morse_index_eq_finrank hf (hnd q hq.1 hqc) hq.2⟩

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/SublevelComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/OneSaddleComponents.lean ======
section


open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

local notation "S₂" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem subsingleton_index_zero_or_index_two_of_one_saddle
    {f : S₂ → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) f x → IsNondegenerateCriticalPointAt (𝓡 2) f x)
    (hinj : InjOn f {x | IsCriticalPointAt (𝓡 2) f x})
    (hone : {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1) :
    {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 0}.Subsingleton ∨
      {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
        (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 2}.Subsingleton := by
  let C := {p | IsCriticalPointAt (𝓡 2) f p}
  let T := fun k => {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
    (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = k}
  have hfin : C.Finite := DifferentialGeometry.Morse.finite_criticalPoints_of_isCompact hf isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun _ _ => mem_univ _) hnd
  have hsub (k : ℕ) : T k ⊆ C := fun _ hp => hp.1
  have hTfin (k : ℕ) : (T k).Finite := hfin.subset (hsub k)
  have hCcard : C.ncard = 4 := by
    change {p | IsCriticalPointAt (𝓡 2) f p}.ncard = 4
    rw [ncard_criticalPoints_sphere_two hf hnd hinj, hone]
  have hdisj : Disjoint (T 0) (T 2) := disjoint_left.mpr (fun _ hp hq => by
    have h := hp.2.symm.trans hq.2
    norm_num at h)
  have hsum : (T 0).ncard + (T 2).ncard ≤ 3 := by
    rw [← ncard_union_eq hdisj (hTfin 0) (hTfin 2)]
    have hsubset : T 0 ∪ T 2 ⊆ C \ T 1 := by
      rintro p (hp | hp)
      · exact ⟨hp.1, fun h => by have hp2 := hp.2; have h2 := h.2; omega⟩
      · exact ⟨hp.1, fun h => by have hp2 := hp.2; have h2 := h.2; omega⟩
    have hle := ncard_le_ncard hsubset hfin.sdiff
    rw [ncard_sdiff (hsub 1) (hTfin 1), hCcard, hone] at hle
    exact hle
  by_cases hzero : (T 0).Subsingleton
  · exact Or.inl hzero
  · right
    have hzeroCard : 1 < (T 0).ncard := lt_of_not_ge (fun h => hzero ((ncard_le_one (hTfin 0)).mp h))
    exact (ncard_le_one (hTfin 2)).mp (by omega)

theorem isPreconnected_sublevel_or_superlevel_of_one_saddle
    {f : S₂ → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) f x → IsNondegenerateCriticalPointAt (𝓡 2) f x)
    (hinj : InjOn f {x | IsCriticalPointAt (𝓡 2) f x})
    (hone : {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1) :
    (∀ a : ℝ, IsPreconnected {x | f x < a}) ∨
      (∀ a : ℝ, IsPreconnected {x | a < f x}) := by
  rcases subsingleton_index_zero_or_index_two_of_one_saddle hf hnd hinj hone with hzero | htwo
  · left
    intro a
    apply isPreconnected_lt_of_subsingleton_index_zero hf
      ((isClosed_le hf.continuous continuous_const).isCompact) (fun p _ => hnd p)
    intro p hp q hq
    exact hzero hp.2 hq.2
  · right
    intro a
    apply isPreconnected_gt_of_subsingleton_index_finrank hf
      ((isClosed_le continuous_const hf.continuous).isCompact) (fun p _ => hnd p)
    intro p hp q hq
    exact htwo ⟨hp.2.1, by simpa using hp.2.2⟩ ⟨hq.2.1, by simpa using hq.2.2⟩

theorem exists_min_saddle_two_max_of_one_saddle
    {f : S₂ → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) f x → IsNondegenerateCriticalPointAt (𝓡 2) f x)
    (hinj : InjOn f {x | IsCriticalPointAt (𝓡 2) f x})
    (hone : {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | f x < a}) :
    ∃ m s p q : S₂,
      f m < f s ∧ f m < f p ∧ f p < f q ∧ f s < f q ∧
      IsMinOn f univ m ∧ IsMaxOn f univ q ∧ IsLocalMax f p ∧
      {x | IsCriticalPointAt (𝓡 2) f x} = {m, s, p, q} ∧
      sigNeg (chartHessianAt (fun y => f ((extChartAt (𝓡 2) m).symm y))
        (extChartAt (𝓡 2) m m)) = 0 ∧
      sigNeg (chartHessianAt (fun y => f ((extChartAt (𝓡 2) s).symm y))
        (extChartAt (𝓡 2) s s)) = 1 ∧
      sigNeg (chartHessianAt (fun y => f ((extChartAt (𝓡 2) p).symm y))
        (extChartAt (𝓡 2) p p)) = 2 ∧
      sigNeg (chartHessianAt (fun y => f ((extChartAt (𝓡 2) q).symm y))
        (extChartAt (𝓡 2) q q)) = 2 := by
  classical
  let C := {x | IsCriticalPointAt (𝓡 2) f x}
  let index (x : S₂) := sigNeg (chartHessianAt
    (fun y => f ((extChartAt (𝓡 2) x).symm y)) (extChartAt (𝓡 2) x x))
  have hCcard : C.ncard = 4 := by
    change {x | IsCriticalPointAt (𝓡 2) f x}.ncard = 4
    rw [ncard_criticalPoints_sphere_two hf hnd hinj, hone]
  obtain ⟨s, hsset⟩ := ncard_eq_one.mp hone
  let : Nonempty S₂ := ⟨s⟩
  obtain ⟨m, q, hbounds, _, _, hm, hq⟩ :=
    exists_unique_min_max_of_injOn_criticalPoints hf.continuous hinj
  have hmmin : IsLocalMin f m := Filter.Eventually.of_forall (fun x => (hbounds x).1)
  have hqmax : IsLocalMax f q := Filter.Eventually.of_forall (fun x => (hbounds x).2)
  have hmindex : index m = 0 := minimum_morse_index_eq_zero hf (hnd m hm) hmmin
  have hqindex : index q = 2 := by
    simpa [index] using maximum_morse_index_eq_finrank hf (hnd q hq) hqmax
  have hs : s ∈ {x | IsCriticalPointAt (𝓡 2) f x ∧ index x = 1} := by
    rw [hsset]
    exact mem_singleton s
  have hsm : s ≠ m := by intro h; have hh := h ▸ hs.2; omega
  have hsq : s ≠ q := by intro h; have hh := h ▸ hs.2; omega
  have hmq : m ≠ q := by intro h; have hh := h ▸ hmindex; omega
  have hsub : ({m, s, q} : Set S₂) ⊆ C := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hm
    · exact hs.1
    · exact hq
  have hthree : ({m, s, q} : Set S₂).ncard = 3 := by
    simp [ncard_insert_of_notMem, hsm.symm, hsq, hmq]
  have hrest : (C \ {m, s, q}).ncard = 1 := by
    rw [ncard_sdiff hsub (toFinite _), hCcard, hthree]
  obtain ⟨p, hpset⟩ := ncard_eq_one.mp hrest
  have hp : p ∈ C \ {m, s, q} := by rw [hpset]; exact mem_singleton p
  have hpm : p ≠ m := fun h => hp.2 (by simp [h])
  have hps : p ≠ s := fun h => hp.2 (by simp [h])
  have hpq : p ≠ q := fun h => hp.2 (by simp [h])
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hpindex : index p = 2 := by
    have hbound : index p ≤ 2 := by
      have h := sigPos_le_finrank (-chartHessianAt
        (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p))
      change index p ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) at h
      rwa [hdim] at h
    have hnzero : index p ≠ 0 := by
      intro hz
      have hmin := (isLocalMin_iff_morse_index_eq_zero hf (hnd p hp.1)).mpr hz
      have hglobal := isMinOn_univ_of_isPreconnected_lt hf (hnd p hp.1) hmin hconn
      exact hpm (eq_of_isMin_of_injOn_criticalPoints hinj
        (fun x => hglobal (mem_univ x)) (fun x => (hbounds x).1))
    have hnone : index p ≠ 1 := by
      intro hone'
      have hmem : p ∈ {x | IsCriticalPointAt (𝓡 2) f x ∧ index x = 1} := ⟨hp.1, hone'⟩
      rw [hsset] at hmem
      exact hps hmem
    omega
  have hpmax : IsLocalMax f p :=
    (isLocalMax_iff_morse_index_eq_finrank hf (hnd p hp.1)).mpr (by rw [hdim]; exact hpindex)
  have hmp : f m < f p := lt_of_le_of_ne (hbounds p).1
    (fun heq => hpm (hinj hm hp.1 heq).symm)
  have hms : f m < f s := lt_of_le_of_ne (hbounds s).1
    (fun heq => hsm (hinj hm hs.1 heq).symm)
  have hpqlt : f p < f q := lt_of_le_of_ne (hbounds p).2
    (fun heq => hpq (hinj hp.1 hq heq))
  have hsqlt : f s < f q := lt_of_le_of_ne (hbounds s).2
    (fun heq => hsq (hinj hs.1 hq heq))
  have hCeq : C = {m, s, p, q} := by
    ext x
    constructor
    · intro hx
      by_cases hxm : x = m
      · simp [hxm]
      by_cases hxs : x = s
      · simp [hxs]
      by_cases hxq : x = q
      · simp [hxq]
      have hxrest : x ∈ C \ {m, s, q} := ⟨hx, by simp [hxm, hxs, hxq]⟩
      rw [hpset] at hxrest
      simp [mem_singleton_iff.mp hxrest]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hm
      · exact hs.1
      · exact hp.1
      · exact hq
  exact ⟨m, s, p, q, hms, hmp, hpqlt, hsqlt,
    fun x _ => (hbounds x).1, fun x _ => (hbounds x).2,
    hpmax, hCeq, hmindex, hs.2, hpindex, hqindex⟩

theorem not_isLocalMax_of_lt_of_one_saddle
    {f : S₂ → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) f x → IsNondegenerateCriticalPointAt (𝓡 2) f x)
    (hinj : InjOn f {x | IsCriticalPointAt (𝓡 2) f x})
    (hone : {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    {p : S₂} (hp : IsLocalMax f p) (hpglobal : ¬ IsMaxOn f univ p)
    {x : S₂} (hx : f x < f p) : ¬ IsLocalMax f x := by
  have hpc := isCriticalPointAt_of_isLocalMax (I := 𝓡 2) hp BoundarylessManifold.isInteriorPoint
  have hconn : ∀ a : ℝ, IsPreconnected {x | f x < a} :=
    (isPreconnected_sublevel_or_superlevel_of_one_saddle hf hnd hinj hone).resolve_right
      (fun hgt => hpglobal (isMaxOn_univ_of_isPreconnected_gt hf (hnd p hpc) hp hgt))
  obtain ⟨m, s, p₀, q, _, _, hpq, _, _, hq, _, hC, hmindex, hsindex, _, _⟩ :=
    exists_min_saddle_two_max_of_one_saddle hf hnd hinj hone hconn
  have hmax (y : S₂) (hy : IsLocalMax f y) : y = p₀ ∨ y = q := by
    have hyc := isCriticalPointAt_of_isLocalMax (I := 𝓡 2) hy BoundarylessManifold.isInteriorPoint
    have hyindex : sigNeg (chartHessianAt
        (fun z => f ((extChartAt (𝓡 2) y).symm z)) (extChartAt (𝓡 2) y y)) = 2 := by
      simpa using maximum_morse_index_eq_finrank hf (hnd y hyc) hy
    have hymem := hC.subset hyc
    rcases hymem with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hpp₀ : p = p₀ := (hmax p hp).resolve_right (fun hpq => hpglobal (hpq.symm ▸ hq))
  intro hxmax
  rcases hmax x hxmax with rfl | rfl
  · rw [hpp₀] at hx
    exact lt_irrefl _ hx
  · rw [hpp₀] at hx
    exact (not_lt_of_ge hpq.le) hx

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/OneSaddleComponents.lean ======
