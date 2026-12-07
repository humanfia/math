-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/ModelRestriction.lean, DifferentialGeometry/Geometry/Boundary/ModelDefiningFunction.lean, DifferentialGeometry/Analysis/Calculus/Inverse/OneSidedTransverseInverse.lean, DifferentialGeometry/Geometry/Boundary/ModelCollarInverse.lean, DifferentialGeometry/Geometry/Boundary/ModelCollarCoordinates.lean, DifferentialGeometry/Analysis/Calculus/Inverse/BoundaryLocalInverse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Submission.DG.Geometry.Boundary.ModelCoordinates
import Submission.DG.Analysis.Calculus.Inverse.TransverseImmersion
import Submission.DG.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.DG.Analysis.Calculus.Inverse.LocalInverse
import Submission.DG.Analysis.Calculus.SmoothExtension.HalfSpaceExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/ModelRestriction.lean ======
section


noncomputable section
open Set Function Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E H F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]

theorem exists_modelRestriction
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (e : OpenPartialHomeomorph E F)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (himage : e.IsImage (range I) (range J)) :
    ∃ d : OpenPartialHomeomorph H G,
      d.source = I ⁻¹' e.source ∧ d.target = J ⁻¹' e.target ∧
      ContMDiffOn I J ∞ d d.source ∧ ContMDiffOn J I ∞ d.symm d.target ∧
      (∀ x ∈ d.source, J (d x) = e (I x)) ∧
      ∀ y ∈ d.target, I (d.symm y) = e.symm (J y) := by
  have hmap : ∀ x, I x ∈ e.source → e (I x) ∈ range J :=
    fun x hx ↦ (himage hx).mpr (mem_range_self x)
  have hinv : ∀ y, J y ∈ e.target → e.symm (J y) ∈ range I :=
    fun y hy ↦ (himage.symm hy).mpr (mem_range_self y)
  have hfor : ∀ x, I x ∈ e.source → J (J.symm (e (I x))) = e (I x) :=
    fun x hx ↦ J.right_inv (hmap x hx)
  have hback : ∀ y, J y ∈ e.target → I (I.symm (e.symm (J y))) = e.symm (J y) :=
    fun y hy ↦ I.right_inv (hinv y hy)
  let d : PartialDiffeomorph I J H G ∞ :=
    { toFun := J.symm ∘ e ∘ I
      invFun := I.symm ∘ e.symm ∘ J
      source := I ⁻¹' e.source
      target := J ⁻¹' e.target
      map_source' := by
        intro x hx
        change J (J.symm (e (I x))) ∈ e.target
        rw [hfor x hx]
        exact e.map_source hx
      map_target' := by
        intro y hy
        change I (I.symm (e.symm (J y))) ∈ e.source
        rw [hback y hy]
        exact e.map_target hy
      left_inv' := by
        intro x hx
        change I.symm (e.symm (J (J.symm (e (I x))))) = x
        rw [hfor x hx, e.left_inv hx, I.left_inv]
      right_inv' := by
        intro y hy
        change J.symm (e (I (I.symm (e.symm (J y))))) = y
        rw [hback y hy, e.right_inv hy, J.left_inv]
      open_source := e.open_source.preimage I.continuous
      open_target := e.open_target.preimage J.continuous
      contMDiffOn_toFun := J.contMDiffOn_symm.comp
        (he.contMDiffOn.comp I.contMDiff.contMDiffOn (fun x hx ↦ hx))
        (fun x hx ↦ hmap x hx)
      contMDiffOn_invFun := I.contMDiffOn_symm.comp
        (hi.contMDiffOn.comp J.contMDiff.contMDiffOn (fun y hy ↦ hy))
        (fun y hy ↦ hinv y hy) }
  exact ⟨d.toOpenPartialHomeomorph, rfl, rfl, d.contMDiffOn, d.symm.contMDiffOn, hfor, hback⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ModelRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/ModelDefiningFunction.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem exists_modelBoundary_definingFunction (p : hI.boundaryE) :
    ∃ U : Set E, IsOpen U ∧ modelBoundaryParam I p ∈ U ∧
      ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ (modelBoundaryParam I p) = 0 ∧
        (∀ y ∈ U, y ∈ range I ↔ 0 ≤ ρ y) ∧
        (∀ y ∈ U, y ∈ interior (range I) ↔ 0 < ρ y) ∧
        (∀ y ∈ U, y ∈ frontier (range I) ↔ ρ y = 0) ∧
        ∀ (w : hI.boundaryE) (c : ℝ),
          fderiv ℝ ρ (modelBoundaryParam I p)
            (fderiv ℝ (modelBoundaryParam I) p w + c • hI.inwardCoordE) = c := by
  obtain ⟨e, hp, _, hi, heq⟩ := exists_modelBoundary_coordinates I p
  have hezero : e (p, 0) = modelBoundaryParam I p := by simp [heq]
  have hyp : modelBoundaryParam I p ∈ e.target := hezero ▸ e.map_source hp
  let ρ : E → ℝ := fun y ↦ (e.symm y).2
  have hρ : ContDiffOn ℝ ∞ ρ e.target := hi.snd
  have hρzero : ρ (modelBoundaryParam I p) = 0 := by
    change (e.symm (modelBoundaryParam I p)).2 = 0
    rw [← hezero, e.left_inv hp]
  have heρ : (ρ ∘ e) =ᶠ[𝓝 (p, (0 : ℝ))] Prod.snd := by
    filter_upwards [e.open_source.mem_nhds hp] with z hz
    change (e.symm (e z)).2 = z.2
    rw [e.left_inv hz]
  let A : hI.boundaryE × ℝ →L[ℝ] E := (fderiv ℝ (modelBoundaryParam I) p).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ hI.inwardCoordE)
  have hde : HasFDerivAt e A (p, 0) := by
    have hparam : HasFDerivAt (modelBoundaryParam I) (fderiv ℝ (modelBoundaryParam I) p) p :=
      (hI.I_inclH_boundaryI_symm_contDiff.differentiable (by simp) p).hasFDerivAt
    have hsnd : HasFDerivAt (fun z : hI.boundaryE × ℝ ↦ z.2)
        (ContinuousLinearMap.snd ℝ hI.boundaryE ℝ) (p, 0) := hasFDerivAt_snd
    have hefun : (e : hI.boundaryE × ℝ → E) =
        fun z ↦ modelBoundaryParam I z.1 + z.2 • hI.inwardCoordE := funext heq
    rw [hefun]
    convert! (hparam.comp (p, 0) hasFDerivAt_fst).add (hsnd.smul_const hI.inwardCoordE) using 1
  have hdρ : DifferentiableAt ℝ ρ (e (p, 0)) := by
    rw [hezero]
    exact (hρ.contDiffAt (e.open_target.mem_nhds hyp)).differentiableAt (by simp)
  have hchain : (fderiv ℝ ρ (modelBoundaryParam I p)).comp A =
      ContinuousLinearMap.snd ℝ hI.boundaryE ℝ := by
    rw [← hezero, ← hde.fderiv, ← fderiv_comp (p, 0) hdρ hde.differentiableAt,
      heρ.fderiv_eq, fderiv_snd]
  refine ⟨e.target, e.open_target, hyp, ρ, hρ, hρzero, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h := modelBoundaryParam_add_mem_range_iff I (e.symm y).1 (e.symm y).2
    rw [← heq, e.right_inv hy] at h
    exact h
  · intro y hy
    have h := modelBoundaryParam_add_mem_interior_iff I (e.symm y).1 (e.symm y).2
    rw [← heq, e.right_inv hy] at h
    exact h
  · intro y hy
    have h := modelBoundaryParam_add_mem_frontier_iff I (e.symm y).1 (e.symm y).2
    rw [← heq, e.right_inv hy] at h
    exact h
  · intro w c
    exact congrArg (fun L : hI.boundaryE × ℝ →L[ℝ] ℝ ↦ L (w, c)) hchain

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/ModelDefiningFunction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Inverse/OneSidedTransverseInverse.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_localInverse_of_one_sided_transverse_family
    {f : E × ℝ → F} {ι : E → F} {V : Set E} {p : E} {ρ : ℝ} {v : F}
    (hV : IsOpen V) (hp : p ∈ V) (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ ∞ f (V ×ˢ Icc 0 ρ))
    (hzero : ∀ x ∈ V, f (x, 0) = ι x)
    (hinj : Function.Injective (fderiv ℝ ι p))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ F)
    (hderiv : HasDerivWithinAt (fun t ↦ f (p, t)) v (Icc 0 ρ) 0)
    (htransverse : v ∉ range (fderiv ℝ ι p)) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) F,
      (p, 0) ∈ e.source ∧ e.source ⊆ V ×ˢ Ioo (-ρ) ρ ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, 0 ≤ z.2 → e z = f z := by
  obtain ⟨gext, W₀, hW₀, hgext, hext⟩ := DifferentialGeometry.Analysis.borel_interval_extend_param
    (fun t x ↦ f (x, t)) ρ hρ V p (by simpa only [hV.interior_eq] using hp)
    (hf.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨hz.2, hz.1⟩))
  obtain ⟨W, hWW₀, hW, hpW⟩ := mem_nhds_iff.mp hW₀
  let g : E × ℝ → F := fun z ↦ gext z.2 z.1
  let D := (W ∩ V) ×ˢ Ioo (-ρ) ρ
  have hD : IsOpen D := (hW.inter hV).prod isOpen_Ioo
  have hpD : (p, (0 : ℝ)) ∈ D := ⟨⟨hpW, hp⟩, neg_neg_of_pos hρ, hρ⟩
  have hg : ContDiffOn ℝ ∞ g D :=
    hgext.comp (contDiffOn_snd.prodMk contDiffOn_fst)
      (fun z hz ↦ ⟨mem_univ _, hWW₀ hz.1.1⟩)
  have hgeq : ∀ x ∈ W, ∀ t ∈ Icc 0 ρ, g (x, t) = f (x, t) :=
    fun x hx t ht ↦ hext t ht x (hWW₀ hx)
  have hgzero : ∀ x, (x, 0) ∈ D → g (x, 0) = ι x := by
    intro x hx
    rw [hgeq x hx.1.1 0 ⟨le_rfl, hρ.le⟩, hzero x hx.1.2]
  have hgd : HasDerivAt (fun t ↦ g (p, t)) (fderiv ℝ g (p, 0) (0, 1)) 0 :=
    ((hg.contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 p).prodMk (hasDerivAt_id 0))
  have hgdWithin : HasDerivWithinAt (fun t ↦ g (p, t)) v (Icc 0 ρ) 0 :=
    hderiv.congr (fun t ht ↦ hgeq p hpW t ht) (hgeq p hpW 0 ⟨le_rfl, hρ.le⟩)
  have ht : deriv (fun t ↦ g (p, t)) 0 = v := by
    rw [hgd.deriv]
    exact (hgd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hρ 0 ⟨le_rfl, hρ.le⟩)).symm.trans
      (hgdWithin.derivWithin (uniqueDiffOn_Icc hρ 0 ⟨le_rfl, hρ.le⟩))
  obtain ⟨e, hpe, heD, he, hi, heq⟩ := exists_localInverse_of_transverse_family hg hD hpD hgzero
    hinj hdim (by rwa [ht])
  refine ⟨e, hpe, (fun z hz ↦ ⟨(heD hz).1.2, (heD hz).2⟩), he, hi, ?_⟩
  intro z hz ht
  rw [heq]
  exact hgeq z.1 (heD hz).1.1 z.2 ⟨ht, (heD hz).2.2.le⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Inverse/OneSidedTransverseInverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/ModelCollarInverse.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

theorem exists_modelBoundary_inverse_of_one_sided
    {f : hI.boundaryE × ℝ → E} {V : Set hI.boundaryE} {p : hI.boundaryE} {ρ : ℝ} {v : E}
    (hV : IsOpen V) (hp : p ∈ V) (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ ∞ f (V ×ˢ Icc 0 ρ))
    (hzero : ∀ x ∈ V, f (x, 0) = modelBoundaryParam I x)
    (hderiv : HasDerivWithinAt (fun t ↦ f (p, t)) v (Icc 0 ρ) 0)
    (hinward : ∃ (w : hI.boundaryE) (c : ℝ), 0 < c ∧
      v = fderiv ℝ (modelBoundaryParam I) p w + c • hI.inwardCoordE) :
    ∃ e : OpenPartialHomeomorph (hI.boundaryE × ℝ) E,
      (p, 0) ∈ e.source ∧ e.source ⊆ V ×ˢ Ioo (-ρ) ρ ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z ∈ e.source, 0 ≤ z.2 → e z = f z) ∧
      (∀ z ∈ e.source, e z ∈ range I ↔ 0 ≤ z.2) ∧
      (∀ z ∈ e.source, e z ∈ interior (range I) ↔ 0 < z.2) ∧
      ∀ z ∈ e.source, e z ∈ frontier (range I) ↔ z.2 = 0 := by
  obtain ⟨A, hA, hpA, r, hr, _, hrange, hinterior, hfrontier, hdr⟩ :=
    exists_modelBoundary_definingFunction I p
  obtain ⟨w, c, hc, hvc⟩ := hinward
  have hvnormal : fderiv ℝ r (modelBoundaryParam I p) v = c := by rw [hvc, hdr]
  have htrans : v ∉ range (fderiv ℝ (modelBoundaryParam I) p) := by
    rintro ⟨w', hw'⟩
    have hh := hdr w' 0
    simp only [zero_smul, add_zero, hw', hvnormal] at hh
    exact hc.ne' hh
  obtain ⟨e, hpe, heV, he, hi, heq⟩ := DifferentialGeometry.Analysis.exists_localInverse_of_one_sided_transverse_family
    hV hp hρ hf hzero (injective_fderiv_modelBoundaryParam I p) hI.finrank_boundaryE_succ hderiv htrans
  have hezero : e (p, 0) = modelBoundaryParam I p := (heq _ hpe le_rfl).trans (hzero p hp)
  have hed : HasDerivWithinAt (fun t ↦ e (p, t)) v (Icc 0 ρ) 0 := by
    apply hderiv.congr_of_eventuallyEq
    · filter_upwards [(continuousAt_const.prodMk continuousAt_id).continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_source.mem_nhds hpe), self_mem_nhdsWithin] with t ht htime
      exact heq (p, t) ht htime.1
    · exact heq _ hpe le_rfl
  have het : HasDerivAt (fun t ↦ e (p, t)) (fderiv ℝ e (p, 0) (0, 1)) 0 :=
    ((he.contDiffAt (e.open_source.mem_nhds hpe)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 p).prodMk (hasDerivAt_id 0))
  have htime : fderiv ℝ e (p, 0) (0, 1) = v :=
    (het.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hρ 0 ⟨le_rfl, hρ.le⟩)).symm.trans
      (hed.derivWithin (uniqueDiffOn_Icc hρ 0 ⟨le_rfl, hρ.le⟩))
  let D₀ := e.source ∩ e ⁻¹' A
  have hD₀ : IsOpen D₀ := e.isOpen_inter_preimage hA
  have hpD₀ : (p, (0 : ℝ)) ∈ D₀ := ⟨hpe, by change e (p, 0) ∈ A; rwa [hezero]⟩
  let q : hI.boundaryE × ℝ → ℝ := r ∘ e
  have hq : ContDiffOn ℝ ∞ q D₀ := hr.comp (he.mono inter_subset_left) (fun z hz ↦ hz.2)
  have hpos : 0 < fderiv ℝ q (p, 0) (0, 1) := by
    have hd₁ := (hr.contDiffAt (hA.mem_nhds (hezero ▸ hpA))).differentiableAt (by simp)
    have hd₂ := (he.contDiffAt (e.open_source.mem_nhds hpe)).differentiableAt (by simp)
    change 0 < fderiv ℝ (r ∘ e) (p, 0) (0, 1)
    rw [fderiv_comp (p, 0) hd₁ hd₂, ContinuousLinearMap.comp_apply, htime, hezero, hvnormal]
    exact hc
  let Ω := D₀ ∩ {z | 0 < fderiv ℝ q z (0, 1)}
  have hΩ : IsOpen Ω :=
    ((hq.continuousOn_fderiv_of_isOpen hD₀ (by simp)).clm_apply continuousOn_const).isOpen_inter_preimage
      hD₀ (isOpen_Ioi (a := (0 : ℝ)))
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds ⟨hpD₀, hpos⟩)
  let D := Metric.ball p δ ×ˢ Ioo (-δ) δ
  have hD : IsOpen D := Metric.isOpen_ball.prod isOpen_Ioo
  have hDΩ : D ⊆ Ω := by
    intro z hz
    apply hδΩ
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
    exact ⟨hz.1, hz.2⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  have hqzero : ∀ x ∈ Metric.ball p δ, q (x, 0) = 0 := by
    intro x hx
    have hxΩ := hDΩ (show (x, (0 : ℝ)) ∈ D from ⟨hx, h0⟩)
    have hxeq := (heq _ hxΩ.1.1 le_rfl).trans (hzero x (heV hxΩ.1.1).1)
    apply (hfrontier _ hxΩ.1.2).mp
    rw [hxeq]
    exact range_modelBoundaryParam I ▸ mem_range_self x
  have hmono : ∀ x ∈ Metric.ball p δ, StrictMonoOn (fun t ↦ q (x, t)) (Ioo (-δ) δ) := by
    intro x hx
    have hdt : ∀ t ∈ Ioo (-δ) δ,
        HasDerivAt (fun s ↦ q (x, s)) (fderiv ℝ q (x, t) (0, 1)) t := by
      intro t ht
      exact ((hq.contDiffAt (hD₀.mem_nhds (hDΩ (show (x, t) ∈ D from ⟨hx, ht⟩)).1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun t ht ↦ (hdt t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hdt t ht).deriv]
      exact (hDΩ (show (x, t) ∈ D from ⟨hx, ht⟩)).2
  let e' := e.restrOpen D hD
  have hpD : (p, (0 : ℝ)) ∈ D := ⟨Metric.mem_ball_self hδ, h0⟩
  refine ⟨e', ⟨hpe, hpD⟩, (fun z hz ↦ heV hz.1), he.mono inter_subset_left,
    hi.mono inter_subset_left, (fun z hz ht ↦ heq z hz.1 ht), ?_, ?_, ?_⟩
  · intro z hz
    change e z ∈ range I ↔ _
    rw [hrange _ (hDΩ hz.2).1.2]
    change (0 ≤ q z) ↔ 0 ≤ z.2
    have hh := (hmono z.1 hz.2.1).le_iff_le h0 hz.2.2
    simpa only [hqzero z.1 hz.2.1] using hh
  · intro z hz
    change e z ∈ interior (range I) ↔ _
    rw [hinterior _ (hDΩ hz.2).1.2]
    change (0 < q z) ↔ 0 < z.2
    have hh := (hmono z.1 hz.2.1).lt_iff_lt h0 hz.2.2
    simpa only [hqzero z.1 hz.2.1] using hh
  · intro z hz
    change e z ∈ frontier (range I) ↔ _
    rw [hfrontier _ (hDΩ hz.2).1.2]
    change q z = 0 ↔ z.2 = 0
    have hh : q z = q (z.1, 0) ↔ z.2 = 0 := (hmono z.1 hz.2.1).injOn.eq_iff hz.2.2 h0
    simpa only [hqzero z.1 hz.2.1] using hh

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/ModelCollarInverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/ModelCollarCoordinates.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [hI : HasSmoothBoundary E H I]

set_option backward.isDefEq.respectTransparency false in
theorem exists_modelBoundary_collar_coordinates
    {f : hI.boundaryE × ℝ → E} {V : Set hI.boundaryE} {p : hI.boundaryE} {ρ : ℝ} {v : E}
    (hV : IsOpen V) (hp : p ∈ V) (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ ∞ f (V ×ˢ Icc 0 ρ))
    (hzero : ∀ x ∈ V, f (x, 0) = modelBoundaryParam I x)
    (hderiv : HasDerivWithinAt (fun t ↦ f (p, t)) v (Icc 0 ρ) 0)
    (hinward : ∃ (w : hI.boundaryE) (c : ℝ), 0 < c ∧
      v = fderiv ℝ (modelBoundaryParam I) p w + c • hI.inwardCoordE) :
    ∃ d : OpenPartialHomeomorph (hI.boundaryE × EuclideanHalfSpace 1) H,
      (p, 0) ∈ d.source ∧
      d.source ⊆ V ×ˢ {t : EuclideanHalfSpace 1 | t.1 0 < ρ} ∧
      ContMDiffOn ((𝓘(ℝ, hI.boundaryE)).prod (𝓡∂ 1)) I ∞ d d.source ∧
      ContMDiffOn I ((𝓘(ℝ, hI.boundaryE)).prod (𝓡∂ 1)) ∞ d.symm d.target ∧
      d (p, 0) = hI.inclH (hI.boundaryI.symm p) ∧
      ∀ z ∈ d.source, I (d z) = f (z.1, z.2.1 0) := by
  obtain ⟨e, hpe, heV, he, hi, heq, hrange, _, _⟩ :=
    exists_modelBoundary_inverse_of_one_sided I hV hp hρ hf hzero hderiv hinward
  let T : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  let L : (hI.boundaryE × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (hI.boundaryE × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ hI.boundaryE).prodCongr T
  let e' := L.toHomeomorph.toOpenPartialHomeomorph.trans e
  let J := (𝓘(ℝ, hI.boundaryE)).prod (𝓡∂ 1)
  have hLval : ∀ z, L z = (z.1, z.2 0) := fun _ ↦ rfl
  have he' : ContDiffOn ℝ ∞ e' e'.source :=
    he.comp L.contDiff.contDiffOn (fun z hz ↦ hz.2)
  have hi' : ContDiffOn ℝ ∞ e'.symm e'.target :=
    L.symm.contDiff.contDiffOn.comp (hi.mono inter_subset_left) (fun _ _ ↦ mem_univ _)
  have hside : e'.IsImage (range J) (range I) := by
    intro z hz
    have hh := hrange (L z) hz.2
    change e (L z) ∈ range I ↔ z ∈ range J
    rw [hh, hLval, ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
    simp
  obtain ⟨d, hsource, _, hd, hdi, hdeq, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_modelRestriction J I e' he' hi' hside
  have hsource' : ∀ z ∈ d.source, (z.1, z.2.1 0) ∈ e.source := by
    intro z hz
    rw [hsource] at hz
    exact hz.2
  have hpD : (p, (0 : EuclideanHalfSpace 1)) ∈ d.source := by
    rw [hsource]
    exact ⟨mem_univ _, hpe⟩
  have hformula : ∀ z ∈ d.source, I (d z) = f (z.1, z.2.1 0) := by
    intro z hz
    rw [hdeq z hz]
    exact heq (z.1, z.2.1 0) (hsource' z hz) z.2.2
  refine ⟨d, hpD, (fun z hz ↦ ⟨(heV (hsource' z hz)).1, (heV (hsource' z hz)).2.2⟩), ?_, ?_, ?_, hformula⟩
  · rw [chartedSpaceSelf_prod]
    exact hd
  · rw [chartedSpaceSelf_prod]
    exact hdi
  · apply I.injective
    rw [hformula (p, 0) hpD]
    exact hzero p hp

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/ModelCollarCoordinates.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Inverse/BoundaryLocalInverse.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_contDiffOn_extension_across_range_frontier {f : E → F} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U ∩ range I) (hf : ContDiffOn ℝ ∞ f (U ∩ range I)) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ g : E → F, ContDiffOn ℝ ∞ g V ∧ EqOn g f (V ∩ range I) := by
  by_cases hsm : x ∈ interior (range I)
  · exact ⟨interior (U ∩ range I), isOpen_interior,
      mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (inter_mem (hU.mem_nhds hx.1) (isOpen_interior.mem_nhds hsm))
          (fun y hy => ⟨hy.1, interior_subset hy.2⟩)),
      interior_subset.trans inter_subset_left, f, hf.mono interior_subset, fun _ _ => rfl⟩
  · obtain ⟨p, hp⟩ : ∃ p : hI.boundaryE, modelBoundaryParam I p = x := by
      have h : x ∈ range (modelBoundaryParam I) := by
        rw [range_modelBoundaryParam I]
        rw [I.isClosed_range.frontier_eq]
        exact ⟨hx.2, hsm⟩
      exact h
    obtain ⟨e, hpe, he, hei, heq⟩ := exists_modelBoundary_coordinates I p
    let U₁ : Set (hI.boundaryE × ℝ) := e.source ∩ e ⁻¹' U
    have hU₁ : IsOpen U₁ := e.isOpen_inter_preimage hU
    have he0 : e (p, (0 : ℝ)) = x := by
      have h := heq (p, 0)
      rw [zero_smul, add_zero] at h
      exact h.trans hp
    have hp₁ : (p, (0 : ℝ)) ∈ U₁ := ⟨hpe, by rw [Set.mem_preimage, he0]; exact hx.1⟩
    have hΦ₁ : ContDiffOn ℝ ∞ (f ∘ ⇑e) (U₁ ∩ (univ ×ˢ Ici (0 : ℝ))) := by
      refine hf.comp (he.mono (fun z hz => hz.1.1)) ?_
      rintro z ⟨hz, -, hz0⟩
      refine ⟨hz.2, ?_⟩
      rw [heq z]
      exact (modelBoundaryParam_add_mem_range_iff I z.1 z.2).2 hz0
    obtain ⟨V₁, hV₁, hpV₁, hV₁U₁, Ψ, hΨ, hΨeq⟩ :=
      exists_contDiffOn_extension_across_halfSpace_boundary hU₁ hp₁ hΦ₁
    have hV₁sub : V₁ ⊆ e.source := fun z hz => (hV₁U₁ hz).1
    have himage : IsOpen (e '' V₁) := by
      rw [e.image_eq_target_inter_inv_preimage hV₁sub]
      exact e.symm.isOpen_inter_preimage hV₁
    refine ⟨e '' V₁, himage, ⟨(p, 0), hpV₁, he0⟩, ?_, Ψ ∘ ⇑e.symm, ?_, ?_⟩
    · rintro y ⟨z, hz, rfl⟩
      exact (hV₁U₁ hz).2
    · refine hΨ.comp (hei.mono ?_) ?_
      · rintro y ⟨z, hz, rfl⟩
        exact e.map_source (hV₁U₁ hz).1
      · rintro y ⟨z, hz, rfl⟩
        rw [OpenPartialHomeomorph.left_inv _ (hV₁U₁ hz).1]
        exact hz
    · intro y hy
      obtain ⟨⟨z, hz, rfl⟩, hyr⟩ := hy
      have hz0 : 0 ≤ z.2 := by
        have h2 : modelBoundaryParam I z.1 + z.2 • hI.inwardCoordE ∈ range I := by
          rw [← heq z]
          exact hyr
        exact (modelBoundaryParam_add_mem_range_iff I z.1 z.2).1 h2
      rw [Function.comp_apply, OpenPartialHomeomorph.left_inv _ (hV₁U₁ hz).1]
      exact hΨeq ⟨hz, mem_univ z.1, hz0⟩

omit [FiniteDimensional ℝ E] in
theorem uniqueDiffWithinAt_of_isOpen_inter_range {U : Set E} {x : E} (hU : IsOpen U)
    (hx : x ∈ U ∩ range I) : UniqueDiffWithinAt ℝ (U ∩ range I) x := by
  have hInterior : (interior (range I)).Nonempty := by
    obtain ⟨ε, hε, h⟩ := hI.inwardCoordE_enters (modelBoundaryParam I (hI.projE 0))
      (by rw [← range_modelBoundaryParam I]; exact mem_range_self _)
    exact ⟨_, h ε ⟨hε, le_rfl⟩⟩
  rw [inter_comm]
  exact (uniqueDiffWithinAt_convex I.convex_range hInterior (subset_closure hx.2)).inter'
    (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.1))

theorem exists_localInverse_of_hasFDerivWithinAt_equiv_of_ne_zero {f : E → F} {U T : Set E}
    {x : E} {A : E ≃L[ℝ] F} (hU : IsOpen U) (hT : T = U ∩ range I) (hx : x ∈ T)
    (hf : ContDiffOn ℝ ∞ f T) (hd : HasFDerivWithinAt f (A : E →L[ℝ] F) T x) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn e f (e.source ∩ T) := by
  subst hT
  by_cases hnhds : U ∩ range I ∈ 𝓝 x
  · obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hnhds
    obtain ⟨e, hxe, hsub, he, hei, heq⟩ :=
      exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero (𝕜 := ℝ) (n := ∞) (by simp)
        (hf.mono hVU) hVopen hxV (hd.hasFDerivAt hnhds)
    exact ⟨e, hxe, hsub.trans (hVU.trans inter_subset_left), he, hei, fun y _ => heq y⟩
  · have hxnotint : x ∉ interior (range I) := fun hc =>
      hnhds (mem_of_superset (inter_mem (hU.mem_nhds hx.1) (isOpen_interior.mem_nhds hc))
        (fun y hy => ⟨hy.1, interior_subset hy.2⟩))
    have hxfront : x ∈ frontier (range I) := by
      rw [I.isClosed_range.frontier_eq]
      exact ⟨hx.2, hxnotint⟩
    have hUD : UniqueDiffWithinAt ℝ (U ∩ range I) x :=
      uniqueDiffWithinAt_of_isOpen_inter_range hU hx
    obtain ⟨V, hV, hxV, hVU, Φ, hΦ, hΦeq⟩ :=
      exists_contDiffOn_extension_across_range_frontier hU hx hf
    have hΦeq' : Φ =ᶠ[𝓝[U ∩ range I] x] f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), self_mem_nhdsWithin]
        with y hy hyT
      exact hΦeq ⟨hy, hyT.2⟩
    have hdΦ : HasFDerivWithinAt Φ (A : E →L[ℝ] F) (U ∩ range I) x :=
      hd.congr_of_eventuallyEq hΦeq' (hΦeq ⟨hxV, hx.2⟩)
    have hderivΦ : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
      ((hΦ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
    have hA : (A : E →L[ℝ] F) = fderiv ℝ Φ x :=
      UniqueDiffWithinAt.eq hUD hdΦ hderivΦ.hasFDerivWithinAt
    obtain ⟨e, hxe, hsub, he, hei, heq⟩ :=
      exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero (𝕜 := ℝ) (n := ∞) (by simp)
        hΦ hV hxV (hA.symm ▸ hderivΦ)
    exact ⟨e, hxe, hsub.trans hVU, he, hei,
      fun y hy => (heq y).trans (hΦeq ⟨hsub hy.1, hy.2.2⟩)⟩

example (p : hI.boundaryE) :
    ∃ e : OpenPartialHomeomorph E E, modelBoundaryParam I p ∈ e.source ∧ e.source ⊆ univ ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn e id (e.source ∩ range I) := by
  have hp : modelBoundaryParam I p ∈ range I :=
    I.isClosed_range.closure_subset
      (frontier_subset_closure (by rw [← range_modelBoundaryParam I]; exact mem_range_self p))
  exact exists_localInverse_of_hasFDerivWithinAt_equiv_of_ne_zero (I := I) (U := univ)
    (T := range I) (f := id) (x := modelBoundaryParam I p) (A := 1) isOpen_univ
    (univ_inter (range I)).symm hp contDiff_id.contDiffOn (hasFDerivWithinAt_id _ _)

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Inverse/BoundaryLocalInverse.lean ======
