-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homeomorph/DisjointFamily.lean, DifferentialGeometry/Topology/Manifold/PolarBandChart.lean, DifferentialGeometry/Topology/Manifold/AnnulusCoreSteps.lean, DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Determinant.lean, DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Locus.lean, DifferentialGeometry/Topology/PlanarJordan/PlaneRectTube.lean, DifferentialGeometry/Topology/PlanarJordan/PlaneRectNeighborhood.lean, DifferentialGeometry/Topology/Manifold/SurfaceArcSmoothing.lean, DifferentialGeometry/Topology/Manifold/SurfaceSegmentSmoothing.lean, DifferentialGeometry/Topology/Manifold/SurfaceSegmentSupport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homeomorph.UniformGluing
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.DG.Topology.PlanarJordan.PlanarArcSmoothing
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Atlas
import Mathlib.Analysis.Real.Pi.Bounds
import Submission.DG.Topology.Manifold.SurfaceChartSmoothing
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Determinant
import Submission.DG.Topology.Manifold.InverseFunction
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homeomorph/DisjointFamily.lean ======
section


open Set

namespace Homeomorph

theorem exists_gluing_family_of_pairwise_disjoint
    {P X ι : Type*} [TopologicalSpace P] [TopologicalSpace X] [Finite ι]
    (f : ι → P → X ≃ₜ X) (U : ι → Set X)
    (hf : ∀ i, Continuous (fun q : P × X => f i q.1 q.2))
    (hfi : ∀ i, Continuous (fun q : P × X => (f i q.1).symm q.2))
    (hfix : ∀ i p, EqOn (f i p) id (U i)ᶜ)
    (hdis : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ g : P → X ≃ₜ X,
      Continuous (fun q : P × X => g q.1 q.2) ∧
      Continuous (fun q : P × X => (g q.1).symm q.2) ∧
      (∀ i p, EqOn (g p) (f i p) (U i)) ∧
      (∀ p, EqOn (g p) id (⋃ i, U i)ᶜ ∧ EqOn (g p).symm id (⋃ i, U i)ᶜ) ∧
      ∀ p, (∀ i, f i p = Homeomorph.refl X) → g p = Homeomorph.refl X := by
  let e (i : ι) : (P × X) ≃ₜ (P × X) :=
    { toFun := fun q => (q.1, f i q.1 q.2)
      invFun := fun q => (q.1, (f i q.1).symm q.2)
      left_inv := fun q => by simp only [symm_apply_apply]
      right_inv := fun q => by simp only [apply_symm_apply]
      continuous_toFun := continuous_fst.prodMk (hf i)
      continuous_invFun := continuous_fst.prodMk (hfi i) }
  have hefix (i : ι) : EqOn (e i) id (univ ×ˢ U i)ᶜ := by
    intro q hq
    have hx : q.2 ∉ U i := fun hx => hq ⟨mem_univ _, hx⟩
    change (q.1, f i q.1 q.2) = q
    rw [hfix i q.1 hx]
    rfl
  have hedis : Pairwise fun i j => Disjoint (univ ×ˢ U i : Set (P × X))
      (univ ×ˢ U j) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (hdis hij) hi.2 hj.2
  obtain ⟨F, hF, hFfix⟩ := exists_gluing_of_pairwise_disjoint e _ hefix hedis
  have hout (q : P × X) (hq : q.2 ∉ ⋃ i, U i) : q ∉ ⋃ i, univ ×ˢ U i := by
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact hq (mem_iUnion.mpr ⟨i, hi.2⟩)
  have hfst (q : P × X) : (F q).1 = q.1 := by
    by_cases hq : q.2 ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      rw [hF i ⟨mem_univ _, hi⟩]
      rfl
    · rw [hFfix (hout q hq)]
      rfl
  have hifst (q : P × X) : (F.symm q).1 = q.1 := by
    have h := hfst (F.symm q)
    rw [F.apply_symm_apply] at h
    exact h.symm
  let g (p : P) : X ≃ₜ X :=
    { toFun := fun x => (F (p, x)).2
      invFun := fun x => (F.symm (p, x)).2
      left_inv := fun x => by
        have h : (p, (F (p, x)).2) = F (p, x) := Prod.ext (hfst (p, x)).symm rfl
        change (F.symm (p, (F (p, x)).2)).2 = x
        rw [h, F.symm_apply_apply]
      right_inv := fun x => by
        have h : (p, (F.symm (p, x)).2) = F.symm (p, x) :=
          Prod.ext (hifst (p, x)).symm rfl
        change (F (p, (F.symm (p, x)).2)).2 = x
        rw [h, F.apply_symm_apply]
      continuous_toFun := F.continuous.snd.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := F.symm.continuous.snd.comp (continuous_const.prodMk continuous_id) }
  have hgf (i : ι) (p : P) : EqOn (g p) (f i p) (U i) := by
    intro x hx
    exact congrArg Prod.snd (hF i ⟨mem_univ p, hx⟩)
  have hgfix (p : P) : EqOn (g p) id (⋃ i, U i)ᶜ := by
    intro x hx
    exact congrArg Prod.snd (hFfix (hout (p, x) hx))
  refine ⟨g, F.continuous.snd, F.symm.continuous.snd, hgf, ?_, ?_⟩
  · intro p
    refine ⟨hgfix p, fun x hx => ?_⟩
    apply (g p).injective
    rw [(g p).apply_symm_apply, id_eq, hgfix p hx]
    rfl
  · intro p hp
    apply Homeomorph.ext
    intro x
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [hgf i p hi, hp i]
    · exact hgfix p hx

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/DisjointFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PolarBandChart.lean ======
section


open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Manifold

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

theorem polarStripMap_add_two_pi_mul (t y : ℝ) (m : ℤ) :
    polarStripMap (Plane.mk (t + 2 * Real.pi * m) y) = polarStripMap (Plane.mk t y) := by
  have hc : Real.cos (t + 2 * Real.pi * m) = Real.cos t := by
    rw [show t + 2 * Real.pi * m = t + (m : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi t m
  have hs : Real.sin (t + 2 * Real.pi * m) = Real.sin t := by
    rw [show t + 2 * Real.pi * m = t + (m : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi t m
  change (3 / 2 + y) • Plane.mk (Real.cos (t + 2 * Real.pi * m)) (Real.sin (t + 2 * Real.pi * m)) =
    (3 / 2 + y) • Plane.mk (Real.cos t) (Real.sin t)
  rw [hc, hs]

theorem polarStripMap_eq_polarStripMap {x y : Plane} (hx : |x 1| < 3 / 2) (hy : |y 1| < 3 / 2)
    (h : polarStripMap x = polarStripMap y) : x 1 = y 1 ∧ ∃ m : ℤ, x 0 = y 0 + 2 * Real.pi * m := by
  have hx' : 0 < 3 / 2 + x 1 := by linarith [neg_abs_le (x 1)]
  have hy' : 0 < 3 / 2 + y 1 := by linarith [neg_abs_le (y 1)]
  have hn := congrArg norm h
  rw [norm_polarStripMap, norm_polarStripMap, abs_of_pos hx', abs_of_pos hy'] at hn
  have h1 : x 1 = y 1 := by linarith
  refine ⟨h1, ?_⟩
  have hc : Real.cos (x 0) = Real.cos (y 0) := by
    have := congrArg (fun v : Plane => v 0) h
    simp only [polarStripMap_apply_zero, h1] at this
    exact mul_left_cancel₀ hy'.ne' this
  have hs : Real.sin (x 0) = Real.sin (y 0) := by
    have := congrArg (fun v : Plane => v 1) h
    simp only [polarStripMap_apply_one, h1] at this
    exact mul_left_cancel₀ hy'.ne' this
  have hc' := Real.cos_sub_cos (x 0) (y 0)
  have hs' := Real.sin_sub_sin (x 0) (y 0)
  rw [hc, sub_self] at hc'
  rw [hs, sub_self] at hs'
  have hd : Real.sin ((x 0 - y 0) / 2) = 0 := by
    by_contra hne
    have ha : Real.sin ((x 0 + y 0) / 2) = 0 := by
      rcases mul_eq_zero.mp hc'.symm with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · norm_num at h4
        · exact h4
      · exact absurd h3 hne
    have hb : Real.cos ((x 0 + y 0) / 2) = 0 := by
      rcases mul_eq_zero.mp hs'.symm with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · norm_num at h4
        · exact absurd h4 hne
      · exact h3
    have := Real.sin_sq_add_cos_sq ((x 0 + y 0) / 2)
    rw [ha, hb] at this
    norm_num at this
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hd
  exact ⟨m, by linarith⟩

theorem symm_restr_polarBand_mem_maximalAtlas {S : Type*} [TopologicalSpace S]
    [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S] (F : OpenPartialHomeomorph Plane S)
    {δ : ℝ} (hδ : δ < 1 / 2) (hsrc : {x : Plane | |‖x‖ - 3 / 2| < δ} ⊆ F.source)
    (hsm : ∀ x : Plane, x 0 ∈ Ico 0 (2 * Real.pi) → |x 1| < δ → ∃ V : Set Plane, IsOpen V ∧
      x ∈ V ∧ (∀ z ∈ V, |z 1| < δ) ∧ ∃ b ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S,
        (∀ z ∈ V, F (polarStripMap z) ∈ b.source) ∧
        ContDiffOn ℝ ∞ (fun z => b (F (polarStripMap z))) V ∧
        ∀ z ∈ V, LinearMap.det
          (fderiv ℝ (fun z => b (F (polarStripMap z))) z : Plane →ₗ[ℝ] Plane) ≠ 0) :
    (F.restr {x : Plane | |‖x‖ - 3 / 2| < δ}).symm ∈
      IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S := by
  set B : Set Plane := {x : Plane | |‖x‖ - 3 / 2| < δ} with hBdef
  have hBo : IsOpen B := isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const))
    continuous_const
  set c := F.restr B with hcdef
  have hcs : c.source = B := by
    rw [hcdef, OpenPartialHomeomorph.restr_source' _ _ hBo, inter_eq_right.mpr hsrc]
  have hcapp : ∀ x, c x = F x := fun x => rfl
  have hpolB : ∀ z : Plane, |z 1| < δ → polarStripMap z ∈ B := by
    intro z hz
    change |‖polarStripMap z‖ - 3 / 2| < δ
    rw [norm_polarStripMap, abs_of_pos (by linarith [neg_abs_le (z 1)] : 0 < 3 / 2 + z 1)]
    simpa using hz
  have hlocal : ∀ w ∈ B, ∃ x : Plane, polarStripMap x = w ∧ ∃ V : Set Plane, IsOpen V ∧
      x ∈ V ∧ (∀ z ∈ V, |z 1| < δ) ∧ ∃ b ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S,
        (∀ z ∈ V, F (polarStripMap z) ∈ b.source) ∧
        ContDiffOn ℝ ∞ (fun z => b (F (polarStripMap z))) V ∧
        ∀ z ∈ V, LinearMap.det
          (fderiv ℝ (fun z => b (F (polarStripMap z))) z : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    intro w hw
    have hw' : |‖w‖ - 3 / 2| < δ := hw
    have hwpos : 0 < ‖w‖ := by
      rw [abs_lt] at hw'
      linarith
    obtain ⟨t, ht, htw⟩ := exists_polarStripMap_eq hwpos
    refine ⟨Plane.mk t (‖w‖ - 3 / 2), htw, hsm _ ht ?_⟩
    simpa using hw'
  refine DifferentialGeometry.OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c.symm ?_ ?_
  · intro y hy
    have hy' : y ∈ c.target := hy
    set w := c.symm y with hwdef
    have hwB : w ∈ B := hcs ▸ c.map_target hy'
    have hcw : c w = y := c.right_inv hy'
    obtain ⟨x, hxw, V, hV, hxV, hVδ, b, hb, hVb, hsmooth, hdet⟩ := hlocal w hwB
    obtain ⟨Γ, hxΓ, hΓV, hΓg, hΓs⟩ := exists_openPartialHomeomorph_contDiffOn_symm hV hsmooth
      hdet hxV
    have hyb : y ∈ b.source := by
      rw [← hcw, hcapp, ← hxw]
      exact hVb x hxV
    have hgx : Γ x = b y := by
      rw [hΓg hxΓ]
      change b (F (polarStripMap x)) = b y
      rw [hxw, ← hcapp, hcw]
    have hbt : b y ∈ Γ.target := hgx ▸ Γ.map_source hxΓ
    have hbc : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ b b.source :=
      contMDiffOn_of_mem_maximalAtlas hb
    have hbcont : ContinuousAt b y :=
      (hbc.continuousOn.continuousAt (b.open_source.mem_nhds hyb))
    have hN : ∀ᶠ y' in 𝓝 y, y' ∈ b.source ∧ b y' ∈ Γ.target :=
      Filter.Eventually.and (b.open_source.mem_nhds hyb)
        (hbcont.preimage_mem_nhds (Γ.open_target.mem_nhds hbt))
    have heq : ∀ᶠ y' in 𝓝 y, c.symm y' = polarStripMap (Γ.symm (b y')) := by
      filter_upwards [hN] with y' hy'
      have hz : Γ.symm (b y') ∈ Γ.source := Γ.map_target hy'.2
      have hzV := hΓV hz
      have hpB : polarStripMap (Γ.symm (b y')) ∈ c.source := hcs ▸ hpolB _ (hVδ _ hzV)
      have hcz : c (polarStripMap (Γ.symm (b y'))) = y' := by
        rw [hcapp]
        have h1 : b (F (polarStripMap (Γ.symm (b y')))) = b y' := by
          have h3 : Γ (Γ.symm (b y')) = b (F (polarStripMap (Γ.symm (b y')))) := hΓg hz
          rw [← h3]
          exact Γ.right_inv hy'.2
        have h2 := congrArg b.symm h1
        rwa [b.left_inv (hVb _ hzV), b.left_inv hy'.1] at h2
      conv_lhs => rw [← hcz]
      exact c.left_inv hpB
    have hsmΓ : ContDiffAt ℝ ∞ Γ.symm (b y) :=
      hΓs.contDiffAt (Γ.open_target.mem_nhds hbt)
    have hcomp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
        (fun y' => polarStripMap (Γ.symm (b y'))) y := by
      have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (fun z => polarStripMap (Γ.symm z)) (b y) :=
        contMDiffAt_iff_contDiffAt.mpr (contDiff_polarStripMap.contDiffAt.comp _ hsmΓ)
      exact h1.comp y (hbc.contMDiffAt (b.open_source.mem_nhds hyb))
    exact (hcomp.congr_of_eventuallyEq heq).contMDiffWithinAt
  · intro w hw
    have hw' : w ∈ c.source := hw
    have hwB : w ∈ B := hcs ▸ hw'
    obtain ⟨x, hxw, V, hV, hxV, hVδ, b, hb, hVb, hsmooth, hdet⟩ := hlocal w hwB
    have hdetP : ∀ z ∈ V, LinearMap.det (fderiv ℝ polarStripMap z : Plane →ₗ[ℝ] Plane) ≠ 0 := by
      intro z hz
      rw [det_fderiv_polarStripMap]
      have := hVδ z hz
      rw [abs_lt] at this
      intro h0
      linarith
    obtain ⟨Λ, hxΛ, hΛV, hΛp, hΛs⟩ := exists_openPartialHomeomorph_contDiffOn_symm hV
      contDiff_polarStripMap.contDiffOn hdetP hxV
    have hwΛ : w ∈ Λ.target := by
      rw [← hxw, ← hΛp hxΛ]
      exact Λ.map_source hxΛ
    have hbs : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ b.symm b.target :=
      contMDiffOn_symm_of_mem_maximalAtlas hb
    have heq : ∀ᶠ w' in 𝓝 w, c.symm.symm w' =
        b.symm ((fun z => b (F (polarStripMap z))) (Λ.symm w')) := by
      filter_upwards [Λ.open_target.mem_nhds hwΛ, hBo.mem_nhds hwB] with w' hw'Λ hw'B
      have hz : Λ.symm w' ∈ Λ.source := Λ.map_target hw'Λ
      have hpz : polarStripMap (Λ.symm w') = w' := by
        rw [← hΛp hz]
        exact Λ.right_inv hw'Λ
      change c w' = b.symm (b (F (polarStripMap (Λ.symm w'))))
      rw [b.left_inv (hVb _ (hΛV hz)), hpz, hcapp]
    have hgx : ContDiffAt ℝ ∞ (fun z => b (F (polarStripMap z))) (Λ.symm w) := by
      have hx' : Λ.symm w = x := by
        rw [← hxw, ← hΛp hxΛ]
        exact Λ.left_inv hxΛ
      rw [hx']
      exact hsmooth.contDiffAt (hV.mem_nhds hxV)
    have hsmΛ : ContDiffAt ℝ ∞ Λ.symm w := hΛs.contDiffAt (Λ.open_target.mem_nhds hwΛ)
    have hbt : b (F (polarStripMap (Λ.symm w))) ∈ b.target :=
      b.map_source (hVb _ (hΛV (Λ.map_target hwΛ)))
    have hcomp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
        (fun w' => b.symm ((fun z => b (F (polarStripMap z))) (Λ.symm w'))) w := by
      have h1 := contMDiffAt_iff_contDiffAt.mpr (hgx.comp w hsmΛ)
      exact (hbs.contMDiffAt (b.open_target.mem_nhds hbt)).comp w h1
    exact (hcomp.congr_of_eventuallyEq heq).contMDiffWithinAt

end DifferentialGeometry.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/PolarBandChart.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/AnnulusCoreSteps.lean ======
section


open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Manifold

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

theorem exists_polarStrip_chart {S : Type*} [TopologicalSpace S]
    (F : OpenPartialHomeomorph Plane S) (hF : {x : Plane | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ F.source)
    (p : Plane) (hp : p 1 = 0) :
    ∃ κ : OpenPartialHomeomorph Plane S, κ.source = planeOpenRect (-1) 3 (-(1 / 2)) (1 / 2) ∧
      ∀ v ∈ κ.source, κ v = F (polarStripMap (p + v)) := by
  set R := planeOpenRect (-1) 3 (-(1 / 2)) (1 / 2) with hR
  have hg : ContinuousOn (fun v => polarStripMap (p + v)) R :=
    (contDiff_polarStripMap.continuous.comp (continuous_const.add continuous_id)).continuousOn
  have hinj : InjOn (fun v => polarStripMap (p + v)) R := by
    intro v hv w hw hvw
    have h1 : |(p + v) 1| < 3 / 2 := by
      rw [PiLp.add_apply, hp, zero_add, abs_lt]
      exact ⟨by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩
    have h2 : |(p + w) 1| < 3 / 2 := by
      rw [PiLp.add_apply, hp, zero_add, abs_lt]
      exact ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
    have h3 : |(p + v) 0 - (p + w) 0| < 2 * Real.pi := by
      rw [PiLp.add_apply, PiLp.add_apply, add_sub_add_left_eq_sub, abs_lt]
      constructor <;> linarith [hv.1, hv.2.1, hw.1, hw.2.1, Real.pi_gt_three]
    exact add_left_cancel (polarStripMap_injective_of_abs_sub_lt h1 h2 h3 hvw)
  obtain ⟨κ₀, hκ₀s, hκ₀e⟩ :=
    exists_openPartialHomeomorph_of_continuousOn_injOn (isOpen_planeOpenRect _ _ _ _) hg hinj
  refine ⟨κ₀.trans F, ?_, fun v hv => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hκ₀s]
    refine inter_eq_left.mpr fun v hv => hF ?_
    rw [hκ₀e (hκ₀s ▸ hv)]
    change 1 < ‖polarStripMap (p + v)‖ ∧ ‖polarStripMap (p + v)‖ < 2
    rw [norm_polarStripMap, PiLp.add_apply, hp, zero_add,
      abs_of_pos (by linarith [hv.2.2.1] : 0 < 3 / 2 + v 1)]
    exact ⟨by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩
  · have hv' : v ∈ κ₀.source := by
      rw [OpenPartialHomeomorph.trans_source] at hv
      exact hv.1
    change F (κ₀ v) = _
    rw [hκ₀e (hκ₀s ▸ hv')]

theorem eq_and_eq_zero_of_abs_sub_lt {n j k : ℕ} (hj : j < n) (hk : k < n) {m : ℤ}
    (h : |(j : ℝ) - k - n * m| < 1) : j = k ∧ m = 0 := by
  have hz : ((j : ℤ) - k - n * m : ℤ) = 0 := by
    rw [abs_lt] at h
    have h1 : (((j : ℤ) - k - n * m : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h2 : (-1 : ℝ) < (((j : ℤ) - k - n * m : ℤ) : ℝ) := by push_cast; linarith
    have h1' : ((j : ℤ) - k - n * m : ℤ) < 1 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < ((j : ℤ) - k - n * m : ℤ) := by exact_mod_cast h2
    omega
  have hn : (0 : ℤ) < n := by omega
  have hm1 : (n : ℤ) * m < n * 1 := by
    have : (n : ℤ) * m = j - k := by linarith
    rw [this]
    omega
  have hm2 : (n : ℤ) * (-1) < n * m := by
    have : (n : ℤ) * m = j - k := by linarith
    rw [this]
    omega
  have hm1' := (mul_lt_mul_iff_right₀ hn).mp hm1
  have hm2' := (mul_lt_mul_iff_right₀ hn).mp hm2
  have hm : m = 0 := by omega
  subst hm
  constructor
  · omega
  · rfl

theorem homeomorph_mem_of_eqOn_compl {X : Type*} (a : X ≃ X) {K : Set X}
    (ha : EqOn a id Kᶜ) {y : X} (hy : y ∈ K) : a y ∈ K := by
  by_contra hn
  have h1 : a (a y) = a y := ha hn
  have h2 : a y = y := a.injective h1
  apply hn
  rw [h2]
  exact hy

theorem exists_isotopy_smooth_polar_junctions {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] [IsManifold 𝓘(ℝ, Plane) ∞ S] (Φ : OpenPartialHomeomorph Plane S)
    (hΦ : {x : Plane | 1 < ‖x‖ ∧ ‖x‖ < 2} ⊆ Φ.source) {n : ℕ} (hn : 0 < n) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀α : r₀ ≤ 2 * Real.pi / n / 8) (hr₀1 : r₀ ≤ 1 / 4) :
    ∃ J : ℝ → S ≃ₜ S, Continuous (fun p : ℝ × S => J p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (J p.1).symm p.2) ∧ J 0 = Homeomorph.refl S ∧
      (∀ y : Plane, |y 1| < 1 / 2 → ∃ y' : Plane, dist y' y < 2 * r₀ ∧ |y' 1| < 1 / 2 ∧
        J 1 (Φ (polarStripMap y)) = Φ (polarStripMap y')) ∧
      ∃ r > 0, ∀ k : Fin n, ∃ c : OpenPartialHomeomorph Plane S,
        c.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S ∧ ball 0 r ⊆ c.source ∧
        ∀ v ∈ ball (0 : Plane) r,
          J 1 (Φ (polarStripMap (Plane.mk (2 * Real.pi / n * k) 0 + v))) = c v := by
  classical
  set α : ℝ := 2 * Real.pi / n with hαdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hα : 0 < α := div_pos Real.two_pi_pos hnR
  have hnα : (n : ℝ) * α = 2 * Real.pi := by
    rw [hαdef]
    field_simp
  let p : Fin n → Plane := fun k => Plane.mk (α * k) 0
  have hp1 : ∀ k, p k 1 = 0 := fun k => rfl
  have hchart : ∀ k : Fin n, ∃ κ : OpenPartialHomeomorph Plane S,
      κ.source = planeOpenRect (-1) 3 (-(1 / 2)) (1 / 2) ∧
        ∀ v ∈ κ.source, κ v = Φ (polarStripMap (p k + v)) :=
    fun k => exists_polarStrip_chart Φ hΦ (p k) (hp1 k)
  choose κ hκs hκe using hchart
  have hballs : ball (0 : Plane) r₀ ⊆ planeOpenRect (-1) 3 (-(1 / 2)) (1 / 2) := by
    intro v hv
    have h0 := (planeAbsSub_le_dist v 0 0).trans (mem_ball.mp hv).le
    have h1 := (planeAbsSub_le_dist v 0 1).trans (mem_ball.mp hv).le
    simp only [PiLp.zero_apply, sub_zero] at h0 h1
    rw [abs_le] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsep : ∀ j k : Fin n, ∀ v ∈ ball (0 : Plane) r₀, ∀ w ∈ ball (0 : Plane) r₀,
      κ j v = κ k w → j = k := by
    intro j k v hv w hw hjk
    rw [hκe j v (hκs j ▸ hballs hv), hκe k w (hκs k ▸ hballs hw)] at hjk
    have hann : ∀ u ∈ ball (0 : Plane) r₀, ∀ i : Fin n,
        polarStripMap (p i + u) ∈ Φ.source := by
      intro u hu i
      apply hΦ
      change 1 < ‖polarStripMap (p i + u)‖ ∧ ‖polarStripMap (p i + u)‖ < 2
      have hu1 := (planeAbsSub_le_dist u 0 1).trans (mem_ball.mp hu).le
      simp only [PiLp.zero_apply, sub_zero] at hu1
      rw [abs_le] at hu1
      rw [norm_polarStripMap, PiLp.add_apply, hp1, zero_add,
        abs_of_pos (by linarith : 0 < 3 / 2 + u 1)]
      exact ⟨by linarith, by linarith⟩
    have hPi := Φ.injOn (hann v hv j) (hann w hw k) hjk
    have hv1 := (planeAbsSub_le_dist v 0 1).trans (mem_ball.mp hv).le
    have hw1 := (planeAbsSub_le_dist w 0 1).trans (mem_ball.mp hw).le
    have hv0 := (planeAbsSub_le_dist v 0 0).trans (mem_ball.mp hv).le
    have hw0 := (planeAbsSub_le_dist w 0 0).trans (mem_ball.mp hw).le
    simp only [PiLp.zero_apply, sub_zero] at hv1 hw1 hv0 hw0
    rw [abs_le] at hv1 hw1 hv0 hw0
    obtain ⟨-, m, hm⟩ := polarStripMap_eq_polarStripMap
      (by rw [PiLp.add_apply, hp1, zero_add, abs_lt]; constructor <;> linarith)
      (by rw [PiLp.add_apply, hp1, zero_add, abs_lt]; constructor <;> linarith) hPi
    simp only [PiLp.add_apply] at hm
    change α * j + v 0 = α * k + w 0 + 2 * Real.pi * m at hm
    have hkey : |(j : ℝ) - k - n * m| < 1 := by
      have heq : α * ((j : ℝ) - k - n * m) = w 0 - v 0 := by
        rw [← hnα] at hm
        linarith
      have hb : |α * ((j : ℝ) - k - n * m)| < α := by
        rw [heq, abs_lt]
        have : r₀ * 8 ≤ α := by linarith [hr₀α]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hα] at hb
      nlinarith [abs_nonneg ((j : ℝ) - k - n * m)]
    exact Fin.ext (eq_and_eq_zero_of_abs_sub_lt j.2 k.2 hkey).1
  have hT1 : ∀ k : Fin n, ∃ K : Set Plane, IsCompact K ∧ K ⊆ ball 0 r₀ ∧
      ∃ a : ℝ → Plane ≃ₜ Plane, (∀ t, EqOn (a t) id Kᶜ) ∧
        ∃ J' : ℝ → S ≃ₜ S, Continuous (fun q : ℝ × S => J' q.1 q.2) ∧
          Continuous (fun q : ℝ × S => (J' q.1).symm q.2) ∧ J' 0 = Homeomorph.refl S ∧
          (∀ t, EqOn (J' t) id (κ k '' K)ᶜ) ∧
          (∀ t q, q ∈ (κ k).source → J' t (κ k q) = κ k (a t q)) ∧
          ∃ r > 0, ∃ c : OpenPartialHomeomorph Plane S, c.source = ball 0 r ∧
            ball (0 : Plane) r ⊆ ball (0 : Plane) r₀ ∧ (∀ q, c q = κ k (a 1 q)) ∧
            c.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ S := by
    intro k
    obtain ⟨K, hK, hKU, -, a, -, -, -, -, hafix, J', hJ'c, hJ'i, hJ'0, hJ'fix, hframe, r, hr, c,
      hcs, hcU, hca, -, hcmax, -⟩ := exists_isotopy_smoothing_surface_chart (κ k) isOpen_ball
      (mem_ball_self hr₀) (hκs k ▸ hballs)
    exact ⟨K, hK, hKU, a, fun t => (hafix t).1, J', hJ'c, hJ'i, hJ'0, fun t => (hJ'fix t).1,
      fun t q hq => (hframe t q hq).1, r, hr, c, hcs, hcU, hca, hcmax⟩
  choose K hK hKU a hafix J' hJ'c hJ'i hJ'0 hJ'fix hframe r hr c hcs hcU hca hcmax using hT1
  have hdis : Pairwise fun i j => Disjoint (κ i '' K i) (κ j '' K j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    exact hij (hsep j i w (hKU j hw) v (hKU i hv) hvw).symm
  obtain ⟨Jg, hJgc, hJgi, hJgeq, hJgfix, hJgrefl⟩ :=
    Homeomorph.exists_gluing_family_of_pairwise_disjoint J' (fun k => κ k '' K k) hJ'c hJ'i
      (fun k t => hJ'fix k t) hdis
  have hJg0 : Jg 0 = Homeomorph.refl S := hJgrefl 0 fun k => hJ'0 k
  have hJgκ : ∀ k : Fin n, ∀ v ∈ ball (0 : Plane) r₀, Jg 1 (κ k v) = J' k 1 (κ k v) := by
    intro k v hv
    by_cases hin : κ k v ∈ κ k '' K k
    · exact hJgeq k 1 hin
    · have hout : κ k v ∉ ⋃ i, κ i '' K i := by
        rw [mem_iUnion]
        rintro ⟨i, w, hw, hwv⟩
        have hik := hsep i k w (hKU i hw) v hv hwv
        subst hik
        exact hin ⟨w, hw, hwv⟩
      rw [(hJgfix 1).1 hout, hJ'fix k 1 hin]
  have hannu : ∀ u : Plane, |u 1| < 1 / 2 → polarStripMap u ∈ Φ.source := by
    intro u hu
    apply hΦ
    change 1 < ‖polarStripMap u‖ ∧ ‖polarStripMap u‖ < 2
    rw [abs_lt] at hu
    rw [norm_polarStripMap, abs_of_pos (by linarith : 0 < 3 / 2 + u 1)]
    exact ⟨by linarith, by linarith⟩
  have hsmall1 : ∀ u ∈ ball (0 : Plane) r₀, |u 1| < r₀ := by
    intro u hu
    have h := planeAbsSub_le_dist u 0 1
    simp only [PiLp.zero_apply, sub_zero] at h
    exact lt_of_le_of_lt h (mem_ball.mp hu)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set rmin : ℝ := Finset.univ.inf' hne r with hrmin
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hne).mpr fun k _ => hr k
  have hrmin_le : ∀ k, rmin ≤ r k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  refine ⟨Jg, hJgc, hJgi, hJg0, ?_, rmin, hrmin_pos, fun k => ⟨c k, hcmax k, ?_, ?_⟩⟩
  · intro y hy
    by_cases hin : Φ (polarStripMap y) ∈ ⋃ i, κ i '' K i
    · obtain ⟨k, v, hv, hvy⟩ := mem_iUnion.mp hin
      have hvb := hKU k hv
      have havK : a k 1 v ∈ K k := homeomorph_mem_of_eqOn_compl (a k 1).toEquiv (hafix k 1) hv
      have havb := hKU k havK
      have hvs : v ∈ (κ k).source := hκs k ▸ hballs hvb
      have havs : a k 1 v ∈ (κ k).source := hκs k ▸ hballs havb
      have hpv1 : (p k + v) 1 = v 1 := by rw [PiLp.add_apply, hp1, zero_add]
      have hpa1 : (p k + a k 1 v) 1 = a k 1 v 1 := by rw [PiLp.add_apply, hp1, zero_add]
      have hv1 := hsmall1 v hvb
      have hav1 := hsmall1 _ havb
      have hPi : polarStripMap (p k + v) = polarStripMap y := by
        rw [hκe k v hvs] at hvy
        exact Φ.injOn (hannu _ (by rw [hpv1]; linarith)) (hannu y hy) hvy
      obtain ⟨hy1, m, hm⟩ := polarStripMap_eq_polarStripMap
        (by rw [hpv1]; rw [abs_lt] at hv1 ⊢; constructor <;> linarith)
        (by rw [abs_lt] at hy ⊢; constructor <;> linarith) hPi
      set y' : Plane := Plane.mk ((p k + a k 1 v) 0 - 2 * Real.pi * m) (a k 1 v 1) with hy'
      have hy'P : polarStripMap y' = polarStripMap (p k + a k 1 v) := by
        have h1 : y' = Plane.mk ((p k + a k 1 v) 0 + 2 * Real.pi * ((-m : ℤ) : ℝ))
            ((p k + a k 1 v) 1) := by
          rw [hy', hpa1]
          push_cast
          ring_nf
        have h2 : Plane.mk ((p k + a k 1 v) 0) ((p k + a k 1 v) 1) = p k + a k 1 v := by
          ext i
          fin_cases i <;> rfl
        rw [h1, polarStripMap_add_two_pi_mul, h2]
      have hdist : dist y' y = dist (a k 1 v) v := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        ext i
        fin_cases i
        · change (p k + a k 1 v) 0 - 2 * Real.pi * m - y 0 = a k 1 v 0 - v 0
          simp only [PiLp.add_apply] at hm ⊢
          linarith
        · change a k 1 v 1 - y 1 = a k 1 v 1 - v 1
          rw [← hy1, hpv1]
      refine ⟨y', ?_, ?_, ?_⟩
      · rw [hdist]
        calc dist (a k 1 v) v ≤ dist (a k 1 v) 0 + dist v 0 := dist_triangle_right _ _ _
          _ < r₀ + r₀ := add_lt_add (mem_ball.mp havb) (mem_ball.mp hvb)
          _ = 2 * r₀ := by ring
      · change |a k 1 v 1| < 1 / 2
        linarith
      · rw [← hvy, hJgκ k v hvb, hframe k 1 v hvs, hκe k _ havs, hy'P]
    · exact ⟨y, by rw [dist_self]; exact mul_pos two_pos hr₀, hy, (hJgfix 1).1 hin⟩
  · exact (ball_subset_ball (hrmin_le k)).trans (hcs k).symm.subset
  · intro v hv
    have hvk : v ∈ ball (0 : Plane) (r k) := ball_subset_ball (hrmin_le k) hv
    have hv0 : v ∈ ball (0 : Plane) r₀ := hcU k hvk
    have hvs : v ∈ (κ k).source := hκs k ▸ hballs hv0
    change Jg 1 (Φ (polarStripMap (p k + v))) = c k v
    rw [← hκe k v hvs, hJgκ k v hv0, hframe k 1 v hvs, hca]

theorem exists_isotopy_smooth_arc_chart {S : Type*} [TopologicalSpace S] [T2Space S]
    (κ : OpenPartialHomeomorph Plane S) (b : OpenPartialHomeomorph S Plane)
    {τa τb ρ₀ W : ℝ} (hρ₀ : 0 < ρ₀) (hW : 0 < W) (hab : τa + 2 * ρ₀ < τb - 2 * ρ₀)
    (hR : planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W ⊆ κ.source)
    (hRb : ∀ v ∈ planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W, κ v ∈ b.source)
    (hsa : ContDiffOn ℝ ∞ (fun v => b (κ v)) (ball (Plane.mk τa 0) ρ₀))
    (hsb : ContDiffOn ℝ ∞ (fun v => b (κ v)) (ball (Plane.mk τb 0) ρ₀))
    (hda : ∀ v ∈ ball (Plane.mk τa 0) ρ₀,
      LinearMap.det (fderiv ℝ (fun v => b (κ v)) v : Plane →ₗ[ℝ] Plane) ≠ 0)
    (hdb : ∀ v ∈ ball (Plane.mk τb 0) ρ₀,
      LinearMap.det (fderiv ℝ (fun v => b (κ v)) v : Plane →ₗ[ℝ] Plane) ≠ 0) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∃ δ > 0, δ < W ∧ ∃ h : Plane ≃ₜ Plane,
      (∀ v : Plane, |v 1| < δ → (v 0 ≤ τa - ρ ∨ τb + ρ ≤ v 0) → h v = v) ∧
      (∀ v ∈ planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ, κ (h v) ∈ b.source) ∧
      ContDiffOn ℝ ∞ (fun v => b (κ (h v))) (planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ) ∧
      (∀ v ∈ planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ,
        LinearMap.det (fderiv ℝ (fun v => b (κ (h v))) v : Plane →ₗ[ℝ] Plane) ≠ 0) ∧
      ∃ G : ℝ → S ≃ₜ S, Continuous (fun q : ℝ × S => G q.1 q.2) ∧
        Continuous (fun q : ℝ × S => (G q.1).symm q.2) ∧ G 0 = Homeomorph.refl S ∧
        (∀ t, EqOn (G t) id (κ '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W)ᶜ) ∧
        ∀ v ∈ κ.source, G 1 (κ v) = κ (h v) := by
  set R₀ := planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W with hR₀
  have hcont : ContinuousOn (fun v => b (κ v)) R₀ :=
    b.continuousOn.comp (κ.continuousOn.mono hR) hRb
  have hinj : InjOn (fun v => b (κ v)) R₀ := fun x hx y hy hxy =>
    κ.injOn (hR hx) (hR hy) (b.injOn (hRb x hx) (hRb y hy) hxy)
  obtain ⟨ρ, hρ, hρρ₀, h, hhid, δ, hδ, hδW, hends, hsm, hdet⟩ :=
    exists_homeomorph_smooth_arc hρ₀ hW hab hcont hinj isOpen_ball isOpen_ball
      (mem_ball_self hρ₀) (mem_ball_self hρ₀) hsa hsb hda hdb
  have hab' : τa - 3 * ρ < τb + 3 * ρ := by linarith
  have hsubR : planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W ⊆ R₀ := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2.1], hv.2.2.1, hv.2.2.2⟩
  have hopenC : planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W ⊆
      planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W := fun v hv =>
    ⟨hv.1.le, hv.2.1.le, hv.2.2.1.le, hv.2.2.2.le⟩
  have hmaps : ∀ v ∈ planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ, κ (h v) ∈ b.source := by
    intro v hv
    have hv' : v ∈ planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W :=
      ⟨hv.1, hv.2.1, by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩
    exact hRb _ (hsubR (hopenC (homeomorph_mem_of_eqOn_compl h.toEquiv hhid hv')))
  obtain ⟨D, hDc, hDi, hD0, hD1, hDfix⟩ :=
    exists_isotopy_eqOn_compl_planeOpenRect hab' (by linarith : -W < W) h hhid
  set C := planeRect (τa - 3 * ρ) (τb + 3 * ρ) (-W) W with hC
  have hCc : IsCompact C := isCompact_planeRect hab' (by linarith)
  have hCt : C ⊆ κ.symm.target := by
    rw [OpenPartialHomeomorph.symm_target]
    exact hsubR.trans hR
  have hfix : ∀ t, EqOn (D t) id Cᶜ ∧ EqOn (D t).symm id Cᶜ := fun t =>
    ⟨(hDfix t).1.mono (compl_subset_compl.mpr hopenC),
      (hDfix t).2.mono (compl_subset_compl.mpr hopenC)⟩
  obtain ⟨G, hGc, hGi, hGe, hGfix⟩ :=
    κ.symm.exists_conjugate_homeomorph_family D hDc hDi hCc hCt hfix
  have hG0 : G 0 = Homeomorph.refl S := by
    refine Homeomorph.ext fun y => ?_
    rw [(hGe 0 y).1, hD0]
    by_cases hy : y ∈ κ.target
    · rw [κ.symm.conjugateMap_of_mem _ hy]
      exact κ.right_inv hy
    · exact κ.symm.conjugateMap_of_notMem _ hy
  refine ⟨ρ, hρ, hρρ₀, δ, hδ, hδW, h, hends, hmaps, hsm, hdet, G, hGc, hGi, hG0,
    fun t y hy => ?_, fun v hv => ?_⟩
  · refine (hGfix t).1 fun hy' => hy ?_
    rw [OpenPartialHomeomorph.symm_symm] at hy'
    exact image_mono hsubR hy'
  · rw [(hGe 1 (κ v)).1, κ.symm.conjugateMap_of_mem _ (κ.map_source hv)]
    change κ (D 1 (κ.symm (κ v))) = κ (h v)
    rw [κ.left_inv hv, hD1]

end DifferentialGeometry.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/AnnulusCoreSteps.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Determinant.lean ======
section


open scoped ContDiff Manifold

namespace IsLocalDiffeomorphAt

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {n : WithTop ℕ∞} {f : E → E} {x : E}

theorem det_fderiv_ne_zero (hf : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) n f x)
    (hn : n ≠ 0) : LinearMap.det (fderiv 𝕜 f x : E →ₗ[𝕜] E) ≠ 0 := by
  let e : E ≃L[𝕜] E :=
    (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm.trans
      ((hf.mfderivToContinuousLinearEquiv hn).trans
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f x)))
  have he : (e : E →L[𝕜] E) = fderiv 𝕜 f x := by
    change (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f x)).toContinuousLinearMap ∘L
      (hf.mfderivToContinuousLinearEquiv hn : _).toContinuousLinearMap ∘L
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm.toContinuousLinearMap = fderiv 𝕜 f x
    rw [hf.mfderivToContinuousLinearEquiv_coe hn, mfderiv_eq_fderiv]
    ext v
    simp
  rw [← he]
  exact e.toLinearEquiv.isUnit_det'.ne_zero

end IsLocalDiffeomorphAt
end
-- ====== end DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Determinant.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Locus.lean ======
section


open Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]

theorem isOpen_setOf_isLocalDiffeomorphAt
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G) (n : WithTop ℕ∞) (f : M → N) :
    IsOpen {x | IsLocalDiffeomorphAt I J n f x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨φ, hx, hφ⟩
  exact Filter.mem_of_superset (φ.open_source.mem_nhds hx) (fun y hy => ⟨φ, hy, hφ⟩)
end
-- ====== end DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Locus.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PlaneRectTube.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

theorem exists_planeRect_subset_of_axis_subset {a b : ℝ} {U : Set Plane}
    (hU : IsOpen U) (haxis : ∀ t ∈ Icc a b, Plane.mk t 0 ∈ U) :
    ∃ δ > 0, planeRect a b (-δ) δ ⊆ U := by
  let e : (ℝ × ℝ) ≃L[ℝ] Plane :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm
  have he (p : ℝ × ℝ) : e p = Plane.mk p.1 p.2 := rfl
  have hprod : Icc a b ×ˢ ({0} : Set ℝ) ⊆ e ⁻¹' U := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain rfl : y = 0 := hy
    exact haxis t ht
  obtain ⟨A, B, -, hB, hA, h0B, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton
      (hU.preimage e.continuous) hprod
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h0B rfl))
  refine ⟨r / 2, half_pos hr, fun v hv => ?_⟩
  have hvB : v 1 ∈ B := by
    apply hball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩
  have h : e (v 0, v 1) ∈ U := hAB ⟨hA ⟨hv.1, hv.2.1⟩, hvB⟩
  have hv' : e (v 0, v 1) = v := by
    rw [he]
    ext i
    fin_cases i <;> rfl
  exact hv' ▸ h

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PlaneRectTube.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PlaneRectNeighborhood.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

theorem ball_subset_planeRect {x : Plane} {r a b c d : ℝ}
    (ha : a ≤ x 0 - r) (hb : x 0 + r ≤ b)
    (hc : c ≤ x 1 - r) (hd : x 1 + r ≤ d) :
    ball x r ⊆ planeRect a b c d := by
  intro y hy
  have h0 := (planeAbsSub_le_dist y x 0).trans_lt (mem_ball.mp hy)
  have h1 := (planeAbsSub_le_dist y x 1).trans_lt (mem_ball.mp hy)
  rw [abs_lt] at h0 h1
  exact ⟨by linarith [h0.1], by linarith [h0.2],
    by linarith [h1.1], by linarith [h1.2]⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PlaneRectNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfaceArcSmoothing.lean ======
section


open Set Metric Filter Topology Manifold
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]

theorem exists_smooth_arc_in_charts (h : M ≃ₜ N)
    (a : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) Plane M ∞)
    (b : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) N Plane ∞)
    {τa τb ρ₀ W : ℝ} (hρ₀ : 0 < ρ₀) (hρW : ρ₀ ≤ W)
    (hab : τa + 2 * ρ₀ < τb - 2 * ρ₀)
    (hR : planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W ⊆ a.source)
    (hRb : ∀ v ∈ planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W, h (a v) ∈ b.source)
    (hends : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h
      (a '' (ball (Plane.mk τa 0) ρ₀ ∪ ball (Plane.mk τb 0) ρ₀))) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∃ δ > 0, δ < W ∧ ∃ g : M ≃ₜ N,
      EqOn g h (a '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W)ᶜ ∧
      g '' (a '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W) =
        h '' (a '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W) ∧
      (∀ v ∈ a.source, |v 1| < δ → (v 0 ≤ τa - ρ ∨ τb + ρ ≤ v 0) →
        g (a v) = h (a v)) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g
        (a '' planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ) ∧
      g '' (a '' planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ) ⊆ b.source ∧
      ∀ x ∉ a '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W,
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h x →
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g x := by
  let R := planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W
  let K := a '' R
  have hW : 0 < W := hρ₀.trans_le hρW
  have hK : IsCompact K := (isCompact_planeRect (by linarith) (by linarith)).image_of_continuousOn
    (a.toOpenPartialHomeomorph.continuousOn.mono hR)
  have hballs : ball (Plane.mk τa 0) ρ₀ ∪ ball (Plane.mk τb 0) ρ₀ ⊆ R := by
    apply union_subset
    · apply ball_subset_planeRect <;>
        norm_num [Schoenflies.Plane.mk] <;> linarith
    · apply ball_subset_planeRect <;>
        norm_num [Schoenflies.Plane.mk] <;> linarith
  let κ := a.toOpenPartialHomeomorph.trans h.toOpenPartialHomeomorph
  have hκR : R ⊆ κ.source := fun v hv => ⟨hR hv, trivial⟩
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
      (fun v => b (κ v)) (ball (Plane.mk τa 0) ρ₀ ∪ ball (Plane.mk τb 0) ρ₀) := by
    intro v
    exact ((a.isLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
      (hR (hballs v.property))).comp 𝓘(ℝ, Plane) _
      (hends ⟨a v, ⟨v, v.property, rfl⟩⟩)).comp 𝓘(ℝ, Plane) _
      (b.isLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (hRb v (hballs v.property)))
  have hleft : ContDiffOn ℝ ∞ (fun v => b (κ v)) (ball (Plane.mk τa 0) ρ₀) :=
    hlocal.contMDiffOn.contDiffOn.mono subset_union_left
  have hright : ContDiffOn ℝ ∞ (fun v => b (κ v)) (ball (Plane.mk τb 0) ρ₀) :=
    hlocal.contMDiffOn.contDiffOn.mono subset_union_right
  obtain ⟨ρ, hρ, hρρ₀, δ, hδ, hδW, η, hηends, hmaps, hsm, hdet,
    G, -, -, -, hGfix, hGκ⟩ :=
    DifferentialGeometry.Manifold.exists_isotopy_smooth_arc_chart κ b.toOpenPartialHomeomorph
      hρ₀ hW hab hκR hRb hleft hright
      (fun v hv => (hlocal ⟨v, Or.inl hv⟩).det_fderiv_ne_zero (by simp))
      (fun v hv => (hlocal ⟨v, Or.inr hv⟩).det_fderiv_ne_zero (by simp))
  let g := h.trans (G 1)
  let T := planeOpenRect (τa - 3 * ρ) (τb + 3 * ρ) (-δ) δ
  have hT : IsOpen T := isOpen_planeOpenRect _ _ _ _
  have hTR : T ⊆ R := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2.1],
      by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩
  have hframe (v : Plane) (hv : v ∈ a.source) : g (a v) = κ (η v) :=
    hGκ v ⟨hv, trivial⟩
  have hgout : EqOn g h Kᶜ := by
    intro x hx
    apply hGfix 1
    rintro ⟨v, hv, heq⟩
    exact hx ⟨v, hv, h.injective heq⟩
  have hgK : g '' K = h '' K := by
    apply compl_injective
    rw [← g.image_compl, ← h.image_compl]
    exact image_congr fun x hx => hgout hx
  have hglocal : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (a '' T) := by
    rintro ⟨x, v, hv, rfl⟩
    let ψ : Plane → Plane := fun w => b (κ (η w))
    have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ ψ v := by
      apply
        DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
          hT hv hsm.contMDiffOn
      have hinv : (fderiv ℝ ψ v).IsInvertible :=
        ⟨(fderiv ℝ ψ v).toContinuousLinearEquivOfDetNeZero (hdet v hv),
          ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
      simpa only [mfderiv_eq_fderiv] using! hinv
    have hψb : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
        (fun w => b.symm (ψ w)) v :=
      hψ.comp 𝓘(ℝ, Plane) N
        (b.symm.isLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (b.map_source (hmaps v hv)))
    have hva : v ∈ a.source := hR (hTR hv)
    have hav : a.symm (a v) = v := a.left_inv hva
    have hlift : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
        (fun y => b.symm (ψ (a.symm y))) (a v) :=
      (a.symm.isLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (a.map_source hva)).comp
        𝓘(ℝ, Plane) N (g := fun w => b.symm (ψ w))
        (by simpa only [hav] using hψb)
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (g := fun y =>
      b.symm (ψ (a.symm y))) _ hlift
    have hTa : IsOpen (a '' T) :=
      a.toOpenPartialHomeomorph.isOpen_image_of_subset_source hT (hTR.trans hR)
    filter_upwards [hTa.mem_nhds ⟨v, hv, rfl⟩] with y hy
    obtain ⟨w, hw, rfl⟩ := hy
    have haw : a.symm (a w) = w := a.left_inv (hR (hTR hw))
    rw [haw, hframe w (hR (hTR hw))]
    exact (b.toPartialEquiv.left_inv (hmaps w hw)).symm
  refine ⟨ρ, hρ, hρρ₀, δ, hδ, hδW, g, hgout, hgK, ?_, hglocal, ?_, ?_⟩
  · intro v hv hδv hend
    rw [hframe v hv, hηends v hδv hend]
    rfl
  · rintro y ⟨x, ⟨v, hv, rfl⟩, rfl⟩
    rw [hframe v (hR (hTR hv))]
    exact hmaps v hv
  · intro x hx hlocalx
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (g := h) _ hlocalx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hgout hy

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfaceArcSmoothing.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfaceSegmentSmoothing.lean ======
section


open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]

theorem exists_smooth_segment_in_charts (h : M ≃ₜ N)
    (a : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) Plane M ∞)
    (b : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) N Plane ∞)
    {τa τb ρ₀ W : ℝ} (hρ₀ : 0 < ρ₀) (hρW : ρ₀ ≤ W)
    (hab : τa + 2 * ρ₀ < τb - 2 * ρ₀)
    (hR : planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W ⊆ a.source)
    (hRb : ∀ v ∈ planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W, h (a v) ∈ b.source)
    (hends : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h
      (a '' (ball (Plane.mk τa 0) ρ₀ ∪ ball (Plane.mk τb 0) ρ₀)))
    (has : ∀ t ∈ Icc (0 : ℝ) 1, Plane.mk t 0 ∈ a.source)
    (htail : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ τa ∨ τb ≤ t →
      IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h (a (Plane.mk t 0))) :
    ∃ g : M ≃ₜ N,
      EqOn g h (a '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W)ᶜ ∧
      g '' (a '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W) =
        h '' (a '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (a (Plane.mk t 0))) ∧
      ∀ x ∉ a '' planeRect (τa - 3 * ρ₀) (τb + 3 * ρ₀) (-W) W,
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h x →
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g x := by
  obtain ⟨ρ, hρ, -, δ, hδ, -, g, hgout, hgimage, hgends, hglocal, -, hgpreserve⟩ :=
    h.exists_smooth_arc_in_charts a b hρ₀ hρW hab hR hRb hends
  refine ⟨g, hgout, hgimage, ?_, hgpreserve⟩
  intro t ht
  by_cases htin : τa - 3 * ρ < t ∧ t < τb + 3 * ρ
  · apply hglocal ⟨a (Plane.mk t 0), Plane.mk t 0, ?_, rfl⟩
    change τa - 3 * ρ < t ∧ t < τb + 3 * ρ ∧ -δ < 0 ∧ 0 < δ
    exact ⟨htin.1, htin.2, by linarith, hδ⟩
  · have htends : t < τa - ρ ∨ τb + ρ < t := by
      rcases le_or_gt t (τa - 3 * ρ) with hleft | hleft
      · exact Or.inl (by linarith)
      · exact Or.inr (by have hr := not_lt.mp (fun hr => htin ⟨hleft, hr⟩); linarith)
    have hth : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h (a (Plane.mk t 0)) :=
      htail t ht (htends.elim (fun h => Or.inl (by linarith))
        (fun h => Or.inr (by linarith)))
    let V := a.source ∩ {v : Plane | |v 1| < δ} ∩
      {v : Plane | v 0 < τa - ρ ∨ τb + ρ < v 0}
    have hV : IsOpen V := (a.open_source.inter
      (isOpen_lt (Plane.continuous_coord 1).abs continuous_const)).inter
      ((isOpen_lt (Plane.continuous_coord 0) continuous_const).union
        (isOpen_lt continuous_const (Plane.continuous_coord 0)))
    have htV : Plane.mk t 0 ∈ V := ⟨⟨has t ht, by simpa using hδ⟩, htends⟩
    have hVa : V ⊆ a.source := fun _ hv => hv.1.1
    have hVaopen : IsOpen (a '' V) :=
      a.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV hVa
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (g := h) _ hth
    filter_upwards [hVaopen.mem_nhds ⟨Plane.mk t 0, htV, rfl⟩] with y hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact hgends v hv.1.1 hv.1.2 (hv.2.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfaceSegmentSmoothing.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfaceSegmentSupport.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]

theorem exists_smooth_segment_within (h : M ≃ₜ N)
    (a : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) Plane M ∞)
    (b : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) N Plane ∞)
    (has : ∀ t ∈ Icc (0 : ℝ) 1, Plane.mk t 0 ∈ a.source)
    (hbs : ∀ t ∈ Icc (0 : ℝ) 1, h (a (Plane.mk t 0)) ∈ b.source)
    (h0 : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h (a (Plane.mk 0 0)))
    (h1 : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h (a (Plane.mk 1 0)))
    {U : Set M} (hU : IsOpen U)
    (hsegment : ∀ t ∈ Ioo (0 : ℝ) 1, a (Plane.mk t 0) ∈ U) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ ∃ g : M ≃ₜ N,
      EqOn g h Kᶜ ∧ g '' K = h '' K ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (a (Plane.mk t 0))) ∧
      ∀ x ∉ K, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h x →
        IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g x := by
  let L := a.source ∩ a ⁻¹' {x | IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h x}
  have hL : IsOpen L := a.toOpenPartialHomeomorph.isOpen_inter_preimage
    (isOpen_setOf_isLocalDiffeomorphAt _ _ _ h)
  let σ : ℝ → Plane := fun t => Plane.mk t 0
  let e : Plane ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hσ : Continuous σ := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have h0L : σ 0 ∈ L := ⟨has 0 ⟨le_rfl, zero_le_one⟩, h0⟩
  have h1L : σ 1 ∈ L := ⟨has 1 ⟨zero_le_one, le_rfl⟩, h1⟩
  obtain ⟨r0, hr0, hball0⟩ := Metric.mem_nhds_iff.mp ((hL.preimage hσ).mem_nhds h0L)
  obtain ⟨r1, hr1, hball1⟩ := Metric.mem_nhds_iff.mp ((hL.preimage hσ).mem_nhds h1L)
  let η := min (1 / 8 : ℝ) (min r0 r1 / 4)
  have hη : 0 < η := lt_min (by norm_num) (div_pos (lt_min hr0 hr1) (by norm_num))
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηr : η ≤ min r0 r1 / 4 := min_le_right _ _
  have hηr0 : η < r0 := by linarith [min_le_left r0 r1]
  have hηr1 : η < r1 := by linarith [min_le_right r0 r1]
  have hleft : ∀ t ∈ Icc (0 : ℝ) η, σ t ∈ L := by
    intro t ht
    apply hball0
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hright : ∀ t ∈ Icc (1 - η) (1 : ℝ), σ t ∈ L := by
    intro t ht
    apply hball1
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ra, hra, hballa⟩ := Metric.mem_nhds_iff.mp
    (hL.mem_nhds (hleft η ⟨hη.le, le_rfl⟩))
  obtain ⟨rb, hrb, hballb⟩ := Metric.mem_nhds_iff.mp
    (hL.mem_nhds (hright (1 - η) ⟨le_rfl, by linarith⟩))
  let O := a.source ∩ a ⁻¹' (U ∩ h ⁻¹' b.source)
  have hO : IsOpen O := a.toOpenPartialHomeomorph.isOpen_inter_preimage
    (hU.inter (b.open_source.preimage h.continuous))
  have haxis : ∀ t ∈ Icc (η / 2) (1 - η / 2), Plane.mk t 0 ∈ O := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨has t ht01, hsegment t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hbs t ht01⟩
  obtain ⟨W, hW, hrect⟩ := exists_planeRect_subset_of_axis_subset hO haxis
  let ρ := min W (min ra (min rb (η / 8)))
  have hρ : 0 < ρ := lt_min hW (lt_min hra (lt_min hrb (div_pos hη (by norm_num))))
  have hρW : ρ ≤ W := min_le_left _ _
  have hρa : ρ ≤ ra := (min_le_right _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ rb := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρη : ρ ≤ η / 8 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hab : η + 2 * ρ < (1 - η) - 2 * ρ := by linarith
  let R := planeRect (η - 3 * ρ) ((1 - η) + 3 * ρ) (-W) W
  have hRO : R ⊆ O := by
    intro v hv
    apply hrect
    exact ⟨by linarith [hv.1], by linarith [hv.2.1], hv.2.2⟩
  have hends : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h
      (a '' (ball (Plane.mk η 0) ρ ∪ ball (Plane.mk (1 - η) 0) ρ)) := by
    rintro ⟨x, v, hv, rfl⟩
    rcases hv with hv | hv
    · exact (hballa (ball_subset_ball hρa hv)).2
    · exact (hballb (ball_subset_ball hρb hv)).2
  have htail : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ η ∨ 1 - η ≤ t →
      IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h (a (Plane.mk t 0)) := by
    intro t ht hend
    exact hend.elim (fun hl => (hleft t ⟨ht.1, hl⟩).2)
      (fun hr => (hright t ⟨hr, ht.2⟩).2)
  obtain ⟨g, hgout, hgimage, hgsmooth, hgpreserve⟩ := h.exists_smooth_segment_in_charts a b
    hρ hρW hab (fun _ hv => (hRO hv).1) (fun _ hv => (hRO hv).2.2) hends has htail
  refine ⟨a '' R, ?_, ?_, g, hgout, hgimage, hgsmooth, hgpreserve⟩
  · exact (isCompact_planeRect (by linarith) (by linarith)).image_of_continuousOn
      (a.toOpenPartialHomeomorph.continuousOn.mono (fun _ hv => (hRO hv).1))
  · rintro _ ⟨v, hv, rfl⟩
    exact (hRO hv).2.1

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfaceSegmentSupport.lean ======
