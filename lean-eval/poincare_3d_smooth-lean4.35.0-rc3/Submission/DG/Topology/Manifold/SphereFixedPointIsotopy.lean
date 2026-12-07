-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SpherePlanarChart.lean, DifferentialGeometry/Geometry/VectorField/ConstantPushforward.lean, DifferentialGeometry/Topology/Manifold/SquareFlowIsotopy.lean, DifferentialGeometry/Topology/Manifold/RelativeSquareIsotopy.lean, DifferentialGeometry/Topology/Manifold/CompactPlanarIsotopy.lean, DifferentialGeometry/Topology/Manifold/ChartSupportedDiffeomorph.lean, DifferentialGeometry/Topology/Manifold/ChartSupportedIsotopy.lean, DifferentialGeometry/Topology/Manifold/SphereRelativeIsotopy.lean, DifferentialGeometry/Topology/Manifold/SphereFixedPointIsotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.Deriv.Add
import Submission.DG.Bundle.VectorField.Pushforward
import Submission.DG.Analysis.ODE.Flow.Planar.RelativeSquareFlow
import Submission.DG.Analysis.Calculus.Interpolation.RelativeRectangleDiffeomorph
import Submission.DG.Analysis.ODE.Flow.Planar.SquareExitTime
import Submission.DG.Topology.Manifold.RectangleFieldDeformation
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Topology.Manifold.ChartSupportedExtension
import Submission.DG.Topology.Manifold.PlanarChartGermIsotopy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SpherePlanarChart.lean ======
section


noncomputable section
open Set Metric Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem exists_smooth_planar_chart_sphere
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ,
      e.source = {v}ᶜ ∧ e.target = univ ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' 2 v
  let L := Complex.orthonormalBasisOneI.repr.symm
  let e := s.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hs : s ∈ IsManifold.maximalAtlas (𝓡 2) ∞
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsManifold.subset_maximalAtlas ⟨v, rfl⟩
  have hss : e.source = s.source := by simp [e]
  have hst : s.target = univ := stereographic'_target v
  have het : e.target = univ := by simp [e, hst]
  refine ⟨e, hss.trans (stereographic'_source v), het, ?_, ?_⟩
  · intro x hx
    have hxs : x ∈ s.source := hss ▸ hx
    exact (L.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas hs hxs)).contMDiffWithinAt
  · intro z _
    have hsz : L.symm z ∈ s.target := hst ▸ mem_univ _
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hs hsz).comp z
      L.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SpherePlanarChart.lean ======

-- ====== begin DifferentialGeometry/Geometry/VectorField/ConstantPushforward.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_pushforward_const
    [FiniteDimensional ℝ E]
    (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (c : E) :
    ContDiff ℝ ∞ (DifferentialGeometry.Diffeomorph.pushforward f (fun _ ↦ c)) := by
  have hc : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun z ↦ (⟨z, c⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact contMDiff_vectorSpace_iff_contDiff.mp
    (DifferentialGeometry.Diffeomorph.pushforward_contMDiff f hc)

theorem pushforward_const_ne_zero
    (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) {c : E} (hc : c ≠ 0) (x : E) :
    DifferentialGeometry.Diffeomorph.pushforward f (fun _ ↦ c) x ≠ 0 := by
  intro hz
  have hi := DifferentialGeometry.Diffeomorph.pushforward_image f (fun _ ↦ c) (f.symm x)
  rw [f.apply_symm_apply] at hi
  have he : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (f.symm x) c = 0 := hi.symm.trans hz
  have hback := DifferentialGeometry.Diffeomorph.mfderiv_symm_self f (f.symm x) c
  rw [he, map_zero] at hback
  exact hc hback.symm

private theorem pushforward_modelSpace_apply
    (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (c x : E) :
    DifferentialGeometry.Diffeomorph.pushforward f (fun _ ↦ c) x =
      fderiv ℝ f (f.symm x) c := by
  have h := DifferentialGeometry.Diffeomorph.pushforward_image f (fun _ ↦ c) (f.symm x)
  rw [f.apply_symm_apply, mfderiv_eq_fderiv] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem tsupport_pushforward_const_sub_subset
    (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (c : E) :
    let W : E → E := DifferentialGeometry.Diffeomorph.pushforward f (fun _ ↦ c)
    tsupport (fun x ↦ W x - c) ⊆
      tsupport (fun x ↦ f x - x) := by
  dsimp only
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hxt
  have he : (f : E → E) =ᶠ[𝓝 x] id :=
    (notMem_tsupport_iff_eventuallyEq.mp hxt).mono (fun _ h ↦ sub_eq_zero.mp h)
  have hfx : f x = x := he.eq_of_nhds
  have hfi : f.symm x = x := by
    apply f.injective
    exact (f.apply_symm_apply x).trans hfx.symm
  have hdf : fderiv ℝ f x = ContinuousLinearMap.id ℝ E :=
    he.fderiv_eq.trans (fderiv_id)
  apply hx
  exact sub_eq_zero.mpr ((pushforward_modelSpace_apply f c x).trans (by
    rw [hfi, hdf, ContinuousLinearMap.id_apply]))

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_pushforward_const_orbit
    (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (c x : E) (t : ℝ) :
    HasDerivAt (fun t ↦ f (f.symm x + t • c))
      (DifferentialGeometry.Diffeomorph.pushforward f (fun _ ↦ c)
        (f (f.symm x + t • c)) : E) t := by
  have he := pushforward_modelSpace_apply f c (f (f.symm x + t • c))
  rw [f.symm_apply_apply] at he
  rw [he]
  have ht : HasDerivAt (fun t : ℝ ↦ f.symm x + t • c) c t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const c).const_add (f.symm x)
  exact (f.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht

end DifferentialGeometry.Geometry.VectorField
end
end
-- ====== end DifferentialGeometry/Geometry/VectorField/ConstantPushforward.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SquareFlowIsotopy.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Analysis

theorem exists_relative_isotopy_of_square_flow
    (f : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞) {δ : ℝ} (hδ : 0 < δ)
    (hffixed : ∀ z : ℂ, z.re ≤ δ ∨ 1 - δ ≤ z.re ∨ z.im ≤ δ ∨ 1 - δ ≤ z.im → f z = z)
    {v : ℝ × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : ℝ → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2))
    (hnz : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z t,
      HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z : ℂ,
      z.re ≤ δ ∨ 1 - δ ≤ z.re ∨ z.im ≤ δ ∨ 1 - δ ≤ z.im → v (p, z) = 1)
    (hzero : ∀ t z, φ 0 t z = f (f.symm z + t • (1 : ℂ)))
    (hone : ∀ t z, φ 1 t z = z + t • (1 : ℂ)) :
    ∃ H : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ H q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (H q.1).symm q.2) ∧
      H 0 = f ∧ H 1 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      (∀ p, HasCompactSupport (fun z ↦ H p z - z)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ p z,
        z.re ≤ ε ∨ 1 - ε ≤ z.re ∨ z.im ≤ ε ∨ 1 - ε ≤ z.im → H p z = z := by
  let Q : Set ℂ := Complex.reProdIm (Icc 0 1) (Icc 0 1)
  have hunit (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (z : ℂ)
      (hz : z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im) : v (p, z) = 1 := by
    apply hfixed p hp z
    rcases hz with hz | hz | hz | hz
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  obtain ⟨τ, hτ, hpos, hhit, huniq, _⟩ := exists_smooth_square_exitTime
    (hv.comp (contDiff_fst.fst.prodMk contDiff_snd))
    (fun p : ℝ × ℝ ↦ φ p.1) (hφ.comp (contDiff_fst.fst.prodMk contDiff_snd))
    (ζ := fun p : ℝ × ℝ ↦ p.2 • Complex.I) (by fun_prop)
    (S := Icc 0 1 ×ˢ Icc 0 1) (fun p hp ↦ hnz p.1 hp.1)
    (fun p hp ↦ hderiv p.1 hp.1) (fun p hp ↦ hunit p.1 hp.1) (by
      intro p hp
      simpa [Complex.real_smul] using
        And.intro (show (0 : ℝ) ∈ Ico 0 1 by norm_num) hp.2)
  have hstart (t y : ℝ) : φ 0 t (y • Complex.I) = f ((t : ℂ) + y • Complex.I) := by
    have hseed : f (y • Complex.I) = y • Complex.I :=
      hffixed _ (Or.inl (by simpa [Complex.real_smul] using hδ.le))
    have hseedinv : f.symm (y • Complex.I) = y • Complex.I := by
      apply f.injective
      exact (f.apply_symm_apply _).trans hseed.symm
    rw [hzero, hseedinv]
    simp [Complex.real_smul, add_comm]
  have hright (y : ℝ) : f (1 + y • Complex.I) = 1 + y • Complex.I :=
    hffixed _ (Or.inr (Or.inl (by simp [Complex.real_smul]; linarith)))
  have hτzero (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : τ (0, y) = 1 := by
    apply (huniq (0, y) ⟨by norm_num, hy⟩ 1 ?_).symm
    rw [hstart]
    simp only [Complex.ofReal_one, hright, Complex.add_re, Complex.one_re,
      Complex.smul_re, Complex.I_re, smul_eq_mul, mul_zero, add_zero]
  have hτone (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : τ (1, y) = 1 := by
    apply (huniq (1, y) ⟨by norm_num, hy⟩ 1 ?_).symm
    rw [hone]
    simp [Complex.real_smul]
  have hezero (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : rightEdgeExitMap φ τ (0, y) = y := by
    simp only [rightEdgeExitMap, hτzero y hy, hstart, Complex.ofReal_one, hright]
    simp [Complex.real_smul]
  have heone (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : rightEdgeExitMap φ τ (1, y) = y := by
    simp [rightEdgeExitMap, hτone y hy, hone, Complex.real_smul]
  obtain ⟨D, hDone, F, G, hF, hG, hend, ε, hε, hεhalf, hprop⟩ :=
    exists_boundary_fixed_square_reconstruction hv φ hφ hδ hnz hderiv hfixed hτ
      (fun p hp y hy ↦ hpos (p, y) ⟨hp, hy⟩) (fun p hp y hy ↦ hhit (p, y) ⟨hp, hy⟩)
  have hFzero (z : ℂ) (hz : z ∈ Q) : F (0, z) = f z := by
    rw [hend 0 (Or.inl rfl) hezero z hz]
    unfold leftEdgeSquareMap
    rw [hτzero z.im hz.2, hDone, hstart]
    congr 1
    apply Complex.ext <;> simp [Complex.real_smul]
  have hFone (z : ℂ) (hz : z ∈ Q) : F (1, z) = z := by
    rw [hend 1 (Or.inr rfl) heone z hz]
    unfold leftEdgeSquareMap
    rw [hτone z.im hz.2, hDone, hone]
    apply Complex.ext <;> simp [Complex.real_smul]
  obtain ⟨H, hH, hHi, hHprop⟩ := exists_diffeomorph_extension_of_rectangle_family
    (a := 0) (b := 1) (c := 0) (d := 1) hε hF hG
    (fun p _ ↦ (hprop p).1) (fun p _ ↦ (hprop p).2.1)
    (fun p _ ↦ (hprop p).2.2.1) (fun p _ ↦ (hprop p).2.2.2.1)
    (fun p _ z hz he ↦ (hprop p).2.2.2.2 z hz (by simpa only [zero_add] using he))
  have hHformula (p : ℝ) (z : ℂ) : H p z = extendRectangleById 0 1 0 1 F (p, z) :=
    (hHprop p (mem_univ _)).1 z
  have hout (z : ℂ) (hz : z ∉ Q) : f z = z := by
    apply hffixed z
    by_contra h
    push Not at h
    exact hz ⟨⟨by linarith [h.1], by linarith [h.2.1]⟩,
      by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  refine ⟨H, contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hH),
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hHi), ?_, ?_,
    fun p ↦ (hHprop p (mem_univ _)).2.2.1, ε, hε, hεhalf, fun p z hz ↦ ?_⟩
  · apply Diffeomorph.ext
    intro z
    rw [hHformula]
    by_cases hz : z ∈ Q
    · exact (show extendRectangleById 0 1 0 1 F (0, z) = F (0, z) from
        ite_eq_left hz).trans (hFzero z hz)
    · exact (show extendRectangleById 0 1 0 1 F (0, z) = z from
        ite_eq_right hz).trans (hout z hz).symm
  · apply Diffeomorph.ext
    intro z
    rw [hHformula]
    change extendRectangleById 0 1 0 1 F (1, z) = z
    by_cases hz : z ∈ Q
    · exact (show extendRectangleById 0 1 0 1 F (1, z) = F (1, z) from
        ite_eq_left hz).trans (hFone z hz)
    · exact ite_eq_right hz
  · exact ((hHprop p (mem_univ _)).2.2.2.2 z (by simpa only [zero_add] using hz)).1

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SquareFlowIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/RelativeSquareIsotopy.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.VectorField

theorem exists_relative_square_isotopy
    (f : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞) {δ : ℝ} (hδ : 0 < δ)
    (hfixed : ∀ z : ℂ, z.re ≤ δ ∨ 1 - δ ≤ z.re ∨ z.im ≤ δ ∨ 1 - δ ≤ z.im → f z = z) :
    ∃ H : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ H q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (H q.1).symm q.2) ∧
      H 0 = f ∧ H 1 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      (∀ p, HasCompactSupport (fun z ↦ H p z - z)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ p z,
        z.re ≤ ε ∨ 1 - ε ≤ z.re ∨ z.im ≤ ε ∨ 1 - ε ≤ z.im → H p z = z := by
  let W : ℂ → ℂ := DifferentialGeometry.Diffeomorph.pushforward f (fun _ ↦ (1 : ℂ))
  have hW : ContDiff ℝ ∞ W := contDiff_pushforward_const f 1
  have hWne (z : ℂ) : W z ≠ 0 := pushforward_const_ne_zero f one_ne_zero z
  let Q : Set ℂ := Complex.reProdIm (Icc δ (1 - δ)) (Icc δ (1 - δ))
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have hfSupport : tsupport (fun z ↦ f z - z) ⊆ Q := by
    apply closure_minimal _ hQ.isClosed
    intro z hz
    by_contra hn
    apply hz
    apply sub_eq_zero.mpr
    apply hfixed z
    by_contra h
    push Not at h
    exact hn ⟨⟨h.1.le, h.2.1.le⟩, h.2.2.1.le, h.2.2.2.le⟩
  have hWSupport : tsupport (fun z ↦ W z - 1) ⊆ Q :=
    (tsupport_pushforward_const_sub_subset f 1).trans hfSupport
  have hWfixed (z : ℂ)
      (hz : z.re ≤ δ / 2 ∨ 1 - δ / 2 ≤ z.re ∨ z.im ≤ δ / 2 ∨ 1 - δ / 2 ≤ z.im) : W z = 1 := by
    have hn : z ∉ Q := by
      intro hzin
      rcases hz with hz | hz | hz | hz
      · linarith [hzin.1.1]
      · linarith [hzin.1.2]
      · linarith [hzin.2.1]
      · linarith [hzin.2.2]
    have hzsupport : z ∉ tsupport (fun z ↦ W z - 1) := fun h ↦ hn (hWSupport h)
    have he := image_eq_zero_of_notMem_tsupport (f := fun z ↦ W z - 1) hzsupport
    exact sub_eq_zero.mp he
  obtain ⟨V, hV, hnz, hVzero, _, hout, φ, hφ, hderiv, hterminal⟩ :=
    exists_rectangle_deformation_with_smooth_flows hW hWne
      (δ / 2) (1 - δ / 2) (δ / 2) (1 - δ / 2) hWfixed
  have hφzero (t : ℝ) (z : ℂ) : φ 0 t z = f (f.symm z + t • (1 : ℂ)) := by
    let R := |t| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hd (s : ℝ) : HasDerivAt (fun s ↦ φ 0 s z) (W (φ 0 s z)) s := by
      simpa only [hVzero] using hderiv 0 (by norm_num) z s
    have he := DifferentialGeometry.Analysis.ODE.Flow.orbit_unique_smooth (hW.of_le (by simp))
      (a := -R) (b := R) (t₀ := 0) ⟨by linarith, hR⟩ (fun s _ ↦ hd s)
      (fun s _ ↦ hasDerivAt_pushforward_const_orbit f (1 : ℂ) z s)
      (by simp only [(φ 0).map_zero_apply, zero_smul, add_zero, f.apply_symm_apply])
    exact he ⟨by dsimp [R]; linarith [neg_abs_le t], by dsimp [R]; linarith [le_abs_self t]⟩
  apply exists_relative_isotopy_of_square_flow f (half_pos hδ) _ hV φ hφ
    (fun p _ ↦ hnz p) hderiv (fun p _ ↦ hout p) hφzero hterminal
  intro z hz
  apply hfixed z
  rcases hz with hz | hz | hz | hz
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/RelativeSquareIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CompactPlanarIsotopy.lean ======
section


noncomputable section
open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

theorem exists_compactly_supported_planar_isotopy
    (f : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞)
    (hf : HasCompactSupport (fun z ↦ f z - z)) :
    ∃ H : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ H q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (H q.1).symm q.2) ∧
      H 0 = f ∧ H 1 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      ∃ K : Set ℂ, IsCompact K ∧ ∀ p z, z ∉ K → H p z = z ∧ (H p).symm z = z := by
  obtain ⟨R, hR, hsupp⟩ := hf.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hRn : 8 * R ≠ 0 := by positivity
  let c : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) • Complex.I
  have hLf : ContDiff ℝ ∞ (fun z : ℂ ↦ (8 * R)⁻¹ • z + c) := by
    have hs : ContDiff ℝ ∞ (fun z : ℂ ↦ (8 * R)⁻¹ • z) :=
      (contDiff_id : ContDiff ℝ ∞ (id : ℂ → ℂ)).const_smul ((8 * R)⁻¹)
    exact hs.add contDiff_const
  have hLi : ContDiff ℝ ∞ (fun z : ℂ ↦ (8 * R) • (z - c)) :=
    (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun z : ℂ ↦ z - c)).const_smul (8 * R)
  let L : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toEquiv :=
        { toFun := fun z ↦ (8 * R)⁻¹ • z + c
          invFun := fun z ↦ (8 * R) • (z - c)
          left_inv := fun z ↦ by
            change (8 * R) • (((8 * R)⁻¹ • z + c) - c) = z
            rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hRn, one_smul]
          right_inv := fun z ↦ by
            change (8 * R)⁻¹ • ((8 * R) • (z - c)) + c = z
            rw [smul_smul, inv_mul_cancel₀ hRn, one_smul, sub_add_cancel] }
      contMDiff_toFun := hLf.contMDiff
      contMDiff_invFun := hLi.contMDiff }
  have hL (z : ℂ) : L z = (8 * R)⁻¹ • z + c := rfl
  have hscale : 0 < (8 * R)⁻¹ := inv_pos.mpr (by positivity)
  have hscaleR : (8 * R)⁻¹ * R = 1 / 8 := by field_simp
  have hinside (z : ℂ) (hz : z ∈ tsupport (fun z ↦ f z - z)) :
      1 / 4 < (L z).re ∧ (L z).re < 3 / 4 ∧ 1 / 4 < (L z).im ∧ (L z).im < 3 / 4 := by
    have hzR : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hsupp hz
    have hre := abs_lt.mp (Complex.abs_re_le_norm z |>.trans_lt hzR)
    have him := abs_lt.mp (Complex.abs_im_le_norm z |>.trans_lt hzR)
    have hrlo := mul_lt_mul_of_pos_left hre.1 hscale
    have hrhi := mul_lt_mul_of_pos_left hre.2 hscale
    have hilo := mul_lt_mul_of_pos_left him.1 hscale
    have hihi := mul_lt_mul_of_pos_left him.2 hscale
    rw [hL]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, c, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor <;> nlinarith
  have hfout (z : ℂ) (hz : z ∉ tsupport (fun z ↦ f z - z)) : f z = z :=
    sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun z ↦ f z - z) hz)
  let g := (L.symm.trans f).trans L
  have hg (z : ℂ) : g z = L (f (L.symm z)) := rfl
  have hgfix (z : ℂ)
      (hz : z.re ≤ 1 / 4 ∨ 1 - 1 / 4 ≤ z.re ∨ z.im ≤ 1 / 4 ∨ 1 - 1 / 4 ≤ z.im) : g z = z := by
    have hout : L.symm z ∉ tsupport (fun z ↦ f z - z) := by
      intro h
      have hi := hinside _ h
      rw [L.apply_symm_apply] at hi
      rcases hz with hz | hz | hz | hz <;> linarith [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    rw [hg, hfout _ hout, L.apply_symm_apply]
  obtain ⟨J, hJ, hJi, hJzero, hJone, _, ε, hε, _, hJfix⟩ :=
    exists_relative_square_isotopy g (δ := 1 / 4) (by norm_num) hgfix
  let H (p : ℝ) := (L.trans (J p)).trans L.symm
  have hH : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ H q.1 q.2) :=
    L.symm.contMDiff.contDiff.comp
      (hJ.comp (contDiff_fst.prodMk (L.contMDiff.contDiff.comp contDiff_snd)))
  have hHi : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (H q.1).symm q.2) :=
    L.symm.contMDiff.contDiff.comp
      (hJi.comp (contDiff_fst.prodMk (L.contMDiff.contDiff.comp contDiff_snd)))
  let Q : Set ℂ := Complex.reProdIm (Icc 0 1) (Icc 0 1)
  let K : Set ℂ := L.symm '' Q
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).image L.symm.contMDiff.continuous
  have hHout (p : ℝ) (z : ℂ) (hz : z ∉ K) : H p z = z := by
    have hzQ : L z ∉ Q := by
      intro hi
      exact hz ⟨L z, hi, L.symm_apply_apply z⟩
    have hj : J p (L z) = L z := by
      apply hJfix p (L z)
      by_contra h
      push Not at h
      exact hzQ ⟨⟨by linarith [h.1], by linarith [h.2.1]⟩,
        by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    change L.symm (J p (L z)) = z
    rw [hj, L.symm_apply_apply]
  refine ⟨H, hH, hHi, ?_, ?_, K, hK, fun p z hz ↦ ⟨hHout p z hz, ?_⟩⟩
  · apply Diffeomorph.ext
    intro z
    change L.symm (J 0 (L z)) = f z
    rw [hJzero, hg, L.symm_apply_apply, L.symm_apply_apply]
  · apply Diffeomorph.ext
    intro z
    change L.symm (J 1 (L z)) = z
    rw [hJone]
    exact L.symm_apply_apply z
  · apply (H p).injective
    exact ((H p).apply_symm_apply z).trans (hHout p z hz).symm

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CompactPlanarIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ChartSupportedDiffeomorph.lean ======
section


noncomputable section
open Set Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ F H}

theorem exists_compactly_supported_chart_representative
    (e : OpenPartialHomeomorph M E) (htarget : e.target = univ)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (f : Diffeomorph I I M M ∞) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source)
    (hfix : ∀ x, x ∉ K → f x = x) :
    ∃ g : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      (∀ z, g z = e (f (e.symm z))) ∧
      (∀ z, g.symm z = e (f.symm (e.symm z))) ∧
      HasCompactSupport (fun z ↦ g z - z) ∧
      ∀ x ∈ e.source, e.symm (g (e x)) = f x := by
  have hfixi (x : M) (hx : x ∉ K) : f.symm x = x := by
    apply f.injective
    exact (f.apply_symm_apply x).trans (hfix x hx).symm
  have hmaps (x : M) (hx : x ∈ e.source) : f x ∈ e.source := by
    by_contra h
    have hfx : f x ∉ K := fun hk ↦ h (hKs hk)
    have heq : f x = x := f.injective (hfix (f x) hfx)
    exact h (heq.symm ▸ hx)
  have hmapsi (x : M) (hx : x ∈ e.source) : f.symm x ∈ e.source := by
    by_contra h
    have hfx : f.symm x ∉ K := fun hk ↦ h (hKs hk)
    have heq : f.symm x = x := f.symm.injective (hfixi (f.symm x) hfx)
    exact h (heq.symm ▸ hx)
  have hes (z : E) : e.symm z ∈ e.source := e.map_target (htarget ▸ mem_univ z)
  have hi : ContMDiff 𝓘(ℝ, E) I ∞ e.symm := contMDiffOn_univ.mp (htarget ▸ hei)
  have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z ↦ e (f (e.symm z))) := by
    intro z
    exact (he.contMDiffAt (e.open_source.mem_nhds (hmaps _ (hes z)))).comp z
      (f.contMDiff.contMDiffAt.comp z hi.contMDiffAt)
  have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z ↦ e (f.symm (e.symm z))) := by
    intro z
    exact (he.contMDiffAt (e.open_source.mem_nhds (hmapsi _ (hes z)))).comp z
      (f.symm.contMDiff.contMDiffAt.comp z hi.contMDiffAt)
  let g : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toEquiv :=
        { toFun := fun z ↦ e (f (e.symm z))
          invFun := fun z ↦ e (f.symm (e.symm z))
          left_inv := fun z ↦ by
            change e (f.symm (e.symm (e (f (e.symm z))))) = z
            rw [e.left_inv (hmaps _ (hes z)), f.symm_apply_apply,
              e.right_inv (htarget ▸ mem_univ z)]
          right_inv := fun z ↦ by
            change e (f (e.symm (e (f.symm (e.symm z))))) = z
            rw [e.left_inv (hmapsi _ (hes z)), f.apply_symm_apply,
              e.right_inv (htarget ▸ mem_univ z)] }
      contMDiff_toFun := hF
      contMDiff_invFun := hG }
  refine ⟨g, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · apply HasCompactSupport.intro (K := e '' K)
      (hK.image_of_continuousOn (he.continuousOn.mono hKs))
    intro z hz
    have hzK : e.symm z ∉ K := fun h ↦ hz ⟨e.symm z, h, e.right_inv (htarget ▸ mem_univ z)⟩
    change e (f (e.symm z)) - z = 0
    rw [hfix _ hzK, e.right_inv (htarget ▸ mem_univ z), sub_self]
  · intro x hx
    change e.symm (e (f (e.symm (e x)))) = f x
    rw [e.left_inv hx, e.left_inv (hmaps x hx)]

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ChartSupportedDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ChartSupportedIsotopy.lean ======
section


noncomputable section
open Set Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {I : ModelWithCorners ℝ F H}

theorem exists_isotopy_of_support_in_planar_chart
    (e : OpenPartialHomeomorph M ℂ) (htarget : e.target = univ)
    (he : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ e.symm e.target)
    (f : Diffeomorph I I M M ∞) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ e.source)
    (hfix : ∀ x, x ∉ K → f x = x) :
    ∃ J : ℝ → Diffeomorph I I M M ∞,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl I M ∞ ∧
      ∃ C : Set M, IsCompact C ∧ C ⊆ e.source ∧
        ∀ p x, x ∉ C → J p x = x ∧ (J p).symm x = x := by
  obtain ⟨g, _, _, hgsupport, hgf⟩ :=
    exists_compactly_supported_chart_representative e htarget he hei f hK hKs hfix
  obtain ⟨D, hD, hDi, hD0, hD1, L, hL, hDfix⟩ :=
    exists_compactly_supported_planar_isotopy g hgsupport
  obtain ⟨J, hJ, hJi, hJe, hJL, hJLs, hJfix⟩ :=
    exists_diffeomorph_extension_of_chart_family e htarget he hei D hD hDi hL hDfix
  refine ⟨J, hJ, hJi, ?_, ?_, e.symm '' L, hJL, hJLs, hJfix⟩
  · apply Diffeomorph.ext
    intro x
    rw [(hJe 0 x).1, hD0]
    by_cases hx : x ∈ e.source
    · exact (show extendChartById e g x = e.symm (g (e x)) from ite_eq_left hx).trans (hgf x hx)
    · exact (show extendChartById e g x = x from ite_eq_right hx).trans
        (hfix x (fun hk ↦ hx (hKs hk))).symm
  · apply Diffeomorph.ext
    intro x
    rw [(hJe 1 x).1, hD1]
    change extendChartById e (id : ℂ → ℂ) x = x
    by_cases hx : x ∈ e.source
    · exact (show extendChartById e id x = e.symm (e x) from ite_eq_left hx).trans (e.left_inv hx)
    · exact ite_eq_right hx

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ChartSupportedIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereRelativeIsotopy.lean ======
section


noncomputable section
open Set Metric Filter Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem exists_sphere_isotopy_of_identity_near_point
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hfix : (f : _ → _) =ᶠ[𝓝 v] id) :
    ∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) _ ∞ ∧
      ∃ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsOpen U ∧ v ∈ U ∧ ∀ p x, x ∈ U → J p x = x ∧ (J p).symm x = x := by
  obtain ⟨N, hNfix, hN, hvN⟩ := _root_.mem_nhds_iff.mp hfix
  obtain ⟨e, hes, het, he, hei⟩ := exists_smooth_planar_chart_sphere v
  have hK : IsCompact Nᶜ := hN.isClosed_compl.isCompact
  have hKs : Nᶜ ⊆ e.source := by
    intro x hx
    rw [hes]
    intro h
    exact hx (mem_singleton_iff.mp h ▸ hvN)
  obtain ⟨J, hJ, hJi, hJ0, hJ1, C, hC, hCs, hJfix⟩ :=
    exists_isotopy_of_support_in_planar_chart e het he hei f hK hKs
      (fun x hx ↦ hNfix (not_not.mp hx))
  refine ⟨J, hJ, hJi, hJ0, hJ1, Cᶜ, hC.isClosed.isOpen_compl, ?_, hJfix⟩
  intro hvC
  have hvs := hCs hvC
  rw [hes] at hvs
  exact hvs (mem_singleton v)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereRelativeIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereFixedPointIsotopy.lean ======
section


noncomputable section
open Set Metric Filter Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem exists_sphere_isotopy_of_positive_fixed_point_chart
    (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ)
    (htarget : e.target = univ)
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target)
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv : v ∈ e.source) (hev : e v = 0) (hfv : f v = v)
    (hpos : 0 < (fderiv ℝ (fun z ↦ e (f (e.symm z))) 0).toLinearMap.det) :
    ∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) _ ∞ := by
  obtain ⟨B, hB, hBi, hB0, hBg, _⟩ :=
    exists_isotopy_realizing_positive_chart_germ e htarget he hei f v hv hev hfv hpos
  let g := f.trans (B 1).symm
  have hg : (g : _ → _) =ᶠ[𝓝 v] id := by
    filter_upwards [hBg] with x hx
    change (B 1).symm (f x) = x
    rw [← hx, (B 1).symm_apply_apply]
  obtain ⟨H, hH, hHi, hH0, hH1, _⟩ := exists_sphere_isotopy_of_identity_near_point g v hg
  let J (p : ℝ) := (H p).trans (B (1 - p))
  have ht : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 1 - q.1) :=
    contMDiff_const.sub contMDiff_fst
  have hJ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) :=
    hB.comp (ht.prodMk hH)
  have hJi : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) :=
    hHi.comp (contMDiff_fst.prodMk (hBi.comp (ht.prodMk contMDiff_snd)))
  refine ⟨J, hJ, hJi, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro x
    change B (1 - 0) (H 0 x) = f x
    rw [sub_zero, hH0]
    exact (B 1).apply_symm_apply (f x)
  · apply Diffeomorph.ext
    intro x
    change B (1 - 1) (H 1 x) = x
    rw [sub_self, hB0, hH1]
    rfl

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereFixedPointIsotopy.lean ======
