import Submission.Obl.Weinstein__hessianSpectralWindows.ChartMatrices
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy
import Submission.Obl.Weinstein__hessianSpectralWindows.ChartIntegrals

/-! # The coordinate weak system of the extended framed Hessian -/

noncomputable section
namespace Submission.Obl.Weinstein__hessianSpectralWindows

open Set Function Filter MeasureTheory
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.RealEllipticRegularity
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_in_double box_open)
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (i : Fin c.size) (r : ℝ) (u : Configuration I M) (t ev : ℝ)

def principalMatrix (j : Fin 3) (y : BoxSpace) :=
  testMatrix (g.frame.boxDensity (c.chart i) y)
    (fun l ↦ physicalSymbol (coeffAxes g.frame (c.chart i) j y) (physBasis l))

def residualColumn (b : Fiber) (x : M) :=
  fiberEquiv (hessian g r u t (fun _ ↦ fiberEquiv.symm b) x) - ev • b

def residualMatrix (y : BoxSpace) := testMatrix (g.frame.boxDensity (c.chart i) y)
  (fun l ↦ residualColumn g r u t ev (physBasis l) (c.chart i y))

theorem principalMatrix_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (principalMatrix g i j) box := by
  intro p hp
  apply (contDiffAt_pi.mpr fun l ↦ contDiffAt_pi.mpr fun m ↦ ?_).contDiffWithinAt
  have hd := (chartDensity_contDiffOn g.frame (c.smooth i) p hp).contDiffAt (box_open.mem_nhds hp)
  apply hd.mul (contDiffAt_const.inner ℝ ?_)
  apply fiberEquiv.contDiff.contDiffAt.comp
  change ContDiffAt ℝ ∞ (fun y ↦ (∑ k, coeffAxes g.frame (c.chart i) j y k • hessianSymbolRow k)
    (fiberEquiv.symm (physBasis l))) p
  simp only [sum_apply, smul_apply]
  apply ContDiffAt.sum
  intro k _
  have hc : ContDiffAt ℝ ∞ (fun y ↦ coeffAxes g.frame (c.chart i) j y k) p :=
    (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
      ((coeffAxes_smooth g.frame (c.smooth i) j p hp).contDiffAt (box_open.mem_nhds hp))
  exact hc.smul contDiffAt_const

theorem residualColumn_smooth (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (b : Fiber) :
    ContMDiff I 𝓘(ℝ,Fiber) ∞ (residualColumn g r u t ev b) :=
  (fiberEquiv.contDiff.contMDiff.comp (HessianEnergy.hessian_smooth g hu r t contMDiff_const)).sub contMDiff_const

theorem residualMatrix_smooth (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    ContDiffOn ℝ ∞ (residualMatrix g i r u t ev) box := by
  intro p hp
  apply (contDiffAt_pi.mpr fun l ↦ contDiffAt_pi.mpr fun m ↦ ?_).contDiffWithinAt
  exact ((chartDensity_contDiffOn g.frame (c.smooth i) p hp).contDiffAt (box_open.mem_nhds hp)).mul
    (contDiffAt_const.inner ℝ (((residualColumn_smooth g r u t ev hu (physBasis l) (c.chart i p)).comp
      p (c.smooth i p (box_in_double hp)).2.1).contDiffAt))

private theorem test_symbol_at {q : BoxSpace → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ box) {p : BoxSpace} (hp : p ∈ box) (b : Fiber) :
    physicalSymbol (fun m ↦ g.frame.deriv m (chartTest (c.chart i) q) (c.chart i p)) b =
      ∑ j, (fderiv ℝ q p (boxBasis (EuclideanSpace.single j 1))) •
        physicalSymbol (coeffAxes g.frame (c.chart i) j p) b := by
  rw [physicalSymbol_sum]
  congr 2
  funext m
  rw [chartTest_frame_deriv (c.smooth i) g.frame hq hc hs hp]
  conv_lhs => rw [← model_expansion (ChartAxes.reference g.frame (c.chart i) m p)]
  simp only [map_sum, map_smul, smul_eq_mul, coeffAxes, mul_comm]

local instance : IsFiniteMeasure g.vol := framed_volume_finite g

private theorem integrable_pair_test (w : SectionL2 g) {s : M → Fiber} (hs : Continuous s) :
    Integrable (fun x ↦ ⟪w x,s x⟫) g.vol := by
  have hm : MemLp s 2 g.vol := hs.memLp_of_hasCompactSupport (.of_compactSpace _)
  apply (L2.integrable_inner (𝕜 := ℝ) w (hm.toLp s)).congr
  filter_upwards [hm.coeFn_toLp] with x hx using congrArg (inner ℝ (w x)) hx

private theorem weak_row (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    {w : SectionL2 g} (he : WeakEigen g r u t ev w) {q : BoxSpace → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (hs : tsupport q ⊆ box) (l : PhysIndex) :
    let v := fun y ↦ physCoord (w (c.chart i y))
    let T := coordinateTest boxBasis (principalMatrix g i) (residualMatrix g i r u t ev) v q
    Integrable (fun y ↦ T y l) ∧ (∫ y, T y l) = 0 := by
  let e := c.chart i
  let b := physBasis l
  let χ := chartTest e q
  let s (x : M) := χ x • fiberEquiv.symm b
  let H := hessian g r u t
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := chartTest_contMDiff (c.smooth i) hq hc hs
  have hS : ContMDiff I 𝓘(ℝ,Variation) ∞ s := hχ.smul contMDiff_const
  let J (x : M) := ⟪w x, fiberEquiv (H s x)⟫ - ev * ⟪w x, fiberEquiv (s x)⟫
  have hI : Integrable (fun x ↦ ⟪w x, fiberEquiv (H s x)⟫) g.vol := integrable_pair_test g w (fiberEquiv.continuous.comp (HessianEnergy.hessian_smooth g hu r t hS).continuous)
  have hI' : Integrable (fun x ↦ ⟪w x, fiberEquiv (s x)⟫) g.vol := integrable_pair_test g w (fiberEquiv.continuous.comp hS.continuous)
  have hJ : Integrable J g.vol := hI.sub (hI'.const_mul ev)
  have hz : (∫ x, J x ∂g.vol) = 0 := by
    change (∫ x, ⟪w x, fiberEquiv (H s x)⟫ - ev * ⟪w x, fiberEquiv (s x)⟫ ∂g.vol) = 0
    rw [integral_sub hI (hI'.const_mul ev), integral_const_mul, sub_eq_zero]
    exact he s hS
  have hJ0 (x : M) (hx : x ∉ e '' box) : J x = 0 := by
    have hn : x ∉ tsupport χ := fun hy ↦ hx ((image_mono hs) (chartTest_support (c.smooth i) hc hs hy))
    have hzero : χ =ᶠ[𝓝 x] (0 : M → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hn
    have hder (m : Fin 3) : g.frame.deriv m χ x = 0 := by
      change mfderiv I 𝓘(ℝ) χ x _ = 0
      rw [hzero.mfderiv_eq]
      change mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0:ℝ)) x _ = 0
      rw [mfderiv_const]
      rfl
    have hχ0 : χ x = 0 := hzero.eq_of_nhds
    simp [J,H,s,hessian_scalar_constant_test g r u t _ hχ x, hder, hχ0, ← symbolMap_apply, symbolMap]
  obtain ⟨hweight,hint⟩ := chart_weighted_integral g i hJ hJ0
  let v (y : BoxSpace) := physCoord (w (e y))
  let T := coordinateTest boxBasis (principalMatrix g i) (residualMatrix g i r u t ev) v q
  have ht (y : BoxSpace) (hy : y ∈ box) : T y l = g.frame.boxDensity e y • J (e y) := by
    have hχy : χ (e y) = q y := (chartTest_eventuallyEq (c.smooth i) hy (q := q)).eq_of_nhds
    simp only [T, coordinateTest, principalMatrix, residualMatrix, testMatrix_apply, v,
      ContinuousLinearEquiv.symm_apply_apply, J, H, s, hessian_scalar_constant_test g r u t _ hχ (e y),
      hχy, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, inner_add_right,
      real_inner_smul_right, residualColumn, inner_sub_right, smul_eq_mul]
    have heq := test_symbol_at g i hq hc hs hy b
    change fiberEquiv (symbolMap (fun m ↦ g.frame.deriv m χ (e y)) (fiberEquiv.symm b)) = _ at heq
    rw [symbolMap_apply] at heq
    rw [heq, inner_sum]
    simp only [real_inner_smul_right]
    have hsum (d : ℝ) (f g : Fin 3 → ℝ) : (∑ j, f j * (d * g j)) = d * (∑ j, f j * g j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    dsimp only [b, e]
    ring
  have hout (y : BoxSpace) (hy : y ∉ box) : T y l = 0 := by
    have hn : y ∉ tsupport q := fun h ↦ hy (hs h)
    have hd : fderiv ℝ q y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hn (tsupport_fderiv_subset ℝ h))
    simp [T, coordinateTest, hd, image_eq_zero_of_notMem_tsupport hn]
  have hae : (fun y ↦ T y l) =ᵐ[volume.restrict box] fun y ↦ g.frame.boxDensity e y • J (e y) :=
    (ae_restrict_mem box_open.measurableSet).mono ht
  exact ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero (hweight.congr hae.symm) hout,
    (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm.trans ((integral_congr_ae hae).trans (hint.trans hz))⟩

theorem weakEigen_chart_Ck (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {w : SectionL2 g}
    (he : WeakEigen g r u t ev w) {p : BoxSpace} (hp : p ∈ box) (k : ℕ) :
    ∃ f : BoxSpace → Fiber, ContDiff ℝ k f ∧ ∃ W ∈ 𝓝 p, IsOpen W ∧ W ⊆ box ∧
      (fun y ↦ w (c.chart i y)) =ᵐ[volume.restrict W] f := by
  let v (y : BoxSpace) := physCoord (w (c.chart i y))
  have hv : IntegrableOn v box := integrableOn_box_comp_chart g i
    (physCoord.toContinuousLinearMap.integrable_comp (φ := fun x ↦ w x) ((Lp.memLp w).integrable (by norm_num)))
  let A := principalMatrix g i
  let B := residualMatrix g i r u t ev
  have ht (q : BoxSpace → ℝ) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (hs : tsupport q ⊆ box) :
      Integrable (coordinateTest boxBasis A B v q) ∧ (∫ y, coordinateTest boxBasis A B v q y) = 0 := by
    have h := weak_row g i r u t ev hu he hq hc hs
    have hi (l : PhysIndex) : Integrable (fun y ↦ coordinateTest boxBasis A B v q y l) := (h l).1
    refine ⟨integrable_pi_iff.mpr hi, funext fun l ↦ (eval_integral hi l).trans (h l).2⟩
  have hρ := Submission.Obl.Weinstein__framedPrimitivePairing.frame_boxDensity_pos g.frame
    (c.smooth i) (box_in_double hp)
  let : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨f,hf,W,hW,ho,hs,ha⟩ := real_elliptic_regular_in_coordinates boxBasis volume box_open
    (principalMatrix_smooth g i) (residualMatrix_smooth g i r u t ev hu) hv ht hp
    (principal_matrix_injective g.frame (c.smooth i) hp hρ) k
  refine ⟨physCoord.symm ∘ f, physCoord.symm.contDiff.comp hf,W,hW,ho,hs,?_⟩
  filter_upwards [ha] with y hy
  exact (physCoord.symm_apply_apply _).symm.trans (congrArg physCoord.symm hy)

/-- Every physical distributional Hessian eigenvector has a smooth representative. -/
theorem weakEigen_smooth_rep (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {w : SectionL2 g}
    (he : WeakEigen g r u t ev w) : ∃ f : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ f ∧
      (fun x ↦ w x) =ᵐ[g.vol] (fun x ↦ fiberEquiv (f x)) := by
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  have hlocal (n : ℕ) (x : M) : ∃ (U : Set M) (f : M → Fiber), x ∈ U ∧ IsOpen U ∧
      ContMDiffOn I 𝓘(ℝ,Fiber) n f U ∧ (fun y ↦ w y) =ᵐ[g.vol.restrict U] f := by
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    obtain ⟨f,hf,W,hW,ho,hs,ha⟩ := weakEigen_chart_Ck g i r u t ev hu he hp n
    have hsrc : W ⊆ (c.chart i).source := fun y hy ↦ (c.smooth i y (box_in_double (hs hy))).1
    refine ⟨c.chart i '' W, f ∘ (c.chart i).symm, mem_image_of_mem _ (mem_of_mem_nhds hW),
      (c.chart i).isOpen_image_of_subset_source ho hsrc, ?_,
      ae_chart_rep g i (Lp.stronglyMeasurable w).measurable hf.continuous ho hs ha⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (hf.contMDiff.contMDiffAt.comp _
      ((c.smooth i p (box_in_double (hs hp))).2.2.of_le (by simp))).contMDiffWithinAt
  obtain ⟨f,hf,ha⟩ := smooth_rep_of_local_Ck hlocal
  refine ⟨fiberEquiv.symm ∘ f, fiberEquiv.symm.contDiff.contMDiff.comp hf,?_⟩
  simpa only [Function.comp_apply, fiberEquiv.apply_symm_apply] using ha

end Submission.Obl.Weinstein__hessianSpectralWindows
