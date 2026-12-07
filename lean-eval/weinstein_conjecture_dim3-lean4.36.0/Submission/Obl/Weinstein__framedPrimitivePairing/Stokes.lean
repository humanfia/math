import Submission.Lib.FramedMonopole
import Submission.Lib.GaugePatching
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates

namespace Submission.Obl.Weinstein__framedPrimitivePairing

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

private def cyc (u : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ j, u j * v (j + 1) (j + 2)

private theorem cyc_expanded (u : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    cyc u v = u 0*v 1 2 + u 1*v 2 0 + u 2*v 0 1 := by
  simp only [cyc,Fin.sum_univ_three]
  rfl

private theorem cyc_change (u : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ)
    (hdiag : ∀ i, v i i = 0) (hsk : ∀ i j, v i j = -v j i) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    cyc (fun j ↦ ∑ i, C i j*u i) (fun j k ↦ ∑ i, ∑ l, C i j * C l k * v i l) =
      C.det * cyc u v := by
  simp only [cyc_expanded,Fin.sum_univ_three,Matrix.det_fin_three,hdiag,hsk 1 0,hsk 2 1,hsk 2 0]
  ring

private theorem cyc_covectors {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V →L[ℝ] ℝ) (F : V →L[ℝ] V →L[ℝ] ℝ)
    (hdiag : ∀ u, F u u = 0) (hsk : ∀ u v, F u v = -F v u)
    (v w : Fin 3 → V) (C : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ j, ∑ i, C i j • v i = w j) :
    cyc (fun j ↦ P (w j)) (fun j k ↦ F (w j) (w k)) =
      C.det * cyc (fun j ↦ P (v j)) (fun j k ↦ F (v j) (v k)) := by
  have hp (j) : P (w j) = ∑ i, C i j * P (v i) := by simp [← h j]
  have hf (j k) : F (w j) (w k) = ∑ i, ∑ l, C i j * C l k * F (v i) (v l) := by
    rw [← h j, ← h k]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  simp_rw [hp,hf]
  exact cyc_change _ _ (fun j ↦ hdiag _) (fun j k ↦ hsk _ _) C

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
local notation "IB" => 𝓘(ℝ, BoxSpace)

private def chartMatrix (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ f.covec i (e p) (mfderiv IB I e p (Frame.boxAxis j))

private def framePair (f : Frame I M) (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (x : M) : ℝ :=
  ∑ j, f.components P x j * f.magnetic F x j

theorem framePair_continuous (f : Frame I M) (P : OneForm I (M := M)) (F : TwoForm I (M := M)) :
    Continuous (framePair f P F) := continuous_finsetSum _ (fun j _ ↦
    (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (f.vec j)).continuous.mul
    (Submission.Lib.ReebFlow.contMDiff_twoForm_apply F (f.vec (j+1)) (f.vec (j+2))).continuous)

variable [FiniteDimensional ℝ E] [T2Space M]

private theorem framePair_coord (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M)
    (he : SmoothChart I e) {P Q : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hQ : IsExteriorDerivative I Q F) {p : BoxSpace} (hp : p ∈ box) :
    cyc (fun j ↦ pullOne I e P p (Frame.boxAxis j))
        (fun j k ↦ curv (pullOne I e Q) p (Frame.boxAxis j) (Frame.boxAxis k)) =
    (chartMatrix f e p).det * framePair f P F (e p) := by
  let D : BoxSpace →L[ℝ] E := mfderiv IB I e p
  let X (j : Fin 3) : E := f.vec j (e p)
  let Y (j : Fin 3) : E := D (Frame.boxAxis j)
  simp_rw [chart_curvature he hQ hp]
  exact cyc_covectors (V := E) (P (e p)) (F (e p))
    (Submission.Lib.ReebFlow.exteriorDerivative_apply_self hQ _) (Submission.Lib.ReebFlow.exteriorDerivative_skew hQ _)
    X Y (chartMatrix f e p) (fun j ↦ f.expand _ (Y j))

private def coords (u : Fin 3 → ℝ) : BoxSpace := ∑ j, u j • Frame.boxAxis j

private theorem coords_injective : Injective coords := by
  have hv (u : Fin 3 → ℝ) : coords u = (u 0, (u 1 : ℂ) + (u 2 : ℂ)*Complex.I) := by
    ext <;> simp [coords,Fin.sum_univ_three,Frame.boxAxis,Complex.real_smul]
  intro u v h
  rw [hv,hv] at h
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg (fun z : BoxSpace ↦ z.2.re) h
  have h₂ := congrArg (fun z : BoxSpace ↦ z.2.im) h
  funext j
  fin_cases j
  · exact h₀
  · simpa using h₁
  · simpa using h₂

omit [T2Space M] in
private theorem chartMatrix_det_ne (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M)
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) : (chartMatrix f e p).det ≠ 0 := by
  let D : BoxSpace →L[ℝ] E := mfderiv IB I e p
  let L := chartMatrix f e p
  have h (u : Fin 3 → ℝ) (i) : L.mulVec u i = f.covec i (e p) (D (coords u)) := by
    let A : BoxSpace →L[ℝ] ℝ := pullOne I e (f.covec i) p
    change ∑ j, (L i j * u j) = A (coords u)
    simp only [coords,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _ ↦ mul_comm (L i j) (u j))
  apply ((Matrix.isUnit_iff_isUnit_det L).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)).ne_zero
  intro u v huv
  have hs (i) := (h u i).symm.trans ((congrFun huv i).trans (h v i))
  have hd : D (coords u) = D (coords v) := by
    rw [← f.expand (e p) (D (coords u)), ← f.expand (e p) (D (coords v))]
    exact Finset.sum_congr rfl (fun i _ ↦ congrArg (fun r : ℝ ↦ r • f.vec i (e p)) (hs i))
  obtain ⟨equ,hu⟩ := chart_invertible he hp
  have hui : Injective D := by
    change Injective (mfderiv IB I e p)
    rw [← hu]
    exact equ.injective
  exact coords_injective (hui hd)

omit [T2Space M] in
private theorem chartMatrix_det_cont (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M)
    (he : SmoothChart I e) : ContinuousOn (fun p ↦ (chartMatrix f e p).det) box := by
  refine (continuous_id.matrix_det (n := Fin 3)).comp_continuousOn ?_
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j p hp
  exact ((pullOne_smoothAt (f.covec i) (he p (box_in_double hp)).2.1).continuousAt.clm_apply
    (continuousAt_const (y := Frame.boxAxis j))).continuousWithinAt

omit [T2Space M] in
private theorem chart_sign (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M)
    (he : SmoothChart I e) : ∃ σ : ℝ, ∀ p ∈ box,
      f.boxDensity e p = σ * (chartMatrix f e p).det := by
  let d := fun p ↦ (chartMatrix f e p).det
  have h₀ : (0 : BoxSpace) ∈ box := box_ball ▸ mem_ball_self zero_lt_one
  have hc : IsPreconnected box := box_ball ▸ (convex_ball (0 : BoxSpace) 1).isPreconnected
  have hseparate {p q : BoxSpace} (hp : p ∈ box) (hq : q ∈ box) (hn : d p ≤ 0) (hm : 0 ≤ d q) : False := by
    obtain ⟨z,hz,heq⟩ := hc.intermediate_value hp hq (chartMatrix_det_cont f e he) (show 0 ∈ Icc (d p) (d q) from ⟨hn,hm⟩)
    exact chartMatrix_det_ne f e he hz heq
  by_cases hpos : 0 ≤ d 0
  · refine ⟨1, fun p hp ↦ ?_⟩
    exact (abs_of_nonneg (le_of_not_ge (fun hn ↦ hseparate hp h₀ hn hpos))).trans (one_mul _).symm
  · refine ⟨-1, fun p hp ↦ ?_⟩
    exact (abs_of_nonpos (le_of_not_ge (fun hn ↦ hseparate h₀ hp (le_of_not_ge hpos) hn))).trans (neg_one_mul _).symm

omit [T2Space M] in
private theorem localized_volume_formula [MeasurableSpace M] [BorelSpace M]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
    (i : Fin c.size) (h : M → ℝ) (hc : Continuous h)
    (hs : ∀ x, x ∉ c.chart i '' box → h x = 0) :
    ∫ x, h x ∂g.vol = ∫ p in box, g.frame.boxDensity (c.chart i) p * h (c.chart i p) := by
  let e := c.chart i
  let f := g.frame.boxDensity e
  have he : ContinuousOn e box := fun p hp ↦ (c.smooth i p (box_in_double hp)).2.1.continuousAt.continuousWithinAt
  have hf : ContinuousOn f box := (chartMatrix_det_cont g.frame e (c.smooth i)).abs
  have hmeas := he.aemeasurable (μ := volume) box_open.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, g.volumeInChart i,
    integral_map (hmeas.mono_ac (withDensity_absolutelyContinuous _ _)) hc.aestronglyMeasurable]
  change (∫ p, h (e p) ∂(volume.restrict box).withDensity (ENNReal.ofReal ∘ f)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ (μ := volume.restrict box) ((ENNReal.continuous_ofReal.comp_continuousOn hf).aemeasurable box_open.measurableSet)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun box_open.measurableSet
  intro p _
  change (ENNReal.ofReal (f p)).toReal * h (e p) = f p * h (e p)
  rw [ENNReal.toReal_ofReal (show 0 ≤ f p from abs_nonneg _)]

private def skew {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P Q : V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ := P.smulRight Q - Q.smulRight P

private theorem skew_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P Q : V →L[ℝ] ℝ) (u v : V) : skew P Q u v = P u * Q v - Q u * P v := rfl

private def boundaryTerm (f : Frame I M) (h : M → ℝ) (P Q : OneForm I (M := M)) (x : M) :=
  cyc (fun j ↦ mvfderiv I h x (f.vec j x))
    (fun j k ↦ P x (f.vec j x)*Q x (f.vec k x) - Q x (f.vec j x)*P x (f.vec k x))

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem boundaryTerm_cont (f : Frame I M) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (P Q : OneForm I (M := M)) : Continuous (boundaryTerm f h P Q) := by
  have hc (A : OneForm I (M := M)) (j : Fin 3) := (Submission.Lib.ReebFlow.contMDiff_oneForm_apply A (f.vec j)).continuous
  unfold boundaryTerm cyc
  apply continuous_finsetSum
  intro j _
  exact (hc (Submission.Lib.GaugePatching.gaugeDifferential hh) j).mul
    (((hc P (j+1)).mul (hc Q (j+2))).sub ((hc Q (j+1)).mul (hc P (j+2))))

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem boundaryTerm_coord (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M)
    (he : SmoothChart I e) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (P Q : OneForm I (M := M)) {p : BoxSpace} (hp : p ∈ box) :
    cyc (fun j ↦ fderiv ℝ (h ∘ e) p (Frame.boxAxis j))
      (fun j k ↦ pullOne I e P p (Frame.boxAxis j)*pullOne I e Q p (Frame.boxAxis k) -
        pullOne I e Q p (Frame.boxAxis j)*pullOne I e P p (Frame.boxAxis k)) =
    (chartMatrix f e p).det * boundaryTerm f h P Q (e p) := by
  let D : BoxSpace →L[ℝ] E := mfderiv IB I e p
  let dh : E →L[ℝ] ℝ := mvfderiv I h (e p)
  let A : E →L[ℝ] ℝ := P (e p)
  let B : E →L[ℝ] ℝ := Q (e p)
  have hdiff : fderiv ℝ (h ∘ e) p = dh.comp D := mfderiv_eq_fderiv.symm.trans
    (mfderiv_comp p (hh.mdifferentiable (by simp) _) ((he p (box_in_double hp)).2.1.mdifferentiableAt (by simp)))
  rw [hdiff]
  exact cyc_covectors dh (skew A B) (fun u ↦ by rw [skew_apply,mul_comm, sub_self])
    (fun u v ↦ by simp only [skew_apply]; ring)
    (fun j ↦ f.vec j (e p)) (fun j ↦ D (Frame.boxAxis j)) (chartMatrix f e p)
    (fun j ↦ f.expand _ _)

private def chartFlux (r : BoxSpace → ℝ) (A B : BoxSpace → BoxSpace →L[ℝ] ℝ) (i : Fin 3) (p : BoxSpace) :=
  r p * (A p (Frame.boxAxis (i+1)) * B p (Frame.boxAxis (i+2)) -
    B p (Frame.boxAxis (i+1)) * A p (Frame.boxAxis (i+2)))

set_option maxHeartbeats 350000 in
private theorem chartFlux_div {r : BoxSpace → ℝ} {A B : BoxSpace → BoxSpace →L[ℝ] ℝ}
    {p : BoxSpace} (hr : DifferentiableAt ℝ r p) (hA : DifferentiableAt ℝ A p)
    (hB : DifferentiableAt ℝ B p) :
    ∑ i, fderiv ℝ (chartFlux r A B i) p (Frame.boxAxis i) =
      cyc (fun j ↦ fderiv ℝ r p (Frame.boxAxis j)) (fun j k ↦ A p (Frame.boxAxis j)*B p (Frame.boxAxis k) -
        B p (Frame.boxAxis j)*A p (Frame.boxAxis k)) +
      r p * (cyc (fun i ↦ B p (Frame.boxAxis i)) (fun j k ↦ curv A p (Frame.boxAxis j) (Frame.boxAxis k)) -
        cyc (fun i ↦ A p (Frame.boxAxis i)) (fun j k ↦ curv B p (Frame.boxAxis j) (Frame.boxAxis k))) := by
  let v := Frame.boxAxis
  let a (i : Fin 3) (p : BoxSpace) := A p (v i)
  let b (i : Fin 3) (p : BoxSpace) := B p (v i)
  have ha (i) : DifferentiableAt ℝ (a i) p := hA.clm_apply (differentiableAt_const _)
  have hb (i) : DifferentiableAt ℝ (b i) p := hB.clm_apply (differentiableAt_const _)
  have hv {C : BoxSpace → BoxSpace →L[ℝ] ℝ} (hC : DifferentiableAt ℝ C p) (i j) :
      fderiv ℝ (fun z ↦ C z (v i)) p (v j) = fderiv ℝ C p (v j) (v i) := by
    simp [fderiv_clm_apply hC (differentiableAt_const (v i))]
  have hdiff (i : Fin 3) :
      fderiv ℝ (chartFlux r A B i) p (v i) = (fderiv ℝ r p (v i)) * (a (i+1) p*b (i+2) p-b (i+1) p*a (i+2) p) +
      r p * (a (i+1) p * fderiv ℝ B p (v i) (v (i+2)) + b (i+2) p * fderiv ℝ A p (v i) (v (i+1)) -
        (b (i+1) p * fderiv ℝ A p (v i) (v (i+2)) + a (i+2) p * fderiv ℝ B p (v i) (v (i+1)))) := by
    let j := i+1
    let k := i+2
    change fderiv ℝ (fun z ↦ r z*(a j z*b k z-b j z*a k z)) p (v i) = _
    rw [fderiv_fun_mul (d := fun z ↦ a j z*b k z-b j z*a k z) hr (((ha j).mul (hb k)).sub ((hb j).mul (ha k))),
      fderiv_fun_sub (f := fun z ↦ a j z*b k z) (g := fun z ↦ b j z*a k z) ((ha j).mul (hb k)) ((hb j).mul (ha k)),fderiv_fun_mul (ha j) (hb k), fderiv_fun_mul (hb j) (ha k)]
    simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
    simp only [a, b, hv hA, hv hB, j, k]
    ring
  change ∑ i, fderiv ℝ (chartFlux r A B i) p (v i) = _
  simp_rw [hdiff]
  simp only [cyc_expanded, Fin.sum_univ_three,curv,a,b]
  norm_num [Fin.reduceFinMk,Fin.isValue,v]
  ring

private theorem integral_compact_flux {T : Fin 3 → BoxSpace → ℝ} {K : Set BoxSpace}
    (hK : IsCompact K) (hKs : K ⊆ box) (hT : ∀ i p, p ∈ box → ContDiffAt ℝ ∞ (T i) p)
    (hz : ∀ i p, p ∈ box → p ∉ K → T i p = 0) :
    ∫ p in box, ∑ i, fderiv ℝ (T i) p (Frame.boxAxis i) = 0 := by
  classical
  let F (i : Fin 3) := box.indicator (T i)
  have hsupp (i) : support (F i) ⊆ K := by
    intro p hp
    by_contra hn
    apply hp
    by_cases hb : p ∈ box
    · exact (indicator_of_mem hb _).trans (hz i p hb hn)
    · exact indicator_of_notMem hb _
  have hts (i) : tsupport (F i) ⊆ K := closure_minimal (hsupp i) hK.isClosed
  have he (i) {p : BoxSpace} (hp : p ∈ box) : F i =ᶠ[𝓝 p] T i :=
    eventually_of_mem (box_open.mem_nhds hp) fun _ hy ↦ indicator_of_mem hy _
  have hsm (i) : ContDiff ℝ ∞ (F i) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ box
    · exact (hT i p hp).congr_of_eventuallyEq (he i hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
        (fun hn ↦ hp (hKs (hts i hn))))
  have hcomp (i) := HasCompactSupport.of_support_subset_isCompact hK (hsupp i)
  let d (i : Fin 3) (p : BoxSpace) := fderiv ℝ (F i) p (Frame.boxAxis i)
  have hI (i) : Integrable (d i) := ((hsm i).continuous_fderiv (by simp)).clm_apply continuous_const
    |>.integrable_of_hasCompactSupport (((hcomp i).fderiv ℝ).comp_left (g := fun L : BoxSpace →L[ℝ] ℝ ↦ L (Frame.boxAxis i)) rfl)
  let : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hzero (i) : ∫ p, d i p = 0 := by
    have := (hsm i).continuous.integrable_of_hasCompactSupport (μ := volume) (hcomp i)
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
      (f := fun _ : BoxSpace ↦ 1) (g := F i) (v := Frame.boxAxis i)
      (by simp) (by simpa using hI i) (by simpa using this)
      (fun _ _ ↦ differentiableAt_const _) (fun p _ ↦ (hsm i).differentiable (by simp) p)
    simpa [d] using hh
  calc
    _ = ∫ p in box, ∑ i, d i p := setIntegral_congr_fun box_open.measurableSet fun p hp ↦
      Finset.sum_congr rfl (fun i _ ↦ DFunLike.congr_fun (he i hp).fderiv_eq.symm _)
    _ = ∫ p, ∑ i, d i p := setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
      Finset.sum_eq_zero fun i _ ↦ by
        change fderiv ℝ (F i) p _ = 0
        rw [fderiv_of_notMem_tsupport ℝ (fun hn ↦ hp (hKs (hts i hn)))]
        rfl
    _ = 0 := by rw [integral_finsetSum _ (fun i _ ↦ hI i)]; simp [hzero]

private theorem localStokes [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
    (i : Fin c.size) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (ht : tsupport h ⊆ c.chart i '' box)
    {P Q : OneForm I (M := M)} {F G : TwoForm I (M := M)}
    (hP : IsExteriorDerivative I P F) (hQ : IsExteriorDerivative I Q G) :
    ∫ x, (h x * (framePair g.frame Q F x - framePair g.frame P G x) + boundaryTerm g.frame h P Q x) ∂g.vol = 0 := by
  classical
  let e := c.chart i
  let f := g.frame
  let N (x : M) := h x * (framePair f Q F x - framePair f P G x) + boundaryTerm f h P Q x
  have hN : Continuous N := (hh.continuous.mul ((framePair_continuous f Q F).sub
    (framePair_continuous f P G))).add (boundaryTerm_cont f hh P Q)
  have hz (x : M) (hx : x ∉ e '' box) : N x = 0 := by
    have he := notMem_tsupport_iff_eventuallyEq.mp (fun hmem ↦ hx (ht hmem))
    have hz' : mvfderiv I h x = mvfderiv I (0 : M → ℝ) x := he.mfderiv_eq
    have he' : mvfderiv I h x = 0 := hz'.trans mvfderiv_zero
    have he₀ : h x = 0 := he.self_of_nhds
    simp [N,he₀,boundaryTerm,cyc,he']
  let A := pullOne I e P
  let B := pullOne I e Q
  let r := h ∘ e
  have he (p) (hp : p ∈ box) := (c.smooth i p (box_in_double hp)).2.1
  have hA (p) (hp : p ∈ box) : ContDiffAt ℝ ∞ A p := pullOne_smoothAt P (he p hp)
  have hB (p) (hp : p ∈ box) : ContDiffAt ℝ ∞ B p := pullOne_smoothAt Q (he p hp)
  have hr (p) (hp : p ∈ box) : ContDiffAt ℝ ∞ r p := contMDiffAt_iff_contDiffAt.mp ((hh _).comp p (he p hp))
  let K := e.symm '' tsupport h
  have hsource : box ⊆ e.source := fun p hp ↦ (c.smooth i p (box_in_double hp)).1
  have hKbox : K ⊆ box := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,rfl⟩ := ht hx
    rwa [e.left_inv (hsource hp)]
  have hK : IsCompact K := (isClosed_tsupport h).isCompact.image_of_continuousOn
    (e.continuousOn_symm.mono (fun x hx ↦ by obtain ⟨p,hp,rfl⟩ := ht hx; exact e.map_source (hsource hp)))
  have hflux := integral_compact_flux (T := chartFlux r A B) hK hKbox (by
    intro j p hp
    have h₁ (k : Fin 3) := (hA p hp).clm_apply (contDiffAt_const (c := Frame.boxAxis k))
    have h₂ (k : Fin 3) := (hB p hp).clm_apply (contDiffAt_const (c := Frame.boxAxis k))
    exact (hr p hp).mul (((h₁ (j+1)).mul (h₂ (j+2))).sub ((h₂ (j+1)).mul (h₁ (j+2))))) (by
    intro j p hp hn
    have h₀ : r p = 0 := by
      by_contra hne
      exact hn ⟨e p, subset_tsupport h hne, e.left_inv (hsource hp)⟩
    simp [chartFlux,h₀])
  obtain ⟨σ,hσ⟩ := chart_sign f e (c.smooth i)
  have hcoord (p) (hp : p ∈ box) : f.boxDensity e p * N (e p) =
      σ * ∑ j, fderiv ℝ (chartFlux r A B j) p (Frame.boxAxis j) := by
    rw [hσ p hp, chartFlux_div ((hr p hp).differentiableAt (by simp))
      ((hA p hp).differentiableAt (by simp)) ((hB p hp).differentiableAt (by simp))]
    let det := (chartMatrix f e p).det
    have h₁ := framePair_coord f e (c.smooth i) (P := Q) hP hp
    have h₂ := framePair_coord f e (c.smooth i) (P := P) hQ hp
    have h₃ := boundaryTerm_coord f e (c.smooth i) hh P Q hp
    dsimp only [A,B,r]
    rw [h₁,h₂,h₃]
    dsimp only [N,comp_apply]
    ring
  calc
    ∫ x, N x ∂g.vol = ∫ p in box, f.boxDensity e p*N (e p) := localized_volume_formula g i N hN hz
    _ = ∫ p in box, σ * ∑ j, fderiv ℝ (chartFlux r A B j) p (Frame.boxAxis j) :=
      setIntegral_congr_fun box_open.measurableSet hcoord
    _ = 0 := by rw [integral_const_mul,hflux,mul_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem scalarDerivative_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, mvfderiv I (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    rw [mvfderiv_fun_add ((hf i).mdifferentiable (by simp) x)
      ((ContMDiff.sum (fun j (_ : j ∈ s) ↦ hf j)).mdifferentiable (by simp) x),add_apply,ih]

/-- Integration by parts for the globally framed curl and the measure specified
by the densities of the covering charts. -/
theorem framed_stokes [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]
    {P Q : OneForm I (M := M)} {F G : TwoForm I (M := M)}
    (hP : IsExteriorDerivative I P F) (hQ : IsExteriorDerivative I Q G) :
    pairing g P G = pairing g Q F := by
  classical
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i ↦ c.chart i '' box)
    (fun i ↦ (c.chart i).isOpen_image_of_subset_source box_open
      (fun p hp ↦ (c.smooth i p (box_in_double hp)).1))
    (fun x _ ↦ mem_iUnion.mpr (c.covers x))
  have hone (x : M) : ∑ i, ρ i x = 1 := by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hd (x : M) (v : TangentSpace I x) : ∑ i, mvfderiv I (ρ i) x v = 0 := by
    rw [← scalarDerivative_sum Finset.univ (fun i ↦ (ρ i : M → ℝ)) (fun i ↦ (ρ i).contMDiff)]
    rw [show (fun y ↦ ∑ i, (ρ i) y) = fun _ : M ↦ (1 : ℝ) from funext hone,mvfderiv_const]
    rfl
  have hcancel (x : M) : ∑ i, boundaryTerm g.frame (ρ i) P Q x = 0 := by
    simp only [boundaryTerm,cyc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j _ ↦ by rw [← Finset.sum_mul,hd,zero_mul])
  let A := framePair g.frame Q F
  let B := framePair g.frame P G
  let N (i : Fin c.size) (x : M) := ρ i x*(A x-B x)+boundaryTerm g.frame (ρ i) P Q x
  have hA := framePair_continuous g.frame Q F
  have hB := framePair_continuous g.frame P G
  have hN (i) : Continuous (N i) := (((ρ i).contMDiff.continuous).mul (hA.sub hB)).add
    (boundaryTerm_cont g.frame (ρ i).contMDiff P Q)
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f g.vol :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero (i) : ∫ x, N i x ∂g.vol = 0 := localStokes g i (ρ i).contMDiff (hρ i) hP hQ
  have hx (x : M) : ∑ i, N i x = A x-B x := by
    simp only [N,Finset.sum_add_distrib,← Finset.sum_mul,hone,one_mul,hcancel,add_zero]
  have h : (∫ x, A x ∂g.vol) - (∫ x, B x ∂g.vol) = 0 := calc
    _ = ∫ x, (A x-B x) ∂g.vol := (integral_sub (hint hA) (hint hB)).symm
    _ = ∫ x, ∑ i, N i x ∂g.vol := integral_congr_ae (ae_of_all _ fun x ↦ (hx x).symm)
    _ = 0 := by rw [integral_finsetSum _ (fun i _ ↦ hint (hN i))]; simp [hzero]
  exact (sub_eq_zero.mp h).symm

/-- The Chern--Simons curvature pairing is independent of the chosen primitive. -/
theorem pairing_primitive_eq [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]
    {P Q : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hP : IsExteriorDerivative I P F) (hQ : IsExteriorDerivative I Q F) :
    pairing g P F = pairing g Q F := framed_stokes g hP hQ

end
end Submission.Obl.Weinstein__framedPrimitivePairing
