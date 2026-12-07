-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/NormalizedCharts.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/NormalizedCharts.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.Gaussian
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume
import Submission.Lib.FramedWeitzenbock.DiracSquare

/-! # Centered coordinates normalized by the orthonormal frame -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Submission.Lib.FramedWeitzenbock
open Filter Set Metric
open scoped Topology ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 4

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A fixed smaller radius still covers the manifold. This leaves room around
every center for the support of the trial column inside its original unit box. -/
theorem inner_boxes_cover [CompactSpace M] (c : BoxCover I M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x : M, ∃ i, x ∈ c.chart i '' ball (0 : BoxSpace) ρ := by
  classical
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨1/2,by norm_num,by norm_num,fun x ↦ isEmptyElim x⟩
  choose idx p hp he using c.covers
  let r x := (1+‖p x‖)/2
  have hr (x) : ‖p x‖ < r x ∧ r x < 1 := by
    have h : ‖p x‖ < 1 := by simpa [box_ball,mem_ball,dist_zero_right] using hp x
    dsimp [r]; constructor <;> linarith
  let U x := c.chart (idx x) '' ball (0 : BoxSpace) (r x)
  have ho x : IsOpen (U x) := (c.chart _).isOpen_image_of_subset_source isOpen_ball (fun y hy ↦
    (c.smooth _ y (box_in_double (by rw [box_ball]; exact ball_subset_ball (hr x).2.le hy))).1)
  have hmem (x) : x ∈ U x := ⟨p x,by simpa [mem_ball] using (hr x).1,he x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ ↦ mem_iUnion.mpr ⟨x,hmem x⟩)
  let x₀ := Classical.choice h
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hs (mem_univ x₀))
  have hne : s.Nonempty := ⟨i,hi⟩
  refine ⟨s.sup' hne r,lt_of_lt_of_le ((norm_nonneg _).trans_lt (hr i).1) (Finset.le_sup' r hi),
    (Finset.sup'_lt_iff hne).2 (fun j _ ↦ (hr j).2),?_⟩
  intro x
  obtain ⟨k,hk,y,hy,hyx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨idx k,y,ball_subset_ball (Finset.le_sup' r hk) hy,hyx⟩

def boxFrameVector (f : Frame I M) (e : BoxSpace → M) (j : Fin 3) (p : BoxSpace) : BoxSpace :=
  VectorField.mpullback 𝓘(ℝ,BoxSpace) I e (f.vec j) p

omit [FiniteDimensional ℝ E] in
theorem boxFrameVector_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) (j : Fin 3) :
    ContDiffAt ℝ ∞ (boxFrameVector f e j) p := by
  obtain ⟨hs,hc,hc'⟩ := he p hp
  obtain ⟨h₁,h₂⟩ := chart_inverse_derivatives hs hc hc'
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (((f.vec j).contMDiff (e p)).mpullback_vectorField_preimage hc
      (.of_inverse h₁ h₂) (m := ∞) (by simp))

theorem chart_frame_dual (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) (i j : Fin 3) :
    pullOne I e (f.covec i) p (boxFrameVector f e j p) = if i = j then 1 else 0 := by
  have h : mfderiv 𝓘(ℝ,BoxSpace) I e p (boxFrameVector f e j p) = f.vec j (e p) :=
    ((chart_invertible he hp).inverse_apply_eq.mp rfl).symm
  change f.covec i (e p) (mfderiv 𝓘(ℝ,BoxSpace) I e p _) = _
  rw [h,f.dual]

theorem chart_frame_expand (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) (v : BoxSpace) :
    ∑ j, pullOne I e (f.covec j) p v • boxFrameVector f e j p = v := by
  let D := mfderiv 𝓘(ℝ,BoxSpace) I e p
  have inv : D.IsInvertible := chart_invertible he hp
  have h := congrArg D.inverse (f.expand (e p) (D v))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (inv.inverse_apply_self v)

/-- From components in the normalized Euclidean coordinates to the box
coordinates of the vector field at the center. -/
def centerFrameMap (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) : HeatSpace →L[ℝ] BoxSpace :=
  ∑ j, (EuclideanSpace.proj j).smulRight (boxFrameVector f e j p)

def centerCoframeMap (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) : BoxSpace →L[ℝ] HeatSpace :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm : _ ≃L[ℝ] _).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j ↦ pullOne I e (f.covec j) p))

omit [FiniteDimensional ℝ E] in
theorem centerFrameMap_apply (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) (z : HeatSpace) :
    centerFrameMap f e p z = ∑ j, z j • boxFrameVector f e j p := by
  simp only [centerFrameMap,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem centerCoframeMap_apply (f : Frame I M) (e : BoxSpace → M) (p v : BoxSpace) (j : Fin 3) :
    centerCoframeMap f e p v j = pullOne I e (f.covec j) p v := rfl

/-- The linear part of the normalized affine chart. The inverse is the actual
pulled-back global coframe at the center. -/
def centerFrameEquiv (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) : HeatSpace ≃L[ℝ] BoxSpace :=
  ContinuousLinearEquiv.equivOfInverse (centerFrameMap f e p) (centerCoframeMap f e p)
    (by
      intro z
      ext i
      rw [centerCoframeMap_apply,centerFrameMap_apply,map_sum]
      simp only [map_smul,chart_frame_dual f he hp,smul_eq_mul]
      simp)
    (by
      intro v
      rw [centerFrameMap_apply]
      exact chart_frame_expand f he hp v)

omit [FiniteDimensional ℝ E] in
theorem centerFrameMap_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) :
    ContDiffAt ℝ ∞ (centerFrameMap f e) p := by
  apply ContDiffAt.sum
  intro j _
  exact (((ContinuousLinearMap.smulRightL ℝ HeatSpace BoxSpace) (EuclideanSpace.proj j)).contDiff.comp_contDiffAt p
    (boxFrameVector_smoothAt f he hp j))

theorem centerCoframeMap_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) :
    ContDiffAt ℝ ∞ (centerCoframeMap f e) p := by
  apply ContDiffAt.clm_comp contDiffAt_const
  exact (ContinuousLinearMap.piEquivL ℝ BoxSpace (fun _ : Fin 3 ↦ ℝ)).contDiff.comp_contDiffAt p
    (contDiffAt_pi.2 (fun j ↦ pullOne_smoothAt (f.covec j) (he p hp).2.1))

/-- Simultaneous compact bounds on a finite collection of box coefficient
functions and their first derivatives. -/
theorem finite_box_jet_bound {ι W : Type*} [Finite ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u : ι → BoxSpace → W)
    (hu : ∀ i x, x ∈ closedBall 0 2 → ContDiffAt ℝ ∞ (u i) x) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ i x, x ∈ box → ‖u i x‖ ≤ k ∧ ‖fderiv ℝ (u i) x‖ ≤ k := by
  let b i (x : BoxSpace) := ‖u i x‖ + ‖fderiv ℝ (u i) x‖
  have hc i : ContinuousOn (b i) (closedBall 0 2) := fun x hx ↦
    ((hu i x hx).continuousAt.norm.add ((hu i x hx).continuousAt_fderiv (by simp)).norm).continuousWithinAt
  choose B hB using fun i ↦ (isCompact_closedBall (0:BoxSpace) 2).exists_bound_of_continuousOn (hc i)
  obtain ⟨k,hk⟩ := Finite.bddAbove_range B
  refine ⟨max 1 k,le_max_left ..,?_⟩
  intro i x hx
  have hh := ((hB i x (box_in_double hx)).trans (hk (mem_range_self i))).trans (le_max_right 1 k)
  have hb : 0 ≤ b i x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hb] at hh
  dsimp only [b] at hh
  exact ⟨by linarith only [hh,norm_nonneg (fderiv ℝ (u i) x)],by linarith only [hh,norm_nonneg (u i x)]⟩

def chartPlace (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) (z : HeatSpace) : BoxSpace :=
  p + centerFrameMap f e p z

def normalizedVector (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) (j : Fin 3)
    (z : HeatSpace) : HeatSpace :=
  centerCoframeMap f e p (boxFrameVector f e j (chartPlace f e p z))

theorem normalizedVector_center (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) (j : Fin 3) :
    normalizedVector f e p j 0 = (EuclideanSpace.basisFun (Fin 3) ℝ) j := by
  ext k
  simp only [normalizedVector,chartPlace,map_zero,add_zero,centerCoframeMap_apply,
    chart_frame_dual f he hp,EuclideanSpace.basisFun_apply]
  exact (PiLp.single_apply 2 ℝ j 1 k).symm

omit [FiniteDimensional ℝ E] in
theorem chartPlace_hasFDerivAt (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) (z : HeatSpace) :
    HasFDerivAt (chartPlace f e p) (centerFrameMap f e p) z :=
  (centerFrameMap f e p).hasFDerivAt.const_add p

/-- A single Euclidean support radius and one bound serve every center in
every inner box. The deviation of the frame from its frozen orthonormal axes
is first order in the chart displacement. -/
theorem normalized_chart_bounds (c : BoxCover I M) (f : Frame I M) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ R m : ℝ, 0 < R ∧ 1 ≤ m ∧ ∀ (i : Fin c.size) (p : BoxSpace), ‖p‖ ≤ ρ →
      ‖centerFrameMap f (c.chart i) p‖ ≤ m ∧ ‖centerCoframeMap f (c.chart i) p‖ ≤ m ∧
      ∀ z : HeatSpace, ‖z‖ < R →
        let e := c.chart i
        let q := chartPlace f e p z
        let Z := fun w ↦ diracCorrection f (e (chartPlace f e p w))
        q ∈ box ∧ DifferentiableAt ℝ Z z ∧ ‖Z z‖ ≤ m ∧ ‖fderiv ℝ Z z‖ ≤ m ∧
        ∀ j, let X := normalizedVector f e p j
          DifferentiableAt ℝ X z ∧ ‖X z‖ ≤ m ∧ ‖fderiv ℝ X z‖ ≤ m ∧
            ‖X z - (EuclideanSpace.basisFun (Fin 3) ℝ) j‖ ≤ m*‖z‖ := by
  let L i := centerFrameMap f (c.chart i)
  let N i := centerCoframeMap f (c.chart i)
  let X (ij : Fin c.size × Fin 3) := boxFrameVector f (c.chart ij.1) ij.2
  let Z (i : Fin c.size) := diracCorrection f ∘ c.chart i
  have hX (ij : Fin c.size × Fin 3) x (hx : x ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (X ij) x :=
    boxFrameVector_smoothAt f (c.smooth _) hx _
  have hZ (i : Fin c.size) x (hx : x ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (Z i) x :=
    contMDiffAt_iff_contDiffAt.mp (((smooth_diracCorrection f) (c.chart i x)).comp x (c.smooth i x hx).2.1)
  obtain ⟨l,hl,hL⟩ := finite_box_jet_bound L fun i _ hx ↦ centerFrameMap_smoothAt f (c.smooth i) hx
  obtain ⟨n,hn,hN⟩ := finite_box_jet_bound N fun i _ hx ↦ centerCoframeMap_smoothAt f (c.smooth i) hx
  obtain ⟨a,ha,hA⟩ := finite_box_jet_bound X hX
  obtain ⟨b,hb,hB⟩ := finite_box_jet_bound Z hZ
  let m := l+n+b+b*l+n*a+n*a*l
  have hl' : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hn' : 0 ≤ n := zero_le_one.trans hn
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hbl : 0 ≤ b*l := by positivity
  have hna : 0 ≤ n*a := by positivity
  have hnal : 0 ≤ n*a*l := by positivity
  have hm : 1 ≤ m := by dsimp only [m]; linarith only [hl,hn',hb',hbl,hna,hnal]
  have hmL : l ≤ m := by dsimp only [m]; linarith only [hn',hb',hbl,hna,hnal]
  have hmN : n ≤ m := by dsimp only [m]; linarith only [hl,hb',hbl,hna,hnal]
  have hmB : b ≤ m := by dsimp only [m]; linarith only [hl,hn',hbl,hna,hnal]
  have hmBL : b*l ≤ m := by dsimp only [m]; linarith only [hl,hn',hb',hna,hnal]
  have hmNA : n*a ≤ m := by dsimp only [m]; linarith only [hl,hn',hb',hbl,hnal]
  have hmNAL : n*a*l ≤ m := by dsimp only [m]; linarith only [hl,hn',hb',hbl,hna]
  refine ⟨(1-ρ)/l,m,div_pos (sub_pos.2 hρ) hl',hm,?_⟩
  intro i p hp
  have hpbox : p ∈ box := by simpa [box_ball,mem_ball] using hp.trans_lt hρ
  have hLp := (hL i p hpbox).1
  have hNp := (hN i p hpbox).1
  refine ⟨hLp.trans hmL,hNp.trans hmN,?_⟩
  intro z hz
  let q := chartPlace f (c.chart i) p z
  have hdisp : ‖L i p z‖ ≤ l*‖z‖ := ((L i p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hLp (norm_nonneg z))
  have hq : q ∈ box := by
    rw [box_ball,mem_ball,dist_zero_right]
    change ‖p+L i p z‖ < 1
    have hsmall := (lt_div_iff₀ hl').mp hz
    linarith only [hsmall,hdisp,hp,norm_add_le p (L i p z)]
  have hplace := chartPlace_hasFDerivAt f (c.chart i) p z
  have hzc := ((hZ i q (box_in_double hq)).differentiableAt (by simp)).hasFDerivAt.comp z hplace
  refine ⟨hq,hzc.differentiableAt,((hB i q hq).1.trans hmB),?_,?_⟩
  · change ‖fderiv ℝ (Z i ∘ chartPlace f (c.chart i) p) z‖ ≤ m
    rw [hzc.fderiv]
    exact ((fderiv ℝ (Z i) q).opNorm_comp_le _).trans
      ((mul_le_mul (hB i q hq).2 hLp (norm_nonneg _) hb').trans hmBL)
  · intro j
    let e := c.chart i
    let Y := X (i,j)
    have hyc := ((hX (i,j) q (box_in_double hq)).differentiableAt (by simp)).hasFDerivAt
    have hd := (N i p).hasFDerivAt.comp z (hyc.comp z hplace)
    change HasFDerivAt (normalizedVector f e p j) _ z at hd
    refine ⟨hd.differentiableAt,?_,?_,?_⟩
    · exact ((N i p).le_opNorm _).trans
        ((mul_le_mul hNp (hA (i,j) q hq).1 (norm_nonneg _) hn').trans hmNA)
    · rw [hd.fderiv]
      apply ((N i p).opNorm_comp_le _).trans
      have hx := ((fderiv ℝ Y q).opNorm_comp_le (L i p)).trans
        (mul_le_mul (hA (i,j) q hq).2 hLp (norm_nonneg _) ha')
      exact (mul_le_mul hNp hx (norm_nonneg _) hn').trans (by linarith only [hmNAL])
    · rw [← normalizedVector_center f (c.smooth i) hpbox j]
      change ‖N i p (Y q) - N i p (Y (p+L i p 0))‖ ≤ _
      rw [map_zero,add_zero,← map_sub]
      have hdY (y : BoxSpace) (hy : y ∈ box) := (hX (i,j) y (box_in_double hy)).differentiableAt (by simp)
      have hconv : Convex ℝ box := box_ball ▸ convex_ball ..
      have hy := hconv.norm_image_sub_le_of_norm_fderiv_le hdY
        (fun y hy ↦ (hA (i,j) y hy).2) hpbox hq
      change ‖Y q-Y p‖ ≤ a*‖(p+L i p z)-p‖ at hy
      rw [add_sub_cancel_left] at hy
      exact ((N i p).le_opNorm _).trans ((mul_le_mul hNp
        (hy.trans (mul_le_mul_of_nonneg_left hdisp ha')) (norm_nonneg _) hn').trans
        (by linarith only [mul_le_mul_of_nonneg_right hmNAL (norm_nonneg z)]))


end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
