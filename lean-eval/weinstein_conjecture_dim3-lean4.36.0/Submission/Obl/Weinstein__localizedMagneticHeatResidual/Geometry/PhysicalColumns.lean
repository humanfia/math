-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/PhysicalColumns.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/PhysicalColumns.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.NormalizedCurvature
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.CutoffEstimate

/-! # The heat residual for the original connection in each normalized chart -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock Submission.Lib.RadialGauge
open NavierStokesR3.Comparison Filter Set Metric
open scoped Topology ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 4

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M]

/-- A column in the original unitary frame, written in the affine chart
centered at p. Its first correction uses the physical curvature at e(p). -/
def physicalColumn (f : Frame I M) (e : BoxSpace → M) (P : OneForm I (M := M))
    (F : TwoForm I (M := M)) (p : BoxSpace) (v : Spinor) (t : ℝ) (z : HeatSpace) : Spinor :=
  inverseRadialPhase (lineIntegral (normalizedPotential f e P p) 0) z •
    trialColumn (f.magnetic F (e p)) v t z

theorem magneticAmplitude_norm {b : Fin 3 → ℝ} {B r t : ℝ} (hB : 0 ≤ B)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r*t ≤ 1) (hb : ∀ j, |b j| ≤ B*r) (v : Spinor) :
    ‖magneticAmplitude t b v‖ ≤ (1+‖cliffPotentialMap‖*B)*‖v‖ := by
  have hbn : ‖b‖ ≤ B*r := (pi_norm_le_iff_of_nonneg (mul_nonneg hB hr)).mpr hb
  have h₁ := ((cliffPotentialMap b).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((cliffPotentialMap.le_opNorm b).trans
      (mul_le_mul_of_nonneg_left hbn (norm_nonneg _))) (norm_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left h₁ ht
  change ‖v + t • spinCliffImag b v‖ ≤ _
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg ht,← cliffPotentialMap_apply]
  linarith only [h₂,mul_le_mul_of_nonneg_left hrt
    (by positivity : 0 ≤ ‖cliffPotentialMap‖*B*‖v‖)]

set_option maxHeartbeats 400000 in
theorem physical_column_cutoff_residual (c : BoxCover I M) (f : Frame I M)
    {ρ B J : ℝ} (hρ : ρ < 1) (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    ∃ R > (0:ℝ), ∀ (κ : HeatSpace → ℝ), ContDiff ℝ ∞ κ → (∀ z, |κ z| ≤ 1) →
      ∃ C ≥ (0:ℝ), ∀
      (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)), 1 ≤ r →
      IsExteriorDerivative I P F → (∀ x j, |f.magnetic F x j| ≤ B*r) →
      (∀ i j x, x ∈ box → ‖fderiv ℝ (fun y ↦ f.magnetic F (c.chart i y) j) x‖ ≤ J*r*Real.sqrt r) →
      ∀ (i : Fin c.size) (p : BoxSpace), ‖p‖ ≤ ρ →
      ∀ (z : HeatSpace) (t : ℝ) (v : Spinor), ‖z‖ < R → 0 < t → r*t ≤ 1 →
        let e := c.chart i
        let X := normalizedVector f e p
        let Z := fun w ↦ diracCorrection f (e (chartPlace f e p w))
        let D := chartDirac X (chartPotential Z (normalizedPotential f e P p) X)
        let k := fun τ w => κ w • physicalColumn f e P F p v τ w
        ‖deriv (fun s ↦ k s z) t + D (D (k t)) z‖ ≤
          C*(1/Real.sqrt t+r*Real.sqrt r*Real.sqrt t+r^2*t)*heatKernel (2*t) z*‖v‖ := by
  obtain ⟨R,m,hR,hm,hgeometry⟩ := normalized_chart_bounds c f hρ
  obtain ⟨K,hK,hcurv⟩ := chartCurvature_uniform_jet c f B J hB hJ
  have hm' : 0 ≤ m := zero_le_one.trans hm
  let U := m + m^2*K + m^3*K
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hmU : m ≤ U := by dsimp [U]; linarith only [show 0 ≤ m^2*K by positivity,show 0 ≤ m^3*K by positivity]
  have hKU : m^2*K ≤ U := by dsimp [U]; linarith only [hm',show 0 ≤ m^3*K by positivity]
  have hJU : m^3*K ≤ U := by dsimp [U]; linarith only [hm',show 0 ≤ m^2*K by positivity]
  obtain ⟨C,hC,hcolumn⟩ := local_parametrix_bound U hU
  refine ⟨R,hR,?_⟩
  intro κ hκ hone
  let d := fderiv ℝ κ
  have hd : ContDiff ℝ ∞ d := hκ.fderiv_right (by simp)
  have hdd := hd.fderiv_right (m := ∞) (by simp)
  obtain ⟨k₁,hk₁⟩ := (isCompact_closedBall (0:HeatSpace) R).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨k₂,hk₂⟩ := (isCompact_closedBall (0:HeatSpace) R).exists_bound_of_continuousOn
    hdd.continuous.continuousOn
  let k := max 0 (max k₁ k₂)
  have hk : 0 ≤ k := le_max_left .. 
  let m' := m+‖cliffPotentialMap‖*U*m
  have hmm : m ≤ m' := le_add_of_nonneg_right (by positivity)
  obtain ⟨Cκ,hCκ,hcut⟩ := cutoff_gaussian_commutator (hm'.trans hmm) hk
  let a₀ := 1+‖cliffPotentialMap‖*B
  have ha₀ : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  refine ⟨C+Cκ*a₀,by positivity,?_⟩
  intro r P F hr hExt hmag hdm i p hp z t v hz ht hrt
  dsimp only
  let e := c.chart i
  let X := normalizedVector f e p
  let Z := fun w ↦ diracCorrection f (e (chartPlace f e p w))
  let A := normalizedPotential f e P p
  let T := normalizedCurvature f e F p
  let Q := radialForm T
  let χ := lineIntegral A 0
  let D := chartDirac X (chartPotential Z A X)
  let DQ := chartDirac X (chartPotential Z Q X)
  let s := ball (0 : HeatSpace) R
  let axes := EuclideanSpace.basisFun (Fin 3) ℝ
  have h0 : 0 ∈ s := mem_ball_self hR
  have hzs : z ∈ s := by simpa [s,mem_ball] using hz
  have hs : IsOpen s := isOpen_ball
  have hc : Convex ℝ s := convex_ball ..
  obtain ⟨hL,_,hgeom⟩ := hgeometry i p hp
  have hbox (w) (hw : w ∈ s) : chartPlace f e p w ∈ box :=
    (hgeom w (by simpa [s,mem_ball] using hw)).1
  have hr' := zero_le_one.trans hr
  have hA : ContDiffOn ℝ ∞ A s := fun w hw ↦ (normalizedPotential_smoothAt f (c.smooth i) P p (hbox w hw)).contDiffWithinAt
  have hT : ContDiffOn ℝ ∞ T s := fun w hw ↦ (normalizedCurvature_smoothAt f (c.smooth i) hExt p (hbox w hw)).contDiffWithinAt
  have hχpair := lineIntegral_smooth hs hc hA
  have hmem : MapsTo (fun w : HeatSpace ↦ ((0:HeatSpace),w)) s (s ×ˢ s) := fun w hw ↦ ⟨h0,hw⟩
  have hp0 : ContDiff ℝ ∞ (fun w : HeatSpace ↦ ((0:HeatSpace),w)) := contDiff_const.prodMk contDiff_id
  have hχc := hχpair.comp hp0.contDiffOn hmem
  change ContDiffOn ℝ ∞ χ s at hχc
  have hAQ (w) (hw : w ∈ s) : Q w = A w - fderiv ℝ χ w :=
    radialForm_eq_residual hc hs h0 hA
      (fun y hy ↦ normalized_curv_eq f (c.smooth i) hExt p (hbox y hy)) hT.continuousOn hw
  have hQsm : ContDiffOn ℝ ∞ Q s :=
    (hA.sub (hχc.fderiv_of_isOpen hs (m := ∞) (by simp))).congr hAQ
  have hTjet (w) (hw : w ∈ s) : ‖T w‖ ≤ (m^2*K)*r ∧ ‖fderiv ℝ T w‖ ≤ (m^3*K)*r*Real.sqrt r := by
    obtain ⟨h₁,h₂⟩ := hcurv r P F hr hExt hmag hdm i _ (hbox w hw)
    obtain ⟨hv,hd⟩ := normalizedCurvature_jet f (c.smooth i) hExt p (hbox w hw)
      (by positivity : 0 ≤ K*r*Real.sqrt r) hL h₁ h₂
    exact ⟨hv.trans_eq (by ring),hd.trans_eq (by ring)⟩
  have hskew (w u v : HeatSpace) : T w u v = - T w v u := normalized_curvature_skew f e hExt _ _ _ _
  obtain ⟨hzrad,hQr,hJr⟩ := radialForm_estimates hc hs h0 (hT.of_le (by simp))
    (fun y _ u ↦ by linarith only [hskew y u u])
    (by positivity : 0 ≤ (m^3*K)*r*Real.sqrt r)
    (fun w hw ↦ (hTjet w hw).1) (fun w hw ↦ (hTjet w hw).2) hzs
  obtain ⟨_,hZ,hZn,hdZ,hX⟩ := hgeom z hz
  have hQ := (hQsm.contDiffAt (hs.mem_nhds hzs)).differentiableAt (by simp)
  have hχ := (hχc.contDiffAt (hs.mem_nhds hzs)).differentiableAt (by simp)
  have hqr : ‖Q z‖ ≤ U*r*‖z‖ := hQr.trans (by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKU hr') (norm_nonneg z)
    linarith only [hh,show 0 ≤ (m^2*K)*r*‖z‖ by positivity])
  have htrial := hcolumn axes Z Q X (T 0) r t z v hr ht hrt (hskew 0) hZ hQ
    (fun j ↦ (hX j).1) (fun j ↦ (hX j).2.1.trans hmU)
    (fun j ↦ (hX j).2.2.2.trans (mul_le_mul_of_nonneg_right hmU (norm_nonneg z)))
    (fun j ↦ (hX j).2.2.1.trans hmU) (hZn.trans hmU) (hdZ.trans hmU)
    ((hTjet 0 h0).1.trans (mul_le_mul_of_nonneg_right hKU hr')) hzrad
    hqr
    (hJr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJU hr') (Real.sqrt_nonneg _)) (norm_nonneg _)))
  have hpb : p ∈ box := by simpa [Submission.Obl.Weinstein__smallCurvaturePrimitive.box_ball,mem_ball] using hp.trans_lt hρ
  have hmvec : (fun j : Fin 3 ↦ T 0 (axes (j+1)) (axes (j+2))) = f.magnetic F (e p) :=
    funext fun j ↦ normalizedCurvature_center f (c.smooth i) F p hpb _ _
  dsimp only at htrial
  rw [hmvec] at htrial
  let b := f.magnetic F (e p)
  let col := trialColumn b v
  let localized τ w := κ w • col τ w
  let Y := chartPotential Z Q X
  have hY := (chartPotential_jet hZ hQ (fun j ↦ (hX j).1)).1
  have hYsize : ‖Y z‖ ≤ m'*(1+r*‖z‖) := by
    have hc : ‖fun j => Q z (X j z)‖ ≤ U*r*‖z‖*m :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
        ((Q z).le_opNorm _).trans (mul_le_mul hqr (hX j).2.1 (norm_nonneg _) (by positivity))
    have hh := add_le_add hZn ((cliffPotentialMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hc (norm_nonneg cliffPotentialMap)))
    apply (norm_add_le ..).trans (hh.trans ?_)
    dsimp only [m']
    linarith only [show 0 ≤ ‖cliffPotentialMap‖*U*m by positivity,
      show 0 ≤ m*r*‖z‖ by positivity]
  have hclosed : z ∈ closedBall (0:HeatSpace) R := mem_closedBall_zero_iff.mpr hz.le
  have hcom := hcut κ X Y r t z (magneticAmplitude t b v) hr ht hrt hκ
    ((hk₁ z hclosed).trans ((le_max_left ..).trans (le_max_right ..)))
    ((hk₂ z hclosed).trans ((le_max_right ..).trans (le_max_right ..)))
    (fun j => (hX j).1) (fun j => (hX j).2.1.trans hmm)
    (fun j => (hX j).2.2.1.trans hmm) hY hYsize
  let L := (1/Real.sqrt t+r*Real.sqrt r*Real.sqrt t+r^2*t)*heatKernel (2*t) z
  have hL₀ : 0 ≤ L := mul_nonneg (by positivity) (heatKernel_nonneg (by positivity) z)
  have hgr := magneticAmplitude_norm hB hr' ht.le hrt (hmag (e p)) v
  have herror : ‖DQ (DQ (localized t)) z - κ z • DQ (DQ (col t)) z‖ ≤
      Cκ*L*(a₀*‖v‖) := hcom.trans (by
    rw [mul_assoc Cκ _ (heatKernel _ _)]
    exact mul_le_mul_of_nonneg_left hgr (mul_nonneg hCκ hL₀))
  have hsD : DifferentiableAt ℝ (DQ (localized t)) z := by
    have hl : localized t = fun y => (κ y * heatKernel t y) • magneticAmplitude t b v := by
      funext y; exact (mul_smul ..).symm
    rw [hl]
    exact chartDirac_scalar_differentiable X _ ((hκ.mul (contDiff_heatKernel t)).of_le (by norm_cast)) z
      (fun j => (hX j).1) hY _
  have hnear : ∀ᶠ y in 𝓝 z, A y-Q y = fderiv ℝ χ y ∧ DifferentiableAt ℝ χ y ∧ DifferentiableAt ℝ (localized t) y := by
    filter_upwards [hs.mem_nhds hzs] with y hy
    refine ⟨by rw [hAQ y hy]; abel,(hχc.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp),?_⟩
    exact (hκ.differentiable (by simp) y).smul (((contDiff_heatKernel t).differentiable (by simp) y).smul_const _)
  have hsq := chartDirac_square_unitary X Z A Q χ (localized t) z hnear hsD
  have hloc (τ w) : κ w • physicalColumn f e P F p v τ w =
      inverseRadialPhase χ w • localized τ w := smul_comm .. 
  change ‖deriv (fun τ => κ z • physicalColumn f e P F p v τ z) t +
    D (D (fun w => κ w • physicalColumn f e P F p v t w)) z‖ ≤ _
  simp only [hloc]
  change ‖deriv ((inverseRadialPhase χ z) • fun τ => localized τ z) t +
    chartDirac X (chartPotential Z A X) (chartDirac X (chartPotential Z A X)
      (fun w => inverseRadialPhase χ w • localized t w)) z‖ ≤ _
  rw [deriv_const_smul_field,hsq,← smul_add,norm_smul,inverseRadialPhase_norm,one_mul]
  change ‖deriv ((κ z) • fun τ => col τ z) t + DQ (DQ (localized t)) z‖ ≤ _
  rw [deriv_const_smul_field]
  let dt := deriv (fun τ => col τ z) t
  have heq : κ z • dt + DQ (DQ (localized t)) z =
      κ z • (dt + DQ (DQ (col t)) z) + (DQ (DQ (localized t)) z - κ z • DQ (DQ (col t)) z) := by
    rw [smul_add]; abel
  change ‖κ z • dt + DQ (DQ (localized t)) z‖ ≤ _
  rw [heq]
  apply (norm_add_le ..).trans
  have hint : ‖dt + DQ (DQ (col t)) z‖ ≤ C*L*‖v‖ := htrial.trans_eq (by dsimp only [L]; ring)
  rw [norm_smul]
  have hh := add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hone z)).trans hint) herror
  exact hh.trans_eq (by dsimp only [L]; ring)

set_option maxHeartbeats 400000 in
theorem physical_column_residual (c : BoxCover I M) (f : Frame I M)
    {ρ B J : ℝ} (hρ : ρ < 1) (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀
      (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)), 1 ≤ r →
      IsExteriorDerivative I P F → (∀ x j, |f.magnetic F x j| ≤ B*r) →
      (∀ i j x, x ∈ box → ‖fderiv ℝ (fun y ↦ f.magnetic F (c.chart i y) j) x‖ ≤ J*r*Real.sqrt r) →
      ∀ (i : Fin c.size) (p : BoxSpace), ‖p‖ ≤ ρ →
      ∀ (z : HeatSpace) (t : ℝ) (v : Spinor), ‖z‖ < R → 0 < t → r*t ≤ 1 →
        let e := c.chart i
        let X := normalizedVector f e p
        let Z := fun w ↦ diracCorrection f (e (chartPlace f e p w))
        let D := chartDirac X (chartPotential Z (normalizedPotential f e P p) X)
        let k := physicalColumn f e P F p v
        ‖deriv (fun s ↦ k s z) t + D (D (k t)) z‖ ≤
          C*(1/Real.sqrt t+r*Real.sqrt r*Real.sqrt t+r^2*t)*heatKernel (2*t) z*‖v‖ := by
  obtain ⟨R,hR,h⟩ := physical_column_cutoff_residual c f hρ hB hJ
  obtain ⟨C,hC,h⟩ := h (fun _ => 1) contDiff_const (by simp)
  exact ⟨R,C,hR,hC,by simpa only [one_smul] using h⟩

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
