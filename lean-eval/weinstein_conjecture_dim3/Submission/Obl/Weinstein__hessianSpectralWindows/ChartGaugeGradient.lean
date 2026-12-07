-- Adapted from this LOT tree, o008/x0023 at cdadef8, ChartGaugeGradient.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.CellEnergy
import Submission.Obl.Weinstein__hessianSpectralWindows.FrameGeometry

namespace Submission.Obl.Weinstein__hessianSpectralWindows.ChartGaugeGradient

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne pullOne_smoothAt)
open HessianGradient SpectralBands MeasureTheory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

/-- Circle multiplication of the spinor block fixes the one-form and gauge blocks. -/
def turn (z : ℂ) : Variation →L[ℝ] Variation :=
  formPart.prod (((((z • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).comp spinPart)).prod gaugePart)

theorem turn_apply (z : ℂ) (v : Variation) : turn z v = (v.1,z • v.2.1,v.2.2) := rfl

theorem turn_norm {z : ℂ} (hz : ‖z‖ = 1) (v : Variation) : ‖turn z v‖ = ‖v‖ := by
  simp only [turn_apply,Prod.norm_def,norm_smul,hz,one_mul]

theorem turn_metric {z : ℂ} (hz : ‖z‖ = 1) (v : Variation) :
    fiberPair (turn z v) (turn z v) = fiberPair v v := by
  simp only [turn_apply,fiberPair_self,Prod.smul_fst,Prod.smul_snd,norm_smul,hz,one_mul]

def rotor (χ : BoxSpace → ℝ) (p : BoxSpace) := Complex.exp ((χ p:ℂ)*Complex.I)

theorem rotor_norm (χ : BoxSpace → ℝ) (p : BoxSpace) : ‖rotor χ p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def gauged (χ : BoxSpace → ℝ) (v : BoxSpace → Variation) (p : BoxSpace) := turn (rotor χ p) (v p)

theorem gauged_smooth {χ : BoxSpace → ℝ} {v : BoxSpace → Variation} {s : Set BoxSpace}
    (hχ : ContDiffOn ℝ ∞ χ s) (hv : ContDiffOn ℝ ∞ v s) : ContDiffOn ℝ ∞ (gauged χ v) s := by
  have hz := ((Complex.ofRealCLM.contDiff.comp_contDiffOn hχ).mul (contDiffOn_const (c := Complex.I))).cexp
  exact (formPart.contDiff.comp_contDiffOn hv).prodMk
    ((hz.smul (spinPart.contDiff.comp_contDiffOn hv)).prodMk (gaugePart.contDiff.comp_contDiffOn hv))

theorem gauged_deriv {χ : BoxSpace → ℝ} {v : BoxSpace → Variation} {p : BoxSpace}
    (hχ : DifferentiableAt ℝ χ p) (hv : DifferentiableAt ℝ v p) (d : BoxSpace) :
    fderiv ℝ (gauged χ v) p d =
      turn (rotor χ p) (fderiv ℝ v p d + fderiv ℝ χ p d • phase (v p)) := by
  have hz := (((Complex.ofRealCLM.hasFDerivAt.comp p hχ.hasFDerivAt).mul_const Complex.I).cexp)
  have hf := formPart.hasFDerivAt.comp p hv.hasFDerivAt
  have hs := spinPart.hasFDerivAt.comp p hv.hasFDerivAt
  have hg := gaugePart.hasFDerivAt.comp p hv.hasFDerivAt
  have he := hf.prodMk ((hz.smul hs).prodMk hg)
  rw [show fderiv ℝ (gauged χ v) p = _ from he.fderiv]
  apply Prod.ext
  · simp [turn_apply,phase_apply]
  · apply Prod.ext
    · apply Prod.ext <;> simp [turn_apply,phase_apply,rotor,smul_eq_mul,Complex.real_smul] <;> ring
    · simp [turn_apply,phase_apply]

theorem phase_norm_le (v : Variation) : ‖phase v‖ ≤ ‖v‖ := by
  simp only [phase_apply,Prod.norm_def,norm_zero,norm_smul,Complex.norm_I,one_mul]
  exact max_le (norm_nonneg v) (max_le ((le_max_left ..).trans (le_max_right ..)) (norm_nonneg v))

theorem gauged_deriv_bound {χ : BoxSpace → ℝ} {v : BoxSpace → Variation} {p : BoxSpace}
    (hχ : DifferentiableAt ℝ χ p) (hv : DifferentiableAt ℝ v p) (A : BoxSpace →L[ℝ] ℝ) (d : BoxSpace) :
    ‖fderiv ℝ (gauged χ v) p d‖ ≤ ‖fderiv ℝ v p d + A d • phase (v p)‖ +
      ‖A - fderiv ℝ χ p‖*‖d‖*‖v p‖ := by
  rw [gauged_deriv hχ hv,turn_norm (rotor_norm _ _)]
  have he : fderiv ℝ v p d + fderiv ℝ χ p d • phase (v p) =
      (fderiv ℝ v p d + A d • phase (v p)) - (A-fderiv ℝ χ p) d • phase (v p) := by
    simp only [sub_apply,sub_smul]; abel
  rw [he]
  refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_smul]
  exact mul_le_mul ((A-fderiv ℝ χ p).le_opNorm d) (phase_norm_le _) (norm_nonneg _) (by positivity)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ,BoxSpace)

/-- The frame covectors pulled back to chart coordinates are uniformly bounded even
on the closed double box. -/
theorem cover_covectors (c : BoxCover I M) (f : Frame I M) :
    ∃ B ≥ (1:ℝ), ∀ i j p, p ∈ closedBall 0 2 → ‖pullOne I (c.chart i) (f.covec j) p‖ ≤ B := by
  let A (q : Fin c.size × Fin 3) := pullOne I (c.chart q.1) (f.covec q.2)
  have hc (q) : ContinuousOn (A q) (closedBall 0 2) := fun p hp =>
    (pullOne_smoothAt (f.covec q.2) (c.smooth q.1 p hp).2.1).continuousAt.continuousWithinAt
  choose D hD using fun q => (isCompact_closedBall (0:BoxSpace) 2).exists_bound_of_continuousOn (hc q)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range D
  exact ⟨max 1 B,le_max_left ..,fun i j p hp =>
    ((hD (i,j) p hp).trans (hB (mem_range_self _))).trans (le_max_right ..)⟩

omit [FiniteDimensional ℝ E] in
/-- The chart covariant derivative is the same one-jet as the three framed derivatives. -/
theorem coordinate_covariant (f : Frame I M) (P : OneForm I (M := M)) {e : BoxSpace → M}
    {p : BoxSpace} (he : ContMDiffAt IB I ∞ e p) {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v)
    (d : BoxSpace) :
    fderiv ℝ (v ∘ e) p d + pullOne I e P p d • phase (v (e p)) =
      ∑ j, (pullOne I e (f.covec j) p d) • nabla f P j v (e p) := by
  let z := e p
  let b (j : Fin 3) := pullOne I e (f.covec j) p d
  let D := mfderiv IB I e p d
  have hd : ∑ j, b j • f.vec j z = D := f.expand z D
  have h₁ : fderiv ℝ (v ∘ e) p d = mfderiv I 𝓘(ℝ,Variation) v z D := by
    have hh := DFunLike.congr_fun (mfderiv_comp p (hv.mdifferentiable (by simp) _) (he.mdifferentiableAt (by simp))) d
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have h₂ : pullOne I e P p d = P z D := rfl
  rw [h₁,h₂,← hd]
  simp only [map_sum,map_smul,Finset.sum_smul,nabla_expansion f P hv,smul_add,Finset.sum_add_distrib,smul_smul]
  rfl

theorem row_bound (d : Fin 3 → Variation) (i : Fin 3) : ‖d i‖ ≤ Real.sqrt (gradientSquare d) := by
  apply Real.le_sqrt_of_sq_le
  exact (norm_sq_le_metric _).trans (Finset.single_le_sum (fun j _ => fiberPair_nonneg (d j)) (Finset.mem_univ i))

omit [FiniteDimensional ℝ E] in
theorem coordinate_deriv_bound (f : Frame I M) (P : OneForm I (M := M))
    {e : BoxSpace → M} {p : BoxSpace} (he : ContMDiffAt IB I ∞ e p)
    {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v)
    {χ : BoxSpace → ℝ} (hχ : DifferentiableAt ℝ χ p) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, ‖pullOne I e (f.covec j) p‖ ≤ B) {η : ℝ} (hη : 0 ≤ η)
    (hA : ‖pullOne I e P p - fderiv ℝ χ p‖ ≤ η) :
    ‖fderiv ℝ (gauged χ (v ∘ e)) p‖^2 ≤
      18*B^2*gradientSquare (fun j => nabla f P j v (e p)) + 2*η^2*fiberPair (v (e p)) (v (e p)) := by
  let d := fun j => nabla f P j v (e p)
  let V := v (e p)
  let D := gradientSquare d
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => fiberPair_nonneg _
  have hV := norm_sq_le_metric V
  have hvc := ((hv _).comp p he).contDiffAt.differentiableAt (by simp)
  have hbnd : ‖fderiv ℝ (gauged χ (v ∘ e)) p‖ ≤ 3*B*Real.sqrt D + η*‖V‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have hg := gauged_deriv_bound hχ hvc (pullOne I e P p) w
    simp only [Function.comp_apply] at hg
    rw [coordinate_covariant f P he hv] at hg
    have hh (j : Fin 3) : ‖pullOne I e (f.covec j) p w • d j‖ ≤ (B*‖w‖)*Real.sqrt D := by
      rw [norm_smul]
      exact mul_le_mul (((pullOne I e (f.covec j) p).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)))
        (row_bound d j) (norm_nonneg _) (by positivity)
    calc
      _ ≤ _ := hg
      _ ≤ (∑ _ : Fin 3, (B*‖w‖)*Real.sqrt D) + η*‖w‖*‖V‖ :=
        add_le_add ((norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => hh j))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _))
      _ = _ := by simp; ring
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hbnd
  change _ ≤ 18*B^2*D+2*η^2*fiberPair V V
  calc
    _ ≤ _ := hsq
    _ ≤ 2*((3*B*Real.sqrt D)^2 + (η*‖V‖)^2) := by nlinarith only [sq_nonneg (3*B*Real.sqrt D - η*‖V‖)]
    _ ≤ _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hD,mul_pow]; nlinarith only [mul_le_mul_of_nonneg_left hV (sq_nonneg η)]

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ =>
  inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

variable [T2Space M]

/-- A bounded intrinsic magnetic field yields a curvature bound over the entire double box. -/
theorem coordinate_curvature_bound (f : Frame I M) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hF : IsExteriorDerivative I P F) {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)
    {p : BoxSpace} (hp : p ∈ wideBox) {B D : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, ‖pullOne I e (f.covec j) p‖ ≤ B) (hd : ∀ j, |f.magnetic F (e p) j| ≤ D)
    (v w : BoxSpace) : |curv (pullOne I e P) p v w| ≤ (6*B^2*D)*‖v‖*‖w‖ := by
  let L := mfderiv IB I e p
  let b (v : BoxSpace) (j : Fin 3) := pullOne I e (f.covec j) p v
  have hex (v : BoxSpace) : frameVector f (e p) (b v) = L v := f.expand ..
  have heq := frame_twoForm_cross f hF (e p) (b v) (b w)
  rw [hex,hex] at heq
  rw [curv_pullOne_on (s := wideBox) isOpen_ball (fun y hy => (he y (ball_subset_closedBall hy)).2.1)
    (fun _ hy => reebChart_invertible he (ball_subset_closedBall hy)) hF hp,heq]
  have hbound (v : BoxSpace) (j : Fin 3) : |b v j| ≤ B*‖v‖ :=
    ((pullOne I e (f.covec j) p).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _))
  have hprod (i j : Fin 3) : |b v i * b w j| ≤ (B*‖v‖)*(B*‖w‖) := by
    rw [abs_mul]
    exact mul_le_mul (hbound v _) (hbound w _) (abs_nonneg _) (by positivity)
  have hcross (j : Fin 3) : |b v (j+1)*b w (j+2)-b v (j+2)*b w (j+1)| ≤ 2*((B*‖v‖)*(B*‖w‖)) :=
    (abs_sub _ _).trans (by linarith only [hprod (j+1) (j+2),hprod (j+2) (j+1)])
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, 2*((B*‖v‖)*(B*‖w‖))*D := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hcross j) (hd j) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- For each small cell, one smooth gauge simultaneously controls the potential
for every test variation. The residual is bounded by curvature times cell diameter. -/
theorem cell_gauges (h : OneForm I (M := M)) (L : ℝ) (hL : 1 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ r (u : Configuration I M) t, 1 ≤ r → t ∈ Icc (0:ℝ) 1 →
      Solves g h r u → Pointwise g L r u → ∀ (n : ℕ) [NeZero n] (i : Fin c.size) (j : BoxGrid.Index n),
      ∃ χ : BoxSpace → ℝ, ContDiffOn ℝ ∞ χ wideBox ∧ ∀ p ∈ BoxGrid.cell n j,
        ‖pullOne I (c.chart i) (t•u.potential : OneForm I (M := M)) p - fderiv ℝ χ p‖ ≤ C*r*(BoxGrid.scale/n) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ := framed_volume_finite g
  obtain ⟨B,hB,hb⟩ := cover_covectors c g.frame
  obtain ⟨J,hJ,hmag⟩ := Submission.Obl.Weinstein__framedPrimitivePairing.magnetic_density_bounds g h L 0 hL
  let C := 6*B^2*(2*J)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro r u t hr ht hu hp n hn i j
  have hr₀ := zero_le_one.trans hr
  let P := t•u.potential
  let F := t•u.curvature
  let e := c.chart i
  let K := BoxGrid.cell n j
  have hk : K ⊆ wideBox := (BoxGrid.cell_subset n j).trans (closedBall_subset_ball (by norm_num))
  by_cases hK : K.Nonempty
  · obtain ⟨o,ho⟩ := hK
    obtain ⟨W,_,hw,hm,_⟩ := hmag r u hr hu hp
    have hF : IsExteriorDerivative I P F := exterior_smul hu.2.1 t
    have hmb (x : M) (m : Fin 3) : |g.frame.magnetic F x m| ≤ 2*J*r := by
      change |t*g.frame.magnetic u.curvature x m| ≤ _
      rw [abs_mul,abs_of_nonneg ht.1]
      calc
        _ ≤ 1*(J*W x) := mul_le_mul ht.2 (hm x _) (abs_nonneg _) zero_le_one
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (hw x).2 (zero_le_one.trans hJ)]
    have hsm : ContDiffOn ℝ ∞ (pullOne I e P) wideBox := fun p hp =>
      (pullOne_smoothAt P (c.smooth i p (ball_subset_closedBall hp)).2.1).contDiffWithinAt
    have hcurv (p : BoxSpace) (h : p ∈ wideBox) (v w : BoxSpace) :
        |curv (pullOne I e P) p v w| ≤ (C*r)*‖v‖*‖w‖ := by
      have hh := coordinate_curvature_bound g.frame hF (c.smooth i) h (zero_le_one.trans hB)
        (fun m => hb i m p (ball_subset_closedBall h)) (hmb (e p)) v w
      convert hh using 1
      dsimp only [C]
      ring
    obtain ⟨χ,hs,_,hχ⟩ := Submission.Lib.RadialGauge.exists_radialGauge (s := wideBox) isOpen_ball
      (convex_ball _ _) hsm (hk ho) (mul_nonneg hC hr₀) hcurv
    refine ⟨χ,hs,fun p hp => ?_⟩
    have hdiam := BoxGrid.cell_diameter n j ho hp
    have hb₁ := mul_le_mul_of_nonneg_left hdiam (mul_nonneg hC hr₀)
    have hb₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 C) hr₀)
      (div_nonneg BoxGrid.scale_nonneg (Nat.cast_nonneg n))
    have hn₀ := mul_nonneg (mul_nonneg hC hr₀) (norm_nonneg (p-o))
    exact (hχ p (hk hp)).2.2.trans (by linarith only [hb₁,hb₂,hn₀])
  · exact ⟨0,contDiffOn_const,fun p hp => (hK ⟨p,hp⟩).elim⟩

end
end Submission.Obl.Weinstein__hessianSpectralWindows.ChartGaugeGradient
