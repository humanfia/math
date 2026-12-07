-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIVolume.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIVolume.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIVertexChart

/-! # The five-form of the three meridians in a type-II room -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIVolume

open Set Metric Topology Filter MeasureTheory TypeIISurface TypeIIPush TypeIIFlux
open TypeIIMeridians TypeIICap TypeIICollar TypeIIThirdMeridian TypeIIVertexChart
open scoped ContDiff unitInterval

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def phaseCovector (a : X → ℂ) (x : X) : X →L[ℝ] ℝ :=
  (2*Real.pi)⁻¹ • Complex.imCLM.comp ((a x)⁻¹ • fderiv ℝ a x)

theorem phase_turns {f : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x) :
    phaseCovector (turns ∘ f) x = fderiv ℝ f x := by
  have h₁ := hf.hasFDerivAt.const_mul (2*Real.pi)
  have h₂ := ((Complex.ofRealCLM.hasFDerivAt.comp x h₁).mul_const Complex.I).cexp
  have he : fderiv ℝ (turns ∘ f) x = _ := h₂.fderiv
  ext v
  rw [phaseCovector, he]
  simp [turns, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ← mul_assoc, Real.pi_ne_zero]

abbrev Slots := Fin 3 ⊕ Fin 2

private def volume5 : (Slots → ℝ) [⋀^Slots]→L[ℝ] ℝ :=
  ⟨⟨Matrix.detRowAlternating.toMultilinearMap, by
    change Continuous (Matrix.det : Matrix Slots Slots ℝ → ℝ)
    fun_prop⟩, Matrix.detRowAlternating.map_eq_zero_of_eq'⟩

private def areaRows (u : X → ℂ × ℝ) (x : X) : Fin 2 → (X →L[ℝ] ℝ) :=
  let D := fderiv ℝ (stereo ∘ u) x
  ![Complex.reCLM.comp D, Complex.imCLM.comp D]

private def capRows (a : X → ℂ) (u : X → ℂ × ℝ) (x : X) : Fin 3 → (X →L[ℝ] ℝ) :=
  Matrix.vecCons (phaseCovector a x) (areaRows u x)

/-- The normalized product of the axial, fixed-peg and marked-ball form factors. -/
def vertexForm (a : X → ℂ) (u v : X → ℂ × ℝ) (x : X) : X [⋀^Slots]→L[ℝ] ℝ :=
  (weight (u x) * weight (v x)) • volume5.compContinuousLinearMap
    (ContinuousLinearMap.pi (Sum.elim (capRows a u x) (areaRows v x)))

set_option maxRecDepth 5000 in
theorem vertexForm_eval (a : X → ℂ) (u v : X → ℂ × ℝ) (x : X) (F : Slots → X) :
    vertexForm a u v x F = weight (u x) * weight (v x) *
      (Matrix.of (fun i j : Slots ↦ (Sum.elim (capRows a u x) (areaRows v x) j) (F i))).det := rfl

private theorem lifted_cap_matrix {a : X → ℝ} (u : X → ℂ × ℝ) {x : X} (ha : DifferentiableAt ℝ a x)
    (v : Fin 3 → X) : meridianForm a u x v =
      weight (u x) * (Matrix.of (fun i j : Fin 3 ↦ capRows (turns ∘ a) u x j (v i))).det := by
  unfold capRows
  rw [phase_turns ha]
  rfl

theorem sphere_chart_density (v : ℂ) :
    weight (leaf v) * jacobian (stereo ∘ leaf) v = kernel v := by
  rcases lt_or_ge ‖v‖ (1/4) with hs | hs
  · have h₁ : ‖v‖ < 1/3 := by linarith
    have he : (stereo ∘ leaf) =ᶠ[𝓝 v] id := by
      filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds h₁] with u hu
      exact stereo_leaf_small hu
    rw [weight_leaf_small h₁, jacobian, he.fderiv_eq]
    simp
  · simp [weight_leaf_large hs, kernel_zero hs]

def productFrame : Slots → Chart := Sum.elim (fun i ↦ (frame i,0))
  (fun j ↦ (0,(![1,Complex.I] : Fin 2 → ℂ) j))

private theorem area_fst (u : Domain → ℂ × ℝ) (hu : ContDiff ℝ ∞ u) (p : Chart) (j : Fin 2) (v : Chart) :
    areaRows (u ∘ Prod.fst) p j v = areaRows u p.1 j v.1 := by
  have hg := (smooth_stereo.comp hu).differentiable (by simp) p.1
  have hd : fderiv ℝ (stereo ∘ (u ∘ Prod.fst)) p =
      (fderiv ℝ (stereo ∘ u) p.1).comp (ContinuousLinearMap.fst ℝ Domain ℂ) :=
    fderiv_comp p hg differentiableAt_fst |>.trans (by rw [fderiv_fst])
  fin_cases j <;> simp [areaRows, hd]

private theorem area_snd (u : ℂ → ℂ × ℝ) (hu : ContDiff ℝ ∞ u) (p : Chart) (j : Fin 2) (v : Chart) :
    areaRows (u ∘ Prod.snd) p j v = areaRows u p.2 j v.2 := by
  have hg := (smooth_stereo.comp hu).differentiable (by simp) p.2
  have hd : fderiv ℝ (stereo ∘ (u ∘ Prod.snd)) p =
      (fderiv ℝ (stereo ∘ u) p.2).comp (ContinuousLinearMap.snd ℝ Domain ℂ) :=
    fderiv_comp p hg differentiableAt_snd |>.trans (by rw [fderiv_snd])
  fin_cases j <;> simp [areaRows, hd]

private theorem cap_fst (p : Chart) (j : Fin 3) (v : Chart) :
    capRows (turns ∘ capLift ∘ Prod.fst) (capSphere ∘ Prod.fst) p j v =
      capRows (turns ∘ capLift) capSphere p.1 j v.1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have ha := smooth_capLift.differentiable (by simp) p.1
    have hb := (smooth_capLift.comp contDiff_fst).differentiable (by simp) p
    simp only [capRows, Matrix.cons_val_zero, phase_turns ha, phase_turns hb]
    rw [fderiv_comp p ha differentiableAt_fst, fderiv_fst]
    rfl
  · exact area_fst capSphere smooth_capSphere p i v

private theorem smooth_leaf : ContDiff ℝ ∞ leaf := smooth_horiz.prodMk smooth_height

theorem product_value (p : Chart) :
    vertexForm (turns ∘ capLift ∘ Prod.fst) (capSphere ∘ Prod.fst) (leaf ∘ Prod.snd) p productFrame =
      capDensity p.1 * kernel p.2 := by
  let A := Matrix.of (fun i j : Fin 3 ↦ capRows (turns ∘ capLift) capSphere p.1 j (frame i))
  let B := Matrix.of (fun i j : Fin 2 ↦ areaRows leaf p.2 j ((![1,Complex.I] : Fin 2 → ℂ) i))
  let M := Matrix.of (fun i j : Slots ↦ (Sum.elim
    (capRows (turns ∘ capLift ∘ Prod.fst) (capSphere ∘ Prod.fst) p) (areaRows (leaf ∘ Prod.snd) p) j)
      (productFrame i))
  have he : M = Matrix.fromBlocks A 0 0 B := by
    ext i j
    cases i <;> cases j <;>
      simp [M, A, B, Matrix.fromBlocks, productFrame, cap_fst, area_snd leaf smooth_leaf]
  have hb : B.det = jacobian (stereo ∘ leaf) p.2 := by
    simp [B, Matrix.det_fin_two, jacobian, areaRows]
  have ha : capDensity p.1 = weight (capSphere p.1) * A.det :=
    lifted_cap_matrix capSphere (smooth_capLift.differentiable (by simp) p.1) frame
  rw [vertexForm_eval]
  change weight (capSphere p.1)*weight (leaf p.2)*M.det = _
  rw [he, Matrix.det_fromBlocks_zero₂₁, hb, ha, ← sphere_chart_density p.2]
  ring

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem phase_comp {a : X → ℂ} {g : Y → X} {x : Y} (ha : DifferentiableAt ℝ a (g x))
    (hg : DifferentiableAt ℝ g x) (v : Y) :
    phaseCovector (a ∘ g) x v = phaseCovector a (g x) (fderiv ℝ g x v) := by
  simp [phaseCovector, fderiv_comp x ha hg]

private theorem areaRows_comp {u : X → ℂ × ℝ} {g : Y → X} {x : Y} (hu : DifferentiableAt ℝ u (g x))
    (hg : DifferentiableAt ℝ g x) (j : Fin 2) (v : Y) :
    areaRows (u ∘ g) x j v = areaRows u (g x) j (fderiv ℝ g x v) := by
  have hf := (smooth_stereo.differentiable (by simp) (u (g x))).comp (g x) hu
  have he : fderiv ℝ (stereo ∘ (u ∘ g)) x =
      (fderiv ℝ (stereo ∘ u) (g x)).comp (fderiv ℝ g x) := fderiv_comp x hf hg
  fin_cases j <;> simp [areaRows, he]

theorem vertexForm_pull {a : X → ℂ} {u v : X → ℂ × ℝ} {g : Y → X} {x : Y}
    (ha : DifferentiableAt ℝ a (g x)) (hu : DifferentiableAt ℝ u (g x))
    (hv : DifferentiableAt ℝ v (g x)) (hg : DifferentiableAt ℝ g x) (F : Slots → Y) :
    vertexForm a u v (g x) (fun i ↦ fderiv ℝ g x (F i)) =
      vertexForm (a ∘ g) (u ∘ g) (v ∘ g) x F := by
  rw [vertexForm_eval, vertexForm_eval]
  congr 2
  ext i j
  rcases j with j | j
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact (phase_comp ha hg _).symm
    · exact (areaRows_comp hu hg _ _).symm
  · exact (areaRows_comp hv hg _ _).symm

theorem vertexForm_germ {a a' : X → ℂ} {u u' v v' : X → ℂ × ℝ} {x : X}
    (ha : a =ᶠ[𝓝 x] a') (hu : u =ᶠ[𝓝 x] u') (hv : v =ᶠ[𝓝 x] v') :
    vertexForm a u v x = vertexForm a' u' v' x := by
  simp only [vertexForm, capRows, areaRows, phaseCovector, ha.eq_of_nhds, hu.eq_of_nhds, hv.eq_of_nhds,
    ha.fderiv_eq, (hu.fun_comp stereo).fderiv_eq, (hv.fun_comp stereo).fderiv_eq]

theorem vertexForm_constant_phase {a : X → ℂ} {x : X} {k : ℂ}
    (hc : a =ᶠ[𝓝 x] fun _ ↦ k) (u v : X → ℂ × ℝ) : vertexForm a u v x = 0 := by
  have hz : phaseCovector a x = 0 := by
    unfold phaseCovector
    rw [hc.fderiv_eq]
    ext y
    simp
  ext F
  rw [vertexForm_eval, Matrix.det_eq_zero_of_column_eq_zero (Sum.inl (0 : Fin 3))]
  · simp
  · intro i
    change phaseCovector a x (F i) = 0
    simp [hz]

/-- The product vanishes on all ordinary page coordinates, including a moving
page map, because the phase is constant on the support of the peg area. -/
theorem vertexForm_physical {f : X → V} {x : X} (hf : ContinuousAt f x) (hp : f x ≠ peg)
    (v : X → ℂ × ℝ) :
    vertexForm (fun y ↦ axial (f y).fst) (pegSphere ∘ f) v x = 0 := by
  by_cases hw : 0 ≤ (pegSphere (f x)).2
  · ext F
    rw [vertexForm_eval]
    simp [weight_upper hw]
  · have hc := (WithLp.continuous_fst 2 ℂ ℝ).continuousAt.comp hf
    have he : (fun y ↦ axial (f y).fst) =ᶠ[𝓝 x] fun _ ↦ 1 :=
      (pegSphere_front (le_of_not_ge hw) hp).comp_tendsto hc
    exact vertexForm_constant_phase he (pegSphere ∘ f) v

variable (K : FilledMotions)

def movingPhase (q : PageChart) := (moving K.vertex q.1 q.2).1
def movingPeg (q : PageChart) := (moving K.vertex q.1 q.2).2
def movingMark (q : PageChart) := direction K q.1 q.2

def movingForm (q : PageChart) := vertexForm (movingPhase K) (movingPeg K) (movingMark K) q

def chartDensity (p : Chart) := movingForm K (embed K p)
  (fun i ↦ fderiv ℝ (embed K) p (productFrame i))

theorem chart_density_extended {p : Chart} (hp : extended p) :
    chartDensity K p = capDensity p.1 * kernel p.2 := by
  have hi : p.1.1 ∈ Icc (0:ℝ) 2 := ⟨hp.1.1.le,hp.1.2.le⟩
  let s : I := ⟨(parameter p.1.2).1,hp.2.1.1.le,hp.2.1.2.le⟩
  let t : I := ⟨(parameter p.1.2).2,hp.2.2.1.le,hp.2.2.2.le⟩
  have hr := point_in_extended_region K hi p.2
  have hm := (smooth_moving K.vertex s t hr).differentiableAt (by simp)
  have he := (smooth_embed K).differentiable (by simp) p
  have hc : DifferentiableAt ℝ (movingMark K) (embed K p) := (smooth_direction K (embed K p) hr).differentiableAt (by simp)
  have ha : movingPhase K ∘ embed K =ᶠ[𝓝 p] (turns ∘ capLift ∘ Prod.fst) := by
    filter_upwards [extended_open.mem_nhds hp] with z hz
    exact congrArg Prod.fst (moving_on_extended_chart K hz)
  have hb : movingPeg K ∘ embed K =ᶠ[𝓝 p] (capSphere ∘ Prod.fst) := by
    filter_upwards [extended_open.mem_nhds hp] with z hz
    exact congrArg Prod.snd (moving_on_extended_chart K hz)
  have hd : movingMark K ∘ embed K =ᶠ[𝓝 p] (leaf ∘ Prod.snd) := by
    filter_upwards [extended_open.mem_nhds hp] with z hz
    exact third_on_extended_chart K hz
  change vertexForm (movingPhase K) (movingPeg K) (movingMark K) (embed K p) _ = _
  rw [vertexForm_pull (g := embed K) (x := p) (F := productFrame)
    (show DifferentiableAt ℝ (movingPhase K) (embed K p) from hm.fst)
    (show DifferentiableAt ℝ (movingPeg K) (embed K p) from hm.snd) hc he,
    vertexForm_germ ha hb hd, product_value]

theorem chart_density {p : Chart} (hp : active p) :
    chartDensity K p = capDensity p.1 * kernel p.2 :=
  chart_density_extended K (active_extended hp)

def parameterInterior : Set ℂ := {w | (parameter w).1 ∈ Ioo 0 1 ∧ (parameter w).2 ∈ Ioo 0 1}

theorem parameterOpen : IsOpen parameterInterior :=
  (isOpen_Ioo.preimage smooth_parameter.continuous.fst).inter
    (isOpen_Ioo.preimage smooth_parameter.continuous.snd)

theorem kernel_outside {w : ℂ} (h : w ∉ parameterInterior) : kernel (right w) = 0 := by
  apply kernel_zero
  by_contra! hn
  rw [norm_right] at hn
  have hh := abs_lt.mp ((Complex.abs_re_le_norm (w-3)).trans_lt hn)
  have hv := abs_lt.mp ((Complex.abs_im_le_norm (w-3)).trans_lt hn)
  simp at hh hv
  apply h
  change (0 < (w.re+8)/16 ∧ (w.re+8)/16 < 1) ∧ 0 < (w.im+8)/16 ∧ (w.im+8)/16 < 1
  constructor <;> constructor <;> linarith

/-- The integral of the actual moving five-form pulled back to the marked spherical collar. -/
theorem chart_integral :
    (∫ t in Ioo (0:ℝ) 1, ∫ w in parameterInterior, ∫ v : ℂ, chartDensity K ((t,w),v)) = -1 := by
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (∫ w in parameterInterior, ∫ v : ℂ, chartDensity K ((t,w),v)) = ∫ w, capDensity (t,w) := by
    calc
      _ = ∫ w in parameterInterior, capDensity (t,w) := by
        apply setIntegral_congr_fun parameterOpen.measurableSet
        intro w hw
        simp_rw [chart_density K (p := ((t,w),_)) (show active ((t,w),_) from ⟨ht,hw⟩)]
        rw [integral_const_mul, kernel_integral, mul_one]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        rw [density_formula, lift_density, kernel_outside hw, neg_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact cap_integral

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIVolume
