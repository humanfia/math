-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIOrdinaryArea.lean, in this LOT tree.
-- Adapted from o005/x0066, commit a2ca93d, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIOrdinaryArea.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageIntegral

/-! # The ordinary meridian areas in the moving vertex integral -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIOrdinaryArea

open Set Metric Filter Topology MeasureTheory TypeIISurface TypeIIPush TypeIIMeridians
open TypeIIFlux TypeIICap TypeIICollar TypeIIVertexChart TypeIIVolume TypeIIPageCoordinates
open TypeIIPageSupport TypeIIPageIntegral TypeIICompression TypeIIRadial
open scoped ContDiff unitInterval

noncomputable section

variable {X : Type*}

def fourValue (u v : X → X → ℝ) (p : Fin 4 → X) :=
  u (p 0) (p 1)*v (p 2) (p 3) - u (p 0) (p 2)*v (p 1) (p 3) +
    u (p 0) (p 3)*v (p 1) (p 2) + u (p 1) (p 2)*v (p 0) (p 3) -
    u (p 1) (p 3)*v (p 0) (p 2) + u (p 2) (p 3)*v (p 0) (p 1)

def fiveValue (a : X → ℝ) (u v : X → X → ℝ) (p : Fin 5 → X) :=
  ∑ i : Fin 5, (-1:ℝ)^(i:ℕ)*a (p i)*fourValue u v (p ∘ i.succAbove)

def minor (c d : X → ℝ) (v w : X) := c v*d w - c w*d v

private theorem det_four (a b c d : X → ℝ) (p : Fin 4 → X) :
    (Matrix.of (fun i j : Fin 4 ↦ (![a,b,c,d] j) (p i))).det =
      fourValue (minor a b) (minor c d) p := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,minor,fourValue]
  ring

theorem det_five (a b c d e : X → ℝ) (p : Fin 5 → X) :
    (Matrix.of (fun i j : Fin 5 ↦ (![a,b,c,d,e] j) (p i))).det =
      fiveValue a (minor b c) (minor d e) p := by
  rw [Matrix.det_succ_column_zero, fiveValue]
  apply Finset.sum_congr rfl
  intro i _
  change _ * (Matrix.of (fun j k : Fin 4 ↦ (![b,c,d,e] k) ((p ∘ i.succAbove) j))).det = _
  rw [det_four]
  rfl

private theorem five_scale (a : X → ℝ) (u v : X → X → ℝ) (c d : ℝ) (p : Fin 5 → X) :
    fiveValue a (fun x y ↦ c*u x y) (fun x y ↦ d*v x y) p = (c*d)*fiveValue a u v p := by
  rw [fiveValue,fiveValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold fourValue
  ring

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private def numbered : Fin 5 ≃ Slots := (@finSumFinEquiv 3 2).symm

private def chartArea (f : X → Z) (x v w : X) :=
  cross (fderiv ℝ (stereo ∘ f) x v) (fderiv ℝ (stereo ∘ f) x w)

def spherePull (f : X → Z) (x h k : X) :=
  sphereArea (f x) (fderiv ℝ f x h) (fderiv ℝ f x k)/(4*Real.pi)

/-- The exterior product of the normalized phase and two metric sphere areas. -/
def ordinaryFive (a : X → ℂ) (u v : X → Z) (x : X) (F : Slots → X) :=
  fiveValue (phaseCovector a x) (spherePull u x) (spherePull v x) (F ∘ numbered)

theorem ordinaryFive_numbered (a : X → ℂ) (u v : X → Z) (x : X) (F : Fin 5 → X) :
    ordinaryFive a u v x (F ∘ (@finSumFinEquiv 3 2)) =
      fiveValue (phaseCovector a x) (spherePull u x) (spherePull v x) F := by
  simp [ordinaryFive, numbered, Function.comp_assoc]

private theorem vertex_value (a : X → ℂ) (u v : X → Z) (x : X) (F : Slots → X) :
    vertexForm a u v x F = (weight (u x)*weight (v x)) *
      fiveValue (phaseCovector a x) (chartArea u x) (chartArea v x) (F ∘ numbered) := by
  let b (y : X) := (fderiv ℝ (stereo ∘ u) x y).re
  let c (y : X) := (fderiv ℝ (stereo ∘ u) x y).im
  let d (y : X) := (fderiv ℝ (stereo ∘ v) x y).re
  let e (y : X) := (fderiv ℝ (stereo ∘ v) x y).im
  have hu : minor b c = chartArea u x := by funext h k; simp [b,c,minor,chartArea,cross,mul_comm]
  have hv : minor d e = chartArea v x := by funext h k; simp [d,e,minor,chartArea,cross,mul_comm]
  rw [vertexForm_eval, ← hu, ← hv, ← det_five]
  apply congrArg (fun y ↦ (weight (u x)*weight (v x))*y)
  refine (Matrix.det_submatrix_equiv_self numbered _).symm.trans ?_
  apply congrArg Matrix.det
  ext i j
  fin_cases j <;> rfl

theorem ordinary_compressions (a : X → ℂ) {u v : X → Z} {x : X}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hs : ∀ᶠ y in 𝓝 x, onSphere (u y)) (ht : ∀ᶠ y in 𝓝 x, onSphere (v y))
    (F : Slots → X) :
    ordinaryFive a (compress ∘ u) (compress ∘ v) x F = vertexForm a u v x F := by
  let area (f : X → Z) (h k : X) :=
    sphereArea (f x) (fderiv ℝ f x h) (fderiv ℝ f x k)/(4*Real.pi)
  have he {f : X → Z} (hf : DifferentiableAt ℝ f x) (hsf : ∀ᶠ y in 𝓝 x, onSphere (f y)) :
      area (compress ∘ f) = fun h k ↦ -weight (f x) * chartArea f x h k := by
    funext h k
    simpa [area,chartArea] using normalized_area hf hsf h k
  change fiveValue _ (area _) (area _) _ = _
  rw [he hu hs, he hv ht, five_scale, neg_mul_neg, vertex_value]

theorem phase_of_unit (a : X → ℂ) {x : X} (ha : ‖a x‖ = 1) (v : X) :
    phaseCovector a x v = cross (a x) (fderiv ℝ a x v)/(2*Real.pi) := by
  have h : Complex.normSq (a x) = 1 := by rw [← Complex.sq_norm,ha,one_pow]
  simp [phaseCovector,cross,Complex.inv_def,h,div_eq_inv_mul]
  ring

variable (K : FilledMotions)

private theorem physical_unit {x : V} (ha : x.fst ≠ 0) (hp : x ≠ peg) :
    ‖(physical x).1‖ = 1 ∧ onSphere (physical x).2 := by
  constructor
  · simp [physical,axial,Complex.norm_exp,norm_ne_zero_iff.mpr ha]
  · exact unitVector_onSphere (pegVector_ne_zero hp)

private theorem cap_unit (r : ℝ) (w : ℂ) : ‖(pair r w).1‖ = 1 ∧ onSphere (pair r w).2 := by
  refine ⟨by simp [pair,turns,Complex.norm_exp],?_⟩
  exact unitVector_onSphere (pegVector_ne_zero (eraseTunnel_avoids _ _))

/-- The moving endpoint maps land on the unit circle and two unit spheres on
a neighborhood of every point of the closed surgery page. -/
theorem unit_germ {q : PageChart} (hq : q ∈ page K) :
    ∀ᶠ y in 𝓝 q, ‖movingPhase K y‖ = 1 ∧ onSphere (movingPeg K y) ∧ onSphere (movingMark K y) := by
  let f (z : PageChart) := K.vertex.move z.1 (flatten K.vertex z.2)
  let s : I := ⟨q.1.1,hq.1.1⟩
  let t : I := ⟨q.1.2,hq.1.2⟩
  have hf := flatten_avoids K.vertex hq.2
  have hp := flow_avoids K.vertex s t hf.1 hf.2
  have hc : ContinuousAt f q :=
    K.vertex.smooth.continuous.continuousAt.comp (continuousAt_fst.prodMk
      ((smooth_flatten K.vertex (away_mark K.vertex hq.2)).continuousAt.comp continuousAt_snd))
  have hax : ContinuousAt (fun z ↦ (f z).fst) q := (WithLp.continuous_fst 2 ℂ ℝ).continuousAt.comp hc
  filter_upwards [hax.eventually_ne hp.1, hc.eventually_ne hp.2,
    (continuousAt_snd (p := q)).eventually_ne (away_mark K.vertex hq.2)] with z haz hpeg hm
  have hy : onSphere (movingMark K z) := unitVector_onSphere
    (fun he ↦ TypeIIThirdMeridian.vector_ne K hm z.1.1 z.1.2 ((WithLp.ofLp_injective 2) he))
  have H : ‖(moving K.vertex z.1 z.2).1‖ = 1 ∧ onSphere (moving K.vertex z.1 z.2).2 := by
    have hphys := physical_unit haz hpeg
    by_cases ht : z.1.1 ∈ Icc (0:ℝ) 1 ∧ z.1.2 ∈ Icc (0:ℝ) 1
    · rcases le_total (5*K.r/8) (radius z.2) with ho | hi
      · rw [moving_outer K.vertex _ _ ho]
        exact hphys
      · let s' : I := ⟨z.1.1,ht.1⟩
        let t' : I := ⟨z.1.2,ht.2⟩
        have h := moving_inner K.vertex s' t' (x := z.2)
          (by change radius z.2 ≤ 3*K.r/4; linarith [K.positive])
        rw [show moving K.vertex z.1 z.2 = _ from h]
        exact cap_unit _ _
    · have hb : z.1.1 ≤ 1/8 ∨ 7/8 ≤ z.1.1 ∨ z.1.2 ≤ 1/8 ∨ 7/8 ≤ z.1.2 := by
        by_contra h
        push Not at h
        exact ht ⟨⟨by linarith [h.1],by linarith [h.2.1]⟩,
          ⟨by linarith [h.2.2.1],by linarith [h.2.2.2]⟩⟩
      rw [moving_on_collar K.vertex _ hb]
      exact hphys
  exact ⟨H.1,H.2,hy⟩

theorem ordinary_moving {q : PageChart} (hq : q ∈ page K) (F : Slots → PageChart) :
    ordinaryFive (movingPhase K) (compress ∘ movingPeg K) (compress ∘ movingMark K) q F =
      movingForm K q F := by
  let s : I := ⟨q.1.1,hq.1.1⟩
  let t : I := ⟨q.1.2,hq.1.2⟩
  have hm := (smooth_moving K.vertex s t hq.2).differentiableAt (by simp)
  have hs := unit_germ K hq
  have hu : DifferentiableAt ℝ (movingPeg K) q := hm.snd
  have hv : DifferentiableAt ℝ (movingMark K) q :=
    (TypeIIThirdMeridian.smooth_direction K q hq.2).differentiableAt (by simp)
  rw [movingForm]
  exact ordinary_compressions (movingPhase K) hu hv
    (hs.mono fun _ h ↦ h.2.1) (hs.mono fun _ h ↦ h.2.2) F

/-- The ordinary normalized circle and sphere factors on the complete moving page
give a unit period, in every linear Cartesian coordinate system. -/
theorem ordinary_page_integral (e : Chart ≃L[ℝ] PageChart) :
    |∫ p in e ⁻¹' page K, ordinaryFive (movingPhase K) (compress ∘ movingPeg K)
      (compress ∘ movingMark K) (e p) (fun i ↦ e (productFrame i))| = 1 := by
  rw [setIntegral_congr_fun ((compact_page K).isClosed.measurableSet.preimage e.continuous.measurable)
    (g := pageDensity K e) (fun p hp ↦ ordinary_moving K hp _), abs_page_integral]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIOrdinaryArea
