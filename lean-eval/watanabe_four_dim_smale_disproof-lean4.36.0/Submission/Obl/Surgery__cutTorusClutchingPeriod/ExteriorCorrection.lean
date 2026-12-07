import Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Cover

/- Adapted from this LOT tree, o020, x0089 at 7a6c56e, ExteriorCorrection.lean. -/

/-!
# A closed cylinder changing the exterior interpolation

Add the difference of two angular pullbacks. It vanishes identically at
short chords. At long chords both vectors are nonzero and each pullback is
smooth and closed. The input polar form need only agree with the original
angular form after restriction to distinct pairs.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Function NormedSpace
open scoped ContDiff Topology

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def corrPolar (D G : Displacement) : ThreeForm PolarFamily :=
  pull (polarVector D G) DiskAngular.normalizedAngular - pull (polarBase D) DiskAngular.normalizedAngular

def corrPair (D G : Displacement) : ThreeForm PairFamily :=
  pull (pairVector D G) DiskAngular.normalizedAngular - pull (baseVector D) DiskAngular.normalizedAngular

def cylinder (θ : ThreeForm PolarChart) (D G : Displacement) : ThreeForm PolarFamily :=
  pull Prod.snd θ + corrPolar D G

private theorem pull_near (A : ThreeForm Y) {u v : X → Y} {z : X} (he : u =ᶠ[𝓝 z] v) :
    pull u A =ᶠ[𝓝 z] pull v A := by
  filter_upwards [he.eventually_nhds] with w hw
  change u =ᶠ[𝓝 w] v at hw
  simp only [pull,hw.self_of_nhds,hw.fderiv_eq]

theorem corrPolar_short (D G : Displacement) {z : PolarFamily} (h : z.2.2.2.1 < threshold D G + 1) :
    corrPolar D G =ᶠ[𝓝 z] 0 := by
  filter_upwards [pull_near DiskAngular.normalizedAngular (polarVector_short D G h)] with w hw
  simp [corrPolar,hw]

theorem corrPair_short (D G : Displacement) {z : PairFamily} (h : radius z.2 < threshold D G + 1) :
    corrPair D G =ᶠ[𝓝 z] 0 := by
  filter_upwards [pull_near DiskAngular.normalizedAngular (pairVector_short D G h)] with w hw
  simp [corrPair,hw]

theorem smooth_corrPolar (D G : Displacement) {z : PolarFamily} (ha : z.1 ∈ Icc (0 : ℝ) 1)
    (hq : z.2.1 ∈ square) (hu : ‖z.2.2.2.2‖ = 1) : ContDiffAt ℝ ∞ (corrPolar D G) z := by
  by_cases h : z.2.2.2.1 < threshold D G + 1
  · exact contDiffAt_const.congr_of_eventuallyEq (corrPolar_short D G h)
  obtain ⟨hn,hb⟩ := polarVector_long D G ha hq hu (by linarith)
  exact (smoothAt_pull (smooth_normalizedAngular hn) (smooth_polarVector D G).contDiffAt).sub
    (smoothAt_pull (smooth_normalizedAngular hb) (smooth_polarBase D).contDiffAt)

private theorem closed_angular {f : X → E} {z : X} (hf : ContDiffAt ℝ ∞ f z) (hn : f z ≠ 0) :
    extDeriv (pull f DiskAngular.normalizedAngular) z = 0 :=
  closed_pull hf (smooth_normalizedAngular hn) (DiskAngular.extDeriv_normalizedAngular hn)

theorem regular_corrPair (D G : Displacement) {z : PairFamily} (ha : z.1 ∈ Icc (0 : ℝ) 1)
    (hq : z.2.1 ∈ square) (hz : z.2.2.1 ≠ z.2.2.2) :
    ContDiffAt ℝ ∞ (corrPair D G) z ∧ extDeriv (corrPair D G) z = 0 := by
  by_cases h : radius z.2 < threshold D G + 1
  · have he := corrPair_short D G h
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he,he.extDeriv_eq.trans (by
      simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply])⟩
  obtain ⟨hn,hb⟩ := pairVector_long D G ha hq (by linarith)
  have hf := smooth_pairVector D G hz
  have hg : ContDiffAt ℝ ∞ (baseVector D) z := ((smooth_chord D).comp contDiff_snd).contDiffAt
  have hs := smoothAt_pull (smooth_normalizedAngular hn) hf
  have ht := smoothAt_pull (smooth_normalizedAngular hb) hg
  exact ⟨hs.sub ht, closed_sub (hs.differentiableAt (by simp)) (ht.differentiableAt (by simp))
    (closed_angular hf hn) (closed_angular hg hb)⟩

def toPolar (z : PairFamily) : PolarFamily := (z.1,pairPolar z.2)

theorem smooth_toPolar {z : PairFamily} (hz : z.2.2.1 ≠ z.2.2.2) : ContDiffAt ℝ ∞ toPolar z :=
  contDiffAt_fst.prodMk ((smoothAt_pairPolar hz).comp z contDiffAt_snd)

theorem corrPolar_onPair (D G : Displacement) {z : PairFamily} (hz : z.2.2.1 ≠ z.2.2.2) :
    pairForm (corrPolar D G) z = corrPair D G z := by
  change pull toPolar (fun w ↦ _ - _) z = _
  rw [pull_sub,pull_compose _ ((smooth_toPolar hz).differentiableAt (by simp))
    ((smooth_polarVector D G).differentiable (by simp) _),
    pull_compose _ ((smooth_toPolar hz).differentiableAt (by simp)) ((smooth_polarBase D).differentiable (by simp) _)]
  have hv : polarVector D G ∘ toPolar = pairVector D G := by
    funext w
    change blend D G _ (toPair (pairPolar w.2)) = _
    rw [toPair_pairPolar]
    rfl
  have hb : polarBase D ∘ toPolar = baseVector D := by
    funext w
    change chord D (toPair (pairPolar w.2)) = _
    rw [toPair_pairPolar]
    rfl
  rw [hv,hb]
  rfl

theorem cylinder_pair (θ : ThreeForm PolarChart) (D G : Displacement) {z : PairFamily}
    (hz : z.2.2.1 ≠ z.2.2.2) :
    pairForm (cylinder θ D G) z = pull Prod.snd (interior θ) z + corrPair D G z := by
  change pull toPolar (fun w ↦ _ + _) z = _
  rw [pull_add,show pull toPolar (corrPolar D G) z = _ from corrPolar_onPair D G hz]
  exact congrArg (· + corrPair D G z) (pull_commute θ (f := toPolar) (B := Prod.snd)
    (A := Prod.snd) (g := pairPolar) rfl
    ((smooth_toPolar hz).differentiableAt (by simp)) differentiableAt_snd differentiableAt_snd
    ((smoothAt_pairPolar hz).differentiableAt (by simp)))

theorem smooth_cylinder {θ : ThreeForm PolarChart} (D G : Displacement) {z : PolarFamily}
    (hs : ContDiffAt ℝ ∞ θ z.2) (ha : z.1 ∈ Icc (0 : ℝ) 1) (hq : z.2.1 ∈ square)
    (hu : ‖z.2.2.2.2‖ = 1) : ContDiffAt ℝ ∞ (cylinder θ D G) z :=
  (smoothAt_pull (f := Prod.snd) hs contDiffAt_snd).add (smooth_corrPolar D G ha hq hu)

theorem closed_cylinder {θ : ThreeForm PolarChart} (D G : Displacement) {z : PairFamily}
    (hs : ContDiffAt ℝ ∞ (interior θ) z.2) (hd : extDeriv (interior θ) z.2 = 0)
    (ha : z.1 ∈ Icc (0 : ℝ) 1) (hq : z.2.1 ∈ square) (hz : z.2.2.1 ≠ z.2.2.2) :
    extDeriv (pairForm (cylinder θ D G)) z = 0 := by
  have he : pairForm (cylinder θ D G) =ᶠ[𝓝 z] pull Prod.snd (interior θ) + corrPair D G := by
    have hf : Continuous (fun w : PairFamily ↦ w.2.2.1) := by fun_prop
    have hg : Continuous (fun w : PairFamily ↦ w.2.2.2) := by fun_prop
    filter_upwards [(isOpen_ne_fun hf hg).mem_nhds hz] with w hw
    exact cylinder_pair θ D G hw
  have h0 := smoothAt_pull (f := (@Prod.snd ℝ PairChart)) hs (contDiffAt_snd (p := z))
  obtain ⟨h1,h1'⟩ := regular_corrPair D G ha hq hz
  rw [he.extDeriv_eq, extDeriv_add (h0.differentiableAt (by simp)) (h1.differentiableAt (by simp)),
    closed_pull (f := (@Prod.snd ℝ PairChart)) contDiffAt_snd hs hd,h1',add_zero]

theorem exterior_cylinder {θ : ThreeForm PolarChart} (D G : Displacement) {R : ℝ}
    (hR : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior θ z = pull (chord D) DiskAngular.normalizedAngular z)
    {z : PairFamily} (hq : z.2.1 ∈ square) (hn : z.2.2.1 ≠ z.2.2.2)
    (hz : farRadius D G R < max ‖z.2.2.1‖ ‖z.2.2.2‖) :
    pairForm (cylinder θ D G) z =
      pull (fun w : PairFamily ↦ blend D G w.1 w.2) DiskAngular.normalizedAngular z := by
  rw [cylinder_pair θ D G hn,pull_eq_at Prod.snd (hR _ hq hn ((farRadius_gt D G R).trans hz)),
    pull_compose _ differentiableAt_snd ((smooth_chord D).differentiable (by simp) _),
    ← pull_pairVector_far D G R hq hn hz]
  change pull (baseVector D) _ z + (pull (pairVector D G) _ z - pull (baseVector D) _ z) = _
  abel

theorem pull_cylinder_pair (θ : ThreeForm PolarChart) (D G : Displacement) {f : X → PairFamily}
    {z : X} (hf : DifferentiableAt ℝ f z) (hz : (f z).2.2.1 ≠ (f z).2.2.2) :
    pull f (pairForm (cylinder θ D G)) z =
      pull (Prod.snd ∘ f) (interior θ) z + pull f (corrPair D G) z := by
  have he : pairForm (cylinder θ D G) (f z) =
      (fun w ↦ pull Prod.snd (interior θ) w + corrPair D G w) (f z) := cylinder_pair θ D G hz
  rw [pull_eq_at (β := fun w ↦ pull Prod.snd (interior θ) w + corrPair D G w) f he,pull_add,pull_compose _ hf differentiableAt_snd]

theorem corrPair_zero_on (D G : Displacement) {f : X → PairFamily} {z : X}
    (hf : DifferentiableAt ℝ f z) (hn : (f z).2.2.1 ≠ (f z).2.2.2) {S : Set X}
    (hz : z ∈ S) (hU : UniqueDiffWithinAt ℝ S z) (he : EqOn (pairVector D G ∘ f) (baseVector D ∘ f) S) :
    pull f (corrPair D G) z = 0 := by
  have h1 := (smooth_pairVector D G hn).differentiableAt (by simp)
  have h0 : DifferentiableAt ℝ (baseVector D) (f z) := ((smooth_chord D).comp contDiff_snd).differentiable (by simp) _
  rw [corrPair,show pull f (pull (pairVector D G) DiskAngular.normalizedAngular -
      pull (baseVector D) DiskAngular.normalizedAngular) z = _ from pull_sub f _ _ z,
    pull_compose _ hf h1,pull_compose _ hf h0,
    pull_eq_nearWithin _ hz hU (by filter_upwards [self_mem_nhdsWithin] with w hw; exact he hw) (h1.comp z hf) (h0.comp z hf),sub_self]

theorem cylinder_start (θ : ThreeForm PolarChart) (D G : Displacement) :
    EndTrace (cylinder θ D G) 0 θ := by
  intro z _ hz
  let f := Prod.mk (0 : ℝ) (β := PairChart)
  have hf : Differentiable ℝ f := (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ (@id PairChart))).differentiable (by simp)
  rw [pull_cylinder_pair θ D G (f := f) (hf _) hz,
    corrPair_zero_on D G (f := f) (hf _) hz (mem_univ z) (uniqueDiffOn_univ z (mem_univ z))
      (fun w _ ↦ by simp [f,pairVector,blend,baseVector,Function.comp_apply]),add_zero]
  change (interior θ z).compContinuousLinearMap (fderiv ℝ id z) = _
  rw [fderiv_id]
  rfl

theorem corrPair_symmetric (D G : Displacement) {z : PairFamily} (ha : z.1 ∈ Icc (0 : ℝ) 1)
    (hq : z.2.1 ∈ square) (hz : z.2.2.1 ≠ z.2.2.2) : pull swap (corrPair D G) z = corrPair D G z := by
  have hρ : radius (swap z).2 = radius z.2 := norm_sub_rev ..
  by_cases h : radius z.2 < threshold D G + 1
  · change (corrPair D G (swap z)).compContinuousLinearMap _ = _
    rw [(corrPair_short D G (z := swap z) (hρ ▸ h)).self_of_nhds,(corrPair_short D G h).self_of_nhds]
    ext
    rfl
  obtain ⟨h1,h0⟩ := pairVector_long D G ha hq (by linarith)
  have hv := (smooth_pairVector D G hz).differentiableAt (by simp)
  have hd : Differentiable ℝ (baseVector D) := ((smooth_chord D).comp contDiff_snd).differentiable (by simp)
  change pull swap (fun w ↦ _ - _) z = _
  rw [pull_sub,pull_compose _ (smooth_swap.differentiable (by simp) _)
    ((smooth_pairVector D G (z := swap z) hz.symm).differentiableAt (by simp)),
    pull_compose _ (smooth_swap.differentiable (by simp) _) (hd _),pairVector_swap,baseVector_swap,
    pull_angular_neg hv h1,pull_angular_neg (hd _) h0]
  rfl

theorem symmetric_cylinder {θ : ThreeForm PolarChart} (D G : Displacement) {z : PairFamily}
    (hs : pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior θ) z.2 = interior θ z.2)
    (ha : z.1 ∈ Icc (0 : ℝ) 1) (hq : z.2.1 ∈ square) (hz : z.2.2.1 ≠ z.2.2.2) :
    pull swap (pairForm (cylinder θ D G)) z = pairForm (cylinder θ D G) z := by
  let g (w : PairChart) : PairChart := (w.1,w.2.swap)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  rw [pull_cylinder_pair θ D G (f := swap) (smooth_swap.differentiable (by simp) _) hz.symm,
    corrPair_symmetric D G ha hq hz,cylinder_pair θ D G hz]
  congr 1
  change pull (g ∘ Prod.snd) (interior θ) z = _
  rw [← pull_compose _ differentiableAt_snd (hg.differentiable (by simp) _)]
  exact pull_eq_at _ hs

private def collision (w : PairFamily) : PolarFamily := (w.1,w.2.1,w.2.2.1,0,normalize w.2.2.2)

theorem collision_cylinder (θ : ThreeForm PolarChart) (D G : Displacement) {z : PairFamily}
    (hu : z.2.2.2 ≠ 0) :
    pull collision (cylinder θ D G) z =
      pull Prod.snd (pull (fun w : PairChart ↦ (w.1,w.2.1,0,normalize w.2.2)) θ) z := by
  let g (w : PairChart) : PolarChart := (w.1,w.2.1,0,normalize w.2.2)
  have hg : ContDiffAt ℝ ∞ g z.2 := contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
    (contDiffAt_const.prodMk ((smooth_normalize hu).comp (f := fun w : PairChart ↦ w.2.2) z.2
      (contDiffAt_snd.comp _ contDiffAt_snd))))
  have hc : ContDiffAt ℝ ∞ collision z := contDiffAt_fst.prodMk (hg.comp z contDiffAt_snd)
  have hshort : (collision z).2.2.2.1 < threshold D G + 1 := by
    change 0 < threshold D G + 1
    linarith [threshold_pos D G]
  have h0 : pull collision (corrPolar D G) z = 0 := by
    change (corrPolar D G (collision z)).compContinuousLinearMap _ = 0
    rw [(corrPolar_short D G hshort).self_of_nhds]
    ext
    rfl
  change pull collision (fun w ↦ _ + _) z = _
  rw [pull_add,h0,add_zero]
  exact pull_commute θ rfl (hc.differentiableAt (by simp)) differentiableAt_snd differentiableAt_snd
    (hg.differentiableAt (by simp))

theorem side_cylinder {θ : ThreeForm PolarChart} (D G : Displacement) {side : ℝ → Base} {motion : ℝ × E → E}
    (hs : ContDiff ℝ ∞ side) (hm : ContDiff ℝ ∞ motion) (hθ : TetrahedronIntegral.SideTrace θ side motion)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G.shift (side t,x) = D.shift (side t,x)) :
    ClutchingCylinder.SideTrace (cylinder θ D G) side (fun w ↦ motion w.2) := by
  intro z _ ht hn
  let f (w : ℝ × ℝ × E × E) : PairFamily := (w.1,side w.2.1,w.2.2)
  let k (w : ℝ × E × E) : PairChart := (side w.1,w.2)
  let v (w : ℝ × E × E) : E := motion (w.1,w.2.2) - motion (w.1,w.2.1)
  have hk : ContDiff ℝ ∞ k := (hs.comp contDiff_fst).prodMk contDiff_snd
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (hk.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ v := (hm.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).sub
    (hm.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  let S : Set (ℝ × ℝ × E × E) := univ ×ˢ (Icc 0 1 ×ˢ univ)
  have hS : z ∈ S := ⟨trivial,ht,trivial⟩
  have hzero : pull f (corrPair D G) z = 0 := by
    apply corrPair_zero_on D G (hf.differentiable (by simp) _) hn hS
      ((uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)) z hS)
    intro w hw
    have hg : chord G (k w.2) = chord D (k w.2) := by
      simp [chord,k,he _ hw.2.1]
    change blend D G _ (k w.2) = chord D (k w.2)
    simp [blend,hg]
  change pull f _ z = pull (v ∘ Prod.snd) DiskAngular.normalizedAngular z
  rw [pull_cylinder_pair θ D G (hf.differentiable (by simp) _) hn,hzero,add_zero]
  change pull (k ∘ Prod.snd) (interior θ) z = _
  rw [← pull_compose _ differentiableAt_snd (hk.differentiable (by simp) _),
    ← pull_compose _ differentiableAt_snd (hv.differentiable (by simp) _)]
  exact pull_eq_at _ (hθ z.2 ht hn)

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord
