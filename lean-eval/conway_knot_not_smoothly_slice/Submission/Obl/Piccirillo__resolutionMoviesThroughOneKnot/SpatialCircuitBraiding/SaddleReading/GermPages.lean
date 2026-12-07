-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/GermPages.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/GermPages.lean.
-- From this LOT tree, o011/x0019, GermPages.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
import Submission.Obl.Piccirillo__halfTwistOfBranchMeridian.RoundExchange

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Obl.Piccirillo__halfTwistOfBranchMeridian (parabolicPoint)
open scoped unitInterval
noncomputable section

private def mid (q h : ℝ) := 2 / max (1/2:ℝ) (1-(q*(1-h))^2)
private def protect (x : ℝ) := max 1 x

private theorem mid_pos (q h : ℝ) : 0 < mid q h :=
  div_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _))
private theorem protect_pos (x : ℝ) : 0 < protect x := zero_lt_one.trans_le (le_max_left _ _)

private theorem mkc {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun p => (⟨f p,g p⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

private theorem mid_cont : Continuous (uncurry mid) := by
  unfold uncurry mid
  fun_prop (disch := exact fun x => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)).ne')

private theorem protected_cont : Continuous protect := by unfold protect; fun_prop

/-- Page coordinates homotope from the original Cartesian x,z plane to the
chart that makes one pair stationary and the other the parabolic exchange.
All other sheets are moved by the same injective map. -/
def deform (q : ℝ) (s : I) (h : ℝ) (z : ℂ) : ℂ :=
  let u := (1-s+s/(q*mid q h))*z.re - s/q
  let v := (1-s+s/(q*protect z.re))*z.im
  let r := u+s*v
  ⟨r,v-s*h*r⟩

theorem deform_cont {q : ℝ} (hq : 0 < q) :
    Continuous (fun p : I × ℝ × ℂ => deform q p.1 p.2.1 p.2.2) := by
  let X := I × ℝ × ℂ
  have sc : Continuous (fun p : X => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have hc : Continuous (fun p : X => p.2.1) := continuous_fst.comp continuous_snd
  have xc : Continuous (fun p : X => p.2.2.re) := Complex.continuous_re.comp (continuous_snd.comp continuous_snd)
  have yc : Continuous (fun p : X => p.2.2.im) := Complex.continuous_im.comp (continuous_snd.comp continuous_snd)
  have mc := mid_cont.comp ((continuous_const (y := q)).prodMk hc)
  have pc := protected_cont.comp xc
  have one : Continuous (fun _ : X => (1:ℝ)) := continuous_const
  have uScale := sc.div ((continuous_const (y := q)).mul mc) (fun p => (mul_pos hq (mid_pos q p.2.1)).ne')
  have vScale := sc.div ((continuous_const (y := q)).mul pc) (fun p => (mul_pos hq (protect_pos p.2.2.re)).ne')
  have uc := (((one.sub sc).add uScale).mul xc).sub (sc.div_const q)
  have vc := ((one.sub sc).add vScale).mul yc
  have rc := uc.add (sc.mul vc)
  exact mkc rc (vc.sub ((sc.mul hc).mul rc))

private theorem coeff_pos {D : ℝ} (s : I) (hd : 0 < D) : 0 < 1-(s:ℝ)+s/D := by
  by_cases hs : (s:ℝ) = 0
  · simp [hs]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.2.2) (div_pos (s.2.1.lt_of_ne (Ne.symm hs)) hd)

theorem deform_injective {q : ℝ} (hq : 0 < q) (s : I) (h : ℝ) :
    Injective (deform q s h) := by
  intro x y e
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  change _ - (s:ℝ)*h*(deform q s h x).re = _ - (s:ℝ)*h*(deform q s h y).re at im
  rw [re] at im
  have ev := sub_left_inj.mp im
  change _ + (s:ℝ)*((1-s+s/(q*protect x.re))*x.im) =
    _ + (s:ℝ)*((1-s+s/(q*protect y.re))*y.im) at re
  rw [ev] at re
  have eu := sub_left_inj.mp (add_right_cancel re)
  have ex := mul_left_cancel₀ (coeff_pos s (mul_pos hq (mid_pos q h))).ne' eu
  rw [ex] at ev
  exact Complex.ext ex (mul_left_cancel₀ (coeff_pos s (mul_pos hq (protect_pos _))).ne' ev)

theorem deform_zero (q h : ℝ) (z : ℂ) : deform q 0 h z = z := by
  apply Complex.ext <;> simp [deform]

def flat (q h : ℝ) (z : ℂ) : ℂ :=
  let u := (z.re/mid q h - 1)/q
  let v := z.im/(q*protect z.re)
  ⟨u+v,v-h*(u+v)⟩

theorem deform_one {q : ℝ} (hq : 0 < q) (h : ℝ) (z : ℂ) : deform q 1 h z = flat q h z := by
  apply Complex.ext <;> simp [deform,flat] <;>
    field_simp [hq.ne',(mid_pos q h).ne',(protect_pos z.re).ne']

private theorem mid_eq {q h : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (hh : h ∈ Icc 0 1) :
    mid q h = 2/(1-(q*(1-h))^2) := by
  have a : 0 ≤ q*(1-h) := mul_nonneg hq.1.le (sub_nonneg.mpr hh.2)
  have b : q*(1-h) ≤ 1/3 := (mul_le_of_le_one_right hq.1.le (by linarith [hh.1])).trans hq.2.le
  have bound := mul_self_le_mul_self a b
  unfold mid
  rw [max_eq_right (by nlinarith)]

private theorem x_mid {q h : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (hh : h ∈ Icc 0 1) (i : Bool) :
    xCoord q i h = mid q h * (1+q*sign i*(1-h)) := by
  rw [mid_eq hq hh]
  have q' : q ∈ Ioo 0 1 := ⟨hq.1,by linarith [hq.2]⟩
  have a := (den_pos q' hh false).ne'
  have b := (den_pos q' hh true).ne'
  simp [den,sign] at a b
  have fac : 1-(q*(1-h))^2 = (1-q*(1-h))*(1+q*(1-h)) := by ring
  have a' : 1+q*(1-h) ≠ 0 := by linarith [mul_nonneg hq.1.le (sub_nonneg.mpr hh.2)]
  cases i <;> simp [xCoord,den,sign,fac] <;> field_simp [b,a']
  ring

private theorem coord_ge_one {q h : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (hh : h ∈ Icc 0 1) (i : Bool) :
    1 ≤ xCoord q i h := by
  have d := den_pos (show q ∈ Ioo 0 1 from ⟨hq.1,by linarith [hq.2]⟩) hh i
  apply (le_div_iff₀ d).mpr
  have a := mul_nonneg hq.1.le (sub_nonneg.mpr hh.2)
  have b := mul_le_of_le_one_right hq.1.le (show 1-h ≤ 1 by linarith [hh.1])
  cases i <;> simp [den,sign] <;> linarith [hq.2]

def cart (p : R3) : ℂ := ⟨p 0,p 2⟩

theorem flat_point {q h : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (hh : h ∈ Icc 0 1) (i j : Bool) :
    flat q h (cart (point q i j h)) =
      (⟨sign i*(1-h)+sign j*h,sign j*h-h*(sign i*(1-h)+sign j*h)⟩ : ℂ) := by
  have u : (xCoord q i h / mid q h - 1)/q = sign i*(1-h) := by
    rw [x_mid hq hh]
    field_simp [(mid_pos q h).ne',hq.1.ne']
    ring
  have p : protect (xCoord q i h) = xCoord q i h := max_eq_right (coord_ge_one hq hh i)
  have v : q*xCoord q i h*(sign j*h) / (q*protect (xCoord q i h)) = sign j*h := by
    rw [p]
    field_simp [hq.1.ne',(zero_lt_one.trans_le (coord_ge_one hq hh i)).ne']
  apply Complex.ext <;> simp [flat,cart,point,mkR3,u,v]

/-- With the same exterior coordinates, the two resolutions read as the
stationary pair and the standard parabolic exchange in the unit disk. -/
theorem read_resolutions {q h : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (hh : h ∈ Icc 0 1) (i : Bool) :
    flat q h (cart (point q i i h)) = (sign i : ℂ) ∧
    flat q h (cart (point q i (!i) h)) = (sign i : ℂ)*parabolicPoint h := by
  rw [flat_point hq hh,flat_point hq hh]
  cases i <;> constructor <;> apply Complex.ext <;>
    simp [sign,parabolicPoint] <;> ring

/-- Place an arbitrary normalized fiber point in its actual page of the tilted
star, extending across q = 0 by collapse to the spatial saddle center. -/
def place (q h : ℝ) (w : ℂ) : R3 :=
  let x := mid q h * (1+q*((1-h)*w.re-w.im))
  mkR3 x (x*slope q h) (q*protect x*(w.im+h*w.re))

theorem place_cont : Continuous (fun p : ℝ × ℝ × ℂ => place p.1 p.2.1 p.2.2) := by
  have mc := mid_cont.comp ((continuous_fst (X := ℝ) (Y := ℝ × ℂ)).prodMk
    (continuous_fst.comp continuous_snd))
  have xc : Continuous (fun p : ℝ × ℝ × ℂ => mid p.1 p.2.1 * (1+p.1*((1-p.2.1)*p.2.2.re-p.2.2.im))) := by
    apply mc.mul; fun_prop
  apply Submission.Lib.BraidSaddleMoves.SaddleBox.mk_cont xc
  · apply xc.mul; unfold slope; fun_prop
  · apply (continuous_fst.mul (protected_cont.comp xc)).mul; fun_prop

theorem place_zero (h : ℝ) (w : ℂ) : place 0 h w = center := by
  apply Submission.Lib.BraidSaddleMoves.SaddleBox.mk_ext <;> norm_num [place,mid,slope,center,mkR3]

theorem place_flat {q : ℝ} (hq : 0 < q) (h : ℝ) (z : ℂ) :
    place q h (flat q h z) = mkR3 z.re (z.re*slope q h) z.im := by
  let u := (z.re / mid q h - 1)/q
  let v := z.im/(q*protect z.re)
  have re : (flat q h z).re = u+v := rfl
  have im : (flat q h z).im = v-h*(u+v) := rfl
  have invu : (1-h)*(flat q h z).re - (flat q h z).im = u := by rw [re,im]; ring
  have invv : (flat q h z).im + h*(flat q h z).re = v := by rw [re,im]; ring
  have xx : mid q h * (1+q*u) = z.re := by dsimp [u]; field_simp [hq.ne',(mid_pos q h).ne']; ring
  have zz : q * protect z.re * v = z.im := by dsimp [v]; field_simp [hq.ne',(protect_pos z.re).ne']
  simp only [place,invu,invv,xx,zz]

open Filter Topology

/-- The entire transverse disk supporting the comparison shrinks into any
given open neighborhood of the physical vertex, uniformly in the page. -/
theorem small_disk {O : Set R3} (hO : O ∈ 𝓝 center) :
    ∀ᶠ q in 𝓝 (0:ℝ), ∀ h ∈ Icc 0 1, ∀ w : ℂ, ‖w‖ ≤ 1 → place q h w ∈ O := by
  let K : Set (ℝ × ℂ) := Icc 0 1 ×ˢ Metric.closedBall 0 1
  have cp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall ..)
  have full : ∀ᶠ q in 𝓝 (0:ℝ), ∀ y ∈ K, place q y.1 y.2 ∈ O :=
    cp.eventually_forall_of_forall_eventually fun y _ => place_cont.continuousAt
      (by simpa only [place_zero] using hO)
  filter_upwards [full] with q hq
  exact fun h hh w hw => hq (h,w) ⟨hh,by simpa using hw⟩

/-- A closed exterior set missing the marked vertex is outside the exchange
disk on every page, as soon as the local window is sufficiently short. -/
theorem exterior_clear {C : Set R3} (hC : IsClosed C) (avoid : center ∉ C) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ h ∈ Icc 0 1, ∀ z : ℂ,
      mkR3 z.re (z.re*slope q h) z.im ∈ C → 1 < ‖flat q h z‖ := by
  have small := small_disk (hC.isOpen_compl.mem_nhds avoid)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with q hq qp
  intro h hh z hz
  by_contra! bound
  have out := hq h hh (flat q h z) bound
  rw [place_flat qp] at out
  exact out hz

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
