import Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber.Coordinates

namespace Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber

open Set Function Filter LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped Topology ContDiff

noncomputable section

abbrev Model := Plane × Plane

/-- The local filled manifold in the polar coordinates of the attaching handle. -/
def filled : Set Model := {p | radius p.2 < 2 ∧ (1 < radius p.1 ∨ radius p.2 < 1)}

def sizeSq (z : Plane) := z.1^2 + z.2^2

theorem sq_size (z : Plane) : radius z ^ 2 = sizeSq z := radius_sq z

theorem size_smul (s : ℝ) (z : Plane) : sizeSq (s • z) = s^2 * sizeSq z := by
  change (s*z.1)^2 + (s*z.2)^2 = s^2 * (z.1^2 + z.2^2)
  ring

def width (w : Plane) := expNegInvGlue (sizeSq w - 1)

private theorem width_pos {w : Plane} (hw : 1 < radius w) : 0 < width w :=
  expNegInvGlue.pos_of_pos (by nlinarith [sq_size w])

private theorem width_zero {w : Plane} (hw : radius w ≤ 1) : width w = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [sq_size w, radius_nonneg w])

private def normFactor (a s : ℝ) := a / Real.sqrt (1+a^2*s)

def scale (p : Model) := normFactor 1 (sizeSq p.2) + normFactor (width p.1) (sizeSq p.2)

def expand (p : Model) : Model := (p.1, scale p • p.2)

private theorem size_nn (z : Plane) : 0 ≤ sizeSq z := by unfold sizeSq; positivity

private theorem scale_pos (p : Model) : 0 < scale p := by
  have := expNegInvGlue.nonneg (sizeSq p.1 - 1)
  have := size_nn p.2
  unfold scale normFactor width
  positivity

theorem scale_smooth : ContDiff ℝ ∞ scale := by
  unfold scale normFactor width sizeSq
  fun_prop (disch := intros; positivity)

theorem expand_smooth : ContDiff ℝ ∞ expand := contDiff_fst.prodMk (scale_smooth.smul contDiff_snd)

private def squash (r : ℝ) := r / Real.sqrt (1+r^2)

private theorem term_deriv (a s n : ℝ) (hn : 0 ≤ n) :
    HasDerivAt (fun t : ℝ => a*t / Real.sqrt (1+(a*t)^2*n))
      (a / (Real.sqrt (1+(a*s)^2*n))^3) s := by
  have h : 0 < 1 + (a*s)^2*n := by positivity
  have hs := Real.sqrt_pos.mpr h
  have num := (hasDerivAt_id s).const_mul a
  have den := (((num.pow 2).mul_const n).const_add 1).sqrt h.ne'
  convert! num.div den hs.ne' using 1
  dsimp
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [hs.ne']
  simp only [← mul_pow,Real.sq_sqrt h.le]
  ring

private theorem squash_strict : StrictMono squash := by
  apply strictMono_of_deriv_pos
  intro x
  have h : HasDerivAt squash (1 / (Real.sqrt (1+x^2))^3) x := by
    unfold squash
    simpa using term_deriv 1 x 1 (by norm_num)
  rw [h.deriv]
  positivity

private theorem squash_lt (x : ℝ) : squash x < 1 := by
  have h : 0 < 1+x^2 := by positivity
  apply (div_lt_one (Real.sqrt_pos.mpr h)).mpr
  nlinarith [Real.sq_sqrt h.le, Real.sqrt_nonneg (1+x^2), sq_nonneg (x-Real.sqrt (1+x^2))]

private theorem squash_large {y : ℝ} (hy : y < 1) : ∃ r : ℝ, 0 ≤ r ∧ y < squash r := by
  let r := (1-y)⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have e : (1-y)*r = 1 := mul_inv_cancel₀ (by linarith)
  have h : 0 < 1+r^2 := by positivity
  have hle : Real.sqrt (1+r^2) ≤ r+1 := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  refine ⟨r,hr.le,lt_of_lt_of_le ?_ (div_le_div_of_nonneg_left hr.le (Real.sqrt_pos.mpr h) hle)⟩
  apply (lt_div_iff₀ (by linarith : 0 < r+1)).mpr
  nlinarith

private theorem squash_cont : Continuous squash := by
  unfold squash; fun_prop (disch := intros; positivity)

private def profile (w : Plane) (r : ℝ) := squash r + squash (width w*r)

private theorem profile_strict (w : Plane) : StrictMono (profile w) := by
  intro x y h
  exact add_lt_add_of_lt_of_le (squash_strict h)
    (squash_strict.monotone (mul_le_mul_of_nonneg_left h.le (expNegInvGlue.nonneg _)))

theorem expand_radius (p : Model) : radius (expand p).2 = profile p.1 (radius p.2) := by
  change radius (scale p • p.2) = _
  rw [radius_smul,abs_of_pos (scale_pos p)]
  simp only [profile,squash,scale,normFactor,← sq_size,mul_pow,one_pow,one_mul]
  ring

theorem expand_regular (p : Model) : RegularAt expand p := by
  let D := fderiv ℝ scale p
  have hrad : 0 < scale p + D (0,p.2) := by
    let n := sizeSq p.2
    let a := width p.1
    have hfun : (fun s : ℝ => s * scale (p.1,s • p.2)) =
        fun s => 1*s / Real.sqrt (1+(1*s)^2*n) + a*s / Real.sqrt (1+(a*s)^2*n) := by
      funext s
      simp only [scale,normFactor,size_smul,a,n,one_pow,one_mul,mul_pow]
      ring_nf
    have hscale := (scale_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1
      ((hasDerivAt_const 1 p.1).prodMk ((hasDerivAt_id (1:ℝ)).smul_const p.2))
    have hder := (hasDerivAt_id (1:ℝ)).mul hscale
    have hder' := (term_deriv 1 1 n (size_nn _)).add (term_deriv a 1 n (size_nn _))
    change HasDerivAt (fun s : ℝ => 1*s / Real.sqrt (1+(1*s)^2*n) + a*s / Real.sqrt (1+(a*s)^2*n)) _ _ at hder'
    rw [← hfun] at hder'
    have eq := hder.unique hder'
    simp only [Function.comp_apply,id_eq,one_mul,one_smul,Prod.mk.eta,mul_one] at eq
    change 0 < scale p + fderiv ℝ scale p (0,p.2)
    rw [eq]
    have ha : 0 ≤ a := expNegInvGlue.nonneg _
    have hn : 0 ≤ n := size_nn _
    positivity
  have hscale := (scale_smooth.differentiable (by simp) p).hasFDerivAt
  refine ⟨expand_smooth.contDiffAt, ?_⟩
  change Injective (fderiv ℝ (fun p : Model => (p.1, scale p • p.2)) p)
  have de := hasFDerivAt_fst.prodMk (hscale.smul hasFDerivAt_snd)
  change HasFDerivAt (fun p : Model => (p.1, scale p • p.2)) _ p at de
  rw [de.fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨w,z⟩ h
  change (w, scale p • z + D (w,z) • p.2) = (0,0) at h
  obtain ⟨rfl,hz⟩ := Prod.mk.inj h
  have he := congrArg D (show scale p • ((0,z):Model) + D (0,z) • ((0,p.2):Model) = 0 from
    Prod.ext (by simp) hz)
  simp only [map_add,map_smul,map_zero,smul_eq_mul] at he
  have hDz : D (0,z) = 0 := by
    apply (mul_eq_zero.mp (show (scale p + D (0,p.2)) * D (0,z) = 0 by linarith)).resolve_left hrad.ne'
  simp [hDz,(scale_pos p).ne'] at hz
  simp [hz]

theorem expand_injective : Injective expand := by
  rintro ⟨w,v⟩ ⟨y,z⟩ h
  obtain ⟨rfl,eq⟩ := Prod.mk.inj h
  have hr := congrArg (fun t : Model => radius t.2) h
  simp only [expand_radius] at hr
  have hr' := (profile_strict w).injective hr
  have e : sizeSq v = sizeSq z := by simp only [← sq_size,hr']
  have e' : scale (w,v) = scale (w,z) := by simp only [scale,e]
  change scale (w,v) • v = scale (w,z) • z at eq
  rw [e'] at eq
  exact Prod.ext rfl ((smul_right_injective _ (scale_pos (w,z)).ne') eq)

theorem expand_image : expand '' univ = filled := by
  apply Subset.antisymm
  · rintro _ ⟨⟨w,z⟩,_,rfl⟩
    change radius (expand (w,z)).2 < 2 ∧ (1 < radius w ∨ radius (expand (w,z)).2 < 1)
    rw [expand_radius]
    let r := radius z
    change squash r + squash (width w*r) < 2 ∧ _
    refine ⟨by linarith [squash_lt r,squash_lt (width w*r)], ?_⟩
    by_cases h : 1 < radius w
    · exact Or.inl h
    · exact Or.inr (by simpa [profile,width_zero (le_of_not_gt h),squash] using squash_lt r)
  · rintro ⟨w,v⟩ ⟨hv,hw⟩
    change radius v < 2 at hv
    change 1 < radius w ∨ radius v < 1 at hw
    let t := radius v
    have ht : 0 ≤ t := radius_nonneg _
    have hr : ∃ r : ℝ, 0 ≤ r ∧ t < profile w r := by
      by_cases hp : 1 < radius w
      · obtain ⟨r,hr,e⟩ := squash_large (y := t/2) (by change t < 2 at hv; linarith)
        let R := max r (r/width w)
        have hwr := (div_le_iff₀ (width_pos hp)).mp (le_max_right r (r/width w))
        exact ⟨R,hr.trans (le_max_left _ _),by
          dsimp only [profile]
          have h1 := squash_strict.monotone (le_max_left r (r/width w))
          have h2 := squash_strict.monotone (show r ≤ width w * R by linarith)
          linarith⟩
      · obtain ⟨r,hr,e⟩ := squash_large (hw.resolve_left hp)
        exact ⟨r,hr,by simpa [profile,width_zero (le_of_not_gt hp),squash] using e⟩
    obtain ⟨r,hr,he⟩ := hr
    have cp : Continuous (profile w) := squash_cont.add (squash_cont.comp (continuous_const.mul continuous_id))
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc hr cp.continuousOn
      (show t ∈ Icc (profile w 0) (profile w r) from ⟨by simpa [profile,squash] using ht,he.le⟩)
    let u := if t = 0 then (1,0) else direction v
    have hu : radius u = 1 := by
      by_cases h : t = 0
      · simp [u,h,radius]
      · simpa [u,h] using mem_circle.mp (direction_mem (lt_of_le_of_ne ht (Ne.symm h)))
    have huv : t • u = v := by
      by_cases h : t = 0
      · simp [u,h,radius_eq_zero.mp h]
      · simpa [u,h,t] using smul_direction v
    let z := s • u
    have hz : radius z = s := by simp [z,radius_smul,abs_of_nonneg hs.1,hu]
    have eq := expand_radius (w,z)
    change radius (scale (w,z) • z) = profile w (radius z) at eq
    rw [radius_smul,abs_of_pos (scale_pos _),hz,es] at eq
    exact ⟨(w,z),trivial,Prod.ext rfl (by change scale (w,z) • (s • u) = v; rwa [smul_smul,eq])⟩

/-- At fixed normalized fiber, the physical radius increases along the
positive core ray and is strictly increasing past the attaching face. -/
theorem ray_mono {u : Plane} (hu : u ∈ circle1) (z : Plane) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    radius (expand (a • u,z)).2 ≤ radius (expand (b • u,z)).2 := by
  simp only [expand_radius,profile,add_le_add_iff_left]
  apply squash_strict.monotone
  apply mul_le_mul_of_nonneg_right _ (radius_nonneg z)
  apply expNegInvGlue.monotone
  simp only [← sq_size,radius_smul,abs_of_nonneg ha,abs_of_nonneg (ha.trans hab),mem_circle.mp hu,mul_one]
  nlinarith

theorem ray_strict {u : Plane} (hu : u ∈ circle1) {z : Plane} (hz : z ≠ 0)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    radius (expand (a • u,z)).2 < radius (expand (b • u,z)).2 := by
  simp only [expand_radius,profile,add_lt_add_iff_left]
  apply squash_strict
  apply mul_lt_mul_of_pos_right _ ((radius_nonneg z).lt_of_ne (Ne.symm (radius_eq_zero.not.mpr hz)))
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  simp only [width,← sq_size,radius_smul,abs_of_nonneg ha0,abs_of_nonneg hb0,mem_circle.mp hu,mul_one]
  have hb' : 0 < b^2-1 := by nlinarith
  rcases eq_or_lt_of_le ha with h | h
  · simp [← h, expNegInvGlue.pos_of_pos hb']
  · have ha' : 0 < a^2-1 := by nlinarith
    simp only [expNegInvGlue,not_le.mpr ha',not_le.mpr hb',ite_false,Real.exp_lt_exp,neg_lt_neg_iff]
    apply (inv_lt_inv₀ hb' ha').mpr
    nlinarith

theorem ray_one {u : Plane} (hu : u ∈ circle1) (z : Plane) :
    radius (expand (u,z)).2 < 1 := by
  rw [expand_radius,profile,width_zero (mem_circle.mp hu).le]
  simpa [squash] using squash_lt (radius z)

theorem expand_axis (w : Plane) : (expand (w,0)).2 = 0 := smul_zero _

def radialCoord : Coord (univ : Set Model) filled :=
  Coord.ofRegular expand isOpen_univ expand_injective.injOn (fun x _ => expand_regular x) expand_image

end
end Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber
