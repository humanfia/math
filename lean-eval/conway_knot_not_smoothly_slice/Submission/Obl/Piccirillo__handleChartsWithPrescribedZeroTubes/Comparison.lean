import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Bridge

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Function Set Filter Quaternion
open Submission.Obl.Piccirillo__existsZeroFraming
open scoped Topology ContinuousMap unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The two normalized secants travel from opposite tangents at zero to the
same antipodal chord at one. -/
structure Secants (X : Type*) [TopologicalSpace X] where
  plus : C(I × X, ℍ)
  minus : C(I × X, ℍ)
  plus_sq : ∀ z, plus z * plus z = -1
  minus_sq : ∀ z, minus z * minus z = -1
  near : ∀ x, minus (0,x) = -plus (0,x)
  far : ∀ x, minus (1,x) = plus (1,x)

def Secants.tan (c : Secants X) (x : X) := c.plus (0,x)

/-- The linking filling identifies the lifts of the two displaced secants.
At width zero they are the original secants. At zero angular separation and
positive width they both point back along the parallel. -/
structure Resolution (c : Secants X) where
  U : C(I × I × X, ℍ)
  V : C(I × I × X, ℍ)
  usq : ∀ z, U z * U z = -1
  vsq : ∀ z, V z * V z = -1
  bottomU : ∀ r x, U (r,0,x) = c.plus (r,x)
  bottomV : ∀ r x, V (r,0,x) = c.minus (r,x)
  side : ∀ x, V (0,1,x) = U (0,1,x)
  matchUV : Bridge (⇑V) (⇑U)
  far_match : ∀ x, matchUV.val (1,0,x) = 1
  side_match : ∀ x, matchUV.val (0,1,x) = 1
  pos : ∀ h x, U (0,h,x) ≠ -c.tan x
  neg : ∀ h x, V (0,h,x) ≠ c.tan x

private theorem short_ne {v t : ℍ} (sv : v*v = -1) (h : v ≠ -t) :
    1 - t*v ≠ 0 := by
  intro e
  have f := congrArg (· * v) (sub_eq_zero.mp e)
  apply h
  simpa [mul_assoc,sv] using f

private theorem short_acts {v t : ℍ} (sv : v*v = -1) (st : t*t = -1) :
    (1-t*v)*v = t*(1-t*v) := by
  rw [sub_mul,mul_sub,one_mul,mul_one,mul_assoc,sv,← mul_assoc t t,st]
  simp [add_comm]

private theorem ne_of_anti {t a : ℍ} (ht : t*t = -1) (ha : a ≠ 0)
    (h : a*(-t) = t*a) : (t*a)*t ≠ t*(t*a) := by
  have tn : t ≠ 0 := by rintro rfl; simp at ht
  intro e
  have ea : a*t = t*a := mul_left_cancel₀ tn (by rwa [← mul_assoc])
  have hz : -(t*a) = t*a := by simpa only [mul_neg,ea] using h
  have hz' : (2:ℝ) • (t*a) = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hz
  exact (mul_ne_zero tn ha) ((smul_eq_zero.mp hz').resolve_left (by norm_num))

/-- Each of the two end fields gives the same logarithmic class in normal
coordinates. The kernel of the coordinates consists of the quaternions
commuting with the tangent. -/
theorem compare_resolutions (c : Secants X) (a b : Resolution c)
    (L : C(X, ℍ →L[ℝ] ℂ))
    (ker : ∀ x q, L x q = 0 ↔ q * c.tan x = c.tan x * q) :
    LogRatio (fun x => L x (a.U (0,1,x))) (fun x => L x (b.U (0,1,x))) := by
  let run (z : I × I × X) := (z.1 * z.2.1,z.2.2)
  have cr : Continuous run := by dsimp [run]; fun_prop
  obtain ⟨P,hP,-,p0⟩ := rotor_transport (c.plus.comp ⟨run,cr⟩) (fun z => c.plus_sq _)
  obtain ⟨M,hM,-,m0⟩ := rotor_transport (c.minus.comp ⟨run,cr⟩) (fun z => c.minus_sq _)
  have hp (r : I) (x : X) : P (r,x) * c.tan x = c.plus (r,x) * P (r,x) := by
    simpa [run,Secants.tan] using (hP (r,x)).2
  have hm (r : I) (x : X) : M (r,x) * (-c.tan x) = c.minus (r,x) * M (r,x) := by
    simpa [run,c.near,Secants.tan] using (hM (r,x)).2
  have pz (x : X) : P (0,x) = 1 := p0 (0,x) (fun t => by simp [run])
  have mz (x : X) : M (0,x) = 1 := m0 (0,x) (fun t => by simp [run])
  let T (x : X) := c.tan x
  have cT : Continuous T := c.plus.continuous.comp (continuous_const.prodMk continuous_id)
  have sq (x) : T x * T x = -1 := c.plus_sq _
  let ref (x : X) := L x (T x * ((P (1,x))⁻¹ * M (1,x)))
  suffices H : ∀ d : Resolution c, LogRatio (fun x => L x (d.U (0,1,x))) ref from
    (H a).trans (H b).symm
  intro d
  let low : C(I × X, I × I × X) := ⟨fun z => (z.1,0,z.2),by fun_prop⟩
  let m : Bridge (fun z : I × X => -T z.2) (fun z => d.V (low z)) :=
    ⟨M,fun z => (hM z).1,fun z => by rw [show d.V (low z) = _ from d.bottomV z.1 z.2]; exact hm ..⟩
  let p : Bridge (fun z : I × X => T z.2) (fun z => d.U (low z)) :=
    ⟨P,fun z => (hP z).1,fun z => by rw [show d.U (low z) = _ from d.bottomU z.1 z.2]; exact hp ..⟩
  let start := p.inv.comp ((d.matchUV.pull low).comp m)
  let middle (x : X) := L x (T x * d.matchUV.val (0,0,x))
  have chain (E : Bridge (fun z : I × X => -T z.2) (fun z => T z.2)) :
      LogRatio (fun x => L x (T x * E.val (0,x))) (fun x => L x (T x * E.val (1,x))) :=
    LogRatio.of_homotopy ⟨_, (L.continuous.comp continuous_snd).clm_apply
      ((cT.comp continuous_snd).mul E.val.continuous)⟩ (fun z =>
        mt (ker _ _).mp (ne_of_anti (sq _) (E.ne _) (E.acts z)))
  have hstart : LogRatio middle ref := by
    convert chain start using 1
    · funext x
      simp [middle,start,p,m,low,Bridge.comp,Bridge.inv,Bridge.pull,pz,mz]
    · funext x
      simp [ref,start,p,m,low,Bridge.comp,Bridge.inv,Bridge.pull,d.far_match]
  let left : C(I × X, I × I × X) := ⟨fun z => (0,z),by fun_prop⟩
  let U := d.U.comp left
  let V := d.V.comp left
  let up : Bridge (⇑U) (fun z => T z.2) :=
    ⟨⟨fun z => 1-T z.2*U z,continuous_const.sub ((cT.comp continuous_snd).mul U.continuous)⟩,
      fun z => short_ne (d.usq _) (d.pos z.1 z.2), fun z => short_acts (d.usq _) (sq _)⟩
  let down : Bridge (fun z : I × X => -T z.2) (⇑V) :=
    ⟨⟨fun z => 1-V z*(-T z.2),continuous_const.sub (V.continuous.mul (cT.comp continuous_snd).neg)⟩,
      fun z => short_ne (by simp [sq]) (by simpa only [ne_eq,neg_inj] using (show T z.2 ≠ V z from (d.neg z.1 z.2).symm)),
      fun z => short_acts (by simp [sq]) (d.vsq _)⟩
  let last := up.comp ((d.matchUV.pull left).comp down)
  have E0 (x) : T x * last.val (0,x) = (4:ℝ) • (T x * d.matchUV.val (0,0,x)) := by
    change T x * ((1-T x*d.U (0,0,x)) * (d.matchUV.val (0,0,x) * (1-d.V (0,0,x)*(-T x)))) = _
    rw [d.bottomU,d.bottomV,c.near]
    change T x * ((1-T x*T x) * (_ * (1-(-T x)*(-T x)))) = _
    simp only [neg_mul_neg,sq,sub_neg_eq_add,add_mul,mul_add,one_mul,mul_one]
    module
  have E1 (x) : L x (T x * last.val (1,x)) = (2:ℝ) • L x (d.U (0,1,x)) := by
    let n := d.U (0,1,x)
    have hn : n*n = -1 := d.usq _
    have eq : T x * last.val (1,x) = T x*n*T x + n := by
      change T x * ((1-T x*n) * (d.matchUV.val (0,1,x) * (1-d.V (0,1,x)*(-T x)))) = _
      rw [d.side_match,d.side,one_mul]
      change T x * ((1-T x*n) * (1-n*(-T x))) = _
      simp only [mul_neg,sub_neg_eq_add,sub_mul,one_mul,mul_add,mul_one]
      rw [mul_assoc (T x) n (n*T x),← mul_assoc n n,hn,neg_one_mul,mul_neg,sq,neg_neg]
      simp only [mul_sub,mul_one,← mul_assoc,sq,neg_one_mul]
      abel
    have comm : (T x*n*T x - n)*T x = T x*(T x*n*T x - n) := by
      simp only [sub_mul,mul_sub,mul_assoc (T x*n),← mul_assoc (T x) (T x*n),← mul_assoc (T x) (T x),sq,mul_neg_one,neg_mul,one_mul]
      abel
    have hz := (ker x _).mpr comm
    rw [map_sub,sub_eq_zero] at hz
    rw [eq,map_add,hz,two_smul]
  obtain ⟨q,hq⟩ := chain last
  apply LogRatio.trans _ hstart
  refine ⟨⟨fun x => Complex.log 2 - q x, continuous_const.sub q.continuous⟩, fun x => ?_⟩
  have e := hq x
  dsimp only at e
  rw [E0,map_smul,E1] at e
  change L x (d.U (0,1,x)) = (Complex.log 2 - q x).exp * middle x
  rw [Complex.exp_sub,Complex.exp_log (by norm_num : (2:ℂ) ≠ 0),div_mul_eq_mul_div,eq_div_iff (Complex.exp_ne_zero _)]
  change (4:ℝ) • middle x = _ at e
  simp only [Complex.real_smul, Complex.ofReal_ofNat] at e
  linear_combination e / (-2)

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
