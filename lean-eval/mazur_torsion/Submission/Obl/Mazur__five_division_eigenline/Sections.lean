import Submission.Obl.Mazur__five_division_eigenline.Orbit
import Submission.Obl.Mazur__five_division_eigenline.SixPoints
namespace Submission.Obl.Mazur__five_division_eigenline
open WeierstrassCurve WeierstrassCurve.Affine
open Submission.Lib.TateNormalForm
variable {K : Type*} [Field K]
/-- The five basis functions, multiplied by their common denominator `x * (x - t)`. -/
private def sectionValue (t a b c d e x y : K) : K :=
  a*x*(x-t) + b*x^2*(x-t) + c*t*y*(x-t) + d*t^2*x*(y-t*x) + e*t^3*x*y
/-- Translation by S cycles the coefficients, with factor `-t^4` on the last one. -/
private theorem translate_section {t a b c d e x y u v : K} (hx : x ≠ 0)
    (hu : u ≠ 0) (hut : u ≠ t) (heq : (tateCurve t t).toAffine.Equation x y)
    (hstep : (u, v) = tateStep t t (x, y)) (hz : sectionValue t a b c d e u v = 0) :
    sectionValue t (-t^4*e) a b c d x y = 0 := by
  have hxy := ((tateCurve t t).toAffine.equation_iff ..).mp heq
  change y^2 + (1-t)*x*y + -t*y = x^3 + -t*x^2 + 0*x + 0 at hxy
  have hU : u = t*y/x^2 := congrArg Prod.fst hstep
  have hV : v = t - (y/x + 1 - t)*u := by
    rw [hU]
    exact congrArg Prod.snd hstep
  have hxU : x^2*u = t*y := by rw [hU]; field_simp
  have hp : u*(y + (1-t)*x - t) = t*(x-t) := by
    rw [hU]
    field_simp
    linear_combination t*hxy
  have h4 : x*v = -t*(u-t) := by
    calc
      _ = t*x - (y+(1-t)*x)*u := by rw [hV]; field_simp; ring
      _ = _ := by linear_combination -hp
  have h2 : x*v*(x-t) = t*(y-t*x)*u := by
    linear_combination (x-t)*h4 - t*hp
  have h3 : x*(v-t*u)*(x-t) = t*y*(u-t) := by
    linear_combination h2 - t*hxU
  have hh : x^2*(x-t) * sectionValue t a b c d e u v =
      (u*(u-t)) * sectionValue t (-t^4*e) a b c d x y := by
    unfold sectionValue
    linear_combination b*(x-t)*u*(u-t)*hxU + c*x*t*(u-t)*h2 +
      d*x*t^2*u*h3 + e*x*(x-t)*t^3*u*h4
  rw [hz, mul_zero, eq_comm] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hu (sub_ne_zero.mpr hut))
variable [DecidableEq K] {t x y : K} {ht : t ≠ 0}
private theorem orbit_sections (O : Orbit t ht x y) :
    (∃ a c d e : K, ∀ i, sectionValue t a 1 c d e (O.X i) (O.Y i) = 0) ∧
    (∀ a c d e : K, (∀ i, sectionValue t a 0 c d e (O.X i) (O.Y i) = 0) →
      a = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) := by
  let U : Fin 6 → K := Fin.cons (0 : K) O.X
  let V : Fin 6 → K := Fin.cons (0 : K) O.Y
  have hUV : ∀ i, (tateCurve t t).toAffine.Nonsingular (U i) (V i) :=
    Fin.cases (tate_nonsingular t t ht) O.nonsingular
  have hU : Function.Injective U :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => O.nonzero i hi, O.injective⟩
  constructor
  · have hsum : ∑ i, Point.some _ _ (hUV i) = 0 := by
      rw [Fin.sum_univ_succ]
      exact O.sum
    obtain ⟨r, s, k, l, m, hz⟩ := six_points_cubic U V hUV hU hsum
    have hk : k = 0 := by simpa [U, V] using hz 0
    subst k
    let a := -s/t
    let c := -m/t^2
    let d := (a-t-r)/t^3
    let e := (l-c*t-d*t^2)/t^3
    refine ⟨a, c, d, e, fun i => ?_⟩
    calc
      _ = O.X i ^ 3 + r * O.X i ^ 2 + s * O.X i + 0 + (l * O.X i + m) * O.Y i := by
        dsimp [sectionValue, a, c, d, e]
        field_simp
        ring
      _ = 0 := hz i.succ
  · intro a c d e hz
    have hv (j : Fin 6) : (a-d*t^3) * U j ^ 2 + (-a*t) * U j + 0 +
        ((c*t+d*t^2+e*t^3) * U j + (-c*t^2)) * V j = 0 := by
      cases j using Fin.cases with
      | zero => simp [U, V]
      | succ i =>
        simp only [U, V, Fin.cons_succ]
        linear_combination (norm := (unfold sectionValue; ring)) hz i
    obtain ⟨hd, ha, _, he, hc⟩ := six_points_independent U V (fun i => (hUV i).1) hU hv
    simp [ht] at ha hc
    subst a c
    simp [ht] at hd
    subst d
    simpa [ht] using he
/-- Comparing a normalized section with its translate determines its first coefficient,
and hence the fifth root of the parameter. -/
theorem orbit_eigenline (O : Orbit t ht x y) :
    ∃ h : K, h^5 = t ∧ h*((h^2-h+1)*x-t)*y = x*((x-h^4)*(x-t)-h^7*x) := by
  obtain ⟨⟨a, c, d, e, hz⟩, hind⟩ := orbit_sections O
  have hrot (i : Fin 5) : sectionValue t (-t^4*e) a 1 c d (O.X i) (O.Y i) = 0 :=
    translate_section (O.nonzero i) (O.nonzero _) (O.ne_param _) (O.nonsingular i).1 (O.step i) (hz _)
  obtain ⟨h0, hc, hd, he⟩ := hind (-t^4*e-a*a) (1-a*c) (c-a*d) (d-a*e) (by
    intro i
    linear_combination (norm := (unfold sectionValue; ring)) hrot i - a * hz i)
  have ha5 : a^5 = -t^4 := by
    linear_combination -a^3*h0 + t^4*(hc + a*hd + a^2*he)
  have ha : a ≠ 0 := fun h => by simp [h] at hc
  let h := -t/a
  have h5 : h^5 = t := by
    rw [show h^5 = (-t)^5/a^5 from div_pow .., ha5]
    field_simp
  have hh : h ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht) ha
  have hah : a*h = -t := by dsimp [h]; field_simp
  have ha' : a = -h^4 := by
    apply mul_right_cancel₀ hh
    linear_combination hah + h5
  have hc' : c*t = -h := by linear_combination c*hah + h*hc
  have hd' : d*t^2 = h^2 := by
    linear_combination t*(d*hah+h*hd) - h*hc'
  have he' : e*t^3 = -h^3 := by
    linear_combination t^2*(e*hah+h*he) - h*hd'
  have hval := hz 0
  rw [O.startX, O.startY] at hval
  unfold sectionValue at hval
  rw [ha', hc', hd', he', ← h5] at hval
  refine ⟨h, h5, ?_⟩
  rw [← h5]
  linear_combination -hval
end Submission.Obl.Mazur__five_division_eigenline
