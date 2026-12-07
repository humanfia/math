import Submission.Lib.VeluSevenSecant.Fibers
namespace Submission.Lib.VeluSevenSecant
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Filter Submission.Lib.Velu Submission.Lib.VeluSevenChart
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]
omit [DecidableEq K] in
private theorem secant_image {t l m x z w y v u : K} (hy : y=l*x+m) (hv : v=l*z+m)
    (hu : u=l*w+m) (hx : y^2=cubic (qa t) (qb t) (qc t) x)
    (hz : v^2=cubic (qa t) (qb t) (qc t) z) (hw : u^2=cubic (qa t) (qb t) (qc t) w)
    (dx : den t x ≠ 0) (dz : den t z ≠ 0) (dw : den t w ≠ 0)
    (hxz : imageX t x ≠ imageX t z) (hxw : imageX t x ≠ imageX t w)
    (hzw : imageX t z ≠ imageX t w) :
    let L := (imageY t x y-imageY t z v)/(imageX t x-imageX t z)
    imageX t w = L^2-qa t-imageX t x-imageX t z ∧
      imageY t w (-u) = -(L*(imageX t w-imageX t x)+imageY t x y) := by
  have h := image_collinear t l m x z w (hy ▸ hx) (hv ▸ hz) (hu ▸ hw) dx dz dw
  rw [← hy, ← hv, ← hu] at h
  obtain ⟨ha,hb⟩ := third_on_chord (image_equation dx hx) (image_equation dz hz)
    (image_equation dw hw) hxz hxw hzw h
  exact ⟨ha, by simpa only [imageY, neg_mul, neg_div] using hb⟩
omit [CharZero K] in
private theorem trace_translate {E : WeierstrassCurve K} (H : AddSubgroup E.toAffine.Point)
    [Fintype H] (P : E.toAffine.Point) (h : H) : traceCoords H (P+h.val) = traceCoords H P := by
  let e := Equiv.addLeft h
  simp only [traceCoords, Finset.sum_sub_distrib]
  apply congrArg (· - ∑ i : H, coords i.val)
  calc
    _ = ∑ i : H, coords (P+(e i).val) := Finset.sum_congr rfl (fun i _ => congrArg coords (add_assoc ..))
    _ = _ := Equiv.sum_comp e (fun i : H => coords (P+i.val))
/-- On the completed Tate chart, the partial-fraction expression for the
orbit trace implies the secant addition law away from finitely many points. -/
theorem chart_secant (t : K) (E : WeierstrassCurve K)
    (hE : E = ⟨0,qa t,0,qb t,qc t⟩) (H : AddSubgroup E.toAffine.Point)
    [Fintype H] (hc : Fintype.card H = 7)
    (hform : ∀ P ∉ H, den t (coords P).1 ≠ 0 ∧ traceCoords H P =
      (imageX t (coords P).1, imageY t (coords P).1 (coords P).2))
    (P : E.toAffine.Point) (hP : P ∉ H) :
    ∀ᶠ Q in cofinite, let A := traceCoords H P; let B := traceCoords H Q
      let L := (A.2-B.2)/(A.1-B.1)
      A.1 ≠ B.1 ∧ traceCoords H (P+Q) =
        (E.toAffine.addX A.1 B.1 L, E.toAffine.addY A.1 B.1 A.2 L) := by
  let f (P : E.toAffine.Point) := (traceCoords H P).1
  have hf (P : E.toAffine.Point) (hP : P ∉ H) := (hform P hP).2
  filter_upwards [generic_abscissas H t hc f (fun Q h => congrArg Prod.fst (trace_translate H Q h))
    (fun Q hn => ⟨(hform Q hn).1, congrArg Prod.fst (hf Q hn)⟩) P hP] with Q hgood
  obtain ⟨hQ, hPQ, h₁, h₂, h₃⟩ := hgood
  refine ⟨h₁, ?_⟩
  rcases P with _ | ⟨x,y,hx⟩
  · exact (hP H.zero_mem).elim
  rcases Q with _ | ⟨z,v,hz⟩
  · exact (hQ H.zero_mem).elim
  have h₁' : imageX t x ≠ imageX t z := by
    simpa only [f, hf _ hP, hf _ hQ, coords] using h₁
  have hxz : x ≠ z := fun h => h₁' (congrArg _ h)
  let l := E.toAffine.slope x z y v
  let m := y-l*x
  let w := E.toAffine.addX x z l
  let u := l*w+m
  have hl : l*(x-z) = y-v := (eq_div_iff (sub_ne_zero.mpr hxz)).mp (slope_of_X_ne (W := E.toAffine) hxz)
  have hy : y = l*x+m := by dsimp only [m]; ring
  have hv : v = l*z+m := by dsimp only [m]; linear_combination hl
  have eqC {a b : K} (h : E.toAffine.Equation a b) :
      b^2 = cubic (qa t) (qb t) (qc t) a := by
    rw [equation_iff] at h
    simpa [hE, cubic] using h
  have negY_eq (a b : K) : E.toAffine.negY a b = -b := by simp [hE]
  have hneg : E.toAffine.addY x z y l = -u := by
    change E.toAffine.negY w (l*(w-x)+y) = _
    rw [negY_eq]
    dsimp only [u, m]; ring
  let hn := nonsingular_add hx hz (fun h => hxz h.1)
  have hnew : u^2 = cubic (qa t) (qb t) (qc t) w := by
    have he := eqC hn.1
    change (E.toAffine.addY x z y l)^2 = _ at he
    simpa only [hneg, neg_sq] using he
  have hsum : coords (some x y hx + some z v hz) = (w,-u) := by
    rw [add_of_X_ne hxz]
    exact Prod.ext rfl hneg
  have hw := hf _ hPQ
  rw [hsum] at hw
  obtain ⟨ha,hb⟩ := secant_image hy hv (rfl : u = l*w+m) (eqC hx.1) (eqC hz.1) hnew
    (hform _ hP).1 (hform _ hQ).1 (by simpa only [hsum] using (hform _ hPQ).1) h₁'
    (by simpa only [f, hf _ hP, hw, coords] using h₂)
    (by simpa only [f, hf _ hQ, hw, coords] using h₃)
  rw [hf _ hP, hf _ hQ, hw]
  simp only [coords, addY, negAddY, negY, addX, hE, zero_mul, add_zero, sub_zero]
  exact Prod.ext ha (by rw [← ha]; exact hb)
end Submission.Lib.VeluSevenSecant
