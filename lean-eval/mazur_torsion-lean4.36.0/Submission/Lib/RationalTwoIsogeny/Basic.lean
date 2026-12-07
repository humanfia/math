import Mathlib
namespace Submission.Lib.RationalTwoIsogeny
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Filter
variable {F : Type*} [Field F]
/-- A Weierstrass model with a marked involution at (0,0). -/
def twoModel (a b : F) : WeierstrassCurve F := ⟨0,a,0,b,0⟩
theorem twoModel_discriminant (a b : F) : (twoModel a b).Δ = 16*b^2*(a^2-4*b) := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, twoModel]
  ring
theorem twoModel_equation (a b x y : F) :
    (twoModel a b).toAffine.Equation x y ↔ y^2 = x^3 + a*x^2 + b*x := by
  rw [equation_iff]
  simp [twoModel]
variable (a b : F)
private def isoX (x : F) := x + a + b/x
private def isoY (x y : F) := y * (1 - b/x^2)
private theorem iso_equation {x y : F} (hx : x ≠ 0) (h : y^2 = x^3+a*x^2+b*x) :
    (twoModel (-2*a) (a^2-4*b)).toAffine.Equation (isoX a b x) (isoY b x y) := by
  rw [twoModel_equation]
  unfold isoX isoY
  rw [mul_pow, h]
  field_simp
  ring
private theorem iso_on_line {l m x : F} (hm : m ≠ 0) (hx : x ≠ 0)
    (hg : (l*x+m)^2 = x^3 + a*x^2 + b*x) :
    isoY b x (l*x+m) = (l-b/m)*isoX a b x + (m + b*l^2/m - a*l) := by
  unfold isoX isoY
  field_simp
  linear_combination -b * hg
private theorem iso_trace {l m x z w : F} (hm : m ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hs : x+z+w = l^2-a) (hp : x*z+x*w+z*w = b-2*l*m) (ht : x*z*w = m^2) :
    isoX a b x + isoX a b z + isoX a b w = (l-b/m)^2 + 2*a := by
  have hi : 1/x + 1/z + 1/w = (b-2*l*m)/m^2 := by
    rw [← ht, ← hp]
    field_simp
    ring
  unfold isoX
  calc
    _ = (x+z+w) + 3*a + b*(1/x+1/z+1/w) := by ring
    _ = _ := by rw [hs, hi]; field_simp; ring
variable [CharZero F]
theorem twoModel_isElliptic {a b : F} (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) : (twoModel a b).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, twoModel_discriminant]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) hd
private theorem quotient_isElliptic (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (twoModel (-2*a) (a^2-4*b)).IsElliptic := by
  apply twoModel_isElliptic hd
  rw [show (-2*a)^2-4*(a^2-4*b) = 16*b by ring]
  exact mul_ne_zero (by norm_num) hb
variable [DecidableEq F] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
/-- The degree two isogeny on a Weierstrass equation with a marked involution.
It kills (0,0) and sends an affine point with x ≠ 0 to
(x+a+b/x, y(1-b/x²)). -/
def twoIsogFun : (twoModel a b).toAffine.Point → (twoModel (-2*a) (a^2-4*b)).toAffine.Point
  | .zero => 0
  | .some x _ h => if hx : x = 0 then 0 else
      .some _ _ (letI := quotient_isElliptic a b hb hd
                 equation_iff_nonsingular.mp (iso_equation a b hx ((twoModel_equation ..).mp h.1)))
private theorem iso_some {x y : F} (h : (twoModel a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    twoIsogFun a b hb hd (.some x y h) = .some (isoX a b x) (isoY b x y)
      (letI := quotient_isElliptic a b hb hd
       equation_iff_nonsingular.mp (iso_equation a b hx ((twoModel_equation ..).mp h.1))) := by
  simp only [twoIsogFun, dite_eq_right hx]
private theorem iso_add_distinct {x y z v : F} (hP : (twoModel a b).toAffine.Nonsingular x y)
    (hQ : (twoModel a b).toAffine.Nonsingular z v)
    (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) (hp : x*z ≠ b) :
    twoIsogFun a b hb hd (some x y hP + some z v hQ) =
      twoIsogFun a b hb hd (some x y hP) + twoIsogFun a b hb hd (some z v hQ) := by
  let E := (twoModel a b).toAffine
  let W := (twoModel (-2*a) (a^2-4*b)).toAffine
  let l := E.slope x z y v
  let m := y - l*x
  let w := E.addX x z l
  have hl : l*(x-z) = y-v := (eq_div_iff (sub_ne_zero.mpr hxz)).mp (slope_of_X_ne hxz (W := E))
  have hxy : l*x+m = y := by dsimp [m]; ring
  have hzv : l*z+m = v := by dsimp [m]; linear_combination -hl
  have hpx : (l*x+m)^2 = x^3+a*x^2+b*x := hxy ▸ (twoModel_equation ..).mp hP.1
  have hqz : (l*z+m)^2 = z^3+a*z^2+b*z := hzv ▸ (twoModel_equation ..).mp hQ.1
  have hw' : w = l^2-a-x-z := by simp [w, E, twoModel]
  have hpair : x*z+x*w+z*w = b-2*l*m := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxz)
    rw [hw']
    linear_combination hpx - hqz
  have hprod : x*z*w = m^2 := by
    rw [hw'] at hpair ⊢
    linear_combination -hpx + x * hpair
  have hw : w ≠ 0 := by
    rintro hw
    have hm : m = 0 := sq_eq_zero_iff.mp (by rw [← hprod, hw, mul_zero])
    exact hp (by simpa only [hw, hm, mul_zero, add_zero, sub_zero] using hpair)
  have hm : m ≠ 0 := by
    intro he
    exact mul_ne_zero (mul_ne_zero hx hz) hw (by rw [hprod, he]; simp)
  have hX : isoX a b x ≠ isoX a b z := by
    intro he
    have he' : (x-z)*(x*z-b) = 0 := by
      unfold isoX at he
      field_simp at he
      linear_combination he
    exact (mul_ne_zero (sub_ne_zero.mpr hxz) (sub_ne_zero.mpr hp)) he'
  let L := l-b/m
  let M := m+b*l^2/m-a*l
  have hYx : isoY b x y = L*isoX a b x + M := hxy ▸ iso_on_line a b hm hx hpx
  have hYz : isoY b z v = L*isoX a b z + M := hzv ▸ iso_on_line a b hm hz hqz
  have hL : W.slope (isoX a b x) (isoX a b z) (isoY b x y) (isoY b z v) = L := by
    rw [slope_of_X_ne hX, div_eq_iff (sub_ne_zero.mpr hX), hYx, hYz]
    ring
  have hXw : W.addX (isoX a b x) (isoX a b z) L = isoX a b w := by
    have ht := iso_trace a b hm hx hz hw (by rw [hw']; ring) hpair hprod
    simp only [addX, W, twoModel, zero_mul, add_zero]
    change _ = _
    dsimp only [L]
    linear_combination -ht
  have hvw : E.addY x z y l = -(l*w+m) := by
    change -(l*(w-x)+y) - 0*w - 0 = -(l*w+m)
    dsimp only [m]
    ring
  have hnew := nonsingular_add hP hQ (fun he => hxz he.1)
  have hgw : (l*w+m)^2 = w^3+a*w^2+b*w := by
    have he := (twoModel_equation ..).mp hnew.1
    change (E.addY x z y l)^2 = _ at he
    simpa only [hvw, neg_sq] using he
  have hYw := iso_on_line a b hm hw hgw
  rw [add_of_X_ne hxz, iso_some _ _ _ _ _ hw, iso_some _ _ _ _ _ hx, iso_some _ _ _ _ _ hz,
    add_of_X_ne hX, some.injEq]
  change isoX a b w = W.addX _ _ _ ∧ isoY b w (E.addY x z y l) = W.addY _ _ _ _
  rw [hL]
  refine ⟨hXw.symm, ?_⟩
  rw [hvw]
  unfold addY negAddY
  rw [hXw]
  change -(l*w+m) * _ = -(L*(isoX a b w - isoX a b x)+isoY b x y) - 0*_ - 0
  change (l*w+m) * _ = _ at hYw
  rw [hYx]
  dsimp only [L, M]
  linear_combination -hYw
private theorem iso_add_kernel (hP : (twoModel a b).toAffine.Nonsingular 0 0)
    {z v : F} (hQ : (twoModel a b).toAffine.Nonsingular z v) (hz : z ≠ 0) :
    twoIsogFun a b hb hd (some 0 0 hP + some z v hQ) = twoIsogFun a b hb hd (some z v hQ) := by
  let E := (twoModel a b).toAffine
  let l := E.slope 0 z 0 v
  have hl : l = v/z := by simp [l, slope_of_X_ne (Ne.symm hz)]
  have he := (twoModel_equation ..).mp hQ.1
  have hx : E.addX 0 z l = b/z := by
    rw [hl]
    change (v/z)^2+0*(v/z)-a-0-z = b/z
    field_simp
    linear_combination he
  have hy : E.addY 0 z 0 l = -(v/z)*(b/z) := by
    change -(l*(E.addX 0 z l-0)+0)-0*_ - 0 = _
    rw [hx,hl]; ring
  have ha : E.addX 0 z l ≠ 0 := hx.trans_ne (div_ne_zero hb hz)
  rw [add_of_X_ne (Ne.symm hz), iso_some _ _ _ _ _ ha, iso_some _ _ _ _ _ hz, some.injEq]
  change isoX a b (E.addX 0 z l) = _ ∧ isoY b (E.addX 0 z l) (E.addY 0 z 0 l) = _
  rw [hx, hy]
  unfold isoX isoY
  constructor <;> field_simp <;> ring
private theorem iso_add_eventually (P : (twoModel a b).toAffine.Point) :
    ∀ᶠ Q in cofinite, twoIsogFun a b hb hd (P+Q) = twoIsogFun a b hb hd P + twoIsogFun a b hb hd Q := by
  have avoid (z : F) : ∀ᶠ Q : (twoModel a b).toAffine.Point in cofinite, Q.xRep 0 ≠ z := by
    apply eventually_cofinite.mpr
    simpa only [not_not] using (finite_preimage_xRep0 (W := (twoModel a b).toAffine) z)
  rcases P with _ | ⟨x,y,hP⟩
  · exact .of_forall fun Q => by rw [← zero_def, zero_add]; exact (zero_add _).symm
  filter_upwards [eventually_cofinite_ne (0 : (twoModel a b).toAffine.Point),
    avoid 0, avoid x, avoid (b/x)] with Q hq hz hxz hprod
  rcases Q with _ | ⟨z,v,hQ⟩
  · exact (hq rfl).elim
  change z ≠ 0 at hz
  change z ≠ x at hxz
  change z ≠ b/x at hprod
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using (twoModel_equation ..).mp hP.1)
    subst y
    rw [iso_add_kernel a b hb hd hP hQ hz]
    have hzero : twoIsogFun a b hb hd (.some 0 0 hP) = 0 := by simp [twoIsogFun]
    rw [hzero, zero_add]
  · exact iso_add_distinct a b hb hd hP hQ hx hz hxz.symm
      (fun e => hprod ((eq_div_iff hx).mpr ((mul_comm ..).trans e)))
variable [IsAlgClosed F]
omit [DecidableEq F] in
include hb hd in
private theorem infinite_model : Infinite (twoModel a b).toAffine.Point := by
  let := twoModel_isElliptic hb hd
  apply Infinite.of_surjective (fun P : (twoModel a b).toAffine.Point => P.xRep 0)
  intro x
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+a*x^2+b*x) (by decide : 0 < 2)
  exact ⟨.mk ((twoModel_equation ..).mpr hy), rfl⟩
/-- The explicit rational two-isogeny as a group homomorphism over an
algebraically closed field of characteristic zero. -/
noncomputable def twoIsogeny :
    (twoModel a b).toAffine.Point →+ (twoModel (-2*a) (a^2-4*b)).toAffine.Point := by
  let f := twoIsogFun a b hb hd
  apply AddMonoidHom.mk' f
  intro P Q
  have := infinite_model a b hb hd
  have h (R : (twoModel a b).toAffine.Point) : ∀ᶠ S in cofinite, f (R+S) = f R + f S :=
    iso_add_eventually a b hb hd R
  have hshift := (add_right_injective Q).tendsto_cofinite.eventually (h P)
  obtain ⟨S,h₁,h₂,h₃⟩ := ((h (P+Q)).and ((h Q).and hshift)).exists
  exact add_right_cancel (calc
    f (P+Q) + f S = f ((P+Q)+S) := h₁.symm
    _ = f P + f Q + f S := by rw [add_assoc, h₃, h₂, add_assoc])
/-- The involution used as the kernel of the isogeny. -/
def markedTwoPoint (a b : F) (hb : b ≠ 0) : (twoModel a b).toAffine.Point :=
  .some 0 0 (nonsingular_zero.mpr ⟨rfl, Or.inr hb⟩)
omit [CharZero F] [IsAlgClosed F] in
theorem markedTwoPoint_add_self : markedTwoPoint a b hb + markedTwoPoint a b hb = 0 :=
  add_self_of_Y_eq (by simp [twoModel])
theorem twoIsogeny_zero_iff (P : (twoModel a b).toAffine.Point) :
    twoIsogeny a b hb hd P = 0 ↔ P = 0 ∨ P = markedTwoPoint a b hb := by
  rcases P with _ | ⟨x,y,h⟩
  · simp [← zero_def]
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using (twoModel_equation ..).mp h.1)
    subst y
    simp [twoIsogeny, twoIsogFun, markedTwoPoint]
  · change twoIsogFun a b hb hd (some x y h) = 0 ↔ _
    rw [iso_some _ _ _ _ _ hx]
    simp [some_ne_zero, markedTwoPoint, hx]
/-- On geometric two-torsion, the image is either zero or the marked
involution of the quotient. -/
theorem twoIsogeny_of_double_zero (P : (twoModel a b).toAffine.Point) (hP : 2 • P = 0) :
    twoIsogeny a b hb hd P = 0 ∨ twoIsogeny a b hb hd P = markedTwoPoint (-2*a) (a^2-4*b) hd := by
  rcases P with _ | ⟨x,y,h⟩
  · left; rfl
  by_cases hx : x = 0
  · left
    simp [twoIsogeny, twoIsogFun, hx]
  · right
    rw [two_nsmul] at hP
    have hy := (some.inj (eq_neg_of_add_eq_zero_left hP)).2
    change y = -y-0*x-0 at hy
    have hy0 : y = 0 := by linear_combination hy / 2
    have he := (twoModel_equation ..).mp h.1
    rw [hy0] at he
    have hz : isoX a b x = 0 := by
      unfold isoX
      field_simp
      apply mul_left_cancel₀ hx
      linear_combination -he
    change twoIsogFun a b hb hd (some x y h) = _
    rw [iso_some _ _ _ _ _ hx, markedTwoPoint, some.injEq]
    exact ⟨hz, by simp [isoY, hy0]⟩
theorem twoIsogeny_surjective : Function.Surjective (twoIsogeny a b hb hd) := by
  rintro (_ | ⟨X,Y,h⟩)
  · exact ⟨0, map_zero _⟩
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((X-a)^2-4*b) (by decide : 0 < 2)
  let z := (X-a+r)/2
  have hz : z^2 - (X-a)*z + b = 0 := by dsimp [z]; linear_combination hr / 4
  have hn : z ≠ 0 := by intro he; exact hb (by simpa [he] using hz)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (z^3+a*z^2+b*z) (by decide : 0 < 2)
  let := twoModel_isElliptic hb hd
  have hns := equation_iff_nonsingular.mp ((twoModel_equation a b z v).mpr hv)
  let P := some z v hns
  have hX : isoX a b z = X := by
    unfold isoX
    field_simp
    linear_combination hz
  have hh : (twoIsogeny a b hb hd P).xRep = (some X Y h).xRep := by
    change (twoIsogFun a b hb hd (some z v hns)).xRep = _
    rw [iso_some _ _ _ _ _ hn, xRep_some, xRep_some, hX]
  rcases eq_or_eq_neg_of_xRep_eq_xRep hh with he | he
  · exact ⟨P,he⟩
  · exact ⟨-P, by rw [map_neg, he, neg_neg]⟩
section BaseChange
variable {K : Type*} [Field K] [DecidableEq K]
private def congrPoints {U V : WeierstrassCurve K} (h : U = V) : U.toAffine.Point ≃+ V.toAffine.Point :=
  h ▸ AddEquiv.refl _
private theorem congrPoints_some {U V : WeierstrassCurve K} (h : U = V) (x y : K)
    (hu : U.toAffine.Nonsingular x y) :
    congrPoints h (.some x y hu) = .some x y (h ▸ hu) := by subst V; rfl
private theorem congrPoints_symm_some {U V : WeierstrassCurve K} (h : U = V) (x y : K)
    (hv : V.toAffine.Nonsingular x y) :
    (congrPoints h).symm (.some x y hv) = .some x y (h.symm ▸ hv) := by subst V; rfl
variable [CharZero K] [IsAlgClosed K]
/-- Over the algebraic closure, the rational two-isogeny is surjective, has
a two-element kernel and is equivariant for the absolute Galois group. Its
image on two-torsion is contained in the subgroup generated by (0,0). -/
theorem rational_two_isogeny (a b : ℚ) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    let S := twoModel a b
    let V := twoModel (-2*a) (a^2-4*b)
    ∃ (π : (S.baseChange K).toAffine.Point →+ (V.baseChange K).toAffine.Point)
      (T : (S.baseChange K).toAffine.Point),
      Function.Surjective π ∧ 2 • T = 0 ∧ (∀ P, π P = 0 ↔ P = 0 ∨ P = T) ∧
      (∀ P, 2 • P = 0 → π P = 0 ∨ π P =
        Point.baseChange (W' := V) ℚ K (markedTwoPoint (-2*a) (a^2-4*b) hd)) ∧
      ∀ (σ : K ≃ₐ[ℚ] K) P, π (Point.map σ.toAlgHom P) = Point.map σ.toAlgHom (π P) := by
  let S := twoModel a b
  let V := twoModel (-2*a) (a^2-4*b)
  let A : K := a
  let B : K := b
  have hB : B ≠ 0 := by dsimp [B]; exact_mod_cast hb
  have hD : A^2-4*B ≠ 0 := by dsimp [A,B]; exact_mod_cast hd
  have hS : S.baseChange K = twoModel A B := by
    ext <;> simp [S, WeierstrassCurve.baseChange, twoModel, A, B]
  have hV : V.baseChange K = twoModel (-2*A) (A^2-4*B) := by
    ext <;> simp [V, WeierstrassCurve.baseChange, twoModel, A, B]
  let eS := congrPoints hS
  let eV := congrPoints hV
  let f := twoIsogeny A B hB hD
  let π := eV.symm.toAddMonoidHom.comp (f.comp eS.toAddMonoidHom)
  let T := eS.symm (markedTwoPoint A B hB)
  have hπ (P) : π P = eV.symm (f (eS P)) := rfl
  have hinv : eV.symm (markedTwoPoint (-2*A) (A^2-4*B) hD) =
      Point.baseChange (W' := V) ℚ K (markedTwoPoint (-2*a) (a^2-4*b) hd) := by
    dsimp only [markedTwoPoint, Point.baseChange, eV]
    rw [congrPoints_symm_some]
    change some 0 0 _ = some ((algebraMap ℚ K) 0) ((algebraMap ℚ K) 0) _
    simp
  refine ⟨π, T, eV.symm.surjective.comp ((twoIsogeny_surjective A B hB hD).comp eS.surjective),
    ?_, ?_, ?_, ?_⟩
  · rw [two_nsmul, show T = eS.symm _ from rfl, ← map_add, markedTwoPoint_add_self, _root_.map_zero]
  · intro P
    rw [hπ, AddEquiv.map_eq_zero_iff, twoIsogeny_zero_iff, AddEquiv.map_eq_zero_iff,
      ← eS.eq_symm_apply]
  · intro P hP
    rcases twoIsogeny_of_double_zero A B hB hD (eS P)
        (by rw [← map_nsmul, hP, _root_.map_zero]) with hzero | he
    · exact Or.inl (by rw [hπ, show f (eS P) = 0 from hzero, _root_.map_zero])
    · exact Or.inr (by rw [hπ, show f (eS P) = _ from he, hinv])
  · intro σ P
    rcases P with _ | ⟨x,y,h⟩
    · rw [← zero_def, _root_.map_zero, _root_.map_zero, _root_.map_zero]
    · let τ := Point.map (W' := V) σ.toAlgHom
      have hτ {u v : K} (hv : (V.baseChange K).toAffine.Nonsingular u v) :
          τ (.some u v hv) = .some (σ u) (σ v) ((V.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr hv) :=
        Point.map_some σ.toAlgHom hv
      change π (Point.map σ.toAlgHom (.some x y h)) = τ (π (.some x y h))
      rw [Point.map_some]
      simp only [hπ, eS, eV, congrPoints_some]
      by_cases hx : x = 0
      · subst x
        simp [f, twoIsogeny, twoIsogFun]
      · have hsx : σ x ≠ 0 := (map_ne_zero σ).mpr hx
        have hfun (R) : f R = twoIsogFun A B hB hD R := rfl
        simp only [hfun, AlgEquiv.coe_toAlgHom, twoIsogFun, dite_eq_right hx, dite_eq_right hsx,
          congrPoints_symm_some, hτ]
        simp [isoX, isoY, A, B]
end BaseChange
end Submission.Lib.RationalTwoIsogeny
