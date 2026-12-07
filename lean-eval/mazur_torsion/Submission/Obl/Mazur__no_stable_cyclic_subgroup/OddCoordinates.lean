import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Four
import Submission.Lib.TateNormalForm.Basic
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
namespace OddCoordinates
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.TateNormalForm
variable {F : Type*} [Field F] [CharZero F]
/-- Complete the square and write the cubic as f(r+hX)/h³. This only uses the x-line. -/
noncomputable def cubic (W : WeierstrassCurve F) (r h : F) : WeierstrassCurve F :=
  ⟨0, (W.b₂ / 4 + 3*r) / h, 0, (W.b₄ / 2 + W.b₂*r / 2 + 3*r^2) / h^2,
   (W.b₆ / 4 + W.b₄*r / 2 + W.b₂*r^2 / 4 + r^3) / h^3⟩
theorem cubic_c₄ (W : WeierstrassCurve F) (r : F) {h : F} (hh : h ≠ 0) :
    (cubic W r h).c₄ * h^2 = W.c₄ := by
  simp only [cubic, c₄, b₂, b₄]
  field_simp
  ring
theorem cubic_c₆ (W : WeierstrassCurve F) (r : F) {h : F} (hh : h ≠ 0) :
    (cubic W r h).c₆ * h^3 = W.c₆ := by
  simp only [cubic, c₆, b₂, b₄, b₆]
  field_simp
  ring
theorem cubic_disc (W : WeierstrassCurve F) (r : F) {h : F} (hh : h ≠ 0) :
    (cubic W r h).Δ * h^6 = W.Δ := by
  apply mul_left_cancel₀ (show (1728 : F) ≠ 0 by norm_num)
  rw [← mul_assoc, WeierstrassCurve.c_relation, WeierstrassCurve.c_relation,
    ← cubic_c₄ W r hh, ← cubic_c₆ W r hh]
  ring
variable {E : WeierstrassCurve ℚ} [DecidableEq K]
noncomputable abbrev x (P : Geom E) (n : ℕ) : K := (n • P).xRep 0
noncomputable abbrev gap (P : Geom E) := x P 2 - x P 1
noncomputable abbrev third (P : Geom E) := (x P 3 - x P 1) / gap P
noncomputable abbrev model (P : Geom E) := cubic (E.baseChange K) (x P 1) (gap P)
theorem x_congr {P : Geom E} {n i j : ℕ} (hn : addOrderOf P = n)
    (h : i % n = j % n ∨ (i+j) % n = 0) : x P i = x P j := by
  rcases h with h | h
  · exact congrArg (fun Q : Geom E => Q.xRep 0) (nsmul_inj_mod.mpr (hn ▸ h))
  · have he := addOrderOf_dvd_iff_nsmul_eq_zero.mp (hn ▸ Nat.dvd_of_mod_eq_zero h : addOrderOf P ∣ i+j)
    rw [add_nsmul] at he
    simp only [x, eq_neg_of_add_eq_zero_left he, xRep_neg]
theorem multiple_ne {P : Geom E} {n : ℕ} (hn : 0 < n) (h : n < addOrderOf P) :
    n • P ≠ 0 := fun he => Nat.not_dvd_of_pos_of_lt hn h (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
theorem x_ne {P : Geom E} {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : i+j < addOrderOf P) :
    x P i ≠ x P j := by
  intro he
  rcases eq_or_neg_of_x (multiple_ne hi (by omega)) (multiple_ne (by omega) (by omega)) he with e | e
  · have h := nsmul_inj_mod.mp e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · exact multiple_ne (by omega : 0 < i+j) hj (by rw [add_nsmul,e,neg_add_cancel])
private theorem double_eq {W : WeierstrassCurve K} (P : W.toAffine.Point) (hn : 2 • P ≠ 0) :
    let r := P.xRep 0
    let f := 4*r^3 + W.b₂*r^2 + 2*W.b₄*r + W.b₆
    f ≠ 0 ∧ (2 • P).xRep 0 * f = r^4 - W.b₄*r^2 - 2*W.b₆*r - W.b₈ := by
  rw [two_nsmul] at hn ⊢
  rcases P with _ | ⟨r,y,hy⟩
  · exact (hn (zero_add 0)).elim
  have hne : y ≠ W.toAffine.negY r y := fun hy' => hn (add_self_of_Y_eq hy')
  have hf := (den_duplication_eq_zero_iff hy.1).not.mpr hne
  exact ⟨hf,(eq_div_iff hf).mp (congrFun (xRep_add_self_of_Y_ne hy hne) 0)⟩
private theorem sum_eq {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P.xRep 0 ≠ Q.xRep 0) :
    let r := P.xRep 0
    let s := Q.xRep 0
    ((P+Q).xRep 0 + (P-Q).xRep 0) * (r-s)^2 =
      2*r*s*(r+s) + W.b₂*r*s + W.b₄*(r+s) + W.b₆ := by
  rcases P with _ | ⟨r,y,hy⟩
  · exact (hp rfl).elim
  rcases Q with _ | ⟨s,z,hz⟩
  · exact (hq rfl).elim
  change r ≠ s at hne
  have h1 := (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))).mp
    (congrFun (xRep_add_of_X_ne hy hz hne) 0)
  have h2 := (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))).mp
    (congrFun (xRep_sub_of_X_ne hy hz hne) 0)
  have hy' := (W.toAffine.equation_iff r y).mp hy.1
  have hz' := (W.toAffine.equation_iff s z).mp hz.1
  change ((some r y hy + some s z hz).xRep 0 + (some r y hy - some s z hz).xRep 0) * (r-s)^2 = _
  simp only [show (some r y hy).xRep 0 = r from rfl, show (some s z hz).xRep 0 = s from rfl, b₂, b₄, b₆]
  linear_combination h1 + h2 + 2*hy' + 2*hz'
/-- Three identities on the normalized cubic. The first two come from doubling
the point at 0 and adding it to its double at 1. The last comes from doubling at 1. -/
theorem model_equations {P : Geom E} (h : 4 < addOrderOf P) :
    let W := model P
    let k := third P
    gap P ≠ 0 ∧ W.a₆ ≠ 0 ∧ W.a₄^2 = 4*W.a₆*(W.a₂+1) ∧
      k = 2*W.a₄ + 4*W.a₆ ∧
      k^2 * ((x P 4 - x P 1) / gap P) = 4*W.a₆*(1-k) := by
  let W := E.baseChange K
  have hg : gap P ≠ 0 := sub_ne_zero.mpr (x_ne (P := P) (i := 1) (j := 2)
    (by decide) (by decide) (by omega)).symm
  have h2 := double_eq P (multiple_ne (by decide) (by omega : 2 < addOrderOf P))
  have h4 := double_eq (2 • P) (by rw [← mul_smul]; exact multiple_ne (by decide) (by omega))
  dsimp only at h2 h4
  rw [← mul_smul, show 2*2=4 by decide] at h4
  have hsum := sum_eq (P := P) (Q := 2 • P)
    (by simpa using multiple_ne (P := P) (n := 1) (by decide) (by omega))
    (multiple_ne (by decide) (by omega)) (by simpa only [x, one_nsmul] using (sub_ne_zero.mp hg).symm)
  dsimp only at hsum
  rw [show P + 2 • P = 3 • P by abel, show P - 2 • P = -P by abel, xRep_neg] at hsum
  have hr : x P 1 = P.xRep 0 := by simp only [x, one_nsmul]
  rw [← hr] at h2 hsum
  let r := x P 1
  let s := x P 2
  let t := x P 3
  let v := x P 4
  change _ ≠ 0 ∧ s * (4*r^3+W.b₂*r^2+2*W.b₄*r+W.b₆) = _ at h2
  change _ ≠ 0 ∧ v * (4*s^3+W.b₂*s^2+2*W.b₄*s+W.b₆) = _ at h4
  change (t+r)*(r-s)^2 = 2*r*s*(r+s)+W.b₂*r*s+W.b₄*(r+s)+W.b₆ at hsum
  have h₈ := W.b_relation
  change s-r ≠ 0 at hg
  let M := cubic W r (s-r)
  have hc : M.a₆ ≠ 0 := by
    dsimp [M,cubic]
    apply div_ne_zero _ (pow_ne_zero _ hg)
    intro he
    exact h2.1 (by linear_combination 4*he)
  have hab : M.a₄^2 = 4*M.a₆*(M.a₂+1) := by
    dsimp [M,cubic]
    field_simp
    linear_combination -16*h2.2 + 4*h₈
  have hk : (t-r)/(s-r) = 2*M.a₄ + 4*M.a₆ := by
    dsimp [M,cubic]
    field_simp
    linear_combination 2*hsum
  refine ⟨hg,hc,hab,hk,?_⟩
  change ((t-r)/(s-r))^2 * ((v-r)/(s-r)) = 4*M.a₆*(1-(t-r)/(s-r))
  rw [hk]
  have hv : 4*(1+M.a₂+M.a₄+M.a₆)*((v-r)/(s-r)) =
      1-2*M.a₄-8*M.a₆ + M.a₄^2 - 4*M.a₂*M.a₆ := by
    dsimp [M,cubic]
    field_simp
    linear_combination 16*h4.2 - 4*h₈
  linear_combination 4*M.a₆*hv + 4*((v-r)/(s-r) + M.a₆)*hab
/-- The scale and the third x-coordinate recover the coefficients of the marked
Tate model using only the x-line. -/
noncomputable def beta (P : Geom E) : K := 1 / (4 * (model P).a₆)
theorem beta_ne {P : Geom E} (h : 4 < addOrderOf P) : beta P ≠ 0 :=
  div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (model_equations h).2.1)
omit [DecidableEq K] in
private theorem recover_coeffs {A B C k : K} (hC : C ≠ 0)
    (hab : B^2 = 4*C*(A+1)) (hk : k = 2*B+4*C) :
    let b := 1/(4*C)
    A = ((1-b*k)^2-4*b)/(4*b) ∧ B = -(1-b*k)/(2*b) ∧ C = 1/(4*b) := by
  dsimp only
  rw [hk]
  constructor
  · field_simp
    linear_combination -4*hab
  constructor
  · field_simp
    ring
  · field_simp
theorem tate_model {P : Geom E} (h : 4 < addOrderOf P) :
    model P = cubic (tateCurve (beta P) (beta P * third P)) 0 (beta P) := by
  obtain ⟨_,hc,hab,hk,_⟩ := model_equations h
  let b := beta P
  have hb : b ≠ 0 := beta_ne h
  obtain ⟨ha,hb',hc'⟩ := recover_coeffs hc hab hk
  change (model P).a₂ = _ / (4*b) at ha
  change (model P).a₄ = _ / (2*b) at hb'
  change (model P).a₆ = 1 / (4*b) at hc'
  change model P = cubic (tateCurve b (b*third P)) 0 b
  ext
  · rfl
  · trans ((1-b*third P)^2-4*b)/(4*b)
    · exact ha
    simp only [cubic,tateCurve,b₂]
    ring
  · rfl
  · trans -(1-b*third P)/(2*b)
    · exact hb'
    simp only [cubic,tateCurve,b₄]
    field_simp
    ring
  · trans 1/(4*b)
    · exact hc'
    simp only [cubic,tateCurve,b₆]
    field_simp
    ring
theorem j_tate {P : Geom E} [E.IsElliptic] (h : 4 < addOrderOf P) :
    let T := tateCurve (beta P) (beta P * third P)
    (E.j : K) * T.Δ = T.c₄^3 := by
  let W := E.baseChange K
  let T := tateCurve (beta P) (beta P * third P)
  have hg := (model_equations h).1
  have hb := beta_ne h
  have h4 := cubic_c₄ W (x P 1) hg
  have hD := cubic_disc W (x P 1) hg
  change (model P).c₄ * (gap P)^2 = W.c₄ at h4
  change (model P).Δ * (gap P)^6 = W.Δ at hD
  have hj : (E.j : K) * W.Δ = W.c₄^3 := by
    change algebraMap ℚ K E.j * (E.map (algebraMap ℚ K)).Δ = (E.map (algebraMap ℚ K)).c₄ ^ 3
    rw [map_Δ, map_c₄, ← map_pow, ← map_mul, WeierstrassCurve.j_eq, mul_comm E.Δ⁻¹, mul_assoc, inv_mul_cancel₀ E.isUnit_Δ.ne_zero, mul_one]
  rw [← h4, ← hD] at hj
  have hm : (E.j : K) * (model P).Δ = (model P).c₄^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 6 hg)
    linear_combination hj
  rw [tate_model h] at hm
  change (E.j : K)*T.Δ = T.c₄^3
  rw [← cubic_disc T 0 hb, ← cubic_c₄ T 0 hb]
  linear_combination (beta P)^6 * hm
theorem tate_disc_ne {P : Geom E} [E.IsElliptic] (h : 4 < addOrderOf P) :
    (tateCurve (beta P) (beta P * third P)).Δ ≠ 0 := by
  let W := E.baseChange K
  have hD := cubic_disc W (x P 1) (model_equations h).1
  have hu : W.Δ ≠ 0 := by
    change (E.map (algebraMap ℚ K)).Δ ≠ 0
    rw [map_Δ]
    exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  change (model P).Δ * _ = _ at hD
  have hm := (mul_ne_zero_iff.mp (hD ▸ hu : (model P).Δ * gap P^6 ≠ 0)).1
  rw [tate_model h] at hm
  rw [← cubic_disc _ 0 (beta_ne h)]
  exact mul_ne_zero hm (pow_ne_zero 6 (beta_ne h))
end OddCoordinates
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
