import Submission.Obl.k4_profile_adapted_degree_reduction.ClearedIntercept
import Submission.Lib.K4QuadraticSheetCore.SheetCore
import Submission.Lib.K4PolynomialRemezThree.Comparison

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MvPolynomial Set MeasureTheory
open Submission.Lib.K4CubicTests Submission.Lib.K4QuadraticSheetCore
open Submission.Lib.K4ChartLifting

noncomputable section

set_option maxHeartbeats 1000000

local notation "Dd" => polynomialDirectionalDerivative

/-- A coordinate Wronskian of two base polynomials. -/
def polynomialWronskian (F G : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    MvPolynomial (Fin 3) ℝ := pderiv i F*G-F*pderiv i G

set_option maxHeartbeats 4000000 in
theorem directional_wronskian (F G : MvPolynomial (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    Dd d F*G-F*Dd d G = ∑ i, C (d i)*polynomialWronskian F G i := by
  simp only [polynomialDirectionalDerivative, polynomialWronskian,
    Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem abs_directional_wronskian_le (F G : MvPolynomial (Fin 3) ℝ)
    (d z : Fin 3 → ℝ) {ε : ℝ}
    (hε : ∀ i, |eval z (polynomialWronskian F G i)| ≤ ε) :
    |eval z (Dd d F)*eval z G-eval z F*eval z (Dd d G)| ≤
      (∑ i, |d i|)*ε := by
  rw [← map_mul, ← map_mul, ← map_sub, directional_wronskian, map_sum]
  calc
    _ ≤ ∑ i, |eval z (C (d i)*polynomialWronskian F G i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |d i| * |eval z (polynomialWronskian F G i)| := by simp only [map_mul, eval_C, abs_mul]
    _ ≤ ∑ i, |d i| * ε := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hε i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- Integrate a small Wronskian on one regular segment. The intercept is
chosen once at the starting point and the estimate loses only inverse powers
of the denominator lower bound. -/
theorem ratio_rigidity_segment (F G : MvPolynomial (Fin 3) ℝ)
    (x y : Fin 3 → ℝ) {ε γ A : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, γ ≤ |eval (fun i => x i+t*(y i-x i)) G|)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (fun i => x i+t*(y i-x i)) (Dd (y-x) F)*
          eval (fun i => x i+t*(y i-x i)) G-
        eval (fun i => x i+t*(y i-x i)) F*
          eval (fun i => x i+t*(y i-x i)) (Dd (y-x) G)| ≤ ε)
    (hA : |eval y G| ≤ A) :
    |eval y F-(eval x F/eval x G)*eval y G| ≤ A*ε/γ^2 := by
  let f : ℝ → ℝ := fun t => eval (fun i => x i+t*(y i-x i)) F
  let g : ℝ → ℝ := fun t => eval (fun i => x i+t*(y i-x i)) G
  let f' : ℝ → ℝ := fun t => eval (fun i => x i+t*(y i-x i)) (Dd (y-x) F)
  let g' : ℝ → ℝ := fun t => eval (fun i => x i+t*(y i-x i)) (Dd (y-x) G)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t ≠ 0 :=
    abs_pos.mp (hγ.trans_le (hG t ht))
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f s/g s) ((f' t*g t-f t*g' t)/(g t)^2) t := by
    exact (hasDerivAt_eval_polynomial_line F x (y-x) t).div
      (hasDerivAt_eval_polynomial_line G x (y-x) t) (hg t ht)
  have hbd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(f' t*g t-f t*g' t)/(g t)^2‖ ≤ ε/γ^2 := by
    rw [Real.norm_eq_abs, abs_div, abs_sq]
    have hsq : γ^2 ≤ (g t)^2 := by
      have hh := hG t ht
      change γ ≤ |g t| at hh
      nlinarith [sq_abs (g t)]
    exact div_le_div₀ hε (hW t ht) (sq_pos_of_pos hγ) hsq
  have hquot := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hder t ht).hasDerivWithinAt)
    (fun t ht => hbd t ⟨ht.1, ht.2.le⟩)
  have heval0 : (fun i => x i+(0 : ℝ)*(y i-x i)) = x := by ext i; ring
  have heval1 : (fun i => x i+(1 : ℝ)*(y i-x i)) = y := by ext i; ring
  have hval : |eval y F/eval y G-eval x F/eval x G| ≤ ε/γ^2 := by
    simpa only [Real.norm_eq_abs, f, g, heval0, heval1] using hquot
  have hgy : eval y G ≠ 0 := by simpa only [g, heval1] using hg 1 ⟨by norm_num, by norm_num⟩
  calc
    _ = |(eval y F/eval y G-eval x F/eval x G)*eval y G| := by
      congr 1
      field_simp
    _ = |eval y F/eval y G-eval x F/eval x G| * |eval y G| := abs_mul _ _
    _ ≤ (ε/γ^2)*A := mul_le_mul hval hA (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A regular convex box suffices to choose the single constant. -/
theorem ratio_rigidity_box (F G : MvPolynomial (Fin 3) ℝ)
    {a b x : Fin 3 → ℝ} (hx : x ∈ Icc a b)
    (hbox : Icc a b ⊆ Icc (0 : Fin 3 → ℝ) 1)
    {ε γ A : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hG : ∀ z ∈ Icc a b, γ ≤ |eval z G|)
    (hW : ∀ z ∈ Icc a b, ∀ i, |eval z (polynomialWronskian F G i)| ≤ ε)
    (hA : ∀ z ∈ Icc a b, |eval z G| ≤ A) :
    ∀ y ∈ Icc a b,
      |eval y F-(eval x F/eval x G)*eval y G| ≤ 3*A*ε/γ^2 := by
  intro y hy
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (fun i => x i+t*(y i-x i)) ∈ Icc a b := by
    constructor <;> intro i
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hx.1 i)),
        mul_nonneg ht.1 (sub_nonneg.mpr (hy.1 i))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hx.2 i)),
        mul_nonneg ht.1 (sub_nonneg.mpr (hy.2 i))]
  have hsum : (∑ i : Fin 3, |(y-x) i|) ≤ 3 := by
    have hh : ∀ i, |(y-x) i| ≤ (1 : ℝ) := by
      intro i
      change |y i-x i| ≤ 1
      apply abs_le.mpr
      have hx' := hbox hx
      have hy' := hbox hy
      have hx0 : 0 ≤ x i := hx'.1 i
      have hx1 : x i ≤ 1 := hx'.2 i
      have hy0 : 0 ≤ y i := hy'.1 i
      have hy1 : y i ≤ 1 := hy'.2 i
      constructor <;> linarith
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hh i)
  have hh := ratio_rigidity_segment F G x y (by positivity : 0 ≤ 3*ε) hγ
    (fun t ht => hG _ (hline t ht))
    (fun t ht => (abs_directional_wronskian_le F G (y-x) _ (hW _ (hline t ht))).trans
      (mul_le_mul_of_nonneg_right hsum hε)) (hA y hy)
  convert hh using 1 <;> ring

/-- A clipped coordinate cube around a point of the unit cube still has a
fixed volume lower bound, including when the point is on its boundary. -/
theorem clipped_cube (x : Fin 3 → ℝ) (hx : x ∈ Icc (0 : Fin 3 → ℝ) 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let a := fun i => max 0 (x i-r)
    let b := fun i => min 1 (x i+r)
    x ∈ Icc a b ∧ Icc a b ⊆ Icc (0 : Fin 3 → ℝ) 1 ∧
    (∀ z ∈ Icc a b, ∀ i, |z i-x i| ≤ r) ∧
    ENNReal.ofReal (r^3) ≤ volume (Icc a b) := by
  intro a b
  have hx' : x ∈ Icc a b := by
    constructor <;> intro i
    · exact max_le (hx.1 i) (by dsimp only; linarith)
    · exact le_min (hx.2 i) (by dsimp only; linarith)
  refine ⟨hx', ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨fun i => (le_max_left 0 (x i-r)).trans (hz.1 i),
      fun i => (hz.2 i).trans (min_le_left 1 (x i+r))⟩
  · intro z hz i
    exact abs_le.mpr ⟨by linarith [(le_max_right 0 (x i-r)).trans (hz.1 i)],
      by linarith [(hz.2 i).trans (min_le_right 1 (x i+r))]⟩
  · have hlength (i : Fin 3) : r ≤ b i-a i := by
      change r ≤ min 1 (x i+r)-max 0 (x i-r)
      have hx0 : 0 ≤ x i := hx.1 i
      have hx1 : x i ≤ 1 := hx.2 i
      rw [le_sub_iff_add_le, add_max, le_min_iff]
      constructor <;> apply max_le <;> linarith
    rw [Real.volume_Icc_pi]
    calc
      ENNReal.ofReal (r^3) = ∏ _ : Fin 3, ENNReal.ofReal r := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact ENNReal.ofReal_pow hr.le 3
      _ ≤ ∏ i : Fin 3, ENNReal.ofReal (b i-a i) :=
        Finset.prod_le_prod' fun i _ => ENNReal.ofReal_le_ofReal (hlength i)

/-- Small polynomial Wronskians force one constant ratio on the entire box.
Only the fixed degree enters the constant. The proof integrates on one
regular clipped cube, then extends the polynomial residual by Remez; the
regular cube is never a restriction of the output source. -/
theorem exists_polynomial_ratio_rigidity_constant (D : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (F G : MvPolynomial (Fin 3) ℝ),
      F.totalDegree ≤ D → G.totalDegree ≤ D → 0 < coeffL1 G →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
        |eval z (polynomialWronskian F G i)| ≤ ε) →
      ∃ c : ℝ, |c| ≤ C₀*coeffL1 F/coeffL1 G ∧
        coeffL1 (F-C c*G) ≤ C₀*ε/coeffL1 G := by
  obtain ⟨Cn₀, hCn₀, hnorm₀⟩ := exists_coeffL1_bound_on_unit_cube (n := 3) D
  let Cn := Cn₀+1
  have hCn : 1 ≤ Cn := by dsimp only [Cn]; linarith
  have hCn0 : 0 < Cn := zero_lt_one.trans_le hCn
  have hnorm (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ D)
      (E : ℝ) (hE : 0 ≤ E)
      (hval : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ E) :
      coeffL1 P ≤ Cn*E := (hnorm₀ P hP E hE hval).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [Cn]; linarith) hE)
  let r : ℝ := 1/(12*((D : ℝ)+1)*Cn)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp only [r]
    apply (div_le_one (by positivity)).mpr
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith
  let Kr : ℝ := (32*((D : ℝ)+1)/r^3)^(3*D)
  have hKr : 0 < Kr := by dsimp only [Kr]; positivity
  let Cw := Cn*Kr*(48*Cn^2)
  have hCw : 0 < Cw := by dsimp only [Cw]; positivity
  refine ⟨Cw+2*Cn, by positivity, ?_⟩
  intro F G hF hG hg ε hε hW
  let g := coeffL1 G
  have hg0 : 0 < g := hg
  obtain ⟨x, hxCube, hxLarge⟩ : ∃ x ∈ Icc (0 : Fin 3 → ℝ) 1,
      g/(2*Cn) ≤ |eval x G| := by
    by_contra! hnot
    have hh := hnorm G hG (g/(2*Cn)) (by positivity) (fun z hz => (hnot z hz).le)
    have heq : Cn*(g/(2*Cn)) = g/2 := by field_simp <;> ring
    rw [heq] at hh
    change g ≤ g/2 at hh
    linarith
  let a := fun i => max 0 (x i-r)
  let b := fun i => min 1 (x i+r)
  obtain ⟨hx, hbox, hclose, hvol⟩ := clipped_cube x hxCube hr hr1
  let γ := g/(4*Cn)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hsum (z : Fin 3 → ℝ) (hz : z ∈ Icc a b) : (∑ i, |z i-x i|) ≤ 3*r := by
    calc
      _ ≤ ∑ _ : Fin 3, r := Finset.sum_le_sum fun i _ => hclose z hz i
      _ = _ := by simp <;> ring
  have hvariation : 3*(D : ℝ)*g*r ≤ γ := by
    have hh : 3*(D : ℝ)*r ≤ 1/(4*Cn) := by
      dsimp only [r]
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [hCn0]
    calc
      _ = (3*(D : ℝ)*r)*g := by ring
      _ ≤ (1/(4*Cn))*g := mul_le_mul_of_nonneg_right hh hg0.le
      _ = γ := by dsimp only [γ]; ring
  have hGregular (z : Fin 3 → ℝ) (hz : z ∈ Icc a b) : γ ≤ |eval z G| := by
    have hzCube := hbox hz
    have hdiff := abs_eval_sub_eval_le G z x
      (abs_le_one_of_mem_cube hzCube) (abs_le_one_of_mem_cube hxCube)
    have hd : (G.totalDegree : ℝ) ≤ D := by exact_mod_cast hG
    have hdiff' : |eval z G-eval x G| ≤ γ := calc
      _ ≤ G.totalDegree*g*(∑ i, |z i-x i|) := hdiff
      _ ≤ (D : ℝ)*g*(3*r) := mul_le_mul
        (mul_le_mul_of_nonneg_right hd hg0.le) (hsum z hz)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ ≤ γ := by nlinarith [hvariation]
    have htri := abs_sub_abs_le_abs_sub (eval x G) (eval z G)
    rw [abs_sub_comm] at htri
    have hdouble : g/(2*Cn) = 2*γ := by dsimp only [γ]; field_simp <;> ring
    rw [hdouble] at hxLarge
    linarith
  have hGupper (z : Fin 3 → ℝ) (hz : z ∈ Icc a b) : |eval z G| ≤ g :=
    abs_eval_le_coeffL1 G z (abs_le_one_of_mem_cube (hbox hz))
  let c := eval x F/eval x G
  have hc : |c| ≤ 2*Cn*coeffL1 F/g := by
    have hFx : |eval x F| ≤ coeffL1 F := abs_eval_le_coeffL1 F x
      (abs_le_one_of_mem_cube hxCube)
    dsimp only [c]
    rw [abs_div]
    calc
      _ ≤ coeffL1 F/(g/(2*Cn)) := div_le_div₀ (coeffL1_nonneg F)
        hFx (by positivity) hxLarge
      _ = _ := by field_simp <;> ring
  let Q := F-C c*G
  have hQ : Q.totalDegree ≤ D := by
    refine (totalDegree_sub _ _).trans (max_le hF ?_)
    exact (totalDegree_mul _ _).trans (by simpa using hG)
  have hQlocal (z : Fin 3 → ℝ) (hz : z ∈ Icc a b) :
      |eval z Q| ≤ 3*g*ε/γ^2 := by
    simpa only [Q, c, map_sub, map_mul, eval_C] using
      ratio_rigidity_box F G hx hbox hε hγ hGregular
        (fun z hz => hW z (hbox hz)) hGupper z hz
  have hQglobal := Submission.Lib.K4PolynomialRemezThree.polynomial_remez_fin3 D Q hQ
    (Icc a b) (pow_pos hr 3) (pow_le_one₀ hr.le hr1) (by positivity)
    hbox hvol hQlocal
  have hQnorm := hnorm Q hQ (Kr*(3*g*ε/γ^2)) (by positivity) hQglobal
  have heq : Cn*(Kr*(3*g*ε/γ^2)) = Cw*ε/g := by
    dsimp only [γ, Cw]
    field_simp
    ring
  rw [heq] at hQnorm
  refine ⟨c, hc.trans ?_, hQnorm.trans ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 2*Cn ≤ Cw+2*Cn) (coeffL1_nonneg F)) hg0.le
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : Cw ≤ Cw+2*Cn) hε) hg0.le

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
