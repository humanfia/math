import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1E1

/-!
# Energy inequality, part 2: the main term in a chart (worker CoreB1)
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

/-- The integrand of the main term after integration by parts. -/
noncomputable def mI (P : EllOp A) (K : M → ℝ) (k : ℝ) (u : M → ℝ) (i : A.ι) {N : ℕ}
    (wd : Fin N → Fin 2) (z : R2) : ℝ :=
  (-(A.wt i z * Real.exp (-2 * A.hat i u z) * ∑ j, ∑ l, ca A P i j l z *
      pd (eb j) (dw wd (A.hat i u)) z * pd (eb l) (dw wd (A.hat i u)) z) -
    ∑ j, ∑ l, pd (eb j) (fun y => A.wt i y * Real.exp (-2 * A.hat i u y) * ca A P i j l y) z *
      dw wd (A.hat i u) z * pd (eb l) (dw wd (A.hat i u)) z) +
  A.wt i z * (dw wd (A.hat i u) z * (dw wd (A.hat i (Fx A P K k u)) z -
    Real.exp (-2 * A.hat i u z) * ∑ j, ∑ l, ca A P i j l z *
      pd (eb j) (pd (eb l) (dw wd (A.hat i u))) z))

theorem wt_smooth' (i : A.ι) : ContDiff ℝ ∞ (A.wt i) := by
  rw [wt_eq_wgt]; exact wgt_smooth A (dens_smooth A i)

theorem mI_zero (P : EllOp A) (K : M → ℝ) (k : ℝ) (u : M → ℝ) (i : A.ι) {N : ℕ}
    (wd : Fin N → Fin 2) {z : R2} (hz : z ∉ Kc A i) : mI A P K k u i wd z = 0 := by
  have hc0 : ∀ j l, ∀ y, y ∉ Kc A i →
      A.wt i y * Real.exp (-2 * A.hat i u y) * ca A P i j l y = 0 :=
    fun j l y hy => by rw [wt_zero' A i hy]; ring
  unfold mI
  rw [wt_zero' A i hz]
  have : ∀ j l, pd (eb j) (fun y => A.wt i y * Real.exp (-2 * A.hat i u y) * ca A P i j l y) z
      = 0 := fun j l => pd_zero_of_not_mem (Kc_compact A i).isClosed (hc0 j l) hz _
  simp only [this, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero, add_zero]

theorem mI_integrable (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    {u : M → ℝ} (hu : A.Smooth u) (i : A.ι) {N : ℕ} (wd : Fin N → Fin 2) :
    Integrable (mI A P K k u i wd) := by
  have hT := (A.ch i).open_target
  have hψ : ContDiffOn ℝ ∞ (dw wd (A.hat i u)) (A.ch i).target := dw_contDiffOn hT (hu i) wd
  have hψ1 : ∀ l, ContDiffOn ℝ ∞ (pd (eb l) (dw wd (A.hat i u))) (A.ch i).target :=
    fun l => pd_contDiffOn hT hψ _
  have hG := exp_contDiffOn (hu i)
  have ha : ∀ j l, ContDiffOn ℝ ∞ (ca A P i j l) (A.ch i).target := (coef_ok A P hK i).1
  have hw := (wt_smooth' A i).contDiffOn (s := (A.ch i).target)
  have hcs : ∀ j l, ContDiffOn ℝ ∞
      (fun y => A.wt i y * Real.exp (-2 * A.hat i u y) * ca A P i j l y) (A.ch i).target :=
    fun j l => (hw.mul hG).mul (ha j l)
  have hh : ContDiffOn ℝ ∞ (A.hat i (Fx A P K k u)) (A.ch i).target :=
    Fx_smooth A P hP hK k hu i
  apply integrable_of_on hT (Kc_compact A i) (Kc_sub A i) _ (fun z hz => mI_zero A P K k u i wd hz)
  unfold mI
  refine ContinuousOn.fun_add (ContinuousOn.fun_sub (ContinuousOn.fun_neg ?_) ?_) ?_
  · exact ((hw.mul hG).continuousOn.fun_mul (continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun l _ =>
        (((ha j l).mul (hψ1 j)).mul (hψ1 l)).continuousOn))
  · exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ =>
      (((pd_contDiffOn hT (hcs j l) _).mul hψ).mul (hψ1 l)).continuousOn
  · exact hw.continuousOn.fun_mul (hψ.continuousOn.fun_mul ((dw_contDiffOn hT hh wd).continuousOn.sub
      (hG.continuousOn.fun_mul (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _
        fun l _ => ((ha j l).mul (pd_contDiffOn hT (hψ1 l) _)).continuousOn))))

/-- The integration by parts identity for the main term. -/
theorem main_identity (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    {u : M → ℝ} (hu : A.Smooth u) (i : A.ι) {N : ℕ} (wd : Fin N → Fin 2) :
    ∫ z, A.wt i z * (dw wd (A.hat i u) z * dw wd (A.hat i (Fx A P K k u)) z) =
      ∫ z, mI A P K k u i wd z := by
  have hT := (A.ch i).open_target
  have hψ : ContDiffOn ℝ ∞ (dw wd (A.hat i u)) (A.ch i).target := dw_contDiffOn hT (hu i) wd
  have hψ1 : ∀ l, ContDiffOn ℝ ∞ (pd (eb l) (dw wd (A.hat i u))) (A.ch i).target :=
    fun l => pd_contDiffOn hT hψ _
  have hG := exp_contDiffOn (hu i)
  have ha : ∀ j l, ContDiffOn ℝ ∞ (ca A P i j l) (A.ch i).target := (coef_ok A P hK i).1
  have hw := (wt_smooth' A i).contDiffOn (s := (A.ch i).target)
  have hh : ContDiffOn ℝ ∞ (A.hat i (Fx A P K k u)) (A.ch i).target :=
    Fx_smooth A P hP hK k hu i
  have hint : ∀ h : R2 → ℝ, ContinuousOn h (A.ch i).target → (∀ z, z ∉ Kc A i → h z = 0) →
      Integrable h :=
    fun h hc h0 => integrable_of_on hT (Kc_compact A i) (Kc_sub A i) hc h0
  set ψ := dw wd (A.hat i u) with hψdef
  set G := fun y => Real.exp (-2 * A.hat i u y) with hGdef
  set X1 := fun z => A.wt i z * ψ z * (G z * ∑ j, ∑ l, ca A P i j l z *
    pd (eb j) (pd (eb l) ψ) z) with hX1
  set X2 := fun z => A.wt i z * (ψ z * (dw wd (A.hat i (Fx A P K k u)) z -
    G z * ∑ j, ∑ l, ca A P i j l z * pd (eb j) (pd (eb l) ψ) z)) with hX2
  have iX1 : Integrable X1 := by
    apply hint
    · exact (hw.continuousOn.fun_mul hψ.continuousOn).mul (hG.continuousOn.mul
        (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ =>
          ((ha j l).mul (pd_contDiffOn hT (hψ1 l) _)).continuousOn))
    · intro z hz; simp [X1, wt_zero' A i hz]
  have iX2 : Integrable X2 := by
    apply hint
    · exact hw.continuousOn.fun_mul (hψ.continuousOn.fun_mul ((dw_contDiffOn hT hh wd).continuousOn.sub
        (hG.continuousOn.fun_mul (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _
          fun l _ => ((ha j l).mul (pd_contDiffOn hT (hψ1 l) _)).continuousOn))))
    · intro z hz; simp [X2, wt_zero' A i hz]
  have hibp := ell_ibp hT (Kc_compact A i) (Kc_sub A i) (wt_smooth' A i)
    (fun z hz => wt_zero' A i hz) hG ha hψ
  set Y1 := fun z => (-(A.wt i z * G z * ∑ j, ∑ l, ca A P i j l z * pd (eb j) ψ z *
      pd (eb l) ψ z) -
    ∑ j, ∑ l, pd (eb j) (fun y => A.wt i y * G y * ca A P i j l y) z * ψ z * pd (eb l) ψ z)
    with hY1
  have iY1 : Integrable Y1 := by
    apply hint
    · have hcs : ∀ j l, ContDiffOn ℝ ∞ (fun y => A.wt i y * G y * ca A P i j l y)
          (A.ch i).target := fun j l => (hw.mul hG).mul (ha j l)
      exact ((((hw.mul hG).mul (ContDiffOn.sum fun j _ => ContDiffOn.sum
        fun l _ => ((ha j l).mul (hψ1 j)).mul (hψ1 l)))).neg.sub
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
          ((pd_contDiffOn hT (hcs j l) _).mul hψ).mul (hψ1 l))).continuousOn
    · intro z hz
      have hc0 : ∀ j l, ∀ y, y ∉ Kc A i → A.wt i y * G y * ca A P i j l y = 0 :=
        fun j l y hy => by rw [wt_zero' A i hy]; ring
      simp only [Y1, wt_zero' A i hz, zero_mul, neg_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
      rw [pd_zero_of_not_mem (Kc_compact A i).isClosed (hc0 j l) hz]
      ring
  have e1 : (fun z => A.wt i z * (ψ z * dw wd (A.hat i (Fx A P K k u)) z)) =
      fun z => X1 z + X2 z := by
    funext z; simp only [X1, X2]; ring
  have e2 : (fun z => mI A P K k u i wd z) = fun z => Y1 z + X2 z := by
    funext z; rfl
  rw [e1, e2, MeasureTheory.integral_add iX1 iX2, MeasureTheory.integral_add iY1 iX2]
  congr 1

theorem amgm_eta {a b η : ℝ} (hη : 0 < η) : a * b ≤ η * a ^ 2 + b ^ 2 / (4 * η) := by
  have h : 4 * η * (a * b) ≤ 4 * η ^ 2 * a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (2 * η * a - b)]
  have e : η * a ^ 2 + b ^ 2 / (4 * η) = (4 * η ^ 2 * a ^ 2 + b ^ 2) / (4 * η) := by
    field_simp
    try ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

theorem main_real {X Y ξ0 ξ1 wt m d₀ dens C1 CR η S D₀ T1 T2 T3 : ℝ}
    (hm : 0 < m) (hd₀ : 0 < d₀) (hη : 0 < η) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hwt : wt = X ^ 2 * dens) (hdens : d₀ ≤ dens) (hwtD : wt ≤ D₀) (hwt0 : 0 ≤ wt)
    (hT1 : T1 ≤ -(m * wt * (ξ0 ^ 2 + ξ1 ^ 2)))
    (hT2 : |T2| ≤ 2 * C1 * X * Y * (|ξ0| + |ξ1|))
    (hT3 : |T3| ≤ wt * Y * (CR * (1 + S))) :
    T1 - T2 + T3 ≤ -(m / 2) * wt * (ξ0 ^ 2 + ξ1 ^ 2) +
      (8 * C1 ^ 2 / (m * d₀) + D₀ / (4 * η)) * Y ^ 2 + η * CR ^ 2 * wt * (1 + S) ^ 2 := by
  have hmd : 0 < m * d₀ / 2 := by positivity
  have hAM := amgm2 (m := m * d₀ / 2) (C := 2 * C1) (X := X) (Y := Y) (a := ξ0) (b := ξ1) hmd
  have e1 : (2 * C1) ^ 2 / (m * d₀ / 2) = 8 * C1 ^ 2 / (m * d₀) := by
    field_simp; ring
  rw [e1] at hAM
  have hΛ : 0 ≤ ξ0 ^ 2 + ξ1 ^ 2 := by positivity
  have h2 : m * d₀ / 2 / 2 * X ^ 2 * (ξ0 ^ 2 + ξ1 ^ 2) ≤ m / 4 * wt * (ξ0 ^ 2 + ξ1 ^ 2) := by
    rw [hwt]
    have : X ^ 2 * d₀ ≤ X ^ 2 * dens := mul_le_mul_of_nonneg_left hdens (sq_nonneg _)
    have h3 : m / 4 * (X ^ 2 * dens) * (ξ0 ^ 2 + ξ1 ^ 2) - m * d₀ / 2 / 2 * X ^ 2 *
        (ξ0 ^ 2 + ξ1 ^ 2) = m / 4 * (ξ0 ^ 2 + ξ1 ^ 2) * (X ^ 2 * dens - X ^ 2 * d₀) := by ring
    have h4 : 0 ≤ m / 4 * (ξ0 ^ 2 + ξ1 ^ 2) * (X ^ 2 * dens - X ^ 2 * d₀) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have h5 : wt * Y * (CR * (1 + S)) ≤ η * CR ^ 2 * wt * (1 + S) ^ 2 + D₀ / (4 * η) * Y ^ 2 := by
    have := amgm_eta (a := CR * (1 + S)) (b := Y) hη
    have h6 : wt * (Y * (CR * (1 + S))) ≤ wt * (η * (CR * (1 + S)) ^ 2 + Y ^ 2 / (4 * η)) := by
      rw [mul_comm Y]; exact mul_le_mul_of_nonneg_left this hwt0
    have h7 : wt * (Y ^ 2 / (4 * η)) ≤ D₀ * (Y ^ 2 / (4 * η)) :=
      mul_le_mul_of_nonneg_right hwtD (by positivity)
    have e2 : wt * Y * (CR * (1 + S)) = wt * (Y * (CR * (1 + S))) := by ring
    have e3 : wt * (η * (CR * (1 + S)) ^ 2 + Y ^ 2 / (4 * η)) =
        η * CR ^ 2 * wt * (1 + S) ^ 2 + wt * (Y ^ 2 / (4 * η)) := by ring
    have e4 : D₀ * (Y ^ 2 / (4 * η)) = D₀ / (4 * η) * Y ^ 2 := by ring
    linarith
  have h8 := neg_abs_le T2
  have h9 := le_abs_self T3
  have e5 : (8 * C1 ^ 2 / (m * d₀) + D₀ / (4 * η)) * Y ^ 2 =
      8 * C1 ^ 2 / (m * d₀) * Y ^ 2 + D₀ / (4 * η) * Y ^ 2 := by ring
  have e6 : -(m / 2) * wt * (ξ0 ^ 2 + ξ1 ^ 2) = -(m * wt * (ξ0 ^ 2 + ξ1 ^ 2)) +
      m / 4 * wt * (ξ0 ^ 2 + ξ1 ^ 2) + m / 4 * wt * (ξ0 ^ 2 + ξ1 ^ 2) := by ring
  have h10 : 0 ≤ m / 4 * wt * (ξ0 ^ 2 + ξ1 ^ 2) := by positivity
  have e7 : 2 * C1 * X * Y * (|ξ0| + |ξ1|) = (2 * C1) * X * Y * (|ξ0| + |ξ1|) := by ring
  rw [e5, e6]
  linarith

/-- Pointwise bound for the main integrand, at a point of `Kc`. -/
theorem mI_pt (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    {u : M → ℝ} (hu : A.Smooth u) (i : A.ι) {N : ℕ} (wd : Fin N → Fin 2) {z : R2}
    (hzK : z ∈ Kc A i) {s₀ : ℕ} {L lam d₀ D₀ Bs B CG CR η : ℝ} (hL0 : 0 ≤ L) (hlam : 0 < lam)
    (hd₀ : 0 < d₀) (hBs0 : 0 ≤ Bs) (hB0 : 0 ≤ B) (hCG : 0 ≤ CG) (hCR : 0 ≤ CR) (hη : 0 < η)
    (hlow : ∀ j ≤ s₀, nD j (A.hat i u) z ≤ L) (hs1 : 1 ≤ s₀)
    (hell : ∀ i, ∀ z ∈ Kc A i, ∀ ξ : Fin 2 → ℝ,
      lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ ∑ j, ∑ l, P.a i z j l * ξ j * ξ l)
    (hdl : d₀ ≤ A.dens i z) (hD0 : |A.dens i z| ≤ D₀) (hD1 : nD 1 (A.dens i) z ≤ D₀)
    (hBs : nD 1 (sh A i) z ≤ Bs) (hcb : CoefBd (ca A P i) (cb A P i) (A.hat i K) z 1 B)
    (hG1 : nD 1 (fun y => Real.exp (-2 * A.hat i u y)) z ≤ CG)
    (hR : |dw wd (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i u)) z -
      Real.exp (-2 * A.hat i u z) * ∑ j, ∑ l, ca A P i j l z *
        pd (eb j) (pd (eb l) (dw wd (A.hat i u))) z| ≤ CR * (1 + Sd (N + 1) (A.hat i u) z)) :
    mI A P K k u i wd z ≤
      -(Real.exp (-2 * L) * lam / 2) * A.wt i z *
        (pd (eb 0) (dw wd (A.hat i u)) z ^ 2 + pd (eb 1) (dw wd (A.hat i u)) z ^ 2) +
      (8 * (2 * Bs * (D₀ * (Real.exp (2 * L) * B)) + (D₀ * (Real.exp (2 * L) * B + CG * B) +
        D₀ * (Real.exp (2 * L) * B))) ^ 2 / (Real.exp (-2 * L) * lam * d₀) + D₀ / (4 * η)) *
        dw wd (A.hat i u) z ^ 2 +
      η * CR ^ 2 * A.wt i z * (1 + Sd (N + 1) (A.hat i u) z) ^ 2 := by
  have hzT := Kc_sub A i hzK
  have hT := (A.ch i).open_target
  have hn := hT.mem_nhds hzT
  set E := Real.exp (2 * L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hD00 : 0 ≤ D₀ := (abs_nonneg _).trans hD0
  have hdpos : 0 ≤ A.dens i z := hd₀.le.trans hdl
  set ψ := dw wd (A.hat i u) with hψdef
  set G := fun y => Real.exp (-2 * A.hat i u y) with hGdef
  have hu0 : |A.hat i u z| ≤ L := by
    have := hlow 0 (Nat.zero_le _); rwa [nD_zero] at this
  have hGpos : 0 < G z := Real.exp_pos _
  have hGz' : G z ≤ E := Real.exp_le_exp.2 (by have := neg_abs_le (A.hat i u z); linarith)
  have ha0 : ∀ j l, |ca A P i j l z| ≤ B := fun j l => by
    have := (hcb 0 (by norm_num)).1 j l; rwa [nD_zero] at this
  have ha1 : ∀ j l, nD 1 (ca A P i j l) z ≤ B := fun j l => (hcb 1 le_rfl).1 j l
  have hok := coef_ok A P hK i
  have hGs : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * A.hat i u y)) (A.ch i).target :=
    exp_contDiffOn (hu i)
  -- T1
  have hT1 := l2_T1 A P hlam hell i hzK (A.dens i) hdpos (A.hat i u) ψ hu0
  have hwt : A.wt i z = |sh A i z| ^ 2 * A.dens i z := by rw [wt_eq' A hzT, sq_abs]
  have hT1' : -(A.wt i z * G z * ∑ j, ∑ l, ca A P i j l z * pd (eb j) ψ z * pd (eb l) ψ z) ≤
      -(Real.exp (-2 * L) * lam * A.wt i z * (pd (eb 0) ψ z ^ 2 + pd (eb 1) ψ z ^ 2)) := by
    rw [wt_eq_wgt] at *
    have e : Real.exp (-2 * L) * lam * wgt A i (A.dens i) z *
        (pd (eb 0) ψ z ^ 2 + pd (eb 1) ψ z ^ 2) = Real.exp (-2 * L) * lam * A.dens i z *
        |sh A i z| ^ 2 * (pd (eb 0) ψ z ^ 2 + pd (eb 1) ψ z ^ 2) := by
      rw [wgt_eq A _ hzT, sq_abs]; ring
    rw [e]; exact hT1
  -- T2
  have hpdc : ∀ j l, |pd (eb j) (fun y => A.wt i y * G y * ca A P i j l y) z| ≤
      |sh A i z| * (2 * Bs * (D₀ * (E * B)) + (D₀ * (E * B + CG * B) + D₀ * (E * B))) := by
    intro j l
    have e : (fun y => A.wt i y * G y * ca A P i j l y) =
        fun y => wgt A i (A.dens i) y * (G y * ca A P i j l y) := by
      funext y; rw [wt_eq_wgt]; ring
    rw [e]
    have hV : ContDiffOn ℝ ∞ (fun y => G y * ca A P i j l y) (A.ch i).target := hGs.mul (hok.1 j l)
    apply cut_bound A i (dens_smooth A i) hV hzK j hBs _ _ hBs0 (by positivity)
    · rw [abs_mul, abs_mul, abs_of_pos hGpos]
      have := mul_le_mul hGz' (ha0 j l) (abs_nonneg _) hE0.le
      exact mul_le_mul hD0 this (by positivity) hD00
    · refine (nD1_mul_le hT (dens_smooth A i) hV hzT).trans ?_
      have hV1 : nD 1 (fun y => G y * ca A P i j l y) z ≤ E * B + CG * B := by
        refine (nD1_mul_le hT hGs (hok.1 j l) hzT).trans ?_
        have hG0 : nD 0 G z ≤ E := by rw [nD_zero, abs_of_pos hGpos]; exact hGz'
        have ha0' : nD 0 (ca A P i j l) z ≤ B := by rw [nD_zero]; exact ha0 j l
        have h1 := mul_le_mul hG0 (ha1 j l) (nD_nonneg _ _ _) hE0.le
        have h2 := mul_le_mul hG1 ha0' (nD_nonneg _ _ _) hCG
        linarith
      have hV0 : nD 0 (fun y => G y * ca A P i j l y) z ≤ E * B := by
        rw [nD_zero, abs_mul, abs_of_pos hGpos]
        exact mul_le_mul hGz' (ha0 j l) (abs_nonneg _) hE0.le
      have hd0' : nD 0 (A.dens i) z ≤ D₀ := by rw [nD_zero]; exact hD0
      have h1 := mul_le_mul hd0' hV1 (nD_nonneg _ _ _) hD00
      have h2 := mul_le_mul hD1 hV0 (nD_nonneg _ _ _) hD00
      linarith
  have hT2 := sum2_bound (dz := ψ z) (ξ := fun l => pd (eb l) ψ z) hpdc
  -- T3
  have hhat : A.hat i (Fx A P K k u) =ᶠ[𝓝 z] Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i u) := by
    filter_upwards [hn] with y hy
    exact Fx_chart A P hP K k hu i hy
  have hR' : |dw wd (A.hat i (Fx A P K k u)) z - G z * ∑ j, ∑ l, ca A P i j l z *
      pd (eb j) (pd (eb l) ψ) z| ≤ CR * (1 + Sd (N + 1) (A.hat i u) z) := by
    rw [dw_congr hhat]; exact hR
  have hwt0 : 0 ≤ A.wt i z := wt_nonneg' A i z
  have hT3 : |A.wt i z * (ψ z * (dw wd (A.hat i (Fx A P K k u)) z - G z * ∑ j, ∑ l,
      ca A P i j l z * pd (eb j) (pd (eb l) ψ) z))| ≤
      A.wt i z * |ψ z| * (CR * (1 + Sd (N + 1) (A.hat i u) z)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hwt0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' (abs_nonneg _)) hwt0
  have hwtD : A.wt i z ≤ D₀ := by
    rw [hwt]
    have h1 : |sh A i z| ^ 2 ≤ 1 := by
      have := sh_abs_le_one A i z
      nlinarith [abs_nonneg (sh A i z)]
    have h2 : A.dens i z ≤ D₀ := (le_abs_self _).trans hD0
    nlinarith [sq_nonneg (sh A i z)]
  have key := main_real (X := |sh A i z|) (Y := |ψ z|) (ξ0 := pd (eb 0) ψ z) (ξ1 := pd (eb 1) ψ z)
    (wt := A.wt i z) (dens := A.dens i z) (m := Real.exp (-2 * L) * lam) (d₀ := d₀)
    (η := η) (S := Sd (N + 1) (A.hat i u) z) (D₀ := D₀) (CR := CR)
    (C1 := 2 * Bs * (D₀ * (E * B)) + (D₀ * (E * B + CG * B) + D₀ * (E * B)))
    (mul_pos (Real.exp_pos _) hlam) hd₀ hη (abs_nonneg _) (abs_nonneg _) hwt hdl hwtD hwt0
    hT1' hT2 hT3
  rw [sq_abs] at key
  unfold mI
  convert key using 2

theorem dens_lower : ∃ d₀ > 0, ∀ i, ∀ z ∈ Kc A i, d₀ ≤ A.dens i z := by
  have per : ∀ i, ∃ d > 0, ∀ z ∈ Kc A i, d ≤ A.dens i z := by
    intro i
    rcases (Kc A i).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by simp [he] at hz⟩
    have hc : ContinuousOn (A.dens i) (Kc A i) :=
      (dens_smooth A i).continuousOn.mono (Kc_sub A i)
    obtain ⟨z₀, hz₀, hmin⟩ := (Kc_compact A i).exists_isMinOn hne hc
    exact ⟨A.dens i z₀, dens_pos A i z₀ (Kc_sub A i hz₀), fun z hz => hmin hz⟩
  choose d hd hl using per
  have hsum : 0 ≤ ∑ i, 1 / d i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hd i)).le
  have hpos : 0 < 1 + ∑ i, 1 / d i := by linarith
  refine ⟨1 / (1 + ∑ i, 1 / d i), one_div_pos.2 hpos, fun i z hz => le_trans ?_ (hl i z hz)⟩
  have h' := hd i
  have : 1 / d i ≤ ∑ i, 1 / d i := Finset.single_le_sum (f := fun i => 1 / d i)
    (fun i _ => (one_div_pos.2 (hd i)).le) (Finset.mem_univ i)
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ h'] at this
  nlinarith

theorem hs2_succ_eq {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (N : ℕ) :
    hs2 (N + 1) g z = ∑ wd : Fin N → Fin 2,
      (pd (eb 0) (dw wd g) z ^ 2 + pd (eb 1) (dw wd g) z ^ 2) := by
  rw [hs2_succ hg]
  refine Finset.sum_congr rfl fun wd _ => ?_
  simp [Fin.sum_univ_two]

/-- Summation of the pointwise bounds over orders and words. -/
theorem main_sum_pt {n : ℕ} {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z)
    {F : ∀ N : ℕ, (Fin N → Fin 2) → ℝ} {wt m A₁ c η CR : ℝ} (hwt : 0 ≤ wt) (hm : 0 < m)
    (hη : 0 < η) (hc : 0 ≤ c)
    (hF : ∀ N ≤ n, ∀ wd : Fin N → Fin 2, F N wd ≤
      -(m / 2) * wt * (pd (eb 0) (dw wd g) z ^ 2 + pd (eb 1) (dw wd g) z ^ 2) +
        A₁ * dw wd g z ^ 2 +
        η * CR ^ 2 * wt * (c * (1 + ∑ j ∈ Finset.range (n + 1 + 1), hs2 j g z)))
    (hθ : 2 ^ (n + 1) * η * CR ^ 2 * c ≤ m / 4) :
    ∑ N ∈ Finset.range (n + 1), ∑ wd : Fin N → Fin 2, F N wd ≤
      -(m / 4) * wt * ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) g z +
        A₁ * ∑ N ∈ Finset.range (n + 1), hs2 N g z +
        (2 ^ (n + 1) * η * CR ^ 2 * c) * wt * (1 + ∑ j ∈ Finset.range (n + 1), hs2 j g z) := by
  set Q := 1 + ∑ j ∈ Finset.range (n + 1 + 1), hs2 j g z with hQ
  set θ := 2 ^ (n + 1) * η * CR ^ 2 * c with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  -- sum over words for fixed N
  have hN : ∀ N ∈ Finset.range (n + 1), ∑ wd : Fin N → Fin 2, F N wd ≤
      -(m / 2) * wt * hs2 (N + 1) g z + A₁ * hs2 N g z + 2 ^ N * (η * CR ^ 2 * wt * (c * Q)) := by
    intro N hN'
    have hNn : N ≤ n := by simp at hN'; omega
    calc ∑ wd : Fin N → Fin 2, F N wd
        ≤ ∑ wd : Fin N → Fin 2, (-(m / 2) * wt * (pd (eb 0) (dw wd g) z ^ 2 +
          pd (eb 1) (dw wd g) z ^ 2) + A₁ * dw wd g z ^ 2 + η * CR ^ 2 * wt * (c * Q)) :=
          Finset.sum_le_sum fun wd _ => hF N hNn wd
      _ = -(m / 2) * wt * hs2 (N + 1) g z + A₁ * hs2 N g z +
          2 ^ N * (η * CR ^ 2 * wt * (c * Q)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hs2_succ_eq hg, hs2_eq_dw]
          simp
  have hS : ∑ N ∈ Finset.range (n + 1), ∑ wd : Fin N → Fin 2, F N wd ≤
      -(m / 2) * wt * ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) g z +
        A₁ * ∑ N ∈ Finset.range (n + 1), hs2 N g z +
        (∑ N ∈ Finset.range (n + 1), (2 : ℝ) ^ N) * (η * CR ^ 2 * wt * (c * Q)) := by
    refine (Finset.sum_le_sum hN).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul]
  have hgeom : (∑ N ∈ Finset.range (n + 1), (2 : ℝ) ^ N) ≤ 2 ^ (n + 1) := by
    have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) (n + 1)
    rw [this]
    have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    norm_num
  have hQ0 : 0 ≤ Q := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n + 1 + 1)) => hs2_nonneg j g z
    linarith
  have hstuff : 0 ≤ η * CR ^ 2 * wt * (c * Q) := by positivity
  have h1 : (∑ N ∈ Finset.range (n + 1), (2 : ℝ) ^ N) * (η * CR ^ 2 * wt * (c * Q)) ≤
      θ * wt * Q := by
    calc (∑ N ∈ Finset.range (n + 1), (2 : ℝ) ^ N) * (η * CR ^ 2 * wt * (c * Q))
        ≤ 2 ^ (n + 1) * (η * CR ^ 2 * wt * (c * Q)) := mul_le_mul_of_nonneg_right hgeom hstuff
      _ = θ * wt * Q := by rw [hθdef]; ring
  have hQsplit : Q = (1 + ∑ j ∈ Finset.range (n + 1), hs2 j g z) + hs2 (n + 1) g z := by
    rw [hQ, Finset.sum_range_succ]; ring
  have hlast : hs2 (n + 1) g z ≤ ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) g z :=
    Finset.single_le_sum (f := fun N => hs2 (N + 1) g z) (fun N _ => hs2_nonneg _ _ _)
      (Finset.mem_range.2 (Nat.lt_succ_self n))
  have h2 : θ * wt * hs2 (n + 1) g z ≤ m / 4 * wt * ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) g z := by
    have h3 : θ * wt ≤ m / 4 * wt := mul_le_mul_of_nonneg_right hθ hwt
    calc θ * wt * hs2 (n + 1) g z ≤ m / 4 * wt * hs2 (n + 1) g z :=
          mul_le_mul_of_nonneg_right h3 (hs2_nonneg _ _ _)
      _ ≤ m / 4 * wt * ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) g z :=
          mul_le_mul_of_nonneg_left hlast (by positivity)
  have e1 : θ * wt * Q = θ * wt * (1 + ∑ j ∈ Finset.range (n + 1), hs2 j g z) +
      θ * wt * hs2 (n + 1) g z := by rw [hQsplit]; ring
  have e2 : -(m / 2) * wt * ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) g z =
      -(m / 4) * wt * ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) g z -
      m / 4 * wt * ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) g z := by ring
  linarith

theorem ind_sum_integrable (i : A.ι) {g : R2 → ℝ} (hg : ContDiffOn ℝ ∞ g (A.ch i).target)
    (n : ℕ) :
    Integrable (fun z => (Kc A i).indicator
      (fun z => ∑ N ∈ Finset.range (n + 1), hs2 N g z) z) := by
  apply IntegrableOn.integrable_indicator _ (Kc_compact A i).isClosed.measurableSet
  exact ContinuousOn.integrableOn_compact (Kc_compact A i)
    ((continuousOn_finsetSum _ fun N _ =>
      hs2_continuousOn (A.ch i).open_target hg N).mono (Kc_sub A i))

theorem wt_sum_integrable {g : R2 → ℝ} (i : A.ι) (hg : ContDiffOn ℝ ∞ g (A.ch i).target)
    (S : Finset ℕ) (f : ℕ → ℕ) (c : ℝ) :
    Integrable (fun z => A.wt i z * (c + ∑ N ∈ S, hs2 (f N) g z)) := by
  apply integrable_of_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
  · exact (wt_cont A i).continuousOn.fun_mul (continuousOn_const.add (continuousOn_finsetSum _
      fun N _ => hs2_continuousOn (A.ch i).open_target hg (f N)))
  · intro z hz; rw [wt_zero' A i hz, zero_mul]

/-- The pointwise bound for the summed main integrand. -/
theorem main_chart_pt (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    {n s₀ : ℕ} (hs1 : 1 ≤ s₀) {L B Bs D₀ d₀ lam CG CR η c A₁ θ : ℝ}
    (hL0 : 0 ≤ L) (hB0 : 0 ≤ B) (hBs0 : 0 ≤ Bs) (hD00 : 0 ≤ D₀) (hd₀ : 0 < d₀) (hlam : 0 < lam)
    (hCG : 0 ≤ CG) (hCR0 : 0 ≤ CR) (hη0 : 0 < η) (hc0 : 0 < c)
    (hc : c = 2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1))
    (hA₁ : A₁ = 8 * (2 * Bs * (D₀ * (Real.exp (2 * L) * B)) + (D₀ * (Real.exp (2 * L) * B +
      CG * (1 + (s₀ + 1) * L) * B) + D₀ * (Real.exp (2 * L) * B))) ^ 2 /
      (Real.exp (-2 * L) * lam * d₀) + D₀ / (4 * η))
    (hθ : θ = 2 ^ (n + 1) * η * CR ^ 2 * c) (hθm : θ ≤ Real.exp (-2 * L) * lam / 4)
    (hB : ∀ i, ∀ z ∈ Kc A i, CoefBd (ca A P i) (cb A P i) (A.hat i K) z (n + 1) B)
    (hBs : ∀ i, ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (sh A i) z ≤ Bs)
    (hD0 : ∀ i, ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (A.dens i) z ≤ D₀)
    (hdl : ∀ i, ∀ z ∈ Kc A i, d₀ ≤ A.dens i z)
    (hell : ∀ i, ∀ z ∈ Kc A i, ∀ ξ : Fin 2 → ℝ,
      lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ ∑ j, ∑ l, P.a i z j l * ξ j * ξ l)
    (hG : ∀ (T : Set R2), IsOpen T → ∀ (u : R2 → ℝ), ContDiffOn ℝ ∞ u T →
      ∀ z ∈ T, (∀ j ≤ s₀, nD j u z ≤ L) →
      ∀ i ≤ 1, nD i (fun y => Real.exp (-2 * u y)) z ≤ CG * (1 + Sd i u z))
    (hRN : ∀ N ≤ n, ∀ (T : Set R2), IsOpen T → ∀ a b Kf, CoefOK T a b Kf →
      ∀ u, ContDiffOn ℝ ∞ u T → ∀ z ∈ T, CoefBd a b Kf z N B → (∀ j ≤ s₀, nD j u z ≤ L) →
      ∀ wd : Fin N → Fin 2,
      |dw wd (Ff k a b Kf u) z -
        Real.exp (-2 * u z) * ∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) (dw wd u)) z| ≤
        CR * (1 + Sd (N + 1) u z))
    {u : M → ℝ} (hu : A.Smooth u) (i : A.ι) (hlowu : ∀ z ∈ Kc A i, ∀ j ≤ s₀, nD j (A.hat i u) z ≤ L)
    (z : R2) :
    ∑ N ∈ Finset.range (n + 1), ∑ wd : Fin N → Fin 2, mI A P K k u i wd z ≤
      -(Real.exp (-2 * L) * lam / 4) * (A.wt i z *
        (0 + ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) (A.hat i u) z)) +
      A₁ * (Kc A i).indicator (fun z => ∑ N ∈ Finset.range (n + 1), hs2 N (A.hat i u) z) z +
      θ * (A.wt i z * (1 + ∑ j ∈ Finset.range (n + 1), hs2 (id j) (A.hat i u) z)) := by
  have hT := (A.ch i).open_target
  have huT : ContDiffOn ℝ ∞ (A.hat i u) (A.ch i).target := hu i
  by_cases hzK : z ∈ Kc A i
  swap
  · rw [Finset.sum_eq_zero fun N _ => Finset.sum_eq_zero fun wd _ => mI_zero A P K k u i wd hzK,
      wt_zero' A i hzK, Set.indicator_of_notMem hzK]
    simp
  have hzT := Kc_sub A i hzK
  rw [Set.indicator_of_mem hzK]
  have hlow := hlowu z hzK
  have hgz : ContDiffAt ℝ ∞ (A.hat i u) z := huT.contDiffAt (hT.mem_nhds hzT)
  have hdens := hD0 i z hzK
  have hG1 : nD 1 (fun y => Real.exp (-2 * A.hat i u y)) z ≤ CG * (1 + (s₀ + 1) * L) := by
    refine (hG _ hT _ huT z hzT hlow 1 le_rfl).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCG
    have := Sd_le_of_low (s := s₀) (N := 1) hs1 (A.hat i u) z hlow
    linarith only [this]
  have hS := one_add_Sd_sq_le (n + 1) (A.hat i u) z
  have hm0 : 0 < Real.exp (-2 * L) * lam := mul_pos (Real.exp_pos _) hlam
  have key := main_sum_pt (n := n) (g := A.hat i u) (z := z) hgz
    (F := fun N wd => mI A P K k u i wd z) (wt := A.wt i z) (m := Real.exp (-2 * L) * lam)
    (A₁ := A₁) (c := c) (η := η) (CR := CR) (wt_nonneg' A i z) hm0 hη0 hc0.le ?_
    (by rw [← hθ]; exact hθm)
  · rw [← hθ] at key
    have e3 : (0 : ℝ) + ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) (A.hat i u) z =
        ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) (A.hat i u) z := zero_add _
    rw [e3]
    have e4 : ∑ j ∈ Finset.range (n + 1), hs2 (id j) (A.hat i u) z =
        ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i u) z := rfl
    rw [e4]
    refine key.trans (le_of_eq ?_)
    ring
  intro N hN wd
  have hR'' := hRN N hN _ hT _ _ _ (coef_ok A P hK i) _ huT z hzT
    (fun i' hi' => hB i z hzK i' (by omega)) hlow wd
  have hpt := mI_pt A P hP hK k hu i wd hzK (s₀ := s₀) (L := L) (lam := lam) (d₀ := d₀)
    (D₀ := D₀) (Bs := Bs) (B := B) (CG := CG * (1 + (s₀ + 1) * L)) (CR := CR) (η := η) hL0 hlam
    hd₀ hBs0 hB0 (by positivity) hCR0 hη0 hlow hs1 hell (hdl i z hzK)
    (by have := hdens 0 (by norm_num); rwa [nD_zero] at this) (hdens 1 le_rfl)
    (hBs i z hzK 1 le_rfl) (fun i' hi' => hB i z hzK i' (by omega)) hG1 hR''
  rw [← hA₁] at hpt
  refine hpt.trans ?_
  have hSN : (1 + Sd (N + 1) (A.hat i u) z) ^ 2 ≤ (1 + Sd (n + 1) (A.hat i u) z) ^ 2 := by
    have h1 := Sd_mono (show N + 1 ≤ n + 1 by omega) (A.hat i u) z
    have h0 := Sd_nonneg (N + 1) (A.hat i u) z
    nlinarith only [h1, h0]
  have hcQ : (1 + Sd (N + 1) (A.hat i u) z) ^ 2 ≤
      c * (1 + ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i u) z) := by
    refine hSN.trans (hS.trans (le_of_eq ?_))
    rw [hc]; push_cast; ring
  have hw0 := wt_nonneg' A i z
  have h5 : η * CR ^ 2 * A.wt i z * (1 + Sd (N + 1) (A.hat i u) z) ^ 2 ≤
      η * CR ^ 2 * A.wt i z * (c * (1 + ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i u) z)) :=
    mul_le_mul_of_nonneg_left hcQ (by positivity)
  linarith only [h5]

set_option maxHeartbeats 800000 in
theorem main_chart (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    (n s₀ m₀ : ℕ) (hs : s₀ + 2 ≤ m₀) (hn : n + 1 ≤ 2 * s₀) (hs1 : 1 ≤ s₀) (R : ℝ) :
    ∃ m > 0, ∃ A₁ A₃ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₃ ∧ ∀ u : M → ℝ, A.Smooth u → A.energy m₀ u ≤ R →
      ∀ i, ∑ N ∈ Finset.range (n + 1), ∑ wd : Fin N → Fin 2,
        ∫ z, A.wt i z * (dw wd (A.hat i u) z * dw wd (A.hat i (Fx A P K k u)) z) ≤
      -(m / 4) * (∫ z, A.wt i z * (0 + ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) (A.hat i u) z)) +
        A₁ * (∫ z, (Kc A i).indicator
          (fun z => ∑ N ∈ Finset.range (n + 1), hs2 N (A.hat i u) z) z) +
        A₃ * ∫ z, A.wt i z * (1 + ∑ j ∈ Finset.range (n + 1), hs2 (id j) (A.hat i u) z) := by
  obtain ⟨L, hL0, hL⟩ := low_bound A s₀ m₀ hs R
  obtain ⟨B, hB0, hB⟩ := coef_bound A P hK (n + 1)
  obtain ⟨Bs, hBs0, hBs⟩ := fin_bound (fun i B => ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (sh A i) z ≤ B)
    (fun i B B' hBB h z hz m hm => (h z hz m hm).trans hBB)
    (fun i => by
      obtain ⟨B, _, h⟩ := bound_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
        (sh_smooth A i) 1
      exact ⟨B, h⟩)
  obtain ⟨D₀, hD00, hD0⟩ := fin_bound (fun i B => ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (A.dens i) z ≤ B)
    (fun i B B' hBB h z hz m hm => (h z hz m hm).trans hBB)
    (fun i => by
      obtain ⟨B, _, h⟩ := bound_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
        (dens_smooth A i) 1
      exact ⟨B, h⟩)
  obtain ⟨d₀, hd₀, hdl⟩ := dens_lower A
  obtain ⟨lam, hlam, hell⟩ := ellip A P
  obtain ⟨CG, hCG, hG⟩ := exp_tame s₀ hL0 1 (by omega)
  have hRb : ∀ N : Fin (n + 1), ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Set R2), IsOpen T → ∀ a b Kf,
      CoefOK T a b Kf → ∀ u, ContDiffOn ℝ ∞ u T → ∀ z ∈ T, CoefBd a b Kf z N B →
      (∀ j ≤ s₀, nD j u z ≤ L) → ∀ wd : Fin N → Fin 2,
      |dw wd (Ff k a b Kf u) z -
        Real.exp (-2 * u z) * ∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) (dw wd u)) z| ≤
        C * (1 + Sd (N + 1) u z) :=
    fun N => R_bound s₀ hL0 hB0 k N (by have := N.isLt; omega)
  choose CRf hCRf hRf using hRb
  set CR := ∑ N : Fin (n + 1), CRf N with hCR
  have hCR0 : 0 ≤ CR := Finset.sum_nonneg fun N _ => hCRf N
  have hRN : ∀ N ≤ n, ∀ (T : Set R2), IsOpen T → ∀ a b Kf, CoefOK T a b Kf →
      ∀ u, ContDiffOn ℝ ∞ u T → ∀ z ∈ T, CoefBd a b Kf z N B → (∀ j ≤ s₀, nD j u z ≤ L) →
      ∀ wd : Fin N → Fin 2,
      |dw wd (Ff k a b Kf u) z -
        Real.exp (-2 * u z) * ∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) (dw wd u)) z| ≤
        CR * (1 + Sd (N + 1) u z) := by
    intro N hN T hT a b Kf hok u hu z hz hcb hlow wd
    have hNfin : N < n + 1 := by omega
    refine (hRf (⟨N, hNfin⟩ : Fin (n + 1)) T hT a b Kf hok u hu z hz hcb hlow wd).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by have := Sd_nonneg (N + 1) u z; linarith)
    exact Finset.single_le_sum (f := fun N => CRf N) (fun N _ => hCRf N)
      (Finset.mem_univ (⟨N, hNfin⟩ : Fin (n + 1)))
  set m := Real.exp (-2 * L) * lam with hm
  have hm0 : 0 < m := mul_pos (Real.exp_pos _) hlam
  set c := 2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1) with hc
  have hc0 : 0 < c := by positivity
  set η := m / (4 * 2 ^ (n + 1) * (CR ^ 2 + 1) * c) with hη
  have hη0 : 0 < η := by positivity
  set A₁ := 8 * (2 * Bs * (D₀ * (Real.exp (2 * L) * B)) + (D₀ * (Real.exp (2 * L) * B +
      CG * (1 + (s₀ + 1) * L) * B) + D₀ * (Real.exp (2 * L) * B))) ^ 2 /
      (Real.exp (-2 * L) * lam * d₀) + D₀ / (4 * η) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  set θ := 2 ^ (n + 1) * η * CR ^ 2 * c with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθm : θ ≤ m / 4 := by
    rw [hθ, hη]
    have h2 : (0 : ℝ) < 4 * 2 ^ (n + 1) * (CR ^ 2 + 1) * c := by positivity
    rw [show 2 ^ (n + 1) * (m / (4 * 2 ^ (n + 1) * (CR ^ 2 + 1) * c)) * CR ^ 2 * c =
      m / 4 * (CR ^ 2 / (CR ^ 2 + 1)) by field_simp]
    have h3 : CR ^ 2 / (CR ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc m / 4 * (CR ^ 2 / (CR ^ 2 + 1)) ≤ m / 4 * 1 := by gcongr
      _ = m / 4 := mul_one _
  refine ⟨m, hm0, A₁, θ, hA₁0, hθ0, ?_⟩
  intro u hu hR i
  have huT : ContDiffOn ℝ ∞ (A.hat i u) (A.ch i).target := hu i
  -- rewrite as one integral
  have e1 : ∑ N ∈ Finset.range (n + 1), ∑ wd : Fin N → Fin 2,
      ∫ z, A.wt i z * (dw wd (A.hat i u) z * dw wd (A.hat i (Fx A P K k u)) z) =
      ∫ z, ∑ N ∈ Finset.range (n + 1), ∑ wd : Fin N → Fin 2, mI A P K k u i wd z := by
    rw [integral_finsetSum _ fun N _ => integrable_finsetSum _ fun wd _ =>
      mI_integrable A P hP hK k hu i wd]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [integral_finsetSum _ fun wd _ => mI_integrable A P hP hK k hu i wd]
    exact Finset.sum_congr rfl fun wd _ => main_identity A P hP hK k hu i wd
  rw [e1]
  have i1 := wt_sum_integrable A i huT (Finset.range (n + 1)) (fun N => N + 1) 0
  have i2 := ind_sum_integrable A i huT n
  have i3 := wt_sum_integrable A i huT (Finset.range (n + 1)) id 1
  have j1 : Integrable (fun z => -(m / 4) *
      (A.wt i z * (0 + ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) (A.hat i u) z))) :=
    i1.const_mul _
  have j2 : Integrable (fun z => A₁ * (Kc A i).indicator
      (fun z => ∑ N ∈ Finset.range (n + 1), hs2 N (A.hat i u) z) z) := i2.const_mul _
  have j3 : Integrable (fun z => θ *
      (A.wt i z * (1 + ∑ j ∈ Finset.range (n + 1), hs2 (id j) (A.hat i u) z))) :=
    i3.const_mul _
  have j12 : Integrable (fun z => -(m / 4) *
      (A.wt i z * (0 + ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) (A.hat i u) z)) +
      A₁ * (Kc A i).indicator
        (fun z => ∑ N ∈ Finset.range (n + 1), hs2 N (A.hat i u) z) z) := j1.add j2
  have e2 : -(m / 4) * (∫ z, A.wt i z * (0 + ∑ N ∈ Finset.range (n + 1),
      hs2 (N + 1) (A.hat i u) z)) +
      A₁ * (∫ z, (Kc A i).indicator (fun z => ∑ N ∈ Finset.range (n + 1),
        hs2 N (A.hat i u) z) z) +
      θ * ∫ z, A.wt i z * (1 + ∑ j ∈ Finset.range (n + 1), hs2 (id j) (A.hat i u) z) =
      ∫ z, (-(m / 4) * (A.wt i z * (0 + ∑ N ∈ Finset.range (n + 1), hs2 (N + 1) (A.hat i u) z)) +
        A₁ * (Kc A i).indicator (fun z => ∑ N ∈ Finset.range (n + 1), hs2 N (A.hat i u) z) z +
        θ * (A.wt i z * (1 + ∑ j ∈ Finset.range (n + 1), hs2 (id j) (A.hat i u) z))) := by
    rw [MeasureTheory.integral_add j12 j3, MeasureTheory.integral_add j1 j2, integral_const_mul,
      integral_const_mul, integral_const_mul]
  rw [e2]
  refine MeasureTheory.integral_mono (integrable_finsetSum _ fun N _ =>
    integrable_finsetSum _ fun wd _ => mI_integrable A P hP hK k hu i wd)
    ((j12.add j3)) fun z => ?_
  exact main_chart_pt A P hP hK k hs1 hL0 hB0 hBs0 hD00 hd₀ hlam hCG hCR0 hη0 hc0 hc hA₁ hθ hθm
    hB hBs hD0 hdl hell hG hRN hu i (fun z hz => hL u hu hR i z hz) z

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
