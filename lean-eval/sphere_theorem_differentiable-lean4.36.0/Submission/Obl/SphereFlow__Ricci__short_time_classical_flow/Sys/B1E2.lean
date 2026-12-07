import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1E1

/-!
# Energy inequality, part 2: the main term in a chart (layer B1E)

Vector and `d`-dimensional port of o071's `An/CoreB1E2.lean`. For a tuple `V` of smooth functions,
a component `α`, a chart `i` and a word `wd`, write `ψ = D^wd V̂_α` (in chart `i`) and
`a c e = Aco (P.a i) V̂ c e` (the principal coefficient evaluated along `V̂`).

* `mI`: the integrand of `∫ wt ψ D^wd (P V)_α` after integrating the principal part by parts
  (`main_identity`, from `B1.ell_ibp`);
* `mI_pt`: its pointwise upper bound
  `-(λ/2) wt |∇ψ|² + A₁ ψ² + η CR² wt (1 + S)²` from ellipticity, a bound on the derivatives of
  `wt · a` (`B1.cut_bound`) and the remainder bound (`B1.R_bound_chart`);
* `main_sum_pt`, `main_chart_pt`: summation over the words of length `≤ n`;
* `main_chart`: the integrated chart estimate, with constants depending only on the low-order
  bound `∑ β, energy m₀ (V β) ≤ R` (`s₀ + d ≤ m₀`, `n + 1 ≤ 2 s₀`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1E

open B1

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

/-- The integrand of the main term after integration by parts. -/
noncomputable def mI (P : QOp A N) (V : Fin N → M → ℝ) (i : A.ι) (α : Fin N) {k : ℕ}
    (wd : Fin k → Fin d) (z : Rn d) : ℝ :=
  (-(A.wt i z * ∑ c, ∑ e, Aco (P.a i) (fun β => A.hat i (V β)) c e z *
      pd (eb c) (dw wd (A.hat i (V α))) z * pd (eb e) (dw wd (A.hat i (V α))) z) -
    ∑ c, ∑ e, pd (eb c) (fun y => A.wt i y * Aco (P.a i) (fun β => A.hat i (V β)) c e y) z *
      dw wd (A.hat i (V α)) z * pd (eb e) (dw wd (A.hat i (V α))) z) +
  A.wt i z * (dw wd (A.hat i (V α)) z * (dw wd (A.hat i (P.op V α)) z -
    ∑ c, ∑ e, Aco (P.a i) (fun β => A.hat i (V β)) c e z *
      pd (eb c) (pd (eb e) (dw wd (A.hat i (V α)))) z))

theorem mI_zero (P : QOp A N) (V : Fin N → M → ℝ) (i : A.ι) (α : Fin N) {k : ℕ}
    (wd : Fin k → Fin d) {z : Rn d} (hz : z ∉ Kc A i) : mI A P V i α wd z = 0 := by
  have hc0 : ∀ c e, ∀ y, y ∉ Kc A i →
      A.wt i y * Aco (P.a i) (fun β => A.hat i (V β)) c e y = 0 :=
    fun c e y hy => by rw [wt_zero' A i hy, zero_mul]
  unfold mI
  rw [wt_zero' A i hz]
  have : ∀ c e, pd (eb c) (fun y => A.wt i y * Aco (P.a i) (fun β => A.hat i (V β)) c e y) z
      = 0 := fun c e => pd_zero_of_not_mem (Kc_compact A i).isClosed (hc0 c e) hz _
  simp only [this, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero, add_zero]

theorem mI_integrable (P : QOp A N) (hP : P.Compatible) {V : Fin N → M → ℝ}
    (hV : ∀ β, A.Smooth (V β)) (i : A.ι) (α : Fin N) {k : ℕ} (wd : Fin k → Fin d) :
    Integrable (mI A P V i α wd) := by
  have hT := (A.ch i).open_target
  have hψ : ContDiffOn ℝ ∞ (dw wd (A.hat i (V α))) (A.ch i).target :=
    dw_contDiffOn hT (hV α i) wd
  have hψ1 : ∀ e, ContDiffOn ℝ ∞ (pd (eb e) (dw wd (A.hat i (V α)))) (A.ch i).target :=
    fun e => pd_contDiffOn hT hψ _
  have ha : ∀ c e, ContDiffOn ℝ ∞ (Aco (P.a i) (fun β => A.hat i (V β)) c e)
      (A.ch i).target := fun c e => Aco_smooth (coef_ok A P i) (fun β => hV β i) c e
  have hw := (wt_smooth' A i).contDiffOn (s := (A.ch i).target)
  have hcs : ∀ c e, ContDiffOn ℝ ∞
      (fun y => A.wt i y * Aco (P.a i) (fun β => A.hat i (V β)) c e y) (A.ch i).target :=
    fun c e => hw.mul (ha c e)
  have hh : ContDiffOn ℝ ∞ (A.hat i (P.op V α)) (A.ch i).target := op_smooth A P hP hV α i
  apply integrable_of_on hT (Kc_compact A i) (Kc_sub A i) _
    (fun z hz => mI_zero A P V i α wd hz)
  unfold mI
  refine ContinuousOn.fun_add (ContinuousOn.fun_sub (ContinuousOn.fun_neg ?_) ?_) ?_
  · exact hw.continuousOn.fun_mul (continuousOn_finsetSum _ fun c _ =>
      continuousOn_finsetSum _ fun e _ => (((ha c e).mul (hψ1 c)).mul (hψ1 e)).continuousOn)
  · exact continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun e _ =>
      (((pd_contDiffOn hT (hcs c e) _).mul hψ).mul (hψ1 e)).continuousOn
  · exact hw.continuousOn.fun_mul (hψ.continuousOn.fun_mul ((dw_contDiffOn hT hh wd).continuousOn.sub
      (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _
        fun e _ => ((ha c e).mul (pd_contDiffOn hT (hψ1 e) _)).continuousOn)))

/-- The integration by parts identity for the main term. -/
theorem main_identity (P : QOp A N) (hP : P.Compatible) {V : Fin N → M → ℝ}
    (hV : ∀ β, A.Smooth (V β)) (i : A.ι) (α : Fin N) {k : ℕ} (wd : Fin k → Fin d) :
    ∫ z, A.wt i z * (dw wd (A.hat i (V α)) z * dw wd (A.hat i (P.op V α)) z) =
      ∫ z, mI A P V i α wd z := by
  have hT := (A.ch i).open_target
  have hψ : ContDiffOn ℝ ∞ (dw wd (A.hat i (V α))) (A.ch i).target :=
    dw_contDiffOn hT (hV α i) wd
  have hψ1 : ∀ e, ContDiffOn ℝ ∞ (pd (eb e) (dw wd (A.hat i (V α)))) (A.ch i).target :=
    fun e => pd_contDiffOn hT hψ _
  have ha : ∀ c e, ContDiffOn ℝ ∞ (Aco (P.a i) (fun β => A.hat i (V β)) c e)
      (A.ch i).target := fun c e => Aco_smooth (coef_ok A P i) (fun β => hV β i) c e
  have hw := (wt_smooth' A i).contDiffOn (s := (A.ch i).target)
  have hh : ContDiffOn ℝ ∞ (A.hat i (P.op V α)) (A.ch i).target := op_smooth A P hP hV α i
  have hint : ∀ h : Rn d → ℝ, ContinuousOn h (A.ch i).target → (∀ z, z ∉ Kc A i → h z = 0) →
      Integrable h :=
    fun h hc h0 => integrable_of_on hT (Kc_compact A i) (Kc_sub A i) hc h0
  have hibp := ell_ibp hT (Kc_compact A i) (Kc_sub A i) (wt_smooth' A i)
    (fun z hz => wt_zero' A i hz) ha hψ
  set ψ := dw wd (A.hat i (V α)) with hψdef
  set a := Aco (P.a i) (fun β => A.hat i (V β)) with hadef
  set X1 := fun z => A.wt i z * ψ z * ∑ c, ∑ e, a c e z * pd (eb c) (pd (eb e) ψ) z with hX1
  set X2 := fun z => A.wt i z * (ψ z * (dw wd (A.hat i (P.op V α)) z -
    ∑ c, ∑ e, a c e z * pd (eb c) (pd (eb e) ψ) z)) with hX2
  have iX1 : Integrable X1 := by
    apply hint
    · exact (hw.continuousOn.fun_mul hψ.continuousOn).mul
        (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun e _ =>
          ((ha c e).mul (pd_contDiffOn hT (hψ1 e) _)).continuousOn)
    · intro z hz; simp [X1, wt_zero' A i hz]
  have iX2 : Integrable X2 := by
    apply hint
    · exact hw.continuousOn.fun_mul (hψ.continuousOn.fun_mul ((dw_contDiffOn hT hh wd).continuousOn.sub
        (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _
          fun e _ => ((ha c e).mul (pd_contDiffOn hT (hψ1 e) _)).continuousOn)))
    · intro z hz; simp [X2, wt_zero' A i hz]
  set Y1 := fun z => (-(A.wt i z * ∑ c, ∑ e, a c e z * pd (eb c) ψ z * pd (eb e) ψ z) -
    ∑ c, ∑ e, pd (eb c) (fun y => A.wt i y * a c e y) z * ψ z * pd (eb e) ψ z) with hY1
  have iY1 : Integrable Y1 := by
    apply hint
    · have hcs : ∀ c e, ContDiffOn ℝ ∞ (fun y => A.wt i y * a c e y) (A.ch i).target :=
        fun c e => hw.mul (ha c e)
      exact ((hw.mul (ContDiffOn.sum fun c _ => ContDiffOn.sum
        fun e _ => ((ha c e).mul (hψ1 c)).mul (hψ1 e))).neg.sub
        (ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ =>
          ((pd_contDiffOn hT (hcs c e) _).mul hψ).mul (hψ1 e))).continuousOn
    · intro z hz
      have hc0 : ∀ c e, ∀ y, y ∉ Kc A i → A.wt i y * a c e y = 0 :=
        fun c e y hy => by rw [wt_zero' A i hy, zero_mul]
      simp only [Y1, wt_zero' A i hz, zero_mul, neg_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
      rw [pd_zero_of_not_mem (Kc_compact A i).isClosed (hc0 c e) hz]
      ring
  have e1 : (fun z => A.wt i z * (ψ z * dw wd (A.hat i (P.op V α)) z)) =
      fun z => X1 z + X2 z := by
    funext z; simp only [X1, X2]; ring
  have e2 : (fun z => mI A P V i α wd z) = fun z => Y1 z + X2 z := by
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

/-- The real-variable inequality behind the pointwise bound of the main integrand. -/
theorem main_real {X Y wt m d₀ dens C1 CR η S D₀ T1 T2 T3 : ℝ} (ξ : Fin d → ℝ)
    (hm : 0 < m) (hd₀ : 0 < d₀) (hη : 0 < η)
    (hwt : wt = X ^ 2 * dens) (hdens : d₀ ≤ dens) (hwtD : wt ≤ D₀) (hwt0 : 0 ≤ wt)
    (hT1 : T1 ≤ -(m * wt * ∑ c, ξ c ^ 2))
    (hT2 : |T2| ≤ C1 * X * Y * ∑ c, |ξ c|)
    (hT3 : |T3| ≤ wt * Y * (CR * (1 + S))) :
    T1 - T2 + T3 ≤ -(m / 2) * wt * ∑ c, ξ c ^ 2 +
      (d * (C1 ^ 2 / (2 * (m * d₀ / 2))) + D₀ / (4 * η)) * Y ^ 2 +
        η * CR ^ 2 * wt * (1 + S) ^ 2 := by
  have hmd : 0 < m * d₀ / 2 := by positivity
  have hAM := amgm_sum (m := m * d₀ / 2) (C := C1) (X := X) (Y := Y) hmd ξ
  have hΛ : 0 ≤ ∑ c, ξ c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have h2 : m * d₀ / 2 / 2 * X ^ 2 * ∑ c, ξ c ^ 2 ≤ m / 4 * wt * ∑ c, ξ c ^ 2 := by
    rw [hwt]
    have : X ^ 2 * d₀ ≤ X ^ 2 * dens := mul_le_mul_of_nonneg_left hdens (sq_nonneg _)
    have h3 : m / 4 * (X ^ 2 * dens) * ∑ c, ξ c ^ 2 - m * d₀ / 2 / 2 * X ^ 2 *
        ∑ c, ξ c ^ 2 = m / 4 * (∑ c, ξ c ^ 2) * (X ^ 2 * dens - X ^ 2 * d₀) := by ring
    have h4 : 0 ≤ m / 4 * (∑ c, ξ c ^ 2) * (X ^ 2 * dens - X ^ 2 * d₀) :=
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
  have e5 : (d * (C1 ^ 2 / (2 * (m * d₀ / 2))) + D₀ / (4 * η)) * Y ^ 2 =
      d * (C1 ^ 2 / (2 * (m * d₀ / 2))) * Y ^ 2 + D₀ / (4 * η) * Y ^ 2 := by ring
  have e6 : -(m / 2) * wt * ∑ c, ξ c ^ 2 = -(m * wt * ∑ c, ξ c ^ 2) +
      m / 4 * wt * ∑ c, ξ c ^ 2 + m / 4 * wt * ∑ c, ξ c ^ 2 := by ring
  have h10 : 0 ≤ m / 4 * wt * ∑ c, ξ c ^ 2 := by positivity
  rw [e5, e6]
  linarith

/-- Pointwise bound for the main integrand, at a point of `Kc`. -/
theorem mI_pt (P : QOp A N) {V : Fin N → M → ℝ} (i : A.ι) (α : Fin N) {k : ℕ}
    (wd : Fin k → Fin d) {z : Rn d} (hzK : z ∈ Kc A i)
    {lam d₀ D₀ C1 CR η S : ℝ} (hlam : 0 < lam) (hd₀ : 0 < d₀) (hη : 0 < η)
    (hell : ∀ ξ : Fin d → ℝ, lam * ∑ c, ξ c ^ 2 ≤
      ∑ c, ∑ e, Aco (P.a i) (fun β => A.hat i (V β)) c e z * ξ c * ξ e)
    (hdl : d₀ ≤ A.dens i z) (hD0 : A.dens i z ≤ D₀)
    (hpdc : ∀ c e, |pd (eb c) (fun y => A.wt i y * Aco (P.a i) (fun β => A.hat i (V β)) c e y)
      z| ≤ |sh A i z| * C1)
    (hR : |dw wd (A.hat i (P.op V α)) z - ∑ c, ∑ e, Aco (P.a i) (fun β => A.hat i (V β)) c e z *
        pd (eb c) (pd (eb e) (dw wd (A.hat i (V α)))) z| ≤ CR * (1 + S)) :
    mI A P V i α wd z ≤
      -(lam / 2) * A.wt i z * ∑ c, pd (eb c) (dw wd (A.hat i (V α))) z ^ 2 +
      (d * ((d * C1) ^ 2 / (2 * (lam * d₀ / 2))) + D₀ / (4 * η)) *
        dw wd (A.hat i (V α)) z ^ 2 + η * CR ^ 2 * A.wt i z * (1 + S) ^ 2 := by
  have hzT := Kc_sub A i hzK
  unfold mI
  set ψ := dw wd (A.hat i (V α)) with hψdef
  set a := Aco (P.a i) (fun β => A.hat i (V β)) with hadef
  have hwt0 : 0 ≤ A.wt i z := wt_nonneg' A i z
  have hdpos : 0 ≤ A.dens i z := hd₀.le.trans hdl
  -- T1
  have hT1 : -(A.wt i z * ∑ c, ∑ e, a c e z * pd (eb c) ψ z * pd (eb e) ψ z) ≤
      -(lam * A.wt i z * ∑ c, pd (eb c) ψ z ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (hell (fun c => pd (eb c) ψ z)) hwt0
    have e : lam * A.wt i z * ∑ c, pd (eb c) ψ z ^ 2 =
        A.wt i z * (lam * ∑ c, pd (eb c) ψ z ^ 2) := by ring
    rw [e]; linarith
  -- T2
  have hT2 := sum_abs_bound (dz := ψ z) (ξ := fun e => pd (eb e) ψ z) hpdc
  -- T3
  have hT3 : |A.wt i z * (ψ z * (dw wd (A.hat i (P.op V α)) z - ∑ c, ∑ e,
      a c e z * pd (eb c) (pd (eb e) ψ) z))| ≤ A.wt i z * |ψ z| * (CR * (1 + S)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hwt0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (abs_nonneg _)) hwt0
  have hwt : A.wt i z = |sh A i z| ^ 2 * A.dens i z := by rw [wt_eq' A hzT, sq_abs]
  have hwtD : A.wt i z ≤ D₀ := by
    rw [hwt]
    have h1 : |sh A i z| ^ 2 ≤ 1 := by
      have := sh_abs_le_one A i z
      nlinarith [abs_nonneg (sh A i z)]
    calc |sh A i z| ^ 2 * A.dens i z ≤ 1 * A.dens i z := mul_le_mul_of_nonneg_right h1 hdpos
      _ = A.dens i z := one_mul _
      _ ≤ D₀ := hD0
  have key := main_real (X := |sh A i z|) (Y := |ψ z|) (fun c => pd (eb c) ψ z)
    (wt := A.wt i z) (dens := A.dens i z) (m := lam) (d₀ := d₀) (η := η) (S := S) (D₀ := D₀)
    (CR := CR) (C1 := d * C1) hlam hd₀ hη hwt hdl hwtD hwt0
    hT1 hT2 hT3
  rw [sq_abs] at key
  exact key

/-- Summation of the pointwise bounds over orders and words. -/
theorem main_sum_pt {n : ℕ} {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z)
    {F : ∀ k : ℕ, (Fin k → Fin d) → ℝ} {wt m A₁ Q : ℝ}
    (hF : ∀ k ≤ n, ∀ wd : Fin k → Fin d, F k wd ≤
      -(m / 2) * wt * ∑ c, pd (eb c) (dw wd g) z ^ 2 + A₁ * dw wd g z ^ 2 + Q) :
    ∑ k ∈ Finset.range (n + 1), ∑ wd : Fin k → Fin d, F k wd ≤
      -(m / 2) * wt * ∑ k ∈ Finset.range (n + 1), hs2 (k + 1) g z +
        A₁ * ∑ k ∈ Finset.range (n + 1), hs2 k g z +
        (∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k) * Q := by
  have hk : ∀ k ∈ Finset.range (n + 1), ∑ wd : Fin k → Fin d, F k wd ≤
      -(m / 2) * wt * hs2 (k + 1) g z + A₁ * hs2 k g z + (d : ℝ) ^ k * Q := by
    intro k hk'
    have hkn : k ≤ n := by simp at hk'; omega
    calc ∑ wd : Fin k → Fin d, F k wd
        ≤ ∑ wd : Fin k → Fin d, (-(m / 2) * wt * ∑ c, pd (eb c) (dw wd g) z ^ 2 +
          A₁ * dw wd g z ^ 2 + Q) := Finset.sum_le_sum fun wd _ => hF k hkn wd
      _ = -(m / 2) * wt * hs2 (k + 1) g z + A₁ * hs2 k g z + (d : ℝ) ^ k * Q := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hs2_succ hg, hs2_eq_dw]
          simp
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul]

theorem ind_sum_integrable (i : A.ι) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g (A.ch i).target)
    (n : ℕ) :
    Integrable (fun z => (Kc A i).indicator
      (fun z => ∑ k ∈ Finset.range (n + 1), hs2 k g z) z) := by
  apply IntegrableOn.integrable_indicator _ (Kc_compact A i).isClosed.measurableSet
  exact ContinuousOn.integrableOn_compact (Kc_compact A i)
    ((continuousOn_finsetSum _ fun k _ =>
      hs2_continuousOn (A.ch i).open_target hg k).mono (Kc_sub A i))

/-- The pointwise bound for the main integrand summed over the words of length `≤ n`. -/
theorem main_chart_pt (P : QOp A N) {V : Fin N → M → ℝ} (hV : ∀ β, A.Smooth (V β))
    (i : A.ι) (α : Fin N) (n : ℕ) {m d₀ D₀ C1 CR η A₁ θ c : ℝ}
    (hm : 0 < m) (hd₀ : 0 < d₀) (hη : 0 < η)
    (hc : c = 2 * ((Fintype.card (Fin N) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) *
      ((d : ℝ) + 1) ^ (n + 1))
    (hA₁ : A₁ = d * ((d * C1) ^ 2 / (2 * (m * d₀ / 2))) + D₀ / (4 * η))
    (hθ : θ = (∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k) * (η * CR ^ 2 * c))
    (hpt : ∀ z ∈ Kc A i,
      (∀ ξ : Fin d → ℝ, m * ∑ c, ξ c ^ 2 ≤
        ∑ c, ∑ e, Aco (P.a i) (fun β => A.hat i (V β)) c e z * ξ c * ξ e) ∧
      d₀ ≤ A.dens i z ∧ A.dens i z ≤ D₀ ∧
      (∀ c e, |pd (eb c) (fun y => A.wt i y * Aco (P.a i) (fun β => A.hat i (V β)) c e y) z| ≤
        |sh A i z| * C1) ∧
      (∀ k ≤ n, ∀ wd : Fin k → Fin d, |dw wd (A.hat i (P.op V α)) z -
        ∑ c, ∑ e, Aco (P.a i) (fun β => A.hat i (V β)) c e z *
          pd (eb c) (pd (eb e) (dw wd (A.hat i (V α)))) z| ≤
        CR * (1 + ∑ β, Sd (k + 1) (A.hat i (V β)) z)))
    (z : Rn d) :
    ∑ k ∈ Finset.range (n + 1), ∑ wd : Fin k → Fin d, mI A P V i α wd z ≤
      -(m / 2) * (A.wt i z * (0 + ∑ k ∈ Finset.range (n + 1), hs2 (k + 1) (A.hat i (V α)) z)) +
      A₁ * (Kc A i).indicator (fun z => ∑ k ∈ Finset.range (n + 1), hs2 k (A.hat i (V α)) z) z +
      θ * (A.wt i z * (1 + ∑ β, ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i (V β)) z)) := by
  by_cases hzK : z ∈ Kc A i
  swap
  · rw [Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun wd _ => mI_zero A P V i α wd hzK,
      wt_zero' A i hzK, Set.indicator_of_notMem hzK]
    simp
  obtain ⟨hell, hdl, hdu, hpdc, hR⟩ := hpt z hzK
  have hzT := Kc_sub A i hzK
  rw [Set.indicator_of_mem hzK]
  have hgz : ContDiffAt ℝ ∞ (A.hat i (V α)) z :=
    (hV α i).contDiffAt ((A.ch i).open_target.mem_nhds hzT)
  set Q := 1 + ∑ β, ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i (V β)) z with hQ
  have hS := one_add_SdV_sq_le (n + 1) (fun β => A.hat i (V β)) z
  have hw0 := wt_nonneg' A i z
  have key := main_sum_pt (n := n) (g := A.hat i (V α)) (z := z) hgz
    (F := fun k wd => mI A P V i α wd z) (wt := A.wt i z) (m := m) (A₁ := A₁)
    (Q := η * CR ^ 2 * A.wt i z * (c * Q)) ?_
  · refine key.trans (le_of_eq ?_)
    rw [hθ]; ring
  intro k hk wd
  have hpt' := mI_pt A P i α wd hzK hm hd₀ hη hell hdl hdu hpdc (hR k hk wd)
  rw [← hA₁] at hpt'
  refine hpt'.trans ?_
  have hSk : (1 + ∑ β, Sd (k + 1) (A.hat i (V β)) z) ^ 2 ≤ c * Q := by
    have h1 := SdV_mono (show k + 1 ≤ n + 1 by omega) (fun β => A.hat i (V β)) z
    have h0 := SdV_nonneg (k + 1) (fun β => A.hat i (V β)) z
    have h2 : (1 + ∑ β, Sd (k + 1) (A.hat i (V β)) z) ^ 2 ≤
        (1 + ∑ β, Sd (n + 1) (A.hat i (V β)) z) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    refine h2.trans (hS.trans (le_of_eq ?_))
    rw [hc]
  have h5 : η * CR ^ 2 * A.wt i z * (1 + ∑ β, Sd (k + 1) (A.hat i (V β)) z) ^ 2 ≤
      η * CR ^ 2 * A.wt i z * (c * Q) :=
    mul_le_mul_of_nonneg_left hSk (by positivity)
  linarith only [h5]

set_option maxHeartbeats 20000000 in
/-- **The main term in a chart.** -/
theorem main_chart (hd : 0 < d) (P : QOp A N) (hP : P.Compatible)
    (n s₀ m₀ : ℕ) (hs : s₀ + d ≤ m₀) (hn : n + 1 ≤ 2 * s₀) (R : ℝ) :
    ∃ m > 0, ∃ A₁ θ : ℝ, 0 ≤ A₁ ∧ 0 ≤ θ ∧ (N : ℝ) * θ ≤ m / 4 ∧
      ∀ V : Fin N → M → ℝ, (∀ β, A.Smooth (V β)) → ∑ β, A.energy m₀ (V β) ≤ R → ∀ i α,
      ∑ k ∈ Finset.range (n + 1), ∑ wd : Fin k → Fin d,
        ∫ z, A.wt i z * (dw wd (A.hat i (V α)) z * dw wd (A.hat i (P.op V α)) z) ≤
      -(m / 2) * (∫ z, A.wt i z *
          (0 + ∑ k ∈ Finset.range (n + 1), hs2 (k + 1) (A.hat i (V α)) z)) +
        A₁ * (∫ z, (Kc A i).indicator
          (fun z => ∑ k ∈ Finset.range (n + 1), hs2 k (A.hat i (V α)) z) z) +
        θ * ∫ z, A.wt i z *
          (1 + ∑ β, ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i (V β)) z) := by
  have hs1 : 1 ≤ s₀ := by omega
  obtain ⟨L, hL0, hL⟩ := vlow_bound (N := N) A hd s₀ m₀ hs R
  obtain ⟨lam, hlam, hell⟩ := ellip A P L
  obtain ⟨Ba, hBa0, hBa⟩ := coef_bd_chart A P L
  obtain ⟨Ca, hCa0, hCa⟩ := coef_tame_chart A P s₀ L
  obtain ⟨CR, hCR0, hRb⟩ := R_bound_chart A P s₀ L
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
  set C1 := 2 * Bs * (D₀ * Ba) + (D₀ * (Ca * (1 + L)) + D₀ * Ba) with hC1
  set c : ℝ := 2 * ((Fintype.card (Fin N) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) *
    ((d : ℝ) + 1) ^ (n + 1) with hc
  have hc0 : 0 < c := by positivity
  set G := ∑ k ∈ Finset.range (n + 1), (d : ℝ) ^ k with hG
  have hG0 : 0 < G := by
    have h1 : (d : ℝ) ^ 0 ≤ G := Finset.single_le_sum (f := fun k => (d : ℝ) ^ k)
      (fun k _ => by positivity) (Finset.mem_range.2 (Nat.succ_pos n))
    rw [pow_zero] at h1
    linarith
  set η := lam / (4 * ((N : ℝ) + 1) * G * (CR ^ 2 + 1) * c) with hη
  have hη0 : 0 < η := by positivity
  set A₁ := d * ((d * C1) ^ 2 / (2 * (lam * d₀ / 2))) + D₀ / (4 * η) with hA₁
  set θ := G * (η * CR ^ 2 * c) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  refine ⟨lam, hlam, A₁, θ, by positivity, hθ0, ?_, ?_⟩
  · have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : (N : ℝ) * θ = lam / 4 * ((N : ℝ) * CR ^ 2 / (((N : ℝ) + 1) * (CR ^ 2 + 1))) := by
      rw [hθ, hη]
      field_simp
    rw [e]
    have h3 : (N : ℝ) * CR ^ 2 / (((N : ℝ) + 1) * (CR ^ 2 + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg CR]
    calc lam / 4 * ((N : ℝ) * CR ^ 2 / (((N : ℝ) + 1) * (CR ^ 2 + 1))) ≤ lam / 4 * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = lam / 4 := mul_one _
  intro V hV hR i α
  have hT := (A.ch i).open_target
  have hVhs : ∀ β, ContDiffOn ℝ ∞ (A.hat i (V β)) (A.ch i).target := fun β => hV β i
  -- the pointwise facts on `Kc A i`
  have hpt : ∀ z ∈ Kc A i,
      (∀ ξ : Fin d → ℝ, lam * ∑ c, ξ c ^ 2 ≤
        ∑ c, ∑ e, Aco (P.a i) (fun β => A.hat i (V β)) c e z * ξ c * ξ e) ∧
      d₀ ≤ A.dens i z ∧ A.dens i z ≤ D₀ ∧
      (∀ c e, |pd (eb c) (fun y => A.wt i y * Aco (P.a i) (fun β => A.hat i (V β)) c e y) z| ≤
        |sh A i z| * C1) ∧
      (∀ k ≤ n, ∀ wd : Fin k → Fin d, |dw wd (A.hat i (P.op V α)) z -
        ∑ c, ∑ e, Aco (P.a i) (fun β => A.hat i (V β)) c e z *
          pd (eb c) (pd (eb e) (dw wd (A.hat i (V α)))) z| ≤
        CR * (1 + ∑ β, Sd (k + 1) (A.hat i (V β)) z)) := by
    intro z hz
    have hzT := Kc_sub A i hz
    have hlow : ∑ β, Sd s₀ (A.hat i (V β)) z ≤ L := hL V hV hR i z hz
    have hU : ∀ β, |A.hat i (V β) z| ≤ L := fun β =>
      (abs_le_SdV s₀ (fun β => A.hat i (V β)) z β).trans hlow
    have hd0 : |A.dens i z| ≤ D₀ := by
      have := hD0 i z hz 0 (by norm_num); rwa [nD_zero] at this
    refine ⟨fun ξ => hell i z hz _ hU ξ, hdl i z hz, (le_abs_self _).trans hd0, ?_, ?_⟩
    · intro c e
      have hAs : ContDiffOn ℝ ∞ (Aco (P.a i) (fun β => A.hat i (V β)) c e) (A.ch i).target :=
        Aco_smooth (coef_ok A P i) hVhs c e
      have ha0 : |Aco (P.a i) (fun β => A.hat i (V β)) c e z| ≤ Ba := hBa i z hz _ hU c e
      have ha1 : nD 1 (Aco (P.a i) (fun β => A.hat i (V β)) c e) z ≤ Ca * (1 + L) := by
        refine (hCa i _ hVhs z hz hlow 1 (by omega) c e).trans ?_
        have : ∑ β, Sd 1 (A.hat i (V β)) z ≤ L :=
          (SdV_mono hs1 (fun β => A.hat i (V β)) z).trans hlow
        exact mul_le_mul_of_nonneg_left (by linarith) hCa0
      have hd1 : nD 1 (A.dens i) z ≤ D₀ := hD0 i z hz 1 le_rfl
      have h0 : |A.dens i z * Aco (P.a i) (fun β => A.hat i (V β)) c e z| ≤ D₀ * Ba := by
        rw [abs_mul]; exact mul_le_mul hd0 ha0 (abs_nonneg _) hD00
      have h1 : nD 1 (fun y => A.dens i y * Aco (P.a i) (fun β => A.hat i (V β)) c e y) z ≤
          D₀ * (Ca * (1 + L)) + D₀ * Ba := by
        refine (nD1_mul_le hT (dens_smooth A i) hAs hzT).trans ?_
        have hd0' : nD 0 (A.dens i) z ≤ D₀ := by rw [nD_zero]; exact hd0
        have ha0' : nD 0 (Aco (P.a i) (fun β => A.hat i (V β)) c e) z ≤ Ba := by
          rw [nD_zero]; exact ha0
        have := mul_le_mul hd0' ha1 (nD_nonneg _ _ _) hD00
        have := mul_le_mul hd1 ha0' (nD_nonneg _ _ _) hD00
        linarith
      rw [wt_eq_wgt]
      exact cut_bound A i (dens_smooth A i) hAs hz c (hBs i z hz 1 le_rfl) h0 h1 hBs0
        (by positivity)
    · intro k hk wd
      rw [dw_congr (op_chart_ev A P hP hV i α hzT) wd]
      exact hRb i (fun β => A.hat i (V β)) hVhs z hz hlow α k wd (by omega)
  -- rewrite as one integral
  have e1 : ∑ k ∈ Finset.range (n + 1), ∑ wd : Fin k → Fin d,
      ∫ z, A.wt i z * (dw wd (A.hat i (V α)) z * dw wd (A.hat i (P.op V α)) z) =
      ∫ z, ∑ k ∈ Finset.range (n + 1), ∑ wd : Fin k → Fin d, mI A P V i α wd z := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun wd _ =>
      mI_integrable A P hP hV i α wd]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun wd _ => mI_integrable A P hP hV i α wd]
    exact Finset.sum_congr rfl fun wd _ => main_identity A P hP hV i α wd
  rw [e1]
  have i1 : Integrable (fun z => A.wt i z *
      (0 + ∑ k ∈ Finset.range (n + 1), hs2 (k + 1) (A.hat i (V α)) z)) :=
    wt_mul_integrable A i (continuousOn_const.fun_add (continuousOn_finsetSum _ fun k _ =>
      hs2_continuousOn hT (hV α i) (k + 1)))
  have i2 := ind_sum_integrable A i (hV α i) n
  have i3 : Integrable (fun z => A.wt i z *
      (1 + ∑ β, ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i (V β)) z)) :=
    wt_mul_integrable A i (continuousOn_const.fun_add (continuousOn_finsetSum _ fun β _ =>
      continuousOn_finsetSum _ fun j _ => hs2_continuousOn hT (hV β i) j))
  have j1 : Integrable (fun z => -(lam / 2) * (A.wt i z *
      (0 + ∑ k ∈ Finset.range (n + 1), hs2 (k + 1) (A.hat i (V α)) z))) := i1.const_mul _
  have j2 : Integrable (fun z => A₁ * (Kc A i).indicator
      (fun z => ∑ k ∈ Finset.range (n + 1), hs2 k (A.hat i (V α)) z) z) := i2.const_mul _
  have j3 : Integrable (fun z => θ * (A.wt i z *
      (1 + ∑ β, ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i (V β)) z))) := i3.const_mul _
  have j12 : Integrable (fun z => -(lam / 2) * (A.wt i z *
      (0 + ∑ k ∈ Finset.range (n + 1), hs2 (k + 1) (A.hat i (V α)) z)) +
      A₁ * (Kc A i).indicator
        (fun z => ∑ k ∈ Finset.range (n + 1), hs2 k (A.hat i (V α)) z) z) := j1.add j2
  have e2 : -(lam / 2) * (∫ z, A.wt i z *
        (0 + ∑ k ∈ Finset.range (n + 1), hs2 (k + 1) (A.hat i (V α)) z)) +
      A₁ * (∫ z, (Kc A i).indicator
        (fun z => ∑ k ∈ Finset.range (n + 1), hs2 k (A.hat i (V α)) z) z) +
      θ * ∫ z, A.wt i z *
        (1 + ∑ β, ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i (V β)) z) =
      ∫ z, (-(lam / 2) * (A.wt i z *
          (0 + ∑ k ∈ Finset.range (n + 1), hs2 (k + 1) (A.hat i (V α)) z)) +
        A₁ * (Kc A i).indicator
          (fun z => ∑ k ∈ Finset.range (n + 1), hs2 k (A.hat i (V α)) z) z +
        θ * (A.wt i z *
          (1 + ∑ β, ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i (V β)) z))) := by
    rw [MeasureTheory.integral_add j12 j3, MeasureTheory.integral_add j1 j2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [e2]
  refine MeasureTheory.integral_mono (integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun wd _ => mI_integrable A P hP hV i α wd)
    (j12.add j3) fun z => ?_
  exact main_chart_pt A P hV i α n hlam hd₀ hη0 hc hA₁ hθ hpt z

end B1E
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
