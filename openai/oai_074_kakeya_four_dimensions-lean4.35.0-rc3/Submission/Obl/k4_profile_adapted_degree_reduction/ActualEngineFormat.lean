import Submission.Obl.k4_profile_adapted_degree_reduction.BoxEngineFormat
import Submission.Lib.K4ChartLifting.NormDensity

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def originalEngineHeightPower (L : ℝ) (MB Mf : ℕ) : ℕ := MB+⌈L⌉₊+Mf+1

def originalEngineCoefficientPower (H L : ℝ) (MB Mf : ℕ) : ℕ :=
  (⌈H*L⌉₊+originalEngineHeightPower L MB Mf+1)*10+1

/-- The engine coefficient exponent is fixed by the problem data and
old atlas format, before the slack and all future sources. -/
theorem BoxEngineInput.original_coefficient_format
    {q MB Mf : ℕ} {H L N g rr B a η : ℝ} {b Q₀ P : MvPolynomial (Fin 3) ℝ}
    (hH : 0 ≤ H) (hgL : g ≤ L) (hN : 2 ≤ N)
    (hC : engineCoefficientConstant q ≤ N) (hB : 0 ≤ B) (hBpow : B ≤ N^MB)
    (hrr : rr ≤ L) (input : BoxEngineInput q a b Q₀ P (N^(H*g)) η)
    (hη : η ≤ 1) (hheight : input.heightCap ≤ (B/δ N rr)*(2*N^Mf)) :
    let MK := originalEngineCoefficientPower H L MB Mf
    (∀ d, |b.coeff d| ≤ N^MK) ∧ (∀ d, |Q₀.coeff d| ≤ N^MK) ∧
    (∀ d, |P.coeff d| ≤ N^MK) ∧ 1 ≤ N^MK ∧ input.heightCap ≤ N^MK ∧
      (B/δ N rr)*(2*N^Mf) ≤ N^MK := by
  let MH := originalEngineHeightPower L MB Mf
  let MA := ⌈H*L⌉₊
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hA : N^(H*g) ≤ N^MA := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1
      ((mul_le_mul_of_nonneg_left hgL hH).trans (Nat.le_ceil _))
  have hG : (B/δ N rr)*(2*N^Mf) ≤ N^MH := native_height_power_bound hN hB hBpow hrr
  have hbound := input.coefficient_bounds hη (by positivity : 0 ≤ N^MH) (hheight.trans hG)
  have hpower := boxCoefficientBudget_power hN hC (by positivity : 0 ≤ N^(H*g)) hA
    (by positivity : 0 ≤ N^MH) (le_rfl : N^MH ≤ N^MH)
  change boxCoefficientBudget q (N^(H*g)) (N^MH) ≤ N^(originalEngineCoefficientPower H L MB Mf) at hpower
  refine ⟨fun d => (hbound.1 d).trans hpower,fun d => (hbound.2.1 d).trans hpower,
    fun d => (hbound.2.2.1 d).trans hpower,hbound.2.2.2.1.trans hpower,?_,?_⟩
  · exact hheight.trans (hG.trans (hbound.2.2.2.2.trans hpower))
  · exact hG.trans (hbound.2.2.2.2.trans hpower)

end
end ConicEngine

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open ConicEngine

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Every assigned line has the same absolute hidden-height envelope on
the whole old block as the discovery input's witnesses. -/
theorem AtlasData.Valid.native_hidden_line_bounds
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hB : ∀ w, 0 ≤ B w) (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) :
    let Fr := d.frameOf T j a
    let delta := δ Nk (r d.i)
    ∀ l ∈ d.A₂ a, ∀ τ ∈ Icc (0 : ℝ) 1,
      |nb_lineX₀ Fr delta (B (γ (d.Χ a))) l+
        τ*nb_lineX₁ Fr delta (B (γ (d.Χ a))) l| ≤
        (B (γ (d.Χ a))/delta)*(2*Nk^Mf) := by
  intro Fr delta l hl τ hτ
  have hq : 0 < Fr.q := by dsimp [Fr,AtlasData.frameOf]; positivity
  have ht0 : 0 ≤ Fr.t₀ := by dsimp [Fr,AtlasData.frameOf]; positivity
  have hend : Fr.t₀+Fr.q ≤ 1 := by
    change (j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i+((2 : ℝ)^T d.i)⁻¹ ≤ 1
    rw [← one_div,← add_div]
    apply (div_le_one (by positivity : 0 < (2 : ℝ)^T d.i)).mpr
    exact_mod_cast Nat.succ_le_of_lt (hj a)
  have ht : Fr.t₀+Fr.q*τ ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hτ.1,hτ.2]
  have hclock : (Fr.t₀+Fr.q*τ-Fr.t₀)/Fr.q = τ := by field_simp; ring
  have hhidden : nb_hidden Fr l τ = graphPoint l (Fr.t₀+Fr.q*τ) 3 := by
    change graphPoint (Fr.normTraj l) τ 3 = _
    simpa only [hclock] using Fr.graphPoint_normTraj_three hq.ne' l (Fr.t₀+Fr.q*τ)
  have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hcoef := (hchart.2.2.2.2.2.2.2.2.2.1 l hl).2.1
  have hh : |graphPoint l (Fr.t₀+Fr.q*τ) 3| ≤ 2*Nk^Mf := by
    have htAbs : |Fr.t₀+Fr.q*τ| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    change |l.2 2+(Fr.t₀+Fr.q*τ)*l.2 5| ≤ _
    calc
      _ ≤ |l.2 2|+|Fr.t₀+Fr.q*τ| * |l.2 5| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ Nk^Mf+1*Nk^Mf := add_le_add (hcoef 2)
        (mul_le_mul htAbs (hcoef 5) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hdelta : 0 < delta := by dsimp [delta,δ]; positivity
  rw [nb_line_hidden,hhidden,abs_mul,abs_of_nonneg (div_nonneg (hB _) hdelta.le)]
  exact mul_le_mul_of_nonneg_left hh (div_nonneg (hB _) hdelta.le)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
