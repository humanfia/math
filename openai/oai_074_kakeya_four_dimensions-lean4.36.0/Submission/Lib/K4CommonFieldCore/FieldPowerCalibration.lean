/- Adapted from: here:o250
Session x0877. -/
import Submission.Lib.K4CommonFieldCore.FieldPowers

namespace Submission.Lib.K4CommonFieldCore.FieldPower

noncomputable def gapExponent (S : ℝ) : ℝ := 1+10/S
noncomputable def totalExponent (S : ℝ) : ℝ := 200+10*gapExponent S

theorem choose_loss {S A θ ε : ℝ} (hS : 0 < S) (hA : 0 < A) (hθ : 0 < θ)
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η+40*totalExponent S*η ≤ ε ∧
      2*totalExponent S*η ≤ A+θ := by
  have hp : 0 < gapExponent S := by dsimp [gapExponent]; positivity
  have hq : 0 < totalExponent S := by dsimp [totalExponent]; positivity
  let D : ℝ := 100*totalExponent S+100
  have hD : 0 < D := by dsimp [D]; positivity
  let η := min (ε/D) ((A+θ)/D)
  have hη : 0 < η := lt_min (div_pos hε hD) (div_pos (by linarith only [hA,hθ]) hD)
  have hεD : η*D ≤ ε := (le_div_iff₀ hD).mp (min_le_left _ _)
  have haD : η*D ≤ A+θ := (le_div_iff₀ hD).mp (min_le_right _ _)
  have hbudget : η+40*totalExponent S*η ≤ ε := by
    calc _ = (1+40*totalExponent S)*η := by ring
      _ ≤ D*η := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith only [hq]) hη.le
      _ = η*D := mul_comm _ _
      _ ≤ ε := hεD
  refine ⟨η,hη,?_,hbudget,?_⟩
  · calc η ≤ η+40*totalExponent S*η := le_add_of_nonneg_right (by positivity)
      _ ≤ ε := hbudget
  · calc _ ≤ D*η := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith only [hq]) hη.le
      _ = η*D := mul_comm _ _
      _ ≤ A+θ := haD

set_option maxRecDepth 4096 in
/-- Comparison of all mesh powers. Once the source power exceeds two,
no further asymptotic constants are needed for these inequalities. -/
theorem power_mesh_conditions {S A θ η N : ℝ}
    (hS : 0 < S) (hA : 0 < A) (hθ : 0 < θ) (hη : 0 < η)
    (hN : 2 ≤ N) (hH : 2 ≤ N^(2*η))
    (hsmall : 2*totalExponent S*η ≤ A+θ) :
    let H := N^(2*η)
    let G := H^(gapExponent S)
    let Z := H^200*G^10
    let δ := N^(-(1000*(A+θ)))
    let e := N^(-θ)
    let ω := N^(-10*(A+θ))/Z^10
    1 ≤ G ∧ δ ≤ ω/(H^3*G) ∧ ω ≤ e/Z^10 ∧ ω ≤ 1/Z^10 ∧
      8*H*ω ≤ N^(-A) ∧ δ ≤ N^(-A) ∧ δ ≤ G⁻¹ ∧ δ ≤ Z⁻¹ := by
  let h := 2*η
  let g := h*gapExponent S
  let z := 200*h+10*g
  let a := A+θ
  let H := N^h
  let G := H^(gapExponent S)
  let Z := H^200*G^10
  let ω := N^(-10*a)/Z^10
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 1 ≤ N := by linarith only [hN]
  have hh : 0 < h := by dsimp [h]; positivity
  have hp : 1 ≤ gapExponent S := by
    dsimp [gapExponent]
    exact le_add_of_nonneg_right (by positivity)
  have hg : h ≤ g := by dsimp [g]; exact le_mul_of_one_le_right hh.le hp
  have hg0 : 0 < g := hh.trans_le hg
  have hz : 0 < z := by dsimp [z]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hhz : h ≤ z := by dsimp [z]; linarith only [hh,hg0]
  have hgz : g ≤ z := by dsimp [z]; linarith only [hh,hg0]
  have hza : z ≤ a := by
    convert hsmall using 1; dsimp [z,g,h,totalExponent]; ring
  have hGform : G=N^g := (Real.rpow_mul hN0.le h (gapExponent S)).symm
  have hZform : Z=N^z := by
    dsimp only [Z]
    rw [hGform,← Real.rpow_mul_natCast hN0.le h 200,
      ← Real.rpow_mul_natCast hN0.le g 10,← Real.rpow_add hN0]
    congr 1
    dsimp [z]
    ring
  have hωform : ω=N^(-10*a-z*10) := by
    dsimp only [ω]
    rw [hZform,← Real.rpow_mul_natCast hN0.le z 10,← Real.rpow_sub hN0]
    norm_num
  have hden : H^3*G=N^(h*3+g) := by
    dsimp only [H]
    rw [hGform,← Real.rpow_mul_natCast hN0.le h 3,← Real.rpow_add hN0]
    norm_num
  have hG1 : 1 ≤ G := by rw [hGform]; exact Real.one_le_rpow hN1 hg0.le
  have hωpos : 0 < ω := by dsimp [ω,Z,H,G]; positivity
  change 1 ≤ G ∧ N^(-(1000*a)) ≤ ω/(H^3*G) ∧
    ω ≤ N^(-θ)/Z^10 ∧ ω ≤ 1/Z^10 ∧ 8*H*ω ≤ N^(-A) ∧
    N^(-(1000*a)) ≤ N^(-A) ∧ N^(-(1000*a)) ≤ G⁻¹ ∧ N^(-(1000*a)) ≤ Z⁻¹
  refine ⟨hG1,?_,?_,?_,?_,?_,?_,?_⟩
  · calc _ ≤ N^((-10*a-z*10)-(h*3+g)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hza,hhz,hgz,ha])
      _ = ω/(H^3*G) := by rw [hωform,hden,← Real.rpow_sub hN0]
  · exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [a]; linarith only [hA,hθ])) (by positivity)
  · have hn : N^(-10*a) ≤ 1 := by
      calc _ ≤ N^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [ha])
        _ = 1 := Real.rpow_zero _
    exact div_le_div_of_nonneg_right hn (by positivity)
  · have h8 : (8:ℝ) ≤ H^3 := by
      have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hH 3
      norm_num at ht
      exact ht
    have heq : H^4*ω=N^(h*4-10*a-z*10) := by
      rw [hωform]
      dsimp only [H]
      rw [← Real.rpow_mul_natCast hN0.le h 4,← Real.rpow_add hN0]
      congr 1
      ring
    calc 8*H*ω ≤ H^3*H*ω := by gcongr
      _ = H^4*ω := by ring
      _ = N^(h*4-10*a-z*10) := heq
      _ ≤ N^(-A) := Real.rpow_le_rpow_of_exponent_le hN1
        (by dsimp [a] at *; linarith only [hhz,hz,hA,hθ])
  · apply Real.rpow_le_rpow_of_exponent_le hN1
    dsimp [a]
    linarith only [hA,hθ]
  · calc _ ≤ N^(-g) := Real.rpow_le_rpow_of_exponent_le hN1
          (by linarith only [hza,hgz,ha])
      _ = G⁻¹ := by rw [hGform,Real.rpow_neg hN0.le]
  · calc _ ≤ N^(-z) := Real.rpow_le_rpow_of_exponent_le hN1
          (by linarith only [hza,ha])
      _ = Z⁻¹ := by rw [hZform,Real.rpow_neg hN0.le]

end Submission.Lib.K4CommonFieldCore.FieldPower
