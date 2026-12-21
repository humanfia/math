import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.EventualEnvelope

namespace Submission.Obl.k4_profile_adapted_degree_reduction

noncomputable section

/-- The step and profile tolerance can be chosen before the grid and
all problem scales, with both return comparisons valid at every scale. -/
theorem exists_assembly_power_parameters {d₁ ρ Hq CB cB : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hρ : 0 < ρ)
    (hHq : 0 ≤ Hq) (hCB : 0 ≤ CB) (hcB : 0 < cB) :
    ∃ step θ : ℝ, 0 < step ∧ step ≤ 1 ∧ step ≤ cB ∧ 0 < θ ∧
      ∀ gain L δ₀ : ℝ, 0 < gain → 0 < L → δ₀ ≤ θ*gain →
        let b := (1-d₁)*(ρ*gain*L)/64
        let g := step*(gain*L)
        0 < b ∧ (Hq+3*CB+1)*g ≤ 3*b/2 ∧ (Hq+2*CB+2)*g ≤ b ∧
          18*(δ₀*L) ≤ b/8 ∧ 64*b ≤ ρ*gain*L := by
  let cost := (1-d₁)*ρ/64
  let den := Hq+3*CB+1
  let step := min 1 (min cB (cost/(100*den)))
  let θ := (1-d₁)*(ρ/100)/1000000
  have hcost : 0 < cost := by dsimp [cost]; positivity
  have hden : 0 < den := by dsimp [den]; linarith
  have hstep : 0 < step := by dsimp [step]; positivity
  have hstep1 : step ≤ 1 := min_le_left _ _
  have hstepB : step ≤ cB := (min_le_right _ _).trans (min_le_left _ _)
  have hstepCost : step ≤ cost/(100*den) := (min_le_right _ _).trans (min_le_right _ _)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hPaid : den*step ≤ cost/100 := by
    have hh := (le_div_iff₀ (show 0 < 100*den by positivity)).mp hstepCost
    nlinarith only [hh]
  have hPaid2 : (Hq+2*CB+2)*step ≤ cost := by
    calc
      _ ≤ 2*(den*step) := by
        dsimp only [den]
        nlinarith only [mul_nonneg hHq hstep.le,mul_nonneg hCB hstep.le]
      _ ≤ 2*(cost/100) := mul_le_mul_of_nonneg_left hPaid (by norm_num)
      _ ≤ cost := by linarith only [hcost]
  refine ⟨step,θ,hstep,hstep1,hstepB,hθ,?_⟩
  intro gain L δ₀ hg hL hδ
  let b := (1-d₁)*(ρ*gain*L)/64
  let g := step*(gain*L)
  have hGL : 0 < gain*L := mul_pos hg hL
  have hb : 0 < b := by dsimp [b]; positivity
  have hbEq : cost*(gain*L)=b := by dsimp [cost,b]; ring
  have hB1 : (Hq+3*CB+1)*g ≤ 3*b/2 := by
    calc
      _ = (den*step)*(gain*L) := by dsimp [den,g]; ring
      _ ≤ (cost/100)*(gain*L) := mul_le_mul_of_nonneg_right hPaid hGL.le
      _ = b/100 := by rw [show (cost/100)*(gain*L)=(cost*(gain*L))/100 by ring,hbEq]
      _ ≤ 3*b/2 := by linarith only [hb]
  have hB2 : (Hq+2*CB+2)*g ≤ b := by
    calc
      _ = ((Hq+2*CB+2)*step)*(gain*L) := by dsimp [g]; ring
      _ ≤ cost*(gain*L) := mul_le_mul_of_nonneg_right hPaid2 hGL.le
      _ = b := hbEq
  have hProfile := Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.profile_gap_budget
    hd₁1 (show 0 < ρ/100 by positivity) hg hL hδ
  have hδBudget : 18*(δ₀*L) ≤ b/8 := by
    calc
      _ ≤ 18*((1-d₁)*((ρ/100)*gain*L)/1000) :=
        mul_le_mul_of_nonneg_left hProfile.2 (by norm_num)
      _ = (1152/100000 : ℝ)*b := by dsimp only [b]; ring
      _ ≤ b/8 := by linarith only [hb]
  have hTotal : 64*b ≤ ρ*gain*L := by
    calc
      _ = (1-d₁)*(ρ*gain*L) := by dsimp only [b]; ring
      _ ≤ 1*(ρ*gain*L) := mul_le_mul_of_nonneg_right (by linarith only [hd₁]) (by positivity)
      _ = _ := one_mul _
  exact ⟨hb,hB1,hB2,hδBudget,hTotal⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
