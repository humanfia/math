/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalBroadScales.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalBroadScales.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GroupStage

/-! Actual support and grouping scales on two fixed original levels. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set

noncomputable section

set_option maxHeartbeats 1000000

structure OriginalCandidateScales {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (Nk L ρ Ξ α e : ℝ) (m : ℕ) (b : Fin p.C) where
  steps : ℕ
  gain : ℝ
  width : ℝ
  support_valid : p.lev b+steps < m
  old_below : a.level ≤ p.lev b
  gain_nonneg : 0 ≤ gain
  gain_lower : Ξ ≤ gain
  gain_upper : gain ≤ 1/8
  room : p.r (p.lev b)+2*gain*L ≤ L
  support_depth : p.r (p.lev b+steps)=p.r (p.lev b)+gain*L
  width_pos : 0 < width
  width_one : width ≤ 1
  width_fine : delta Nk (p.r (p.lev b+steps)) ≤ width
  depth : p.r a.level ≤ p.r (p.lev b)+gain*L
  own_fit : Nk^α*delta Nk (p.r a.level+e*
    (Real.log ((2:ℝ)^p.T a.level)/Real.log Nk)) ≤ width
  fit : ∀ τ : ℝ, 0 ≤ τ → Nk^α ≤ Nk^(ρ*Ξ*L+τ) ∧
    Nk^α*delta Nk (p.r a.level+e*
      (Real.log ((2:ℝ)^p.T a.level)/Real.log Nk))+width/2 ≤
        Nk^(ρ*Ξ*L+τ)*delta Nk (p.r (p.lev b)+gain*L)

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df qd α e H)

include hp ha in
/-- The extra smallness is chosen in `e0`, before the grid. Both levels
are literal original levels; the candidate gain is their exact depth
difference, which avoids a fixed-gain rounding cost. -/
theorem exists_original_candidate_scales {ρ u0 : ℝ} (hNk : 2 ≤ Nk) (hL : 0 < L)
    (hgrid : Grid κ₁ ρ m s Ξ δ₀ u0) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1/8) (hfitSmall : 2*Ξ ≤ e*κ₁^2/64)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hα : α ≤ groupToleranceBound L ρ Ξ)
    (hfour : 4 ≤ Nk^(Ξ*L/2)) (htwo : 2 ≤ Nk^(L/8))
    (b : Fin p.C) (hb : p.lev b = groupDepth m s κ₁ Ξ a.level) :
    Nonempty (OriginalCandidateScales p a Nk L ρ Ξ α e m b) := by
  have hΞ : 0 < Ξ := hgrid.2.1
  have hδΞ : δ₀ ≤ Ξ/100 := hgrid.2.2.2.2.2.2.2.2.2.1
  have hκsq : κ₁^2 ≤ κ₁ := by nlinarith
  have hsmall : 2*Ξ ≤ κ₁/512 := by
    have hh := mul_le_mul he1 hκsq (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1/8)
    linarith
  have hgrid2 : Grid κ₁ ρ m s (2*Ξ) δ₀ u0 := by
    obtain ⟨hm,hΞ0,hΞ8,hδ,hδρ,hev,hm2,hs,hmesh,hδ100,hδu,hδρ100,hu,huΞ⟩ := hgrid
    refine ⟨hm,by positivity,?_,hδ,?_,hev,hm2,hs,?_,?_,hδu,?_,hu,?_⟩
    · nlinarith
    · nlinarith
    · calc
        1/(m:ℝ) ≤ Ξ/κ₁ := hmesh
        _ ≤ 2*Ξ/κ₁ := by
          rw [mul_div_assoc]
          nlinarith [div_pos hΞ hκ]
    · nlinarith
    · nlinarith
    · nlinarith
  let j := groupDepth m s κ₁ Ξ a.level
  let j₂ := groupDepth m s κ₁ (2*Ξ) a.level
  obtain ⟨hij,hjm,hjlo,hjhi⟩ := groupDepth_nominal hgrid hκ (by linarith) a.level ha.1 ha.2.2.1
  obtain ⟨hi₂,hj₂m,h₂lo,h₂hi⟩ := groupDepth_nominal hgrid2 hκ hsmall a.level ha.1 ha.2.2.1
  simp only [show (3:ℝ)*(2*Ξ)/κ₁=6*Ξ/κ₁ by ring,
    show (4:ℝ)*(2*Ξ)/κ₁=8*Ξ/κ₁ by ring] at h₂lo h₂hi
  have hji₂ : j ≤ j₂ := Submission.Obl.k4_finite_affine_parent_sources.gridDepth_mono m s
    (by
      rw [show (4:ℝ)*(2*Ξ)/κ₁=8*(Ξ/κ₁) by ring,
        show (4:ℝ)*Ξ/κ₁=4*(Ξ/κ₁) by ring]
      nlinarith only [div_pos hΞ hκ])
  have hri := hp.level_bounds a.level ha.1
  have hrj := hp.level_bounds j hjm
  have hr₂ := hp.level_bounds j₂ hj₂m
  have hiAbs := abs_le.mp hri.1
  have hjAbs := abs_le.mp hrj.1
  have h₂Abs := abs_le.mp hr₂.1
  have hκΞ : Ξ ≤ Ξ/κ₁ := (le_div_iff₀ hκ).mpr (by nlinarith)
  have hΞκ : Ξ/κ₁ ≤ 1/1024 := (div_le_iff₀ hκ).mpr (by linarith)
  have h₂lo' : s a.level+6*(Ξ/κ₁) ≤ s j₂ := by simpa only [mul_div_assoc] using h₂lo
  have h₂hi' : s j₂ ≤ s a.level+8*(Ξ/κ₁) := by simpa only [mul_div_assoc] using h₂hi
  have hjlo' : s a.level+3*(Ξ/κ₁) ≤ s j := by simpa only [mul_div_assoc] using hjlo
  have hjhi' : s j ≤ s a.level+4*(Ξ/κ₁) := by simpa only [mul_div_assoc] using hjhi
  have hsdifflo : Ξ ≤ s j₂-s j-2*δ₀ := by
    nlinarith only [h₂lo',hjhi',hκΞ,hδΞ,hΞ]
  have hsdiffhi : s j₂-s j+2*δ₀ ≤ 1/8 := by
    nlinarith only [hjlo',h₂hi',hΞκ,hκΞ,hδΞ,hΞ]
  let ag := (p.r j₂-p.r j)/L
  have hagdepth : p.r j+ag*L=p.r j₂ := by dsimp only [ag]; field_simp; ring
  have haglo : Ξ ≤ ag := by
    apply (le_div_iff₀ hL).mpr
    have := mul_le_mul_of_nonneg_right hsdifflo hL.le
    nlinarith only [this,hjAbs,h₂Abs]
  have haghi : ag ≤ 1/8 := by
    apply (div_le_iff₀ hL).mpr
    have := mul_le_mul_of_nonneg_right hsdiffhi hL.le
    nlinarith only [this,hjAbs,h₂Abs]
  have hroom : p.r j+2*ag*L ≤ L := by
    have hnomroom : 2*s j₂-s j+3*δ₀ ≤ 1 := by
      nlinarith only [hjlo',h₂hi',hΞκ,hκΞ,hδΞ,hΞ,ha.2.2.1]
    have := mul_le_mul_of_nonneg_right hnomroom hL.le
    nlinarith only [this,hjAbs,h₂Abs,hagdepth]
  have hdepth : p.r a.level ≤ p.r j₂ := by
    have hnomdepth : s a.level+2*δ₀ ≤ s j₂ := by
      nlinarith only [h₂lo',hκΞ,hδΞ,hΞ]
    have := mul_le_mul_of_nonneg_right hnomdepth hL.le
    nlinarith only [this,hiAbs,h₂Abs]
  have hlogN : 0 < Real.log Nk := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < Nk^((κ₁*s a.level-δ₀)*L)) hri.2.2.1
  rw [Real.log_rpow (by linarith : 0 < Nk)] at hlog
  have hclock : (κ₁*s a.level-δ₀)*L ≤ Real.log ((2:ℝ)^p.T a.level)/Real.log Nk :=
    (le_div_iff₀ hlogN).mpr (by nlinarith)
  have hprecision : (p.r j₂-Ξ*L)+2*Ξ*L ≤ p.r a.level+
      e*(Real.log ((2:ℝ)^p.T a.level)/Real.log Nk) := by
    have hfit16 : 32*Ξ/κ₁ ≤ e*κ₁/4 := by
      apply (div_le_iff₀ hκ).mpr
      nlinarith only [hfitSmall]
    have hnomfit : s j₂+δ₀+Ξ ≤ s a.level-δ₀+e*(κ₁*s a.level-δ₀) := by
      have heδ : e*δ₀ ≤ δ₀/8 := by
        nlinarith only [mul_le_mul_of_nonneg_right he1 hgrid.2.2.2.1.le]
      have hmul := mul_le_mul_of_nonneg_left ha.2.1 (mul_nonneg he.le hκ.le)
      have hfit16' : 32*(Ξ/κ₁) ≤ e*κ₁/4 := by simpa only [mul_div_assoc] using hfit16
      nlinarith only [h₂hi',hmul,hfit16',hδΞ,hκΞ,hΞ,heδ]
    have := mul_le_mul_of_nonneg_right hnomfit hL.le
    nlinarith only [this,hiAbs,h₂Abs,mul_le_mul_of_nonneg_left hclock he.le]
  have hlow : L/8 ≤ (p.r j₂-Ξ*L)+Ξ*L-ρ*Ξ*L := by
    have hnomlow : (1:ℝ)/8 ≤ s j₂-δ₀-ρ*Ξ := by
      nlinarith only [h₂lo',ha.2.1,hδΞ,hκΞ,hΞ,mul_le_of_le_one_left hΞ.le hρ1]
    have := mul_le_mul_of_nonneg_right hnomlow hL.le
    nlinarith only [this,h₂Abs]
  have hα0 : α ≤ ρ*Ξ*L := hα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαΞ : α ≤ Ξ*L/4 := by
    have := hα.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  obtain ⟨hwidth,hwidth1,hbudget⟩ := groupWidth_budget hNk hL hΞ hρ hα0 hαΞ
    hprecision hlow hfour htwo
  let w := groupWidth Nk L ρ Ξ (p.r j₂-Ξ*L)
  have hwdef : w = Nk^(ρ*Ξ*L)*delta Nk (p.r j₂) := by
    dsimp only [w,groupWidth]
    rw [show p.r j₂-Ξ*L+Ξ*L=p.r j₂ by ring]
  have hown := (hbudget 0 le_rfl).2
  rw [add_zero] at hown
  have hwown : Nk^α*delta Nk (p.r a.level+e*
      (Real.log ((2:ℝ)^p.T a.level)/Real.log Nk)) ≤ w := by
    change _ ≤ Nk^(ρ*Ξ*L)*delta Nk ((p.r j₂-Ξ*L)+Ξ*L) at hown
    change _ ≤ w
    change _ ≤ w at hown
    linarith [hwidth]
  refine ⟨⟨j₂-j,ag,w,?_,?_,hΞ.le.trans haglo,haglo,haghi,?_,?_,hwidth,hwidth1,?_,?_,hwown,?_⟩⟩
  · rw [hb]
    dsimp only [j]
    rw [Nat.add_sub_of_le hji₂]
    exact hj₂m
  · rw [hb]
    exact hij.le
  · simpa only [hb] using hroom
  · rw [hb,Nat.add_sub_of_le hji₂]
    exact hagdepth.symm
  · rw [hb,Nat.add_sub_of_le hji₂,hwdef]
    exact le_mul_of_one_le_left (by
      unfold delta Submission.Obl.k4_quadratic_finite_greedy_cover.δ
      positivity) (Real.one_le_rpow (by linarith) (by positivity))
  · rw [hb,hagdepth]
    exact hdepth
  · intro τ hτ
    have hh := hbudget τ hτ
    rw [show (p.r j₂-Ξ*L)+Ξ*L=p.r j₂ by ring] at hh
    simpa only [hb,show groupDepth m s κ₁ Ξ a.level=j from rfl,hagdepth,w] using hh

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
