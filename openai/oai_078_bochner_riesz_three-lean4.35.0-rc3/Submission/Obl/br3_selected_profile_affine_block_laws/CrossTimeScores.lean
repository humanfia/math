/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CrossTimeScores.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/CrossTimeScores.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CrossTimeApertures

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical
open Finset MeasureTheory
open Submission.Lib.BR3Transport (RootBound apertureWeight InRectangle)
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3ApertureCoherence
open Submission.Lib.BR3PacketFinite.Information

namespace CrossTimeAperturePair

variable {ρ r t L br er bt et : ℝ} (S : CrossTimeAperturePair ρ r t L br er bt et)

noncomputable def leftData : ApertureData ρ r L := by
  apply apertureOfFiniteLaw S.p S.T S.left S.V S.A₀ (fun _ => br) (fun _ => br + er)
    (fun j => S.coarsePhysical (S.leftTime j)) S.r₁ S.z₁ S.w₁ S.nonneg S.prob S.norm
  · intro j
    exact ⟨S.shape₁.1, by linarith [S.shape₁.2.1], S.shape₁.2.2, S.coarse_bounds _, S.frame₁ _⟩
  · intro j l hjl
    exact S.coarse_sep _ _ hjl
  · intro ω hω
    simpa only [← S.left_time ω hω] using S.compat₁ ω hω

noncomputable def rightData (hfine : ∀ j, S.finePhysical j ∈ Set.Icc (0 : ℝ) 1) : ApertureData ρ t L := by
  apply apertureOfFiniteLaw S.p S.T S.right S.V S.A₀ (fun _ => bt) (fun _ => bt + et)
    (fun j => S.finePhysical (S.fineTime j)) S.r₂ S.z₂ S.w₂ S.nonneg S.prob S.norm
  · intro j
    exact ⟨S.shape₂.1, by linarith [S.shape₂.2.1], S.shape₂.2.2, hfine _, S.frame₂ _⟩
  · intro j l hjl
    exact S.fine_sep _ _ hjl
  · exact S.compat₂

theorem leftData_particleLaw : S.leftData.μ = fiberMass S.p S.T := by
  funext i
  unfold leftData
  exact apertureOfFiniteLaw_particle_marginal ..

theorem rightData_particleLaw (hfine : ∀ j, S.finePhysical j ∈ Set.Icc (0 : ℝ) 1) :
    (S.rightData hfine).μ = fiberMass S.p S.T := by
  funext i
  unfold rightData
  exact apertureOfFiniteLaw_particle_marginal ..

theorem leftData_score {γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) : S.leftData.score γ = S.leftScore γ := by
  have hshape (j : Fin S.M) : 0 ≤ br ∧ br ≤ br + er ∧ br + er + r ≤ L ∧
      S.coarsePhysical (S.leftTime j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖S.r₁ j‖ = 1 :=
    ⟨S.shape₁.1, by linarith [S.shape₁.2.1], S.shape₁.2.2, S.coarse_bounds _, S.frame₁ _⟩
  have hsep (j l : Fin S.M) (hjl : S.coarsePhysical (S.leftTime j) ≠ S.coarsePhysical (S.leftTime l)) :
      ρ ^ r ≤ |S.coarsePhysical (S.leftTime j) - S.coarsePhysical (S.leftTime l)| := S.coarse_sep _ _ hjl
  have hcompat (ω : Fin S.N) (hω : 0 < S.p ω) :
      InRectangle (S.V (S.T ω)) (S.z₁ (S.left ω)) (S.r₁ (S.left ω)) (ρ ^ br) (ρ ^ (br + er)) ∧
      InRectangle (S.A₀ (S.T ω) + S.coarsePhysical (S.leftTime (S.left ω)) • S.V (S.T ω))
        (S.w₁ (S.left ω)) (S.r₁ (S.left ω)) (ρ ^ (br + r)) (ρ ^ (br + er + r)) := by
    simpa only [← S.left_time ω hω] using S.compat₁ ω hω
  have hh := apertureOfFiniteLaw_information_score (γ := γ) hρ hρ1 S.p S.T S.left S.leftTime
    S.coarsePhysical S.coarse_injective S.V S.A₀ (fun _ => br) (fun _ => br + er)
    S.r₁ S.z₁ S.w₁ S.nonneg S.prob S.norm hshape hsep hcompat
  have hmean : (∑ ω, S.p ω * apertureWeight γ br (br + er)) = apertureWeight γ br (br + er) := by
    rw [← sum_mul, S.prob, one_mul]
  have hclock : conditional (tableMeasure S.p) (S.leftTime ∘ S.left) S.T =
      conditional (tableMeasure S.p) S.time S.T := by
    apply conditional_congr_ae (tableMeasure S.p) _ Filter.EventuallyEq.rfl
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive S.p S.nonneg] with ω hω
    exact (S.left_time ω hω).symm
  rw [hmean, hclock] at hh
  exact hh

theorem rightData_score {γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hfine : ∀ j, S.finePhysical j ∈ Set.Icc (0 : ℝ) 1) :
    (S.rightData hfine).score γ = S.rightScore γ := by
  have hshape (j : Fin S.K) : 0 ≤ bt ∧ bt ≤ bt + et ∧ bt + et + t ≤ L ∧
      S.finePhysical (S.fineTime j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖S.r₂ j‖ = 1 :=
    ⟨S.shape₂.1, by linarith [S.shape₂.2.1], S.shape₂.2.2, hfine _, S.frame₂ _⟩
  have hsep (j l : Fin S.K) (hjl : S.finePhysical (S.fineTime j) ≠ S.finePhysical (S.fineTime l)) :
      ρ ^ t ≤ |S.finePhysical (S.fineTime j) - S.finePhysical (S.fineTime l)| := S.fine_sep _ _ hjl
  have hh := apertureOfFiniteLaw_information_score (γ := γ) hρ hρ1 S.p S.T S.right S.fineTime
    S.finePhysical S.fine_injective S.V S.A₀ (fun _ => bt) (fun _ => bt + et)
    S.r₂ S.z₂ S.w₂ S.nonneg S.prob S.norm hshape hsep S.compat₂
  have hmean : (∑ ω, S.p ω * apertureWeight γ bt (bt + et)) = apertureWeight γ bt (bt + et) := by
    rw [← sum_mul, S.prob, one_mul]
  rw [hmean] at hh
  exact hh

theorem actualRootBound {γ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    RootBound ρ γ L (fiberMass S.p S.T) S.V S.A₀ (S.root γ) :=
  (S.convertedPair hρ).actualRootBound hρ hρ1 hγ hγ1

theorem leftScore_upper {γ β κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (Hap : ∀ F : ApertureData ρ r L, ∀ h : ℝ,
      RootBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * r + κ) :
    S.leftScore γ ≤ S.root γ + β * r + κ := by
  rw [← S.leftData_score hρ hρ1]
  apply Hap
  rw [S.leftData_particleLaw]
  exact S.actualRootBound hρ hρ1 hγ hγ1

theorem rightScore_upper {γ β κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hfine : ∀ j, S.finePhysical j ∈ Set.Icc (0 : ℝ) 1)
    (Hap : ∀ F : ApertureData ρ t L, ∀ h : ℝ,
      RootBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ) :
    S.rightScore γ ≤ S.root γ + β * t + κ := by
  rw [← S.rightData_score hρ hρ1 hfine]
  apply Hap
  rw [S.rightData_particleLaw hfine]
  exact S.actualRootBound hρ hρ1 hγ hγ1

noncomputable def leftDeficit (γ β : ℝ) : ℝ := S.root γ + β * r - S.leftScore γ
noncomputable def rightDeficit (γ β : ℝ) : ℝ := S.root γ + β * t - S.rightScore γ

end CrossTimeAperturePair

end Submission.Obl.br3_selected_profile_affine_block_laws
