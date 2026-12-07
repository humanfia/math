import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousBoundedRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.TupleRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Forgetting one bounded data component from an augmented parent costs
at most that component's entropy, in the reverse direction only. -/
theorem obs_parent_forget_data_bounds {Ω E D L : Type*} [Fintype Ω]
    [DecidableEq E] [DecidableEq D] [DecidableEq L]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → E) (data : Ω → D) (label : Ω → L) :
    Obs.condEnt p (fun ω => (base ω, label ω)) (fun ω => (base ω, (data ω, label ω))) = 0 ∧
      Obs.condEnt p (fun ω => (base ω, (data ω, label ω))) (fun ω => (base ω, label ω)) ≤
        Obs.ent p data := by
  constructor
  · apply obs_condEnt_of_factor p
      (fun ω => (base ω, label ω)) (fun ω => (base ω, (data ω, label ω)))
    intro ω ω' h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2⟩
  · have hh := Obs.condEnt_le_ent hp hp1 data (fun ω => (base ω, label ω))
    have heq : Obs.ent p (fun ω => ((base ω, (data ω, label ω)), (base ω, label ω))) =
        Obs.ent p (fun ω => (data ω, (base ω, label ω))) := by
      apply Obs.ent_congr
      intro ω ω'
      simp only [Prod.mk.injEq]
      tauto
    unfold Obs.condEnt at hh ⊢
    rwa [heq]

/-- Bounded two-way parent recovery preserves the original homogeneous
child exponent, including its sampled-surprise concentration. -/
theorem homogeneous_same_child_of_bounded_parent_recovery {Ω P P' X : ℕ → Type*}
    [∀ l, Fintype (Ω l)] [∀ l, Fintype (P l)] [∀ l, Fintype (P' l)] [∀ l, Fintype (X l)]
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε1 : ∀ l, ε l < 1)
    (hlim : Tendsto ε atTop (𝓝 0))
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (parent : ∀ l, Ω l → P l) (parent' : ∀ l, Ω l → P' l) (child : ∀ l, Ω l → X l)
    {a C : ℝ} (H : Homogeneous ε p parent' child a)
    (hC : ∀ᶠ l in atTop,
      Obs.condEnt (p l) (parent l) (parent' l) +
        Obs.condEnt (p l) (parent' l) (parent l) ≤ C) :
    Homogeneous ε p parent child a := by
  apply homogeneous_of_recovery_limit ε p parent child parent' child hp hp1 hε hε1 H
  let cost := fun l =>
    Obs.condEnt (p l) (fun ω => (parent l ω, child l ω))
      (fun ω => (parent' l ω, child l ω)) +
    Obs.condEnt (p l) (fun ω => (parent' l ω, child l ω))
      (fun ω => (parent l ω, child l ω)) +
    (Obs.condEnt (p l) (parent l) (parent' l) +
      Obs.condEnt (p l) (parent' l) (parent l))
  have hell (l : ℕ) : 0 < Real.log (1 / ε l) := Real.log_pos ((one_lt_div (hε l)).mpr (hε1 l))
  have hcost (l : ℕ) : 0 ≤ cost l :=
    add_nonneg (add_nonneg (Obs.condEnt_nonneg (hp l) _ _) (Obs.condEnt_nonneg (hp l) _ _))
      (add_nonneg (Obs.condEnt_nonneg (hp l) _ _) (Obs.condEnt_nonneg (hp l) _ _))
  have hbound : ∀ᶠ l in atTop, cost l ≤ 2 * C := by
    filter_upwards [hC] with l hl
    have hz := obs_condEnt_of_factor (p l) (child l) (child l) (fun _ _ h => h)
    have h1 := obs_condEnt_pair_recovery_le (p l) (hp l) (hp1 l)
      (parent l) (child l) (parent' l) (child l)
    have h2 := obs_condEnt_pair_recovery_le (p l) (hp l) (hp1 l)
      (parent' l) (child l) (parent l) (child l)
    dsimp only [cost]
    rw [hz, add_zero] at h1 h2
    linarith only [h1, h2, hl]
  change Tendsto (fun l => cost l / Real.log (1 / ε l)) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun l => div_nonneg (hcost l) (hell l).le) ?_
    (show Tendsto (fun l => (2 * C) / Real.log (1 / ε l)) atTop (𝓝 (0 : ℝ)) from
      tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hε hlim))
  filter_upwards [hbound] with l hl
  exact div_le_div_of_nonneg_right hl (hell l).le

end Submission.Obl.br3_selected_profile_affine_block_laws
