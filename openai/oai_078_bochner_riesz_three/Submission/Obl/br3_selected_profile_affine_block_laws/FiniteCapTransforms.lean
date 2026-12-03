/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteCapTransforms.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit4cedd07.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteCapTransforms.lean. Written in this workspace by x0559.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalApertures
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteLocalization
import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalPredecessors
import Submission.Obl.br3_selected_profile_affine_block_laws.RetainedScores

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3RateModel Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- A fixed unit rotation changes neither cap dimensions nor cap level. -/
theorem capMassBound_rotate_unit {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A : Fin n → ℂ} (Q : ℂ) (hQ : ‖Q‖ = 1)
    (H : CapMassBound ρ γ L μ V A h) :
    CapMassBound ρ γ L μ (fun i => V i * Q) (fun i => A i * Q) h := by
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hQ
    exact zero_ne_one hQ
  intro B A' R Z W hB hBA hAL hR
  have hh := H B A' (Q * R) (Z / Q) (W / Q) hB hBA hAL (by simp only [norm_mul, hQ, hR, one_mul])
  have heq (v z : ℂ) : (v - z / Q) * (Q * R) = (v * Q - z) * R := by
    field_simp [hQ0]
  simpa only [heq] using hh

namespace FiniteCapData

variable {γ ρ a : ℝ} (F : Submission.Lib.BR3RateModel.FiniteCapData γ ρ a)

noncomputable def rotateUnit (Q : ℂ) (hQ : ‖Q‖ = 1) :
    Submission.Lib.BR3RateModel.FiniteCapData γ ρ a := by
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hQ
    exact zero_ne_one hQ
  refine {
    n := F.n, m := F.m, p := F.p, μ := F.μ, ν := F.ν
    V := fun i => F.V i * Q, A₀ := fun i => F.A₀ i * Q
    c := F.c, r := fun j => F.r j / Q
    z := fun j => F.z j * Q, w := fun j => F.w j * Q, h := F.h
    nonneg := F.nonneg, prob := F.prob, row := F.row, col := F.col
    norm := ?_, time := ?_, sep := F.sep, compat := ?_
    cap := capMassBound_rotate_unit Q hQ F.cap }
  · intro i
    simpa only [norm_mul, hQ, mul_one] using F.norm i
  · intro j
    exact ⟨(F.time j).1, by simp only [norm_div, (F.time j).2, hQ, div_one]⟩
  · intro i j hij
    have hv : ((F.V i * Q - F.z j * Q) * (F.r j / Q)) = (F.V i - F.z j) * F.r j := by
      field_simp [hQ0]
    have ha : ((F.A₀ i * Q + F.c j • (F.V i * Q) - F.w j * Q) * (F.r j / Q)) =
        (F.A₀ i + F.c j • F.V i - F.w j) * F.r j := by
      simp only [Complex.real_smul]
      field_simp [hQ0]
    rw [hv, ha]
    exact F.compat i j hij

theorem rotateUnit_excess (Q : ℂ) (hQ : ‖Q‖ = 1) :
    (rotateUnit F Q hQ).excess = F.excess := rfl

/-- Restrict to an actual column tag, preserving every original label
and its physical time; the cap level has the exact mass shift. -/
noncomputable def conditionColumn {J : Type} [DecidableEq J]
    (tag : Fin F.m → J) (q : J) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hq : 0 < fiberMass (Function.uncurry F.p) (fun ω => tag ω.2) q) :
    Submission.Lib.BR3RateModel.FiniteCapData γ ρ a := by
  let p := fun i j => Obs.condLaw (Function.uncurry F.p) (fun ω => tag ω.2) q (i, j)
  have hp : ∀ i j, 0 ≤ p i j := fun i j =>
    Obs.condLaw_nonneg (fun ω : Fin F.n × Fin F.m => F.nonneg ω.1 ω.2) _ _ _
  have hμ : fiberMass (Function.uncurry F.p) Prod.fst = F.μ := by
    funext i
    exact (Obs.fiberMass_tableLaw_fst F.p i).trans (F.row i).symm
  have hcap := conditional_particle_cap (Function.uncurry F.p) (fun ω => F.nonneg ω.1 ω.2)
    Prod.fst F.V F.A₀ (fun ω => tag ω.2) q hρ hρ1 hq (by rw [hμ]; exact F.cap)
  refine {
    n := F.n, m := F.m, p := p
    μ := fun i => ∑ j, p i j, ν := fun j => ∑ i, p i j
    V := F.V, A₀ := F.A₀, c := F.c, r := F.r, z := F.z, w := F.w
    h := F.h - Real.log (fiberMass (Function.uncurry F.p) (fun ω => tag ω.2) q) / Real.log (1 / ρ)
    nonneg := hp, prob := ?_, row := fun _ => rfl, col := fun _ => rfl
    norm := F.norm, time := F.time, sep := F.sep, compat := ?_, cap := ?_ }
  · simpa only [Fintype.sum_prod_type] using
      Obs.sum_condLaw (P := Function.uncurry F.p) (fun ω => tag ω.2) hq.ne'
  · intro i j hij
    exact F.compat i j (conditional_law_support (Function.uncurry F.p)
      (fun ω => F.nonneg ω.1 ω.2) (fun ω => tag ω.2) q (i, j) hij)
  · have hμ' : fiberMass (Obs.condLaw (Function.uncurry F.p) (fun ω => tag ω.2) q) Prod.fst =
        fun i => ∑ j, p i j := by
      funext i
      exact Obs.fiberMass_tableLaw_fst p i
    rw [hμ'] at hcap
    exact hcap

theorem conditionColumn_positive_tag {J : Type} [DecidableEq J]
    (tag : Fin F.m → J) (q : J) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hq : 0 < fiberMass (Function.uncurry F.p) (fun ω => tag ω.2) q)
    (i : Fin F.n) (j : Fin F.m) (hij : 0 < (conditionColumn F tag q hρ hρ1 hq).p i j) : tag j = q :=
  ((condLaw_pos_iff (Function.uncurry F.p) (fun ω => tag ω.2) q hq (i, j)).mp hij).1

theorem excess_eq_observationScore :
    F.excess = observationScore (Function.uncurry F.p) Prod.fst Prod.snd (fun ω => F.c ω.2)
      (fun _ => apertureWeight γ 0 a) (Real.log (1 / ρ)) - F.h := by
  have hs := (finiteCapAperture F).score_eq_obs
  rw [finiteCapAperture_score] at hs
  have hw : (∑ ω : Fin F.n × Fin F.m, F.p ω.1 ω.2 * apertureWeight γ 0 a) = apertureWeight γ 0 a := by
    rw [← sum_mul, Fintype.sum_prod_type, F.prob, one_mul]
  unfold observationScore Obs.score
  change F.excess = (∑ ω : Fin F.n × Fin F.m, F.p ω.1 ω.2 * apertureWeight γ 0 a) + _ - F.h
  rw [hw]
  dsimp only [finiteCapAperture] at hs
  exact (eq_sub_iff_add_eq).mpr hs

/-- A bounded finite column partition retains a positive class with a
near-critical excess, at the exact conditional cap level. -/
theorem exists_column_cell_near_excess {J : Type} [Fintype J] [DecidableEq J]
    (tag : Fin F.m → J) (hρ : 0 < ρ) (hρ1 : ρ < 1) {β η : ℝ} (hη : 0 < η)
    (hlower : β - η / 8 ≤ F.excess)
    (hcost : 4 * Obs.ent (Function.uncurry F.p) (fun ω => tag ω.2) / Real.log (1 / ρ) ≤ η / 8)
    (hupper : ∀ q (hq : 0 < fiberMass (Function.uncurry F.p) (fun ω => tag ω.2) q),
      (conditionColumn F tag q hρ hρ1 hq).excess ≤ β + η / 4) :
    ∃ q, ∃ hq : 0 < fiberMass (Function.uncurry F.p) (fun ω => tag ω.2) q,
      1 / (2 * (Fintype.card J : ℝ)) ≤ fiberMass (Function.uncurry F.p) (fun ω => tag ω.2) q ∧
        β - η ≤ (conditionColumn F tag q hρ hρ1 hq).excess := by
  let ell := Real.log (1 / ρ)
  have hell : 0 < ell := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hs := excess_eq_observationScore F
  have hp : ∀ ω : Fin F.n × Fin F.m, 0 ≤ Function.uncurry F.p ω := fun ω => F.nonneg ω.1 ω.2
  have hp1 : ∑ ω : Fin F.n × Fin F.m, Function.uncurry F.p ω = 1 := by
    rw [Fintype.sum_prod_type]
    exact F.prob
  obtain ⟨q, hq, hmass, hscore⟩ := exists_common_saturated_cell
    (I := Fin 1) (Function.uncurry F.p) hp hp1 Prod.fst
    (fun _ => Prod.snd) (fun _ ω => F.c ω.2) (fun _ _ => apertureWeight γ 0 a)
    (fun ω => tag ω.2) (fun _ => F.h + β)
    (ell := ell) (δ := η / 8) (κ := η / 4) (ε := η / 4) (η := η)
    hell (by positivity) hη le_rfl (by dsimp only [ell]; linarith only [hcost])
    (by intro i; linarith only [hs, hlower])
    (by
      intro i q hq
      have hc := excess_eq_observationScore (conditionColumn F tag q hρ hρ1 hq)
      change (conditionColumn F tag q hρ hρ1 hq).excess =
        observationScore (Obs.condLaw (Function.uncurry F.p) (fun ω => tag ω.2) q)
          Prod.fst Prod.snd (fun ω => F.c ω.2) (fun _ => apertureWeight γ 0 a) ell -
          (F.h - Real.log (fiberMass (Function.uncurry F.p) (fun ω => tag ω.2) q) / ell) at hc
      linarith only [hc, hupper q hq])
    (by norm_num; linarith)
  refine ⟨q, hq, hmass, ?_⟩
  have hsq := hscore 0
  have hc := excess_eq_observationScore (conditionColumn F tag q hρ hρ1 hq)
  change (conditionColumn F tag q hρ hρ1 hq).excess =
    observationScore (Obs.condLaw (Function.uncurry F.p) (fun ω => tag ω.2) q)
      Prod.fst Prod.snd (fun ω => F.c ω.2) (fun _ => apertureWeight γ 0 a) ell -
      (F.h - Real.log (fiberMass (Function.uncurry F.p) (fun ω => tag ω.2) q) / ell) at hc
  linarith only [hc, hsq]

end FiniteCapData

end Submission.Obl.br3_selected_profile_affine_block_laws
