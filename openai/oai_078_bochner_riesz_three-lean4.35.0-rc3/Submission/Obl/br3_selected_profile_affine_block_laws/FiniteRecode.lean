/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteRecode.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FixedObservations

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A finite common sample may be recoded by a single Fin alphabet,
without forgetting any of its old or incoming observations. -/
noncomputable def finiteRecodeLaw {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    Fin (Fintype.card Ω) → ℝ := fun i => p ((Fintype.equivFin Ω).symm i)

theorem finiteRecodeLaw_nonneg {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (i : Fin (Fintype.card Ω)) : 0 ≤ finiteRecodeLaw p i := hp _

theorem finiteRecodeLaw_sum {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    (∑ i, finiteRecodeLaw p i) = ∑ ω, p ω :=
  (Fintype.equivFin Ω).symm.sum_comp p

theorem finiteRecodeLaw_push {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) :
    Obs.push (finiteRecodeLaw p) (Fintype.equivFin Ω).symm = p := by
  classical
  funext ω
  unfold Obs.push fiberMass finiteRecodeLaw
  rw [(Fintype.equivFin Ω).symm.sum_comp (fun z => if z = ω then p z else 0)]
  simp

theorem finiteRecodeLaw_marginal {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (p : Ω → ℝ) (particle : Ω → T) (i : T) :
    fiberMass (finiteRecodeLaw p) (fun j => particle ((Fintype.equivFin Ω).symm j)) i =
      fiberMass p particle i := by
  classical
  have hh := Obs.fiberMass_push (finiteRecodeLaw p) (Fintype.equivFin Ω).symm particle i
  rw [finiteRecodeLaw_push] at hh
  exact hh.symm

namespace ApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

noncomputable def finiteRecode (F : ApertureObservation ρ t L p particle V A) :
    ApertureObservation ρ t L (finiteRecodeLaw p)
      (fun j => particle ((Fintype.equivFin Ω).symm j)) V A :=
  F.pullback (finiteRecodeLaw p) (Fintype.equivFin Ω).symm (fun _ h => h)

theorem finiteRecode_score (F : ApertureObservation ρ t L p particle V A) (γ : ℝ) :
    F.finiteRecode.score γ = F.score γ := by
  classical
  exact F.pullback_score (finiteRecodeLaw p) (Fintype.equivFin Ω).symm
    (fun _ h => h) (finiteRecodeLaw_push p) γ

end ApertureObservation

namespace FixedApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

noncomputable def finiteRecode (F : FixedApertureObservation ρ t L p particle V A) :
    FixedApertureObservation ρ t L (finiteRecodeLaw p)
      (fun j => particle ((Fintype.equivFin Ω).symm j)) V A :=
  F.pullback (finiteRecodeLaw p) (Fintype.equivFin Ω).symm (fun _ h => h)

theorem finiteRecode_score (F : FixedApertureObservation ρ t L p particle V A) (γ : ℝ) :
    F.finiteRecode.score γ = F.score γ := F.obs.finiteRecode_score γ

end FixedApertureObservation
end Submission.Obl.br3_selected_profile_affine_block_laws
