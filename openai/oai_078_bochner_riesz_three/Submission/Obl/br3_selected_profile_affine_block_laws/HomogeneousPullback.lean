/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousPullback.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousPullback.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Lib.BR3Homogenization.ProfileSelection
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsFinite

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap

theorem homogeneous_table_push {Ω Ψ A B : Type*}
    [Fintype Ω] [Fintype Ψ] [Fintype A] [Fintype B] [DecidableEq Ψ]
    (p : Ω → ℝ) (f : Ω → Ψ) (X : Ψ → A) (Y : Ψ → B) :
    table (Obs.push p f) X Y = table p (X ∘ f) (Y ∘ f) := by
  classical
  funext x y
  simpa only [table, Submission.Lib.BR3PacketFinite.Information.fiberMass,
    Submission.Lib.BR3Transport.fiberMass, Function.comp_def, Prod.mk.injEq] using
    Obs.fiberMass_push p f (fun z => (X z, Y z)) (x, y)

theorem homogeneous_surprise_push {Ω Ψ A B : Type*}
    [Fintype Ω] [Fintype Ψ] [Fintype A] [Fintype B] [DecidableEq Ψ]
    (e : ℝ) (p : Ω → ℝ) (f : Ω → Ψ) (X : Ψ → A) (Y : Ψ → B) (ω : Ω) :
    surprise e (Obs.push p f) X Y (f ω) = surprise e p (X ∘ f) (Y ∘ f) ω := by
  simp only [surprise, homogeneous_table_push, Function.comp_def]

/-- Homogeneous conditional entropy and sampled surprise on the original
source law remain exactly the same on any finite extension of that law.
This carries initial homogeneity to the entire retained mesh sample. -/
theorem homogeneous_of_push {Ω Ψ A B : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (Ψ n)]
    [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, DecidableEq (Ψ n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ) (f : ∀ n, Ω n → Ψ n)
    (X : ∀ n, Ψ n → A n) (Y : ∀ n, Ψ n → B n) {d : ℝ}
    (H : Homogeneous e (fun n => Obs.push (p n) (f n)) X Y d) :
    Homogeneous e p (fun n => X n ∘ f n) (fun n => Y n ∘ f n) d := by
  classical
  constructor
  · simpa only [FiniteObservations.entropy, homogeneous_table_push] using H.1
  · intro δ hδ
    apply (H.2 δ hδ).congr'
    apply Eventually.of_forall
    intro n
    have hh := Obs.push_sum_mul (p n) (f n)
      (fun z => if δ < |surprise (e n) (Obs.push (p n) (f n)) (X n) (Y n) z - d|
        then 1 else 0)
    simpa only [mul_ite, mul_one, mul_zero, homogeneous_surprise_push] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
