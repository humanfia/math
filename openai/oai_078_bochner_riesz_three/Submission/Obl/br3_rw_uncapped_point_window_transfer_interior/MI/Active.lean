/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Active.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Product
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Asymptotics

/-!
# The product inequality on the active windows

Only the active (long) windows need an estimate. On an active window of mesh
`σ` with weighted configurations of ball constant `A ≤ σ^(-ν)` and an admissible
cardinality bound `C (8σ)^(-b+α) m ≤ #union`, the window term is at least
`(b - α') log (1/σ) (1 - β)` minus one, with the explicit small bad mass
`β = levels σ * σ^μ + 36 σ^(-2) 2^(-levels σ)`, as soon as the three scalar
conditions of `window_params_small` hold at `σ`.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped Classical

/-- The explicit bad mass at mesh `σ`. -/
noncomputable def badMass (μ σ : ℝ) : ℝ :=
  (levels σ : ℝ) * σ ^ μ + 36 / σ ^ 2 * (1 / 2 : ℝ) ^ levels σ

variable {N : ℕ} {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}

/-- The product inequality where the active windows carry weighted
configurations and admissible cardinality bounds. -/
theorem log_union_ge_active (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m)
    (J : ℕ) (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1))
    (hreg : ∀ i < J, RegAt N (lev (i + 1)) P)
    (active : ℕ → Prop) [DecidablePred active]
    (A K s v b α α' μ η' C : ℕ → ℝ) (Extra : ℕ → Finset Plane → Prop)
    (hExtra_mono : ∀ i < J, active i → ∀ A' B', A' ⊆ B' → Extra i B' → Extra i A')
    (hX : ∀ i < J, active i → ∀ (P' : Finset Plane) (m' : ℕ) (T' : Plane → Finset Plane),
      Adm (wmesh N (lev i) (lev (i + 1))) (η' i) (K i) (s i) (v i) P' m' T' → Extra i P' →
        C i * (8 * wmesh N (lev i) (lev (i + 1))) ^ (-b i + α i) * m' ≤
          ((P'.biUnion T').card : ℝ))
    (hW : ∀ i < J, active i → ∀ x₀ ∈ P,
      WCfg (wmesh N (lev i) (lev (i + 1))) (A i) (K i) (s i) (v i)
        (wY N (lev i) (lev (i + 1)) P x₀) (wSp N (lev i) (lev (i + 1)) P T x₀)
        (wν N (lev i) (lev (i + 1)) P T m x₀))
    (hWex : ∀ i < J, active i → ∀ x₀ ∈ P, Extra i (wY N (lev i) (lev (i + 1)) P x₀))
    (hbα : ∀ i < J, active i → α' i ≤ b i)
    (hμ : ∀ i < J, active i → 0 < μ i)
    (hcard : ∀ i < J, active i → 4 < wmesh N (lev i) (lev (i + 1)) ^ μ i *
      (C i * (8 * wmesh N (lev i) (lev (i + 1))) ^ (-b i + α i)) *
        wmesh N (lev i) (lev (i + 1)) ^ (b i - α' i))
    (hball : ∀ i < J, active i →
      4 / wmesh N (lev i) (lev (i + 1)) ^ μ i * A i ≤
        wmesh N (lev i) (lev (i + 1)) ^ (-η' i)) :
    Real.log m + ∑ i ∈ Finset.range J, (if active i then (b i - α' i) *
        Real.log (1 / wmesh N (lev i) (lev (i + 1))) *
          (1 - badMass (μ i) (wmesh N (lev i) (lev (i + 1)))) else 0) - J ≤
      Real.log ((P.biUnion T).card) := by
  have hσpos : ∀ i, 0 < wmesh N (lev i) (lev (i + 1)) := fun i => by
    unfold wmesh
    have := Submission.Obl.br3_rw_multiscale_of_expansion.mesh_pos N (lev (i + 1) - lev i)
    positivity
  have hσ1 : ∀ i, wmesh N (lev i) (lev (i + 1)) ≤ 1 := fun i => by
    unfold wmesh Submission.Obl.br3_rw_multiscale_of_expansion.mesh
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (N * (lev (i + 1) - lev i)) := one_le_pow₀ (by norm_num)
    rw [div_div, div_le_one (by positivity)]
    nlinarith
  have h := log_union_ge_mixed (N := N) hP hm hT J lev hmono hreg active
    (fun i => (b i - α' i) * Real.log (1 / wmesh N (lev i) (lev (i + 1))))
    (fun i => badMass (μ i) (wmesh N (lev i) (lev (i + 1))))
    (fun i hi ha => mul_nonneg (sub_nonneg.mpr (hbα i hi ha))
      (Real.log_nonneg (by rw [one_div, one_le_inv₀ (hσpos i)]; exact hσ1 i)))
    (fun i hi ha x₀ hx₀ => by
      set σ := wmesh N (lev i) (lev (i + 1)) with hσ
      have hθ : 0 < σ ^ (b i - α' i) := Real.rpow_pos_of_pos (hσpos i) _
      have hexp : Real.exp (-((b i - α' i) * Real.log (1 / σ))) = σ ^ (b i - α' i) := by
        rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.rpow_def_of_pos (hσpos i),
          mul_comm]
      rw [hexp]
      have := bad_mass_le (hσpos i) (hσ1 i) hθ (Real.rpow_pos_of_pos (hσpos i) (μ i))
        (Extra i) (hExtra_mono i hi ha) (X := C i * (8 * σ) ^ (-b i + α i))
        (fun P' m' T' hadm hex => hX i hi ha P' m' T' hadm hex)
        (hW i hi ha x₀ hx₀) (hWex i hi ha x₀ hx₀) (hball i hi ha)
        (by
          have h1 := hcard i hi ha
          linarith only [h1])
        (levels σ)
      unfold badMass
      exact this)
  exact h

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
