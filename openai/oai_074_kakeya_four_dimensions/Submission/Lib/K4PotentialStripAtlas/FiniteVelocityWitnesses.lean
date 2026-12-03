/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/FiniteVelocityWitnesses.lean.
   Actual witness/polynomial certificate export; earlier provenance retained. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Mathlib

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The unchanged original interval caps select any fixed finite number
of actual separated velocities. This is used for every polynomial jet
order, rather than only quadratic interpolation. -/
theorem finite_separated_velocity_witnesses
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω)
    (v : Ω → ℝ) (r : ℝ) (cap : ENNReal)
    (hcap : ∀ w : ℝ, μ (A ∩ {p | |v p - w| ≤ r}) ≤ cap) :
    ∀ n : ℕ, (n : ENNReal) * cap < μ A →
      ∃ p : Fin n → Ω, (∀ i, p i ∈ A) ∧
        ∀ i j, i ≠ j → r < |v (p i) - v (p j)| := by
  classical
  intro n
  induction n with
  | zero =>
    intro hmass
    exact ⟨Fin.elim0, (by intro i; exact Fin.elim0 i), fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro hmass
    have hmass₀ : (n : ENNReal) * cap < μ A := by
      apply lt_of_le_of_lt ?_ hmass
      gcongr
      exact_mod_cast Nat.le_succ n
    obtain ⟨p, hpA, hpsep⟩ := ih hmass₀
    have hex : ∃ p₀ ∈ A, ∀ i, r < |v p₀ - v (p i)| := by
      by_contra hn
      have hcover : A ⊆ ⋃ i : Fin n, A ∩ {p₀ | |v p₀ - v (p i)| ≤ r} := by
        intro p₀ hp₀
        have hi : ∃ i, |v p₀ - v (p i)| ≤ r := by
          by_contra hi
          apply hn
          refine ⟨p₀, hp₀, ?_⟩
          intro i
          exact lt_of_not_ge (fun hh => hi ⟨i, hh⟩)
        obtain ⟨i, hi⟩ := hi
        exact mem_iUnion.mpr ⟨i, hp₀, hi⟩
      have hle : μ A ≤ (n : ENNReal) * cap := by
        calc
          _ ≤ μ (⋃ i : Fin n, A ∩ {p₀ | |v p₀ - v (p i)| ≤ r}) := measure_mono hcover
          _ ≤ ∑ i : Fin n, μ (A ∩ {p₀ | |v p₀ - v (p i)| ≤ r}) :=
            measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin n, cap := Finset.sum_le_sum fun i _ => hcap (v (p i))
          _ = _ := by simp [nsmul_eq_mul]
      exact hmass₀.not_ge hle
    obtain ⟨p₀, hp₀, hnew⟩ := hex
    refine ⟨Fin.cons p₀ p, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hp₀
      · exact hpA j
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro hij
          exact (hij rfl).elim
        · intro hij
          exact hnew j
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro hij
          simpa only [Fin.cons_succ, Fin.cons_zero, abs_sub_comm] using hnew i
        · intro hij
          exact hpsep i j (fun h => hij (congrArg Fin.succ h))

end

end Submission.Lib.K4PotentialStripAtlas
