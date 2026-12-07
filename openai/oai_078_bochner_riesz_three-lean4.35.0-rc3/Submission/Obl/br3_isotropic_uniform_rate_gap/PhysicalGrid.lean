import Submission.Obl.br3_isotropic_uniform_rate_gap.NestedGrid
import Submission.Obl.br3_isotropic_uniform_rate_gap.GridPacking
import Submission.Lib.BR3PacketFinite.Prediction

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- The physical time--position point attached to a particle and its sampled time. -/
def physicalObservation {Ω T : Type*} (particle : Ω → T) (c : Ω → ℝ)
    (V A : T → Fin 2 → ℝ) (ω : Ω) : Fin 3 → ℝ :=
  Fin.cases (c ω) (fun j => A (particle ω) j + c ω * V (particle ω) j)

/-- On one particle fiber and one time cell, physical point-cell ambiguity is
bounded independently of the precision, depth and number of particles. -/
theorem physicalPrefix_distance {Ω T : Type*} (particle : Ω → T) (c : Ω → ℝ)
    (V A : T → Fin 2 → ℝ) (M k N : ℕ) (hV : ∀ t j, |V t j| ≤ N)
    {ω ω' : Ω} (hT : particle ω' = particle ω)
    (hC : scalarPrefix M k (c ω') = scalarPrefix M k (c ω)) :
    ∀ j : Fin 3, |(vectorPrefix M k (physicalObservation particle c V A ω') j : ℝ) -
      vectorPrefix M k (physicalObservation particle c V A ω) j| ≤ (N : ℝ) + 1 := by
  have ht : |(M : ℝ) ^ k * c ω' - (M : ℝ) ^ k * c ω| < 1 :=
    Int.abs_sub_lt_one_of_floor_eq_floor hC
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · change |(scalarPrefix M k (c ω') : ℝ) - scalarPrefix M k (c ω)| ≤ _
    rw [hC, sub_self, abs_zero]
    positivity
  · change |(scalarPrefix M k (A (particle ω') j + c ω' * V (particle ω') j) : ℝ) -
        scalarPrefix M k (A (particle ω) j + c ω * V (particle ω) j)| ≤ _
    rw [hT]
    have hx : |(M : ℝ) ^ k * (A (particle ω) j + c ω' * V (particle ω) j) -
        (M : ℝ) ^ k * (A (particle ω) j + c ω * V (particle ω) j)| ≤ (N : ℝ) := by
      calc
        _ = |V (particle ω) j| * |(M : ℝ) ^ k * c ω' - (M : ℝ) ^ k * c ω| := by
          rw [← abs_mul]
          congr 1
          ring
        _ ≤ (N : ℝ) * 1 :=
          mul_le_mul (hV _ _) ht.le (abs_nonneg _) (Nat.cast_nonneg _)
        _ = _ := mul_one _
    have hh := Submission.Lib.BR3PacketFinite.floor_prediction_error hx
    unfold scalarPrefix
    exact_mod_cast hh

/-- The physical point prefix costs only a fixed amount beyond the exact
particle and its time prefix. -/
theorem physicalPrefix_condEnt_le {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (particle : Ω → T) (c : Ω → ℝ) (V A : T → Fin 2 → ℝ)
    (M k N : ℕ) (hV : ∀ t j, |V t j| ≤ N) :
    Obs.condEnt P (fun ω => vectorPrefix M k (physicalObservation particle c V A ω))
      (fun ω => (particle ω, scalarPrefix M k (c ω))) ≤ 3 * Real.log (2 * (N : ℝ) + 4) := by
  classical
  let point (ω : Ω) := vectorPrefix M k (physicalObservation particle c V A ω)
  have hcard (ω : Ω) (hω : 0 < P ω) :
      (((univ.filter (fun ω' => 0 < P ω' ∧
        (particle ω', scalarPrefix M k (c ω')) = (particle ω, scalarPrefix M k (c ω)))).image
          point).card : ℝ) ≤ (2 * (N : ℝ) + 4) ^ 3 := by
    calc
      _ ≤ (2 * ((N : ℝ) + 1) + 2) ^ 3 := by
        apply integer_box_card _ (fun j => (point ω j : ℝ)) (by positivity)
        intro v hv j
        obtain ⟨ω', hω', rfl⟩ := mem_image.mp hv
        have heq := (mem_filter.mp hω').2.2
        exact physicalPrefix_distance particle c V A M k N hV
          (congrArg Prod.fst heq) (congrArg Prod.snd heq) j
      _ = _ := by congr 1; ring
  have hh := Obs.condEnt_le_log_of_card hP point
    (fun ω => (particle ω, scalarPrefix M k (c ω))) hcard
  rw [hP1, mul_one, Real.log_pow] at hh
  exact hh

/-- Point entropy and time entropy conditioned on the particle differ by the
bounded physical-cell ambiguity above. -/
theorem physicalPrefix_time_entropy_gap {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (particle : Ω → T) (c : Ω → ℝ) (V A : T → Fin 2 → ℝ)
    (M k N : ℕ) (hV : ∀ t j, |V t j| ≤ N) :
    0 ≤ Obs.condEnt P (fun ω => vectorPrefix M k (physicalObservation particle c V A ω)) particle -
      Obs.condEnt P (fun ω => scalarPrefix M k (c ω)) particle ∧
    Obs.condEnt P (fun ω => vectorPrefix M k (physicalObservation particle c V A ω)) particle -
      Obs.condEnt P (fun ω => scalarPrefix M k (c ω)) particle ≤
        3 * Real.log (2 * (N : ℝ) + 4) := by
  classical
  let point (ω : Ω) := vectorPrefix M k (physicalObservation particle c V A ω)
  let time (ω : Ω) := scalarPrefix M k (c ω)
  have ht (ω : Ω) : point ω 0 = time ω := rfl
  have he : Obs.ent P (fun ω => (point ω, (particle ω, time ω))) =
      Obs.ent P (fun ω => (point ω, particle ω)) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, (ht ω').symm.trans ((congrFun h.1 0).trans (ht ω))⟩
  have hgap : Obs.condEnt P point particle - Obs.condEnt P time particle =
      Obs.condEnt P point (fun ω => (particle ω, time ω)) := by
    unfold Obs.condEnt
    rw [he, Obs.ent_pair_comm P particle time]
    ring
  have hl := Obs.condEnt_nonneg hP point (fun ω => (particle ω, time ω))
  have hu := physicalPrefix_condEnt_le P hP hP1 particle c V A M k N hV
  change 0 ≤ Obs.condEnt P point particle - Obs.condEnt P time particle ∧
    Obs.condEnt P point particle - Obs.condEnt P time particle ≤ _
  rw [hgap]
  exact ⟨hl, hu⟩

end Submission.Obl.br3_isotropic_uniform_rate_gap
