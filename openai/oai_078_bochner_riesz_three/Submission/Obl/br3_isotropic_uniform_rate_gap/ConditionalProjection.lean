import Submission.Obl.br3_isotropic_uniform_rate_gap.EntropyProjection

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport

/-- Changing observation values on zero-mass sample points does not change entropy. -/
theorem obs_ent_congr_support {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (P : Ω → ℝ) (X Y : Ω → A) (h : ∀ ω, P ω ≠ 0 → X ω = Y ω) :
    Obs.ent P X = Obs.ent P Y := by
  have hf (ω : Ω) (hω : P ω ≠ 0) : fiberMass P X (X ω) = fiberMass P Y (Y ω) := by
    unfold fiberMass
    apply sum_congr rfl
    intro ω' hω'
    by_cases hz : P ω' = 0
    · simp [hz]
    · rw [h ω hω, h ω' hz]
  unfold Obs.ent
  apply sum_congr rfl
  intro ω hω
  by_cases hz : P ω = 0
  · simp [hz]
  · rw [hf ω hz]

/-- The three-slope entropy bound is stable under arbitrary finite conditioning,
with a frame that can depend on the conditioning label. -/
theorem entropy_three_slopes_conditional {Ω K : Type*} [Fintype Ω] [DecidableEq K]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (Q : Ω → Fin 3 → ℤ) (base : Ω → K) (v : K → Fin 3 → Fin 2 → ℝ)
    (hv : ∀ b j k, |v b j k| ≤ 2) {D : ℝ} (hD : 0 < D)
    (hdet : ∀ ω, 0 < P ω → D ≤
      |Submission.Obl.br3_isotropic_grid_projections.directionDet (v (base ω))|) :
    2 * Obs.condEnt P Q base ≤
      (∑ j : Fin 3, Obs.condEnt P (fun ω =>
        Submission.Obl.br3_isotropic_grid_projections.interceptGrid (v (base ω)) j (Q ω)) base) +
        6 * Real.log (84 / D) + 3 * Real.log 441 := by
  classical
  let proj (j : Fin 3) (ω : Ω) :=
    Submission.Obl.br3_isotropic_grid_projections.interceptGrid (v (base ω)) j (Q ω)
  let err : ℝ := 6 * Real.log (84 / D) + 3 * Real.log 441
  have hcell (b : K) :
      fiberMass P base b * (2 * Obs.ent (Obs.condLaw P base b) Q) ≤
        fiberMass P base b * ((∑ j : Fin 3, Obs.ent (Obs.condLaw P base b) (proj j)) + err) := by
    by_cases hb : fiberMass P base b = 0
    · simp only [hb, zero_mul, le_refl]
    have hbpos : 0 < fiberMass P base b :=
      lt_of_le_of_ne (fiberMass_nonneg P base hP b) (Ne.symm hb)
    obtain ⟨ω, -, hω'⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
      (g := fun ω => if base ω = b then P ω else 0) (by simpa [fiberMass] using hbpos)
    have hbase : base ω = b := by
      by_contra hn
      simp [hn] at hω'
    have hω : 0 < P ω := by simpa [hbase] using hω'
    have hdetb : D ≤ |Submission.Obl.br3_isotropic_grid_projections.directionDet (v b)| := by
      simpa only [hbase] using hdet ω hω
    have hh := entropy_three_slopes (Obs.condLaw P base b)
      (Obs.condLaw_nonneg hP base b) (Obs.sum_condLaw base hb) Q (v b) (hv b) hD hdetb
    have heq (j : Fin 3) : Obs.ent (Obs.condLaw P base b) (proj j) =
        Obs.ent (Obs.condLaw P base b) (fun ω =>
          Submission.Obl.br3_isotropic_grid_projections.interceptGrid (v b) j (Q ω)) := by
      apply obs_ent_congr_support
      intro ω hω
      have hbase : base ω = b := by
        by_contra hn
        simp [Obs.condLaw, hn] at hω
      simp only [proj, hbase]
    have hsum : (∑ j : Fin 3, Obs.ent (Obs.condLaw P base b) (proj j)) =
        ∑ j : Fin 3, Obs.ent (Obs.condLaw P base b) (fun ω =>
          Submission.Obl.br3_isotropic_grid_projections.interceptGrid (v b) j (Q ω)) :=
      sum_congr rfl fun j _ => heq j
    rw [← hsum] at hh
    have hh' : 2 * Obs.ent (Obs.condLaw P base b) Q ≤
        (∑ j : Fin 3, Obs.ent (Obs.condLaw P base b) (proj j)) + err := by
      dsimp [err]
      linarith only [hh]
    exact mul_le_mul_of_nonneg_left hh' hbpos.le
  have hsum := sum_le_sum (s := univ.image base) (fun b _ => hcell b)
  have hlhs : (∑ b ∈ univ.image base, fiberMass P base b *
      (2 * Obs.ent (Obs.condLaw P base b) Q)) = 2 * Obs.condEnt P Q base := by
    rw [Obs.condEnt_eq_sum_condLaw hP Q base, mul_sum]
    apply sum_congr rfl
    intro b hb
    ring
  have hrhs : (∑ b ∈ univ.image base, fiberMass P base b *
      ((∑ j : Fin 3, Obs.ent (Obs.condLaw P base b) (proj j)) + err)) =
        (∑ j : Fin 3, Obs.condEnt P (proj j) base) + err := by
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [sum_fiberMass P base, hP1, one_mul]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    exact (Obs.condEnt_eq_sum_condLaw hP (proj j) base).symm
  rw [hlhs, hrhs] at hsum
  change 2 * Obs.condEnt P Q base ≤ (∑ j : Fin 3, Obs.condEnt P (proj j) base) +
    6 * Real.log (84 / D) + 3 * Real.log 441
  dsimp only [err] at hsum
  linarith only [hsum]

end Submission.Obl.br3_isotropic_uniform_rate_gap
