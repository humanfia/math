import Submission.Obl.br3_isotropic_uniform_rate_gap.ConditionalProjection

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport

/-- Sum a cellwise entropy inequality against the actual conditioning marginal. -/
theorem obs_average_conditional_inequality {Ω K I A B : Type*} [Fintype Ω] [Fintype I]
    [DecidableEq K] [DecidableEq A] [DecidableEq B]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (base : Ω → K) (Q : Ω → A) (R : I → Ω → B) (c E : ℝ) (penalty : K → ℝ)
    (hc : ∀ b, 0 < fiberMass P base b →
      c * Obs.ent (Obs.condLaw P base b) Q ≤
        (∑ i, Obs.ent (Obs.condLaw P base b) (R i)) + E + penalty b) :
    c * Obs.condEnt P Q base ≤ (∑ i, Obs.condEnt P (R i) base) + E +
      ∑ b ∈ univ.image base, fiberMass P base b * penalty b := by
  have hcell (b : K) : fiberMass P base b * (c * Obs.ent (Obs.condLaw P base b) Q) ≤
      fiberMass P base b * ((∑ i, Obs.ent (Obs.condLaw P base b) (R i)) + E + penalty b) := by
    by_cases hb : fiberMass P base b = 0
    · simp [hb]
    · exact mul_le_mul_of_nonneg_left
        (hc b (lt_of_le_of_ne (fiberMass_nonneg P base hP b) (Ne.symm hb)))
        (fiberMass_nonneg P base hP b)
  have hh := sum_le_sum (s := univ.image base) (fun b _ => hcell b)
  have hlhs : (∑ b ∈ univ.image base, fiberMass P base b *
      (c * Obs.ent (Obs.condLaw P base b) Q)) = c * Obs.condEnt P Q base := by
    rw [Obs.condEnt_eq_sum_condLaw hP Q base, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have hrhs : (∑ b ∈ univ.image base, fiberMass P base b *
      ((∑ i, Obs.ent (Obs.condLaw P base b) (R i)) + E + penalty b)) =
      (∑ i, Obs.condEnt P (R i) base) + E +
        ∑ b ∈ univ.image base, fiberMass P base b * penalty b := by
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [sum_fiberMass P base, hP1, one_mul]
    congr 2
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (Obs.condEnt_eq_sum_condLaw hP (R i) base).symm
  rwa [hlhs, hrhs] at hh

/-- A frame parameter can be fixed inside its own conditional law. -/
theorem obs_ent_condLaw_parameter {Ω K A : Type*} [Fintype Ω]
    [DecidableEq K] [DecidableEq A] (P : Ω → ℝ) (base : Ω → K) (b : K)
    (F : K → Ω → A) :
    Obs.ent (Obs.condLaw P base b) (fun ω => F (base ω) ω) =
      Obs.ent (Obs.condLaw P base b) (F b) := by
  apply obs_ent_congr_support
  intro ω hω
  have hb : base ω = b := by
    by_contra hn
    simp [Obs.condLaw, hn] at hω
  rw [hb]

/-- The entropy projection estimate allows a small mass of nontransverse slope
tuples, charged only their point-entropy capacity. -/
theorem entropy_three_slopes_with_exception {Ω K : Type*} [Fintype Ω] [DecidableEq K]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (Q : Ω → Fin 3 → ℤ) (base : Ω → K) (v : K → Fin 3 → Fin 2 → ℝ)
    (hv : ∀ b j k, |v b j k| ≤ 2) {D : ℝ} (hD : 0 < D) (hD1 : D ≤ 1)
    (Good : K → Prop) [DecidablePred Good]
    (hdet : ∀ ω, 0 < P ω → Good (base ω) → D ≤
      |Submission.Obl.br3_isotropic_grid_projections.directionDet (v (base ω))|)
    (L : ℝ) (hcap : ∀ b, 0 < fiberMass P base b → Obs.ent (Obs.condLaw P base b) Q ≤ L) :
    2 * Obs.condEnt P Q base ≤
      (∑ j : Fin 3, Obs.condEnt P (fun ω =>
        Submission.Obl.br3_isotropic_grid_projections.interceptGrid (v (base ω)) j (Q ω)) base) +
        (6 * Real.log (84 / D) + 3 * Real.log 441) +
          2 * L * (∑ b ∈ univ.image base, if Good b then 0 else fiberMass P base b) := by
  classical
  let proj (j : Fin 3) (ω : Ω) :=
    Submission.Obl.br3_isotropic_grid_projections.interceptGrid (v (base ω)) j (Q ω)
  let err : ℝ := 6 * Real.log (84 / D) + 3 * Real.log 441
  have herr : 0 ≤ err := by
    have hlogD : 0 ≤ Real.log (84 / D) := Real.log_nonneg ((le_div_iff₀ hD).mpr (by linarith))
    have hlogC : 0 ≤ Real.log 441 := Real.log_nonneg (by norm_num)
    dsimp [err]
    positivity
  have hcell (b : K) (hb : 0 < fiberMass P base b) :
      2 * Obs.ent (Obs.condLaw P base b) Q ≤
        (∑ j : Fin 3, Obs.ent (Obs.condLaw P base b) (proj j)) + err +
          (if Good b then 0 else 2 * L) := by
    have hpc := Obs.condLaw_nonneg hP base b
    have hpc1 := Obs.sum_condLaw (P := P) base hb.ne'
    by_cases hg : Good b
    · obtain ⟨ω, -, hω'⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
        (g := fun ω => if base ω = b then P ω else 0) (by simpa [fiberMass] using hb)
      have hbase : base ω = b := by by_contra hn; simp [hn] at hω'
      have hω : 0 < P ω := by simpa [hbase] using hω'
      have hdetb : D ≤ |Submission.Obl.br3_isotropic_grid_projections.directionDet (v b)| := by
        simpa [hbase] using hdet ω hω (by simpa [hbase] using hg)
      have hh := entropy_three_slopes (Obs.condLaw P base b) hpc hpc1 Q (v b) (hv b) hD hdetb
      have hproj (j : Fin 3) : Obs.ent (Obs.condLaw P base b) (proj j) =
          Obs.ent (Obs.condLaw P base b) (fun ω =>
            Submission.Obl.br3_isotropic_grid_projections.interceptGrid (v b) j (Q ω)) :=
        obs_ent_condLaw_parameter P base b
          (fun b ω => Submission.Obl.br3_isotropic_grid_projections.interceptGrid (v b) j (Q ω))
      have hsum := sum_congr (s₁ := univ) rfl (fun j _ => hproj j)
      rw [← hsum] at hh
      rw [if_pos hg, add_zero]
      dsimp only [err]
      linarith only [hh]
    · have hnonneg : 0 ≤ ∑ j : Fin 3, Obs.ent (Obs.condLaw P base b) (proj j) :=
        sum_nonneg fun j _ => Obs.ent_nonneg hpc hpc1 (proj j)
      rw [if_neg hg]
      linarith only [hcap b hb, hnonneg, herr]
  have hh := obs_average_conditional_inequality P hP hP1 base Q proj 2 err
    (fun b => if Good b then 0 else 2 * L) hcell
  have hpen : (∑ b ∈ univ.image base, fiberMass P base b * (if Good b then 0 else 2 * L)) =
      2 * L * (∑ b ∈ univ.image base, if Good b then 0 else fiberMass P base b) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro b hb
    split_ifs <;> ring
  rw [hpen] at hh
  exact hh

end Submission.Obl.br3_isotropic_uniform_rate_gap
