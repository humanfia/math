import Submission.Obl.k4_matched_pair_representative_realization.FormatOps
import Submission.Obl.k4_quadratic_finite_greedy_cover.EligibilityFormat
import Submission.Obl.k4_eligibility_sign_description.Descriptions
import Submission.Obl.k4_quadratic_atlas_normalization.RefinementFormat
import Submission.Obl.k4_quadratic_atlas_normalization.Curvature

/-!
Adapted within this LOT tree from o114/x0383, commit c2103e0,
Submission/Obl/k4_terminal_representative_atlas/GeometricFormat.lean.
The Boolean sign conversion is imported from accepted o170.

Whole-block quadratic bounds have a fixed Boolean polynomial description in
the six trajectory coefficients. The source index and time endpoints are fixed.
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Set MvPolynomial
open Submission.Obl.k4_eligibility_sign_description (Quadratic SignRep)
open Submission.Obl.k4_quadratic_atlas_normalization (x fmt fixedTrace fixedTrace_degree eval_fixedTrace)

private theorem geometric_fmt_of_signRep {n m D : ℕ} (S : Set (Fin n → ℝ))
    (h : SignRep id m D (fun x => x ∈ S)) : fmt n (2 * (m : ℝ)) D S := by
  refine ⟨m + m, by push_cast; linarith, ?_⟩
  exact Submission.Obl.k4_quadratic_finite_greedy_cover.signRep_boolFormat
    id m D (fun x => x ∈ S) h

/-- The geometric whole-block value predicate costs24 Boolean atoms of degree4. -/
theorem fmt_whole_block_value (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ 2)
    (i : ℕ) (H s e : ℝ) (hse : s ≤ e) :
    fmt 6 24 4 {z | ∀ t ∈ Icc s e, |eval (x (i,z) t) R| ≤ H} := by
  have heval (z : Fin 6 → ℝ) (t : ℝ) :
      eval z (fixedTrace R t) = eval (x (i,z) t) R := eval_fixedTrace R t i z
  have hquad (z : Fin 6 → ℝ) : Quadratic (fun t => eval z (fixedTrace R t)) := by
    let a : Fin 4 → ℝ := ![0, z 0, z 1, z 2]
    let b : Fin 4 → ℝ := ![1, z 3, z 4, z 5]
    have hx (t : ℝ) : x (i,z) t = (fun j => a j + t * b j) := by
      funext j
      fin_cases j <;> simp [x, a, b]
    have heq : (fun t => eval z (fixedTrace R t)) =
        (fun t => eval (fun j => a j + t*b j) R) := by
      funext t
      rw [heval, hx]
    rw [heq]
    exact Quadratic.mv_line R hR a b
  have hsign := SignRep.quadratic_abs_family id false (fixedTrace R)
    (fun t => (fixedTrace_degree R t).trans hR) hquad H s e hse
  have hsign' : SignRep id 12 4
      (fun z : Fin 6 → ℝ => ∀ t ∈ Icc s e, |eval (x (i,z) t) R| ≤ H) := by
    simpa only [Bool.false_eq_true, ↓reduceIte, id_eq, heval] using hsign
  convert geometric_fmt_of_signRep {z : Fin 6 → ℝ | ∀ t ∈ Icc s e, |eval (x (i,z) t) R| ≤ H} hsign' using 1 <;> norm_num <;> rfl

/-- The same fixed format controls the hidden derivative on the whole block. -/
theorem fmt_whole_block_derivative (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ 2)
    (i : ℕ) (H s e : ℝ) (hse : s ≤ e) :
    fmt 6 24 4 {z | ∀ t ∈ Icc s e, |eval (x (i,z) t) (pderiv (3 : Fin 4) R)| ≤ H} :=
  fmt_whole_block_value _
    ((Submission.Obl.k4_eligibility_sign_description.degree_pderiv_le R _).trans hR) i H s e hse

/-- Joining the value and derivative predicates costs48 atoms, independently
of the length of the time interval. -/
theorem fmt_whole_block_value_derivative (R : MvPolynomial (Fin 4) ℝ)
    (hR : R.totalDegree ≤ 2) (i : ℕ) (H H' s e : ℝ) (hse : s ≤ e) :
    fmt 6 48 4 {z | (∀ t ∈ Icc s e, |eval (x (i,z) t) R| ≤ H) ∧
      (∀ t ∈ Icc s e, |eval (x (i,z) t) (pderiv (3 : Fin 4) R)| ≤ H')} := by
  convert fmt_inter (fmt_whole_block_value R hR i H s e hse)
    (fmt_whole_block_derivative R hR i H' s e hse) using 1 <;> norm_num <;> rfl

/-- The source discriminant test is a fixed-time quadratic predicate in the
trajectory coefficients. -/
theorem fmt_source_discriminant (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ 2)
    (i : ℕ) (t V : ℝ) :
    fmt 6 2 2 {z | V ≤ |(eval (x (i,z) t) (pderiv (3 : Fin 4) R))^2 -
      2 * eval (x (i,z) t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R)) *
        eval (x (i,z) t) R|} := by
  let Δ := Submission.Obl.k4_quadratic_atlas_normalization.discriminant R (3 : Fin 4)
  have hΔ : Δ.totalDegree ≤ 2 :=
    Submission.Obl.k4_quadratic_atlas_normalization.discriminant_totalDegree R hR _
  have hf := Submission.Obl.k4_quadratic_atlas_normalization.format_abs_ge
    (fixedTrace Δ t) ((fixedTrace_degree Δ t).trans hΔ) V
  have heval (z : Fin 6 → ℝ) : eval z (fixedTrace Δ t) =
      (eval (x (i,z) t) (pderiv (3 : Fin 4) R))^2 -
        2 * eval (x (i,z) t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R)) *
          eval (x (i,z) t) R := by
    rw [eval_fixedTrace Δ t i z]
    dsimp only [Δ]
    rw [Submission.Obl.k4_quadratic_atlas_normalization.discriminant_eval,
      Submission.Obl.k4_quadratic_atlas_normalization.second_pderiv_eq_curvature R hR,
      eval_C]
  change fmt 6 2 2 {z | V ≤ |eval z (fixedTrace Δ t)|} at hf
  simpa only [heval] using hf

/-- The complete geometric cut used in a merged representative assignment has
50 Boolean atoms of degree4, independent of all selected anchor data. -/
theorem fmt_representative_geometric_cut (R : MvPolynomial (Fin 4) ℝ)
    (hR : R.totalDegree ≤ 2) (i : ℕ) (H H' s e t₀ V : ℝ) (hse : s ≤ e) :
    fmt 6 50 4 {z | ((∀ t ∈ Icc s e, |eval (x (i,z) t) R| ≤ H) ∧
      (∀ t ∈ Icc s e, |eval (x (i,z) t) (pderiv (3 : Fin 4) R)| ≤ H')) ∧
      V ≤ |(eval (x (i,z) t₀) (pderiv (3 : Fin 4) R))^2 -
        2 * eval (x (i,z) t₀) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R)) *
          eval (x (i,z) t₀) R|} := by
  convert fmt_inter (fmt_whole_block_value_derivative R hR i H H' s e hse)
    (fmt_source_discriminant R hR i t₀ V) using 1 <;> norm_num <;> rfl

/-- The geometric cut on trajectory labels, after the common source time is fixed. -/
def geometryCut (R : MvPolynomial (Fin 4) ℝ) (H H' s e t₀ V : ℝ) :
    Set (ℕ × (Fin 6 → ℝ)) :=
  {l | ((∀ t ∈ Icc s e, |eval (x l t) R| ≤ H) ∧
      (∀ t ∈ Icc s e, |eval (x l t) (pderiv (3 : Fin 4) R)| ≤ H')) ∧
      V ≤ |(eval (x l t₀) (pderiv (3 : Fin 4) R)) ^ 2 -
        2 * eval (x l t₀) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) R)) *
          eval (x l t₀) R|}

lemma fmt_geometryCut (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ 2)
    (i : ℕ) (H H' s e t₀ V : ℝ) (hse : s ≤ e) :
    fmt 6 50 4 {z | (i, z) ∈ geometryCut R H H' s e t₀ V} :=
  fmt_representative_geometric_cut R hR i H H' s e t₀ V hse

lemma measurableSet_geometryCut (R : MvPolynomial (Fin 4) ℝ)
    (hR : R.totalDegree ≤ 2) (H H' s e t₀ V : ℝ) (hse : s ≤ e) :
    MeasurableSet (geometryCut R H H' s e t₀ V) := by
  have hm := measurableSet_of_fmt (fmt_geometryCut R hR 0 H H' s e t₀ V hse)
  change MeasurableSet (Prod.snd ⁻¹' {z | (0, z) ∈ geometryCut R H H' s e t₀ V})
  exact hm.preimage measurable_snd

end Submission.Obl.k4_matched_pair_representative_realization
