import Mathlib
import Submission.Obl.k4_quadratic_atlas_normalization.RefinementFormat

/-!
# Closure properties of the fixed polynomial format `fmt`
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Obl.k4_quadratic_atlas_normalization MvPolynomial

variable {n : ℕ}

theorem fmt_mono {H H' : ℝ} {D D' : ℕ} {S : Set (Fin n → ℝ)} (h : fmt n H D S) (hH : H ≤ H')
    (hD : D ≤ D') : fmt n H' D' S :=
  Submission.Obl.k4_dyadic_crop_worlds.BoolFormat.mono h hH hD

theorem fmt_inter {H H' : ℝ} {D D' : ℕ} {S T : Set (Fin n → ℝ)} (hS : fmt n H D S)
    (hT : fmt n H' D' T) : fmt n (H + H') (max D D') (S ∩ T) :=
  Submission.Obl.k4_dyadic_crop_worlds.BoolFormat.inter hS hT

theorem fmt_union {H H' : ℝ} {D D' : ℕ} {S T : Set (Fin n → ℝ)} (hS : fmt n H D S)
    (hT : fmt n H' D' T) : fmt n (H + H') (max D D') (S ∪ T) :=
  format_union hS hT

theorem fmt_compl {H : ℝ} {D : ℕ} {S : Set (Fin n → ℝ)} (hS : fmt n H D S) :
    fmt n H D Sᶜ :=
  format_compl hS

theorem fmt_empty' {H : ℝ} (D : ℕ) (hH : 0 ≤ H) : fmt n H D (∅ : Set (Fin n → ℝ)) :=
  fmt_empty n D hH

theorem fmt_univ {H : ℝ} (D : ℕ) (hH : 0 ≤ H) : fmt n H D (Set.univ : Set (Fin n → ℝ)) := by
  have h := fmt_compl (fmt_empty' (n := n) D hH)
  rwa [Set.compl_empty] at h

theorem fmt_biUnion {ι : Type*} (s : Finset ι) {H : ℝ} {D : ℕ} (hH : 0 ≤ H)
    (S : ι → Set (Fin n → ℝ)) (h : ∀ i ∈ s, fmt n H D (S i)) :
    fmt n (s.card * H) D (⋃ i ∈ s, S i) := by
  classical
  -- the hypothesis `0 ≤ H` is not needed: the empty case has budget `0 * H = 0`
  have _ := hH
  induction s using Finset.induction_on with
  | empty =>
    have h0 := fmt_empty' (n := n) (H := 0) D le_rfl
    simpa using h0
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := fmt_union h1 h2
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine fmt_mono h3 (le_of_eq ?_) (le_of_eq (max_self D))
    push_cast
    ring

theorem fmt_biInter {ι : Type*} (s : Finset ι) {H : ℝ} {D : ℕ} (hH : 0 ≤ H)
    (S : ι → Set (Fin n → ℝ)) (h : ∀ i ∈ s, fmt n H D (S i)) :
    fmt n (s.card * H) D (⋂ i ∈ s, S i) := by
  classical
  -- the hypothesis `0 ≤ H` is not needed: the empty case has budget `0 * H = 0`
  have _ := hH
  induction s using Finset.induction_on with
  | empty =>
    have h0 := fmt_univ (n := n) (H := 0) D le_rfl
    simpa using h0
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := fmt_inter h1 h2
    rw [Finset.set_biInter_insert, Finset.card_insert_of_notMem ha]
    refine fmt_mono h3 (le_of_eq ?_) (le_of_eq (max_self D))
    push_cast
    ring

theorem fmt_abs_le {d : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d) (X : ℝ) :
    fmt n 2 d {z | |eval z P| ≤ X} :=
  format_abs_le P hP X

theorem fmt_le_abs {d : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d) (X : ℝ) :
    fmt n 2 d {z | X ≤ |eval z P|} :=
  format_abs_ge P hP X

theorem measurableSet_of_fmt {H : ℝ} {D : ℕ} {S : Set (Fin n → ℝ)} (h : fmt n H D S) :
    MeasurableSet S :=
  Submission.Obl.k4_dyadic_crop_worlds.BoolFormat.measurableSet h

/-- The substitution `z ↦ Fin.snoc z t` by polynomials of degree at most one. -/
private noncomputable def snocSub (t : ℝ) : Fin 7 → MvPolynomial (Fin 6) ℝ :=
  Fin.lastCases (C t) (fun i : Fin 6 => X i)

private lemma snocSub_degree (t : ℝ) (i : Fin 7) : (snocSub t i).totalDegree ≤ 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [snocSub, Fin.lastCases_last, totalDegree_C]
    exact Nat.zero_le 1
  · rw [snocSub, Fin.lastCases_castSucc, totalDegree_X]

private lemma eval_snocSub (t : ℝ) (z : Fin 6 → ℝ) :
    (fun i => eval z (snocSub t i)) = (Fin.snoc z t : Fin 7 → ℝ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [snocSub, Fin.lastCases_last, eval_C, Fin.snoc_last]
  · rw [snocSub, Fin.lastCases_castSucc, eval_X, Fin.snoc_castSucc]

/-- Fixing the last (time) coordinate of a seven-coordinate set. -/
theorem fmt_section {H : ℝ} {D : ℕ} {S : Set (Fin 7 → ℝ)} (h : fmt 7 H D S) (t : ℝ) :
    fmt 6 H D {z : Fin 6 → ℝ | (Fin.snoc z t : Fin 7 → ℝ) ∈ S} := by
  have hp := Submission.Obl.k4_dyadic_crop_worlds.BoolFormat.affine_preimage h (snocSub t)
    (snocSub_degree t)
  have hset : {z : Fin 6 → ℝ | (Fin.snoc z t : Fin 7 → ℝ) ∈ S} =
      (fun z i => eval z (snocSub t i)) ⁻¹' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, eval_snocSub]
  rw [hset]
  exact hp

/-- A six-coordinate set as a cylinder in seven coordinates. -/
theorem fmt_cylinder {H : ℝ} {D : ℕ} {A : Set (Fin 6 → ℝ)} (h : fmt 6 H D A) :
    fmt 7 H D {r : Fin 7 → ℝ | (fun e : Fin 6 => r e.castSucc) ∈ A} := by
  have hp := Submission.Obl.k4_dyadic_crop_worlds.BoolFormat.affine_preimage h
    (fun e : Fin 6 => (X e.castSucc : MvPolynomial (Fin 7) ℝ)) (by intro e; simp)
  have hset : {r : Fin 7 → ℝ | (fun e : Fin 6 => r e.castSucc) ∈ A} =
      (fun r (e : Fin 6) => eval r (X e.castSucc : MvPolynomial (Fin 7) ℝ)) ⁻¹' A := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, eval_X]
  rw [hset]
  exact hp

theorem fmt_time_mem_Icc (lo hi : ℝ) : fmt 7 2 1 {r : Fin 7 → ℝ | r 6 ∈ Set.Icc lo hi} := by
  classical
  refine ⟨2, by norm_num, ![X 6 - C lo, C hi - X 6], ?_, fun b => b 0 && b 1, ?_⟩
  · intro i
    fin_cases i
    · exact (totalDegree_sub _ _).trans (by simp)
    · exact (totalDegree_sub _ _).trans (by simp)
  · intro r
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Bool.and_eq_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, decide_eq_true_eq, map_sub, eval_X, eval_C, sub_nonneg]

/-- A bound on a test along trajectories at a fixed time is a two-atom condition. -/
theorem fmt_trace_abs_le {d : ℕ} (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ d)
    (i : ℕ) (t X : ℝ) : fmt 6 2 d {z : Fin 6 → ℝ | |eval (x (i, z) t) R| ≤ X} := by
  have hset : {z : Fin 6 → ℝ | |eval (x (i, z) t) R| ≤ X} =
      {z : Fin 6 → ℝ | |eval z (fixedTrace R t)| ≤ X} := by
    ext z
    simp only [Set.mem_ofPred_eq, eval_fixedTrace R t i z]
  rw [hset]
  exact fmt_abs_le (fixedTrace R t) ((fixedTrace_degree R t).trans hR) X

theorem fmt_trace_le_abs {d : ℕ} (R : MvPolynomial (Fin 4) ℝ) (hR : R.totalDegree ≤ d)
    (i : ℕ) (t X : ℝ) : fmt 6 2 d {z : Fin 6 → ℝ | X ≤ |eval (x (i, z) t) R|} := by
  have hset : {z : Fin 6 → ℝ | X ≤ |eval (x (i, z) t) R|} =
      {z : Fin 6 → ℝ | X ≤ |eval z (fixedTrace R t)|} := by
    ext z
    simp only [Set.mem_ofPred_eq, eval_fixedTrace R t i z]
  rw [hset]
  exact fmt_le_abs (fixedTrace R t) ((fixedTrace_degree R t).trans hR) X

end Submission.Obl.k4_matched_pair_representative_realization
