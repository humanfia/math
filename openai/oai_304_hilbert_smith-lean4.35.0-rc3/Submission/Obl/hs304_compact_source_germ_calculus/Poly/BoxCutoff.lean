-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/BoxCutoff.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.PolyhedralCutoff

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff

open Set Metric

/-- A compact set in an open set has a finite cover by open balls whose
closed versions still lie in that open set. -/
theorem finite_ball_cutoff {E : Type*} [MetricSpace E] (F V : Set E)
    (hF : IsCompact F) (hV : IsOpen V) (hFV : F ⊆ V) :
    ∃ r : F → ℝ, (∀ x, 0 < r x) ∧ ∃ S : Finset F,
      F ⊆ ⋃ x ∈ S, ball x.val (r x) ∧
      ∀ x ∈ S, closedBall x.val (r x) ⊆ V := by
  classical
  have hrad : ∀ x : F, ∃ r : ℝ, 0 < r ∧ closedBall x.val r ⊆ V := by
    intro x
    obtain ⟨ε, hε, hx⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hFV x.property))
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hx⟩
  choose r hr hclosed using hrad
  obtain ⟨S, hS⟩ := hF.elim_finite_subcover (fun x : F => ball x.val (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩)
  exact ⟨r, hr, S, hS, fun x _ => hclosed x⟩

/-- The signed coordinate functionals defining a box in the supremum norm. -/
def boxFunctional (n : ℕ) (k : Fin n × Bool) : (Fin n → ℝ) →L[ℝ] ℝ :=
  if k.2 then -(ContinuousLinearMap.proj k.1) else ContinuousLinearMap.proj k.1

/-- Each coordinate contributes an upper and a lower bound. -/
def boxBound {n : ℕ} (b : Fin n → ℝ) (r : ℝ) (k : Fin n × Bool) : ℝ :=
  if k.2 then -b k.1 + r else b k.1 + r

/-- Closed supremum balls are exactly the closed cells of the signed
coordinate functionals, including in dimension zero. -/
theorem closedCell_box_eq {n : ℕ} {ι : Type*} (s : Set (Fin n → ℝ))
    (b : ι → Fin n → ℝ) (r : ι → ℝ) (i : ι) (hr : 0 ≤ r i) :
    closedCell s (fun _ => boxFunctional n) (fun j => boxBound (b j) (r j)) i =
      s ∩ closedBall (b i) (r i) := by
  ext x
  rw [closedBall_pi _ hr]
  simp only [closedCell, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_pi,
    mem_univ, forall_const, mem_closedBall, Real.dist_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun k => ?_⟩
    have hp := h (k, false)
    have hm := h (k, true)
    change x k ≤ b i k + r i at hp
    change -x k ≤ -b i k + r i at hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨k, v⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (h k)
    cases v
    · change x k ≤ b i k + r i
      linarith
    · change -x k ≤ -b i k + r i
      linarith

/-- Strict signed coordinate inequalities give the corresponding open ball. -/
theorem openCell_box_eq {n : ℕ} {ι : Type*} (s : Set (Fin n → ℝ))
    (b : ι → Fin n → ℝ) (r : ι → ℝ) (i : ι) (hr : 0 < r i) :
    openCell s (fun _ => boxFunctional n) (fun j => boxBound (b j) (r j)) i =
      s ∩ ball (b i) (r i) := by
  ext x
  rw [ball_pi _ hr]
  simp only [openCell, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_pi,
    mem_univ, forall_const, mem_ball, Real.dist_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun k => ?_⟩
    have hp := h (k, false)
    have hm := h (k, true)
    change x k < b i k + r i at hp
    change -x k < -b i k + r i at hm
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro ⟨k, v⟩
    obtain ⟨hl, hu⟩ := abs_lt.mp (h k)
    cases v
    · change x k < b i k + r i
      linarith
    · change -x k < -b i k + r i
      linarith

end Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff
