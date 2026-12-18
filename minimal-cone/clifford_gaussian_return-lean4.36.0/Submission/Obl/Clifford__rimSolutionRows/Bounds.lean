import Submission.Obl.Clifford__rimSolutionRows.Family

open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordSamples (Word partials basis)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open CliffordGaussianReturn
open Submission.Obl.Clifford__rimDirectionRows.Direction
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__rimSolutionRows

/-! Derivatives through order n−2 of a coefficient are uniformly bounded.
At the next order the top jet may enter once. At order n, subtract the
full linear response in the slope before estimating. -/

variable {R : Region} {F : Args → ℝ}

namespace Nice

theorem increment_step {b : Trial R → ℝ} (h : Nice R F) (a : Index) (w : Word)
    (h₀ : Bd b (fun s => s.increment (dir (pointDir a) F) w))
    (h₁ : ∀ d u, List.length u ≤ w.length →
      Bd 1 (fun s : Trial R => partials (s.pull (dir d F)) u s.p))
    (h₂ : ∀ v : Word, v.length ≤ w.length + 2 →
      Bd b (fun s => partials s.V v s.p)) :
    Bd b (fun s => s.increment F (a :: w)) := by
  have hval : Bd b (fun s => partials (s.pull (dir valDir F) * part a s.V) w s.p) := by
    apply prod_bd (fun s => s.pull_sm (h.d valDir)) (fun s => s.smooth.part a)
    intro u v huv
    apply ((h₁ valDir u (by omega)).mul (h₂ (a :: v) (by simp; omega))).congr
    intro s
    rw [(turn s.smooth a v).eq_of_nhds]
  have hgrad (i : Index) : Bd b (fun s =>
      partials (s.pull (dir (gradDir i) F) * part i (part a s.V)) w s.p) := by
    apply prod_bd (fun s => s.pull_sm (h.d (gradDir i))) (fun s => (s.smooth.part a).part i)
    intro u v huv
    apply ((h₁ (gradDir i) u (by omega)).mul (h₂ (i :: a :: v) (by simp; omega))).congr
    intro s
    rw [turn₂ s.smooth]
  exact (h₀.add (hval.add (Bd.sum hgrad))).congr fun s => (s.increment_cons h a w).symm

theorem pull_low (h : Nice R F) (w : Word) (hw : w.length ≤ R.n - 2) :
    Bd 1 (fun s : Trial R => partials (s.pull F) w s.p) := by
  have hn := R.hn
  suffices H : ∀ m : ℕ, m ≤ R.n - 2 → ∀ G, Nice R G → ∀ v : Word, v.length ≤ m →
      Bd 1 (fun s : Trial R => s.increment G v) from
    ((h.ref_bd w).add ((bd_e R).mul (H _ hw _ h w le_rfl))).congr
      fun s => (s.pull_eq F w).symm
  intro m
  induction m with
  | zero =>
    intro _ G hG v hv
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)]
    exact hG.increment_nil
  | succ m ih =>
    intro hm G hG v hv
    cases v with
    | nil => exact hG.increment_nil
    | cons a v =>
      rw [List.length_cons] at hv
      have H := ih (by omega)
      refine hG.increment_step a v (H _ (hG.d _) _ (by omega)) ?_
        (fun u hu => bd_V_low u (by omega))
      intro d u hu
      exact (((hG.d d).ref_bd u).add ((bd_e R).mul
        (H _ (hG.d d) u (by omega)))).congr fun s => (s.pull_eq _ u).symm

theorem increment_bd (h : Nice R F) (w : Word) (hw : w.length ≤ R.n - 1) :
    Bd Trial.B (fun s : Trial R => s.increment F w) := by
  induction w generalizing F with
  | nil => exact h.increment_nil.weaken Trial.one
  | cons a w ih =>
    rw [List.length_cons] at hw
    exact h.increment_step a w (ih (h.d _) (by omega))
      (fun d u hu => (h.d d).pull_low u (by omega)) (fun v hv => bd_V v (by omega))

theorem pull_bd (h : Nice R F) (w : Word) (hw : w.length ≤ R.n - 1) :
    Bd Trial.B (fun s : Trial R => partials (s.pull F) w s.p) :=
  (((h.ref_bd w).weaken Trial.one).add
    ((bd_e R).mul (h.increment_bd w hw))).congr fun s => (s.pull_eq F w).symm

/-- An intermediate term in any product of a coefficient with a derivative
of the profile. For n ≥ 4 the two factors cannot both require the last jet. -/
theorem mixed (h : Nice R F) (u v : Word) (hu : u.length ≤ R.n - 1)
    (hv : v.length ≤ R.n) (huv : u.length + v.length ≤ R.n + 2) :
    Bd Trial.B (fun s : Trial R => partials (s.pull F) u s.p * partials s.V v s.p) := by
  by_cases H : u.length ≤ R.n - 2
  · exact (h.pull_low u H).mul (bd_V v hv)
  · have := R.hn
    exact (h.pull_bd u hu).mul_right (bd_V_low v (by omega))

theorem value_product (h : Nice R F) (a : Index) (w : Word) (hw : w.length ≤ R.n - 1) :
    Bd Trial.B (fun s : Trial R => partials (s.pull F * part a s.V) w s.p) := by
  apply prod_bd (fun s => s.pull_sm h) (fun s => s.smooth.part a)
  intro u v huv
  have := R.hn
  exact (h.mixed u (a :: v) (by omega) (by simp; omega) (by simp; omega)).congr
    fun s => by rw [(turn s.smooth a v).eq_of_nhds]

theorem gradient_product (h : Nice R F) (i a : Index) (w : Word) (hw : w.length ≤ R.n - 1) :
    Bd Trial.B (fun s : Trial R => partials (s.pull F * part i (part a s.V)) w s.p -
      s.pull F s.p * partials s.V (i :: a :: w) s.p) := by
  have h₁ : Bd Trial.B (fun s : Trial R => partials (s.pull F * part i (part a s.V)) w s.p -
      s.pull F s.p * partials (part i (part a s.V)) w s.p) := by
    apply once_bd (fun s => s.pull_sm h) (fun s => (s.smooth.part a).part i)
    intro u v huv hu
    exact (h.mixed u (i :: a :: v) (by omega) (by simp; omega) (by simp; omega)).congr
      fun s => by rw [turn₂ s.smooth]
  exact h₁.congr fun s => by rw [turn₂ s.smooth]

theorem increment_error (h : Nice R F) (w : Word) (hw : w.length ≤ R.n) :
    Bd Trial.B (fun s : Trial R => s.increment F w - s.slope F w) := by
  cases w with
  | nil =>
    have hs (i : Index) : Bd Trial.B (fun s : Trial R =>
        s.pull (dir (gradDir i) F) s.p * partials s.V [i] s.p) :=
      ((h.d (gradDir i)).pull_low [] (by simp)).mul
        (bd_V [i] (by have := R.hn; simp; omega))
    exact (h.increment_nil.weaken Trial.one).sub (Bd.sum hs)
  | cons a w =>
    rw [List.length_cons] at hw
    have hw' : w.length ≤ R.n - 1 := by omega
    have hc := (h.d (pointDir a)).increment_bd w hw'
    have hv := (h.d valDir).value_product a w hw'
    have hg := Bd.sum fun i => (h.d (gradDir i)).gradient_product i a w hw'
    exact (hc.add (hv.add hg)).congr fun s => by
      rw [s.increment_cons h, Trial.slope, Finset.sum_sub_distrib]
      ring

theorem pull_error (h : Nice R F) (w : Word) (hw : w.length ≤ R.n) :
    Bd Trial.B (fun s : Trial R => partials (s.pull F) w s.p - s.e * s.slope F w) := by
  exact (((h.ref_bd w).weaken Trial.one).add
    ((bd_e R).mul (h.increment_error w hw))).congr fun s => by
      rw [s.pull_eq]
      ring

end Nice

end Submission.Obl.Clifford__rimSolutionRows
