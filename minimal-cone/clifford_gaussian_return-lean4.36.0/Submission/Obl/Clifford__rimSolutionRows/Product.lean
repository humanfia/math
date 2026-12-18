import Submission.Obl.Clifford__rimSolutionRows.Words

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

/-! Leibniz estimates allowing either factor to have the highest derivative.
The hypotheses only bound the terms left after subtracting the indicated
parts of the expansion. -/

variable {α : Type} {p : α → Point} {b : α → ℝ} {f g : α → Profile}

theorem prod_bd (hf : ∀ s, Smooth (f s) (p s)) (hg : ∀ s, Smooth (g s) (p s))
    (w : Word) (h : ∀ u v : Word, u.length + v.length = w.length →
      Bd b (fun s => partials (f s) u (p s) * partials (g s) v (p s))) :
    Bd b (fun s => partials (f s * g s) w (p s)) := by
  induction w generalizing f g with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    rw [List.length_cons] at h
    have h₁ := ih (fun s => (hf s).part a) hg fun u v huv =>
      (h (a :: u) v (by simp; omega)).congr (y := fun s =>
        partials (part a (f s)) u (p s) * partials (g s) v (p s))
        fun s => by rw [(turn (hf s) a u).eq_of_nhds]
    have h₂ := ih hf (fun s => (hg s).part a) fun u v huv =>
      (h u (a :: v) (by simp; omega)).congr (y := fun s =>
        partials (f s) u (p s) * partials (part a (g s)) v (p s))
        fun s => by rw [(turn (hg s) a v).eq_of_nhds]
    exact (h₁.add h₂).congr fun s => (leibniz (hf s) (hg s) a w).symm

theorem once_bd (hf : ∀ s, Smooth (f s) (p s)) (hg : ∀ s, Smooth (g s) (p s))
    (w : Word) (h : ∀ u v : Word, u.length + v.length = w.length → 1 ≤ u.length →
      Bd b (fun s => partials (f s) u (p s) * partials (g s) v (p s))) :
    Bd b (fun s => partials (f s * g s) w (p s) - f s (p s) * partials (g s) w (p s)) := by
  induction w generalizing g with
  | nil => exact (Bd.zero b).congr fun s => (sub_self (f s (p s) * g s (p s))).symm
  | cons a w ih =>
    rw [List.length_cons] at h
    have h₁ := prod_bd (fun s => (hf s).part a) hg w fun u v huv =>
      (h (a :: u) v (by simp; omega) (by simp)).congr (y := fun s =>
        partials (part a (f s)) u (p s) * partials (g s) v (p s))
        fun s => by rw [(turn (hf s) a u).eq_of_nhds]
    have h₂ := ih (fun s => (hg s).part a) fun u v huv hu =>
      (h u (a :: v) (by simp; omega) hu).congr (y := fun s =>
        partials (f s) u (p s) * partials (part a (g s)) v (p s))
        fun s => by rw [(turn (hg s) a v).eq_of_nhds]
    exact (h₁.add h₂).congr fun s => by
      rw [leibniz (hf s) (hg s), (turn (hg s) a w).eq_of_nhds, add_sub_assoc]

theorem twice_bd (hf : ∀ s, Smooth (f s) (p s)) (hg : ∀ s, Smooth (g s) (p s))
    (w : Word) (h : ∀ u v : Word, u.length + v.length = w.length → 2 ≤ u.length →
      Bd b (fun s => partials (f s) u (p s) * partials (g s) v (p s))) :
    Bd b (fun s => partials (f s * g s) w (p s) - f s (p s) * partials (g s) w (p s)
      - first (f s) (g s) w (p s)) := by
  induction w generalizing g with
  | nil => exact (Bd.zero b).congr fun s => by simp [partials, first]
  | cons a w ih =>
    rw [List.length_cons] at h
    have h₁ := once_bd (fun s => (hf s).part a) hg w fun u v huv hu =>
      (h (a :: u) v (by simp; omega) (by simp; omega)).congr (y := fun s =>
        partials (part a (f s)) u (p s) * partials (g s) v (p s))
        fun s => by rw [(turn (hf s) a u).eq_of_nhds]
    have h₂ := ih (fun s => (hg s).part a) fun u v huv hu =>
      (h u (a :: v) (by simp; omega) hu).congr (y := fun s =>
        partials (f s) u (p s) * partials (part a (g s)) v (p s))
        fun s => by rw [(turn (hg s) a v).eq_of_nhds]
    exact (h₁.add h₂).congr fun s => by
      rw [leibniz (hf s) (hg s), first_cons (hg s), (turn (hg s) a w).eq_of_nhds]
      ring

theorem ends_bd (hf : ∀ s, Smooth (f s) (p s)) (hg : ∀ s, Smooth (g s) (p s))
    (w : Word) (hw : 1 ≤ w.length)
    (h : ∀ u v : Word, u.length + v.length = w.length → 1 ≤ u.length → 1 ≤ v.length →
      Bd b (fun s => partials (f s) u (p s) * partials (g s) v (p s))) :
    Bd b (fun s => partials (f s * g s) w (p s) - f s (p s) * partials (g s) w (p s)
      - partials (f s) w (p s) * g s (p s)) := by
  cases w with
  | nil => simp at hw
  | cons a w =>
    rw [List.length_cons] at h
    have h₁ := once_bd hg (fun s => (hf s).part a) w fun v u huv hv =>
      (h (a :: u) v (by simp; omega) (by simp) hv).congr (y := fun s =>
        partials (g s) v (p s) * partials (part a (f s)) u (p s))
        fun s => by rw [(turn (hf s) a u).eq_of_nhds, mul_comm]
    have h₂ := once_bd hf (fun s => (hg s).part a) w fun u v huv hu =>
      (h u (a :: v) (by simp; omega) hu (by simp)).congr (y := fun s =>
        partials (f s) u (p s) * partials (part a (g s)) v (p s))
        fun s => by rw [(turn (hg s) a v).eq_of_nhds]
    exact (h₁.add h₂).congr fun s => by
      rw [leibniz (hf s) (hg s), mul_comm (g s) (part a (f s)),
        (turn (hf s) a w).eq_of_nhds, (turn (hg s) a w).eq_of_nhds]
      ring

theorem middle_bd (hf : ∀ s, Smooth (f s) (p s)) (hg : ∀ s, Smooth (g s) (p s))
    (w : Word) (hw : 2 ≤ w.length)
    (h : ∀ u v : Word, u.length + v.length = w.length → 2 ≤ u.length → 1 ≤ v.length →
      Bd b (fun s => partials (f s) u (p s) * partials (g s) v (p s))) :
    Bd b (fun s => partials (f s * g s) w (p s) - f s (p s) * partials (g s) w (p s)
      - first (f s) (g s) w (p s) - partials (f s) w (p s) * g s (p s)) := by
  cases w with
  | nil => simp at hw
  | cons a w =>
    rw [List.length_cons] at h hw
    have h₁ := ends_bd (fun s => (hf s).part a) hg w (by omega) fun u v huv hu hv =>
      (h (a :: u) v (by simp; omega) (by simp; omega) hv).congr (y := fun s =>
        partials (part a (f s)) u (p s) * partials (g s) v (p s))
        fun s => by rw [(turn (hf s) a u).eq_of_nhds]
    have h₂ := twice_bd hf (fun s => (hg s).part a) w fun u v huv hu =>
      (h u (a :: v) (by simp; omega) hu (by simp)).congr (y := fun s =>
        partials (f s) u (p s) * partials (part a (g s)) v (p s))
        fun s => by rw [(turn (hg s) a v).eq_of_nhds]
    exact (h₁.add h₂).congr fun s => by
      rw [leibniz (hf s) (hg s), first_cons (hg s),
        (turn (hf s) a w).eq_of_nhds, (turn (hg s) a w).eq_of_nhds]
      ring

end Submission.Obl.Clifford__rimSolutionRows
