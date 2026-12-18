import Mathlib
import Submission.Obl.Clifford__rimDirectionRows.Direction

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

variable {f : Profile} {p : Point}

theorem smooth_scale (hf : Smooth f p) (c : ℝ) : Smooth (c • f) p :=
  hf.mono fun _ h => h.const_smul c

theorem part_scale (hf : Smooth f p) (c : ℝ) (w : Word) :
    partials (c • f) w p = c * partials f w p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    have he : partials (c • f) w =ᶠ[𝓝 p] c • partials f w :=
      (eventually_eventually_nhds.mpr hf).mono fun _ h => ih h
    rw [partials, dir, he.fderiv_eq,
      fderiv_const_smul ((hf.word w).self_of_nhds.differentiableAt (by simp))]
    rfl

/-! Bounds uniform over the samples. The weight is either 1 or a bound
on the whole jet through the final order. -/

variable {α : Type} {b x y : α → ℝ}

def Bd (b x : α → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |x s| ≤ C * b s

theorem Bd.congr (hx : Bd b x) (h : ∀ s, x s = y s) : Bd b y := funext h ▸ hx

theorem Bd.zero (b : α → ℝ) : Bd b (fun _ => 0) :=
  ⟨0, le_rfl, by simp⟩

theorem Bd.of_le {c : ℝ} (h : ∀ s, |x s| ≤ c) : Bd 1 x :=
  ⟨|c|, abs_nonneg _, fun s => by simpa using (h s).trans (le_abs_self c)⟩

theorem Bd.weaken (hx : Bd 1 x) (hb : ∀ s, 1 ≤ b s) : Bd b x := by
  obtain ⟨C,hC,h⟩ := hx
  exact ⟨C,hC,fun s => (h s).trans (mul_le_mul_of_nonneg_left (hb s) hC)⟩

theorem Bd.add (hx : Bd b x) (hy : Bd b y) : Bd b (fun s => x s + y s) := by
  obtain ⟨C,hC,h⟩ := hx
  obtain ⟨D,hD,k⟩ := hy
  exact ⟨C+D, add_nonneg hC hD, fun s => by
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (h s) (k s))⟩

theorem Bd.sub (hx : Bd b x) (hy : Bd b y) : Bd b (fun s => x s - y s) := by
  obtain ⟨C,hC,h⟩ := hx
  obtain ⟨D,hD,k⟩ := hy
  exact ⟨C+D, add_nonneg hC hD, fun s => by
    rw [add_mul]
    exact (abs_sub ..).trans (add_le_add (h s) (k s))⟩

theorem Bd.mul (hx : Bd 1 x) (hy : Bd b y) : Bd b (fun s => x s * y s) := by
  obtain ⟨C,hC,h⟩ := hx
  obtain ⟨D,hD,k⟩ := hy
  refine ⟨C*D,mul_nonneg hC hD, fun s => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (by simpa using h s) (k s) (abs_nonneg _) hC

theorem Bd.mul_right (hx : Bd b x) (hy : Bd 1 y) : Bd b (fun s => x s * y s) :=
  (hy.mul hx).congr fun _ => mul_comm ..

theorem Bd.sum {ι : Type} [Fintype ι] {F : ι → α → ℝ} (h : ∀ i, Bd b (F i)) :
    Bd b (fun s => ∑ i, F i s) := by
  choose C hC h using h
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun s => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => h i s)

theorem Bd.uniform {ι : Type} {S : Set ι} (hS : S.Finite) {F : ι → α → ℝ}
    (hb : ∀ s, 1 ≤ b s) (h : ∀ i ∈ S, Bd b (F i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ S, ∀ s, |F i s| ≤ C * b s := by
  choose C _ h using fun i : S => h _ i.property
  have := hS.fintype
  obtain ⟨D,hD⟩ := (finite_range C).bddAbove
  refine ⟨max 1 D,le_max_left _ _,fun i hi s => (h ⟨i,hi⟩ s).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((hD (mem_range_self _)).trans (le_max_right _ _))
    (zero_le_one.trans (hb s))

end Submission.Obl.Clifford__rimSolutionRows
