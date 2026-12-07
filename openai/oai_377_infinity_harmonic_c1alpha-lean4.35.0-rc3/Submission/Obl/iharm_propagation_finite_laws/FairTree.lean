import Mathlib

namespace Submission.Obl.iharm_propagation_finite_laws

open MeasureTheory

inductive FairTree (α : Type*) where
  | leaf (x : α)
  | fork (left right : FairTree α)

namespace FairTree

noncomputable section

variable {α β : Type*}

def avg : FairTree α → (α → ℝ) → ℝ
  | .leaf x, f => f x
  | .fork l r, f => (l.avg f + r.avg f) / 2

def All : FairTree α → (α → Prop) → Prop
  | .leaf x, P => P x
  | .fork l r, P => l.All P ∧ r.All P

def map (f : α → β) : FairTree α → FairTree β
  | .leaf x => .leaf (f x)
  | .fork l r => .fork (l.map f) (r.map f)

@[simp] theorem avg_map (t : FairTree α) (f : α → β) (g : β → ℝ) :
    (t.map f).avg g = t.avg (g ∘ f) := by
  induction t <;> simp_all [map, avg]

@[simp] theorem all_map (t : FairTree α) (f : α → β) (P : β → Prop) :
    (t.map f).All P ↔ t.All (P ∘ f) := by
  induction t <;> simp_all [map, All]

theorem All.imp {t : FairTree α} {P Q : α → Prop} (h : t.All P)
    (hpq : ∀ x, P x → Q x) : t.All Q := by
  induction t with
  | leaf x => exact hpq x h
  | fork l r hl hr => exact ⟨hl h.1, hr h.2⟩

theorem all_true (t : FairTree α) : t.All (fun _ => True) := by
  induction t <;> simp_all [All]

@[simp] theorem avg_const (t : FairTree α) (c : ℝ) : t.avg (fun _ => c) = c := by
  induction t <;> simp_all [avg]

theorem avg_congr {t : FairTree α} {f g : α → ℝ} (h : t.All (fun x => f x = g x)) :
    t.avg f = t.avg g := by
  induction t with
  | leaf x => exact h
  | fork l r hl hr => simp only [avg, hl h.1, hr h.2]

theorem avg_mono {t : FairTree α} {f g : α → ℝ} (h : t.All (fun x => f x ≤ g x)) :
    t.avg f ≤ t.avg g := by
  induction t with
  | leaf x => exact h
  | fork l r hl hr => dsimp [avg]; linarith [hl h.1, hr h.2]

theorem avg_nonneg {t : FairTree α} {f : α → ℝ} (h : t.All (fun x => 0 ≤ f x)) :
    0 ≤ t.avg f := by
  simpa using (avg_mono h : t.avg (fun _ => 0) ≤ t.avg f)

@[simp] theorem avg_add (t : FairTree α) (f g : α → ℝ) :
    t.avg (fun x => f x + g x) = t.avg f + t.avg g := by
  induction t <;> simp_all [avg] <;> ring

@[simp] theorem avg_sub (t : FairTree α) (f g : α → ℝ) :
    t.avg (fun x => f x - g x) = t.avg f - t.avg g := by
  induction t <;> simp_all [avg] <;> ring

@[simp] theorem avg_mul (t : FairTree α) (c : ℝ) (f : α → ℝ) :
    t.avg (fun x => c * f x) = c * t.avg f := by
  induction t <;> simp_all [avg] <;> ring

noncomputable def prob (t : FairTree α) (P : α → Prop) : ℝ := by
  classical
  exact t.avg (fun x => if P x then 1 else 0)

theorem prob_nonneg (t : FairTree α) (P : α → Prop) : 0 ≤ t.prob P := by
  classical
  apply avg_nonneg
  exact (all_true t).imp (by intro x _; split_ifs <;> norm_num)

theorem prob_le_one (t : FairTree α) (P : α → Prop) : t.prob P ≤ 1 := by
  classical
  unfold prob
  have h : t.avg (fun x => if P x then 1 else 0) ≤ t.avg (fun _ => 1) :=
    avg_mono ((all_true t).imp (by intro x _; split_ifs <;> norm_num))
  rw [avg_const] at h
  exact h

theorem prob_le_of_bound {t : FairTree α} {P : α → Prop} {f : α → ℝ} {b : ℝ}
    (hf : t.All (fun x => 0 ≤ f x ∧ (P x → b ≤ f x))) :
    b * t.prob P ≤ t.avg f := by
  classical
  unfold prob
  rw [← avg_mul]
  apply avg_mono (hf.imp _)
  intro x hx
  split_ifs with h
  · simpa using hx.2 h
  · simpa using hx.1

def run (step : α → Bool → α) : ℕ → α → FairTree α
  | 0, x => .leaf x
  | n + 1, x => .fork (run step n (step x true)) (run step n (step x false))

theorem all_run {P : α → Prop} {step : α → Bool → α}
    (hs : ∀ x, P x → ∀ b, P (step x b)) {x : α} (hx : P x) (n : ℕ) :
    (run step n x).All P := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ⟨ih (hs x hx true), ih (hs x hx false)⟩

theorem avg_run_le {P : α → Prop} {step : α → Bool → α} {f : α → ℝ}
    (hs : ∀ x, P x → ∀ b, P (step x b))
    (hf : ∀ x, P x → (f (step x true) + f (step x false)) / 2 ≤ f x)
    {x : α} (hx : P x) (n : ℕ) : (run step n x).avg f ≤ f x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    dsimp [run, avg]
    linarith [ih (hs x hx true), ih (hs x hx false), hf x hx]

theorem avg_run_ge {P : α → Prop} {step : α → Bool → α} {f : α → ℝ}
    (hs : ∀ x, P x → ∀ b, P (step x b))
    (hf : ∀ x, P x → f x ≤ (f (step x true) + f (step x false)) / 2)
    {x : α} (hx : P x) (n : ℕ) : f x ≤ (run step n x).avg f := by
  have h := avg_run_le hs (f := fun x => -f x)
    (by intro x hx; linarith [hf x hx]) hx n
  have he : (run step n x).avg (fun x => -f x) = -(run step n x).avg f := by
    simpa using avg_mul (run step n x) (-1) f
  linarith

def measure [MeasurableSpace α] : FairTree α → Measure α
  | .leaf x => Measure.dirac x
  | .fork l r => (1 / 2 : ENNReal) • l.measure + (1 / 2 : ENNReal) • r.measure

theorem measure_univ [MeasurableSpace α] (t : FairTree α) : t.measure Set.univ = 1 := by
  induction t with
  | leaf x => simp [measure]
  | fork l r hl hr =>
    simp [measure, Measure.add_apply, Measure.smul_apply, hl, hr,
      ENNReal.inv_two_add_inv_two]

def law [MeasurableSpace α] (t : FairTree α) : ProbabilityMeasure α :=
  ⟨t.measure, ⟨t.measure_univ⟩⟩

theorem integrable [MeasurableSpace α] [MeasurableSingletonClass α]
    (t : FairTree α) (f : α → ℝ) : Integrable f t.measure := by
  induction t with
  | leaf x => exact integrable_dirac (by finiteness)
  | fork l r hl hr =>
    exact (hl.smul_measure (c := (1 / 2 : ENNReal)) (by norm_num)).add_measure
      (hr.smul_measure (c := (1 / 2 : ENNReal)) (by norm_num))

theorem integral_eq_avg [MeasurableSpace α] [MeasurableSingletonClass α]
    (t : FairTree α) (f : α → ℝ) : ∫ x, f x ∂t.measure = t.avg f := by
  induction t with
  | leaf x => exact integral_dirac f x
  | fork l r hl hr =>
    dsimp only [measure, avg]
    rw [integral_add_measure ((l.integrable f).smul_measure (by norm_num))
      ((r.integrable f).smul_measure (by norm_num)), integral_smul_measure,
      integral_smul_measure, hl, hr]
    norm_num
    ring

theorem measureReal_eq_prob [MeasurableSpace α] [MeasurableSingletonClass α]
    (t : FairTree α) {P : α → Prop} (hP : MeasurableSet {x | P x}) :
    t.measure.real {x | P x} = t.prob P := by
  classical
  rw [← integral_indicator_one hP, integral_eq_avg]
  rfl

end
end FairTree
end Submission.Obl.iharm_propagation_finite_laws
