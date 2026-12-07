/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.PhaseCompiler
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift.MaskedCircuit

open Matrix

variable {n k : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

def mapInputs (f : Fin n → Fin k) : MaskedCircuit n ι → MaskedCircuit k ι
  | .done => .done
  | .gate U p => .gate U (p.mapInputs f)
  | .query active addr p => .query active (f ∘ addr) (p.mapInputs f)

theorem mapInputs_cost (f : Fin n → Fin k) (p : MaskedCircuit n ι) :
    (p.mapInputs f).cost = p.cost := by
  induction p <;> simp_all [mapInputs, cost]

theorem mapInputs_run (f : Fin n → Fin k) (p : MaskedCircuit n ι)
    (x : Fin k → Bool) (v : ι → ℂ) :
    (p.mapInputs f).run x v = p.run (x ∘ f) v := by
  induction p generalizing v with
  | done => rfl
  | gate U p ih => exact ih _
  | query active addr p ih => exact ih _

def onFirst : MaskedCircuit n ι → MaskedCircuit n (ι × κ)
  | .done => .done
  | .gate U p => .gate (tensorUnitary U 1) p.onFirst
  | .query active addr p => .query (active ∘ Prod.fst) (addr ∘ Prod.fst) p.onFirst

theorem onFirst_cost (p : MaskedCircuit n ι) : (p.onFirst (κ := κ)).cost = p.cost := by
  induction p <;> simp_all [onFirst, cost]

theorem onFirst_run (p : MaskedCircuit n ι) (x : Fin n → Bool)
    (v : ι → ℂ) (w : κ → ℂ) :
    (p.onFirst (κ := κ)).run x (fun s => v s.1 * w s.2) =
      fun s => p.run x v s.1 * w s.2 := by
  induction p generalizing v with
  | done => rfl
  | gate U p ih =>
    simp only [onFirst, run]
    have h : (tensorUnitary U (1 : Matrix.unitaryGroup κ ℂ) :
        Matrix (ι × κ) (ι × κ) ℂ) *ᵥ (fun s => v s.1 * w s.2) =
        fun s => ((U : Matrix ι ι ℂ) *ᵥ v) s.1 * w s.2 := by
      funext ⟨a, b⟩
      simpa only [Matrix.UnitaryGroup.one_val, Matrix.one_mulVec] using
        tensorUnitary_mulVec U 1 v w a b
    rw [h, ih]
  | query active addr p ih =>
    simp only [onFirst, run]
    have h : (Matrix.diagonal (fun s : ι × κ =>
        if (active ∘ Prod.fst) s && x ((addr ∘ Prod.fst) s) then (-1 : ℂ) else 1)) *ᵥ
        (fun s => v s.1 * w s.2) =
        fun s => ((Matrix.diagonal (fun a => if active a && x (addr a) then (-1 : ℂ) else 1)) *ᵥ
          v) s.1 * w s.2 := by
      funext ⟨a, b⟩
      simp [Matrix.mulVec_diagonal]
    rw [h, ih]

def onSecond : MaskedCircuit n κ → MaskedCircuit n (ι × κ)
  | .done => .done
  | .gate U p => .gate (tensorUnitary 1 U) p.onSecond
  | .query active addr p => .query (active ∘ Prod.snd) (addr ∘ Prod.snd) p.onSecond

theorem onSecond_cost (p : MaskedCircuit n κ) : (p.onSecond (ι := ι)).cost = p.cost := by
  induction p <;> simp_all [onSecond, cost]

theorem onSecond_run (p : MaskedCircuit n κ) (x : Fin n → Bool)
    (v : ι → ℂ) (w : κ → ℂ) :
    (p.onSecond (ι := ι)).run x (fun s => v s.1 * w s.2) =
      fun s => v s.1 * p.run x w s.2 := by
  induction p generalizing w with
  | done => rfl
  | gate U p ih =>
    simp only [onSecond, run]
    have h : (tensorUnitary (1 : Matrix.unitaryGroup ι ℂ) U :
        Matrix (ι × κ) (ι × κ) ℂ) *ᵥ (fun s => v s.1 * w s.2) =
        fun s => v s.1 * ((U : Matrix κ κ ℂ) *ᵥ w) s.2 := by
      funext ⟨a, b⟩
      simpa only [Matrix.UnitaryGroup.one_val, Matrix.one_mulVec] using
        tensorUnitary_mulVec 1 U v w a b
    rw [h, ih]
  | query active addr p ih =>
    simp only [onSecond, run]
    have h : (Matrix.diagonal (fun s : ι × κ =>
        if (active ∘ Prod.snd) s && x ((addr ∘ Prod.snd) s) then (-1 : ℂ) else 1)) *ᵥ
        (fun s => v s.1 * w s.2) =
        fun s => v s.1 * ((Matrix.diagonal (fun a =>
          if active a && x (addr a) then (-1 : ℂ) else 1)) *ᵥ w) s.2 := by
      funext ⟨a, b⟩
      simp [Matrix.mulVec_diagonal]
    rw [h, ih]

def tensor (p : MaskedCircuit n ι) (q : MaskedCircuit n κ) : MaskedCircuit n (ι × κ) :=
  p.onFirst.append q.onSecond

theorem tensor_cost (p : MaskedCircuit n ι) (q : MaskedCircuit n κ) :
    (p.tensor q).cost = p.cost + q.cost := by
  simp [tensor, cost_append, onFirst_cost, onSecond_cost]

theorem tensor_run (p : MaskedCircuit n ι) (q : MaskedCircuit n κ)
    (x : Fin n → Bool) (v : ι → ℂ) (w : κ → ℂ) :
    (p.tensor q).run x (fun s => v s.1 * w s.2) =
      fun s => p.run x v s.1 * q.run x w s.2 := by
  rw [tensor, run_append, onFirst_run, onSecond_run]

def relabel (e : ι ≃ κ) : MaskedCircuit n ι → MaskedCircuit n κ
  | .done => .done
  | .gate U p => .gate (relabelUnitary e U) (p.relabel e)
  | .query active addr p => .query (active ∘ e.symm) (addr ∘ e.symm) (p.relabel e)

theorem relabel_cost (e : ι ≃ κ) (p : MaskedCircuit n ι) : (p.relabel e).cost = p.cost := by
  induction p <;> simp_all [relabel, cost]

theorem relabel_run (e : ι ≃ κ) (p : MaskedCircuit n ι)
    (x : Fin n → Bool) (v : κ → ℂ) :
    (p.relabel e).run x v = p.run x (v ∘ e) ∘ e.symm := by
  induction p generalizing v with
  | done => simp [relabel, run, Function.comp_def]
  | gate U p ih =>
    simp only [relabel, run, relabelUnitary_mulVec, ih]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
  | query active addr p ih =>
    simp only [relabel, run, ih]
    have h : ((Matrix.diagonal (fun s : κ =>
        if (active ∘ e.symm) s && x ((addr ∘ e.symm) s) then (-1 : ℂ) else 1)) *ᵥ v) ∘ e =
        (Matrix.diagonal (fun s : ι => if active s && x (addr s) then (-1 : ℂ) else 1)) *ᵥ
          (v ∘ e) := by
      funext a
      simp [Matrix.mulVec_diagonal]
    rw [h]

def parallel : {r : ℕ} → (Fin r → MaskedCircuit n ι) → MaskedCircuit n (Fin r → ι)
  | 0, _ => .done
  | r + 1, p => ((p 0).tensor (parallel (fun j : Fin r => p j.succ))).relabel
      (Fin.consEquiv (fun _ : Fin (r + 1) => ι))

theorem parallel_cost {r : ℕ} (p : Fin r → MaskedCircuit n ι) :
    (parallel p).cost = ∑ h, (p h).cost := by
  induction r with
  | zero => simp [parallel, cost]
  | succ r ih =>
    simp only [parallel, relabel_cost, tensor_cost, ih, Fin.sum_univ_succ]

theorem parallel_run {r : ℕ} (p : Fin r → MaskedCircuit n ι) (x : Fin n → Bool)
    (v : Fin r → ι → ℂ) (out : Fin r → ι) :
    (parallel p).run x (fun s => ∏ h, v h (s h)) out =
      ∏ h, (p h).run x (v h) (out h) := by
  induction r with
  | zero => simp [parallel, run]
  | succ r ih =>
    rw [parallel, relabel_run]
    have hinit : (fun s : Fin (r + 1) → ι => ∏ h, v h (s h)) ∘
        Fin.consEquiv (fun _ : Fin (r + 1) => ι) =
        fun s : ι × (Fin r → ι) => v 0 s.1 * ∏ h, v h.succ (s.2 h) := by
      funext ⟨a, bs⟩
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    simp only [Function.comp_apply, hinit]
    rw [tensor_run (p 0) (parallel (fun j : Fin r => p j.succ)) x (v 0)
      (fun bs : Fin r → ι => ∏ h, v h.succ (bs h))]
    change (p 0).run x (v 0) (out 0) *
      (parallel (fun j : Fin r => p j.succ)).run x
        (fun s => ∏ h, v h.succ (s h)) (fun h => out h.succ) = _
    rw [ih, Fin.prod_univ_succ]

end Submission.Obl.Quantum__subinput_lift.MaskedCircuit
