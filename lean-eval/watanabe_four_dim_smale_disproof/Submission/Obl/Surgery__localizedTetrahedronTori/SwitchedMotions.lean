import Submission.Obl.Surgery__localizedTetrahedronTori.SwitchedFlags
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalPair

/-! The true physical maps of the four switched fibers. In a smooth
coordinate at an active stationary site its inverse selector is the inverse
smooth extension, evaluated at the read coordinate. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set Filter Topology Function
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

abbrev Parameters := ℝ × ℝ × ℝ
abbrev Clocks := ℝ × ℝ
abbrev Source := Clocks × E × E

def switchOn (a b : Bool) (i : Fin 4) := if i = 0 then a else if i = 1 then b else false
theorem switchOn_iff (a b : Bool) (i : Fin 4) : switchOn a b i = true ↔ Active a b i := by
  unfold Active
  fin_cases i <;> cases a <;> cases b <;> decide

def localTime (i : Fin 4) (q : Clocks) := if i = 2 then q.1 else if i = 3 then q.2 else 0
theorem smooth_localTime (i : Fin 4) : ContDiff ℝ ∞ (localTime i) := by
  unfold localTime
  by_cases h : i = 2 <;> by_cases k : i = 3 <;> simp only [h,k,ite_true,ite_false] <;>
    first | exact contDiff_fst | exact contDiff_snd | exact contDiff_const

def times (a b : Bool) (q : Clocks) (i : Fin 4) : Time := (switchOn a b i,localTime i q)

section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def conjugate (e : X ≃ₘ[ℝ] Y) (f : Z → X ≃ₘ[ℝ] X) (w : Z) : Y ≃ₘ[ℝ] Y :=
  (e.symm.trans (f w)).trans e

theorem smooth_conjugate (e : X ≃ₘ[ℝ] Y) {f : Z → X ≃ₘ[ℝ] X}
    (hf : ContDiff ℝ ∞ (fun z : Z × X ↦ f z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : Z × Y ↦ conjugate e f z.1 z.2) :=
  e.contDiff.comp (hf.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))

end

variable (S : PhysicalSurgerySystem.System)
def staticAmbient (i : Fin 4) := conjugate (chart S.stationary S.moving S.disk i)
  (fun w : Parameters ↦ S.staticFamily.extDir true w.1 w.2.1)
def movingAmbient (i : Fin 4) := conjugate (chart S.stationary S.moving S.disk i) S.moving.path

theorem smooth_staticAmbient (i : Fin 4) : ContDiff ℝ ∞ (fun z : Parameters × E ↦ staticAmbient S i z.1 z.2) :=
  smooth_conjugate _ (S.staticFamily.smooth_extDir true)

theorem smooth_movingAmbient (i : Fin 4) : ContDiff ℝ ∞ (fun z : Parameters × E ↦ movingAmbient S i z.1 z.2) :=
  smooth_conjugate _ S.moving.smooth_path

theorem moving_motion {i : Fin 4} (hi : 1 < i.val) (w : ℝ × ℝ) (b : Bool) (t : ℝ) (x : E) :
    (placed S i).motion w (b,t) x = movingAmbient S i (w.1,w.2,t) x := by
  rw [motion_placed]
  simp only [localKernel,not_le_of_gt hi,ite_false]
  rfl

theorem inactive_motion {i : Fin 4} (hi : i.val ≤ 1) (w : ℝ × ℝ) (t : ℝ) (x : E) :
    (placed S i).motion w (false,t) x = x := by
  rw [motion_placed]
  simp only [localKernel,hi,ite_true]
  exact (chart S.stationary S.moving S.disk i).apply_symm_apply x

theorem active_motion {i : Fin 4} (hi : i.val ≤ 1) (w : ℝ × ℝ) (t : ℝ) (x : E) :
    (placed S i).motion w (true,t) x = staticAmbient S i (w.1,w.2,t) ((placed S i).read x) := by
  let e := chart S.stationary S.moving S.disk i
  have he (v : E) : staticAmbient S i (w.1,w.2,t) v =
    e ((S.staticFamily.extMap w.1 w.2).symm (e.symm v)) := rfl
  rw [motion_placed,he,read_placed]
  change e ((localKernel S i).motion w (true,t) (e.symm x)) =
    e ((S.staticFamily.extMap w.1 w.2).symm (e.symm (e ((localKernel S i).read (e.symm x)))))
  rw [Diffeomorph.symm_apply_apply]
  simp only [localKernel,hi,ite_true]
  rfl

namespace Selection
variable {S} (F : Selection S)

def control (a b : Bool) (i : Fin 4) (p : E × E) :=
  (F.flags i).controls (seen S a b i p.1) (seen S a b i p.2)

def param (a b : Bool) (i : Fin 4) (z : Source) : Parameters :=
  ((F.control a b i z.2).1,(F.control a b i z.2).2,localTime i z.1)

theorem smooth_param {a b : Bool} {i : Fin 4} (h : 1 < i.val ∨ Active a b i) : ContDiff ℝ ∞ (F.param a b i) := by
  have p := F.smooth_observed h
  have h₁ := (smooth_eitherFlag (contDiff_fst.comp p)).comp (contDiff_snd (E := Clocks))
  have h₂ := (smooth_eitherFlag (contDiff_snd.comp p)).comp (contDiff_snd (E := Clocks))
  exact h₁.prodMk (h₂.prodMk ((smooth_localTime i).comp contDiff_fst))

theorem param_swap (a b : Bool) (i : Fin 4) (q : Clocks) (p : E × E) :
    F.param a b i (q,p.swap) = F.param a b i (q,p) := by
  have he : F.control a b i p.swap = F.control a b i p :=
    RawAssembly.Kernel.control_swap (F.flags i) (seen S a b i p.2) (seen S a b i p.1)
  simp only [param,he]

/-- The actual first output in the switched chart; the second output is
obtained by exchanging the endpoints. -/
def output (a b : Bool) (z : Source) : E :=
  F.rawSystem.point (times a b z.1) (input S a b z.2.1) (input S a b z.2.2)

def physicalPair (a b : Bool) (z : Source) := (F.output a b z,F.output a b (z.1,z.2.swap))

theorem physical_eq (a b : Bool) (q : Clocks) (p : E × E) :
    F.physicalPair a b (q,p) = F.rawSystem.pair (times a b q) (Prod.map (input S a b) (input S a b) p) := rfl

theorem physical_distinct (a b : Bool) (q : Clocks) {p : E × E} (h : p.1 ≠ p.2) :
    (F.physicalPair a b (q,p)).1 ≠ (F.physicalPair a b (q,p)).2 := by
  rw [physical_eq]
  apply F.rawSystem.distinct
  exact (input S a b).injective.ne h

theorem physical_swap (a b : Bool) (q : Clocks) (p : E × E) :
    F.physicalPair a b (q,p.swap) = (F.physicalPair a b (q,p)).swap := by simp only [physicalPair,Prod.swap_swap,Prod.swap_prod_mk]

theorem isolated_output {a b : Bool} {i : Fin 4} {x : E}
    (h : ∀ j ≠ i, input S a b x ∉ S.disk.room j) (q : Clocks) (y : E) :
    F.output a b (q,x,y) = (placed S i).motion (F.control a b i (x,y)) (times a b q i) (input S a b x) :=
  F.rawSystem.only_room _ i (fun j hj ↦ (F.room_eq j).symm ▸ h j hj) _

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
