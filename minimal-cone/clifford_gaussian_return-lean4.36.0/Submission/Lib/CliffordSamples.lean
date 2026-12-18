import Submission.Lib.CliffordSamples.Grid

/-! # Finite feasibility criterion for a nonflat signed Gaussian profile

The outer parameters consist of a point, pointwise bounds for the arrays
and a family of finite tests excluding potential signed Jacobi fields.
For fixed parameters, each problem has only finitely many real unknowns.

The construction uses compactness twice. Bounded arrays of partial
derivatives form a compact box in the topology of pointwise convergence.
For a fixed profile, compactness of bounded test arrays turns the qualitative
kernel condition into finite inequalities with strict gaps. In the opposite
direction, the inequalities are closed constraints on the profile, so they
pass to the joint limit of finite problems. Taylor bounds at every order
force the resulting data to be the actual derivatives of a smooth profile.

No common inverse bound, polynomial density or smoothness of the
approximants is needed. The remaining feasibility problem is open.
-/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSamples

theorem check_closed (B : Budget) (W : Challenge → Window) (ε : ℝ) (i : Request) :
    IsClosed {A | check B W ε A i} := by
  cases i with
  | inl t => exact isClosed_le (base_cont B t) continuous_const
  | inr d =>
    simp only [check,finite_exclusion_iff]
    exact closed_excludes _ _

theorem check_mono (B : Budget) (W : Challenge → Window) (A : Data) (i : Request)
    {r s : ℝ} (h : r ≤ s) (he : check B W r A i) : check B W s A i := by
  cases i with
  | inl t => exact le_trans he h
  | inr d => exact he

theorem limit_data {x : X} {B : Budget} {W : Challenge → Window}
    (h : ∀ S : Finset Request, ∀ ε : ℝ, 0 < ε → problem x B W S ε) :
    ∃ A ∈ box B, A (x,1) [] = 0 ∧ (∀ t, base B A t ≤ 0) ∧
      ∀ d, excludes d (W d) A := by
  obtain ⟨A,ha,hl⟩ := compact_constraints (compact_box B)
    (fun i r A => |A (x,1) []| ≤ r ∧ check B W r A i)
    (fun i r _ => (isClosed_le (entry _ _).abs continuous_const).inter (check_closed B W r i))
    (fun i _ _ A hle hh => ⟨hh.1.trans hle,check_mono B W A i hle hh.2⟩)
    (fun S r hr => by
      obtain ⟨a,hw,he⟩ := h S r hr
      exact ⟨extend a,extend_box a,fun i hi => ⟨hw,he i hi⟩⟩)
  refine ⟨A,ha,?_,fun t => ?_,fun d => ?_⟩
  · apply abs_nonpos_iff.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact (hl (.inl (.inl (.odd (0,1) zero_le_one))) ε hε).1
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact (hl (.inl t) ε hε).2
  · exact finite_exclusion_iff.mp (hl (.inr d) 1 zero_lt_one).2

def Feasible : Prop := ∃ (x : X) (B : Budget) (W : Challenge → Window), x 4 ≠ 0 ∧
  ∀ S : Finset Request, ∀ ε : ℝ, 0 < ε → problem x B W S ε

theorem of_feasible (h : Feasible) :
    ∃ H : Profile, Admissible H ∧ Transverse H ∧ Solves 0 H ∧ Nondegenerate H := by
  obtain ⟨x,B,W,hx,h⟩ := h
  obtain ⟨A,_,hz,ht,hw⟩ := limit_data h
  obtain ⟨hh,htr,he⟩ := solution_of_base ht hx hz
  exact ⟨read A [], hh,htr,he,kernel_of_windows (tests_of_base ht) (fun d => ⟨_,hw d⟩)⟩

theorem feasible_of_solution {H : Profile} (hh : Admissible H) (ht : Transverse H)
    (he : Solves 0 H) (hn : Nondegenerate H) : Feasible := by
  obtain ⟨x,hz,hx⟩ := hh.nonflat
  obtain ⟨B,hb,htest⟩ := base_of_solution hh ht he
  choose W hw using window_exists hh.smooth hn
  refine ⟨x,B,W,hx,fun S ε hε => restrict_problem hb ?_ ?_⟩
  · change |slice H x| ≤ ε
    rw [hz,abs_zero]
    exact hε.le
  · intro i _
    cases i with
    | inl t => exact (htest t).trans hε.le
    | inr d => exact finite_exclusion_iff.mpr (hw d)

theorem feasible_iff :
    Feasible ↔ ∃ H : Profile, Admissible H ∧ Transverse H ∧ Solves 0 H ∧ Nondegenerate H :=
  ⟨of_feasible, fun ⟨_,hh,ht,he,hn⟩ => feasible_of_solution hh ht he hn⟩

end Submission.Lib.CliffordSamples
