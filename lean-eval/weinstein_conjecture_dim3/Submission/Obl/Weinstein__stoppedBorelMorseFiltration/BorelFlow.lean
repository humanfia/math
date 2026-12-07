-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, BorelFlow.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, BorelFlow.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelLift
import Submission.Lib.IsolatedRampIndex.RampFamily

/-! Finite Borel lifts of a full equivariant ramp family and its isolation window. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell.BorelLift

open Set Topology BorelCoordinates
open Submission.Lib.IsolatedRampIndex.FiniteIsolation

variable {E V W A : Type*} [TopologicalSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace A]
  {φ : A → Flow ℝ (E × V)} {D T : ℝ}
  (R : RampFamily φ D)

def Equivariant : Prop := ∀ p q t u (c : ℂ), ‖c‖ = 1 → ∀ x,
  (R.ramp p q).evolve () t u (rotate c x) = rotate c ((R.ramp p q).evolve () t u x)

private abbrev Times (A : Type*) := (A × A) × (ℝ × ℝ)

private def rawEvolve : C(Times A × (E × V),E × V) where
  toFun z := (R.ramp z.1.1.1 z.1.1.2).evolve () z.1.2.1 z.1.2.2 z.2
  continuous_toFun := R.continuous.comp (f := fun z : Times A × (E × V) => (z.1.1,z.1.2,z.2)) (by fun_prop)

variable (W) (hR : Equivariant R)

def evolve : C(Times A × Space E V W,Space E V W) :=
  lift W (rawEvolve R) (fun p c hc x => hR p.1.1 p.1.2 p.2.1 p.2.2 c hc x)

theorem evolve_project (p q : A) (s t : ℝ) (x : E × V) (w : AuxSphere W) :
    evolve W R hR (((p,q),(s,t)),project E V W (x,w)) =
      project E V W ((R.ramp p q).evolve () s t x,w) :=
  lift_project (rawEvolve R) _ _ _ _

private theorem evolve_diag (p : A) (t : ℝ) (x : E × V) (w : AuxSphere W) :
    evolve W R hR (((p,p),(0,t)),project E V W (x,w)) = project E V W (φ p t x,w) := by
  rw [evolve_project,R.diagonal,sub_zero]

def flow (p : A) : Flow ℝ (Space E V W) where
  toFun t z := evolve W R hR (((p,p),(0,t)),z)
  cont' := (evolve W R hR).continuous.comp (f := fun z : ℝ × Space E V W => (((p,p),(0,z.1)),z.2)) (by fun_prop)
  map_add' a b z := by
    obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
    rw [evolve_diag,evolve_diag,evolve_diag,Flow.map_add]
  map_zero' z := by
    obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
    rw [evolve_diag,Flow.map_zero_apply]

theorem flow_project (p : A) (t : ℝ) (x : E × V) (w : AuxSphere W) :
    flow W R hR p t (project E V W (x,w)) = project E V W (φ p t x,w) :=
  evolve_diag W R hR p t x w

def process (p q : A) : RampProcess Unit (flow W R hR p) (flow W R hR q) D where
  evolve _ s t z := evolve W R hR (((p,q),(s,t)),z)
  continuous := (evolve W R hR).continuous.comp (f := fun z : (Unit × ℝ) × (ℝ × Space E V W) =>
    (((p,q),(z.1.2,z.2.1)),z.2.2)) (by fun_prop)
  refl _ s z := by
    obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
    rw [evolve_project,(R.ramp p q).refl]
  trans _ s t u z := by
    obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
    rw [evolve_project,evolve_project,evolve_project,(R.ramp p q).trans]
  left _ s t z hs ht := by
    obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
    rw [evolve_project,(R.ramp p q).left _ _ _ _ hs ht,flow_project]
  right _ s t z hs ht := by
    obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
    rw [evolve_project,(R.ramp p q).right _ _ _ _ hs ht,flow_project]

/-- The original physical ramp on a sphere representative descends at every
time, continuously also in both endpoints. -/
def family : RampFamily (flow W R hR) D where
  ramp := process W R hR
  continuous := (evolve W R hR).continuous.comp (f := fun z : (A × A) × ((ℝ × ℝ) × Space E V W) =>
    ((z.1,z.2.1),z.2.2)) (by fun_prop)
  diagonal p s t z := by
    obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
    change evolve W R hR (((p,p),(s,t)),project E V W (x,w)) = _
    rw [evolve_project,R.diagonal,flow_project]

theorem family_project (p q : A) (s t : ℝ) (x : E × V) (w : AuxSphere W) :
    ((family W R hR).ramp p q).evolve () s t (project E V W (x,w)) =
      project E V W ((R.ramp p q).evolve () s t x,w) := evolve_project W R hR p q s t x w

variable {K : Set (E × V)} (hK : ∀ c : ℂ, ‖c‖ = 1 → ∀ x ∈ K, rotate c x ∈ K)
include hK

theorem window (h : R.Window K T) : (family W R hR).Window (block W K) T := by
  intro p q a s z hz
  cases a
  obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
  apply project_interior _ w
  apply h p q () s x
  intro t ht
  apply (project_mem hK _ w).mp
  simpa only [family_project] using hz t ht

theorem descent (p : A) (a : C(A × (E × V),ℝ))
    (ha : ∀ p c, ‖c‖ = 1 → ∀ x, a (p,rotate c x) = a (p,x))
    (hd : Descends (φ p) K (fun x => a (p,x))) :
    Descends (flow W R hR p) (block W K) (fun z => observe W a ha (p,z)) := by
  intro z t ht hz
  obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
  change observe W a ha (p,flow W R hR p t (project E V W (x,w))) ≤ observe W a ha (p,project E V W (x,w))
  rw [flow_project,observe_project,observe_project]
  apply hd x t ht
  intro u hu
  apply (project_mem hK _ w).mp
  simpa only [flow_project] using hz u hu

/-- An entire crossing in the Borel space gives one physical initial state
for the same two actions throughout the complete ramp. -/
theorem physical_crossing (p q : A) (a : C(A × (E × V),ℝ))
    (ha : ∀ p c, ‖c‖ = 1 → ∀ x, a (p,rotate c x) = a (p,x)) {u v : ℝ}
    (z : Space E V W)
    (stay : ∀ s, ((family W R hR).ramp p q).evolve () 0 s z ∈ block W K)
    (left : ∀ s ≤ 0, observe W a ha (p,((family W R hR).ramp p q).evolve () 0 s z) ≤ u)
    (right : ∀ s ≥ D, v ≤ observe W a ha (q,((family W R hR).ramp p q).evolve () 0 s z)) :
    ∃ x, (∀ s, (R.ramp p q).evolve () 0 s x ∈ K) ∧
      (∀ s ≤ 0, a (p,(R.ramp p q).evolve () 0 s x) ≤ u) ∧
      ∀ s ≥ D, v ≤ a (q,(R.ramp p q).evolve () 0 s x) := by
  obtain ⟨⟨x,w⟩,rfl⟩ := project_open.surjective z
  refine ⟨x,fun s => (project_mem hK _ w).mp ?_,fun s hs => ?_,fun s hs => ?_⟩
  · simpa only [family_project] using stay s
  · simpa only [family_project,observe_project] using left s hs
  · simpa only [family_project,observe_project] using right s hs

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell.BorelLift
