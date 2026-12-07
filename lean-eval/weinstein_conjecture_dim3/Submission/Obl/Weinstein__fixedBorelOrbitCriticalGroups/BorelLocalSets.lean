-- Adapted from this LOT tree, o064/x0160 at 021555a, BorelLocalSets.lean.
-- Adapted from this LOT tree, o060/x0158 at 4d37e99, BorelLocalSets.lean.
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.BorelNeighborhood

/-! # The critical sublevel, puncture and orbit in a finite Borel chart -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.BorelNeighborhood

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber (orbit_invariant project_mem)
open Set Topology
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration

variable {b c b' c' N : ℕ} {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

theorem project_sublevel (B : Presentation b c N Y) (f : State b c → ℝ)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (x : State b c) (v : State b c × Sphere N) :
    B.project v ∈ B.criticalSublevel f x ↔ f v.1 ≤ f x := by
  apply project_mem B _ v.1 v.2
  intro z hz y hy
  change f (rotate z y) ≤ f x
  rwa [inv z hz]

theorem project_punctured (B : Presentation b c N Y) (f : State b c → ℝ)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (x : State b c) (v : State b c × Sphere N) :
    B.project v ∈ B.punctured f x ↔ f v.1 ≤ f x ∧ v.1 ∉ orbit x := by
  rw [Presentation.punctured,Set.mem_sdiff,project_sublevel B f inv,project_mem B (orbit_invariant x)]

/-- A local equivariant chart respecting the critical level identifies the
upper and punctured sublevels, in arbitrary Borel presentations. -/
theorem critical_chart (B : Presentation b c N Y) (C : Presentation b' c' N Y')
    {S : Set (State b c)} {T : Set (State b' c')}
    (hS : ∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) S S)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) T T)
    (e : S ≃ₜ T) (equiv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x y : S, y.val = rotate z x.val →
      (e y).val = rotate z (e x).val)
    (f : State b c → ℝ) (g : State b' c' → ℝ)
    (invf : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x)
    (invg : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, g (rotate z x) = g x) (x : S)
    (level : ∀ v : S, f v.val ≤ f x.val ↔ g (e v).val ≤ g (e x).val) :
    ∃ H : B.liftSet S ≃ₜ C.liftSet T,
      (∀ y, y.val ∈ B.criticalSublevel f x.val ↔ (H y).val ∈ C.criticalSublevel g (e x).val) ∧
      ∀ y, y.val ∈ B.punctured f x.val ↔ (H y).val ∈ C.punctured g (e x).val := by
  have orbits (v : S) : v.val ∈ orbit x.val ↔ (e v).val ∈ orbit (e x).val := by
    constructor
    · rintro ⟨z,hz,h⟩
      exact ⟨z,hz,(equiv z hz x v h.symm).symm⟩
    · rintro ⟨z,hz,h⟩
      let w : S := ⟨rotate z x.val,hS z hz x.property⟩
      have he : e w = e v := Subtype.ext ((equiv z hz x w rfl).trans h)
      exact ⟨z,hz,congrArg Subtype.val (e.injective he)⟩
  obtain ⟨H,hH⟩ := lift_chart B C hS hT e equiv
  have both (y : B.liftSet S) :
      (y.val ∈ B.criticalSublevel f x.val ↔ (H y).val ∈ C.criticalSublevel g (e x).val) ∧
      (y.val ∈ B.punctured f x.val ↔ (H y).val ∈ C.punctured g (e x).val) := by
    obtain ⟨v,hv,h⟩ := y.property
    let w : S := ⟨v.1,hv.1⟩
    have image : (H y).val = C.project ((e w).val,v.2) := by
      exact (congrArg (fun q : B.liftSet S => (H q).val) (Subtype.ext h.symm)).trans (hH w v.2)
    rw [← h,image,project_sublevel B f invf,project_sublevel C g invg,
      project_punctured B f invf,project_punctured C g invg]
    exact ⟨level w,and_congr (level w) (not_congr (orbits w))⟩
  exact ⟨H,fun y => (both y).1,fun y => (both y).2⟩

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.BorelNeighborhood
