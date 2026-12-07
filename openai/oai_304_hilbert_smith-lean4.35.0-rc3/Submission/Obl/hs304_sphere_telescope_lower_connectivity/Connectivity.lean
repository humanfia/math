import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces

/-!
# Connectivity of the concrete mapping telescope

The quotient relation here is definitionally the relation in the frozen statement.
No homological assumption on the bonding maps is needed for path connectedness.
-/

namespace Submission.Obl.hs304_sphere_telescope_lower_connectivity

open scoped unitInterval Topology

universe u

variable {X : Type u} [TopologicalSpace X]

local instance intervalPathConnectedSpace : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- The endpoint identifications defining the mapping telescope. -/
def telescopeRel (f : ℕ → C(X, X)) (p q : ℕ × (I × X)) : Prop :=
  ∃ (k : ℕ) (x : X), p = (k, 1, x) ∧ q = (k + 1, 0, f k x)

/-- The mapping telescope, with the quotient topology. -/
abbrev Telescope (f : ℕ → C(X, X)) := Quot (telescopeRel f)

/-- Inclusion of the `k`th cylinder. -/
def cylinderInclusion (f : ℕ → C(X, X)) (k : ℕ) : C(I × X, Telescope f) :=
  ⟨fun p => Quot.mk _ (k, p),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩

/-- The two representatives of a glued endpoint give the same telescope point. -/
theorem cylinderInclusion_glue (f : ℕ → C(X, X)) (k : ℕ) (x : X) :
    cylinderInclusion f k (1, x) = cylinderInclusion f (k + 1) (0, f k x) :=
  Quot.sound ⟨k, x, rfl, rfl⟩

/-- Each cylinder has path connected image. -/
theorem joined_cylinder [PathConnectedSpace X] (f : ℕ → C(X, X)) (k : ℕ)
    (p q : I × X) : Joined (cylinderInclusion f k p) (cylinderInclusion f k q) :=
  (PathConnectedSpace.joined p q).map (cylinderInclusion f k).continuous

/-- Every cylinder is joined to the initial stage, by induction across the seams. -/
theorem joined_initial [PathConnectedSpace X] (f : ℕ → C(X, X)) (x₀ : X)
    (k : ℕ) (p : I × X) :
    Joined (cylinderInclusion f 0 (0, x₀)) (cylinderInclusion f k p) := by
  induction k generalizing p with
  | zero => exact joined_cylinder f 0 (0, x₀) p
  | succ k ih =>
    have h := ih (1, x₀)
    rw [cylinderInclusion_glue] at h
    exact h.trans (joined_cylinder f (k + 1) (0, f k x₀) p)

/-- A telescope of nonempty path connected spaces is path connected. -/
scoped instance telescopePathConnectedSpace [PathConnectedSpace X] (f : ℕ → C(X, X)) :
    PathConnectedSpace (Telescope f) where
  nonempty := by
    obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
    exact ⟨cylinderInclusion f 0 (0, x)⟩
  joined a b := by
    obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
    induction a using Quot.inductionOn with
    | h a =>
      induction b using Quot.inductionOn with
      | h b =>
        exact (joined_initial f x₀ a.1 a.2).symm.trans (joined_initial f x₀ b.1 b.2)

/-- Path connectedness also computes the zeroth Mathlib homotopy group. -/
theorem telescope_pi_zero_subsingleton [PathConnectedSpace X]
    (f : ℕ → C(X, X)) (t : Telescope f) :
    Subsingleton (HomotopyGroup.Pi 0 (Telescope f) t) :=
  HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton

/-- Every positive-dimensional Euclidean unit sphere is path connected. -/
theorem spherePathConnectedSpace (n : ℕ) (hn : 1 ≤ n) :
    PathConnectedSpace (Submission.Lib.HS304LocalInterfaces.Sphere n) := by
  have hd : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hd (0 : EuclideanSpace ℝ (Fin (n + 1))) zero_le_one)

/-- The spheres appearing in the obligation satisfy the connectivity premise. -/
scoped instance oddSpherePathConnectedSpace (j : ℕ) :
    PathConnectedSpace (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) :=
  spherePathConnectedSpace _ (by omega)

end Submission.Obl.hs304_sphere_telescope_lower_connectivity
