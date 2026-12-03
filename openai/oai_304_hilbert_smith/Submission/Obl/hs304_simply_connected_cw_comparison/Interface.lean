import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real

/-!
# The interface between the CW model and the comparisons

A *cellular model* of a space `Y` is a space `W` with a map `f : W → Y` and a
filtration `skel : ℕ → Set W` (`skel n` plays the part of the union of the
cells of dimension `< n`) such that

* `lift`: a boundary datum on the cube `[-1,1]^n` landing in `skel n`, compatible
  with a map of the cube into `Y`, extends over the cube into `skel (n + 1)`,
  lifting the map into `Y` exactly;
* `approx`: a map of the cube `[-1,1]^k` sending its boundary into `skel k` is
  homotopic, relative to the points it already sends into `skel (k + 1)`, to a
  map into `skel (k + 1)` (relative cellular approximation).

Cubes are the closed unit balls of the sup norm, as in Mathlib's classical CW
complexes. The skeletal small-object construction (one `n`-cell for every
lifting problem with boundary in the `(n-1)`-skeleton) satisfies `lift` by
construction; `approx` is cellular approximation.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

/-- The closed cube `[-1,1]^n`: the closed unit ball of the sup norm. -/
abbrev Disk (n : ℕ) : Set (Fin n → ℝ) := Metric.closedBall 0 1

/-- The boundary of `[-1,1]^n`: the unit sphere of the sup norm. -/
abbrev Bdry (n : ℕ) : Set (Fin n → ℝ) := Metric.sphere 0 1

theorem bdry_subset_disk (n : ℕ) : Bdry n ⊆ Disk n := Metric.sphere_subset_closedBall

/-- A boundary point as a point of the cube. -/
abbrev toDisk {n : ℕ} (x : Bdry n) : Disk n := ⟨x.1, bdry_subset_disk n x.2⟩

/-- The properties of a CW model `f : W → Y` used by the comparisons. -/
structure CellularModel {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    (f : C(W, Y)) (skel : ℕ → Set W) : Prop where
  skel_mono : ∀ n, skel n ⊆ skel (n + 1)
  lift : ∀ (n : ℕ) (u : C(Bdry n, W)), (∀ x, u x ∈ skel n) →
    ∀ v : C(Disk n, Y), (∀ x : Bdry n, f (u x) = v (toDisk x)) →
      ∃ w : C(Disk n, W), (∀ x, w x ∈ skel (n + 1)) ∧
        (∀ x : Bdry n, w (toDisk x) = u x) ∧ ∀ x, f (w x) = v x
  approx : ∀ (k : ℕ) (g : C(Disk k, W)), (∀ x : Bdry k, g (toDisk x) ∈ skel k) →
    ∃ g' : C(Disk k, W), (∀ x, g' x ∈ skel (k + 1)) ∧
      Nonempty (g.HomotopyRel g' {x | g x ∈ skel (k + 1)})

end Submission.Obl.hs304_simply_connected_cw_comparison
