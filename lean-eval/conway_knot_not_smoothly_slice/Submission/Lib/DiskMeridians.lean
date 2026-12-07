-- Adapted from: here:o048
import Mathlib
import ChallengeDeps
import Submission.Lib.BraidedSurface
import Submission.Lib.RibbonBoundary

/-! Based disk meridians and the geometric braid classes of a marked fiber map. -/

namespace Submission.Lib.DiskMeridians

open Set TopologicalSpace
open Submission.Lib.BraidedSurface Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary

def InteriorValues (V : Finset ℂ) : Prop := ∀ z ∈ V, ‖z‖ < 1

abbrev PuncturedDisk (V : Finset ℂ) := {z : ℂ // ‖z‖ ≤ 1 ∧ z ∉ V}

def basepoint {V : Finset ℂ} (hV : InteriorValues V) : PuncturedDisk V :=
  ⟨1, (norm_one (α := ℂ)).le, fun h => (norm_one (α := ℂ)).not_lt (hV 1 h)⟩

abbrev DiskGroup {V : Finset ℂ} (hV : InteriorValues V) :=
  FundamentalGroup (PuncturedDisk V) (basepoint hV)

/-- Inverse classes multiply in the order of path traversal. -/
noncomputable def loopValue {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) :
    FundamentalGroup X x :=
  (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))⁻¹

def IsOuter {V : Finset ℂ} (hV : InteriorValues V) (g : DiskGroup hV) : Prop :=
  ∃ p : Path (basepoint hV) (basepoint hV),
    (∀ t, (p t).val = Complex.equivRealProdCLM.symm (unitCircle t)) ∧ loopValue p = g

/-- The round disk enclosed by the positive circuit contains just one puncture. -/
def IsMeridian {V : Finset ℂ} (hV : InteriorValues V) (a : ℂ) (g : DiskGroup hV) : Prop :=
  a ∈ V ∧ ∃ r : ℝ, 0 < r ∧ ‖a‖ + r < 1 ∧ (∀ b ∈ V, b ≠ a → r < dist b a) ∧
    ∃ (y : PuncturedDisk V) (stem : Path (basepoint hV) y) (p : Path y y),
      (∀ t, (p t).val = circleMap a r (2 * Real.pi * t)) ∧
        loopValue ((stem.trans p).trans stem.symm) = g

/-- Unordered plane configurations with the Vietoris topology. -/
abbrev Conf (n : ℕ) := {K : Compacts ℂ // Nonempty (Fin n ≃ (K : Set ℂ))}

def standardPoint {n : ℕ} (i : Fin n) : ℂ := (i.val + 1 : ℕ)

def standardConf (n : ℕ) : Conf n :=
  ⟨⟨range (@standardPoint n), (finite_range _).isCompact⟩, ⟨Equiv.ofInjective standardPoint
    (fun _ _ h => Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R := ℂ) h)))⟩⟩

abbrev GeometricBraid (n : ℕ) := FundamentalGroup (Conf n) (standardConf n)

/-- Position in the positive crossing slab. The left point passes on the positive
imaginary side. The formula and standard row are those of x0111's WordLoops. -/
def crossingPoint (k : ℕ) (t : ℝ) (p : ℕ) : ℂ :=
  let z : ℂ := (t : ℂ) + ((t * (1-t) : ℝ) : ℂ) * Complex.I
  if p = k then (p : ℂ) + z else if p = k+1 then (p : ℂ) - z else p

/-- Based paths displaying the explicit adjacent exchanges. Their values at
every time are prescribed, including both endpoints. -/
structure PositiveLoops (n : ℕ) where
  loop : ∀ k : ℕ, 0 < k ∧ k < n → Path (standardConf n) (standardConf n)
  points : ∀ k hk t, (((loop k hk t).val : Compacts ℂ) : Set ℂ) =
    range (fun i : Fin n => crossingPoint k t (i.val+1))

noncomputable def PositiveLoops.generator {n : ℕ} (A : PositiveLoops n) (g : ℤ) :
    GeometricBraid n :=
  if h : 0 < g.natAbs ∧ g.natAbs < n then
    let b : GeometricBraid n := FundamentalGroup.fromPath (.mk (A.loop g.natAbs h))
    if 0 < g then b else b⁻¹
  else 1

noncomputable def PositiveLoops.wordClass {n : ℕ} (A : PositiveLoops n) (w : List ℤ) :
    GeometricBraid n := (w.map (fun g => (A.generator g)⁻¹)).prod

noncomputable def branchValues {d n : ℕ} (P : Projection d n) : Finset ℂ :=
  P.ramification.image P.base

theorem valuesInterior {d n : ℕ} (P : Projection d n) : InteriorValues (branchValues P) := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hd, hi⟩ := P.interiorPoints a ha
  exact lt_of_le_of_ne (P.toDisk a hd) (fun h => hi ((P.boundary a hd).1 h))

/-- The actual configuration over each regular base value and an access path
from the standard row to the configuration over the boundary basepoint. -/
structure MarkedFiberMap {d n : ℕ} (P : Projection d n) (q : Plane → ℂ) where
  config : C(PuncturedDisk (branchValues P), Conf n)
  points : ∀ z, ((config z).val : Set ℂ) = q '' {a | a ∈ domain d ∧ P.base a = z.val}
  tail : Path (standardConf n) (config (basepoint (valuesInterior P)))

noncomputable def MarkedFiberMap.read {d n : ℕ} {P : Projection d n} {q : Plane → ℂ}
    (F : MarkedFiberMap P q) : DiskGroup (valuesInterior P) →* GeometricBraid n :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath F.tail.symm).toMonoidHom.comp
    (FundamentalGroup.map F.config (basepoint (valuesInterior P)))

/-- The re-based inverse class of the actual q-fiber loop over the positive outer circle. -/
def BoundaryClass {d n : ℕ} (P : Projection d n) (q : Plane → ℂ) (b : GeometricBraid n) : Prop :=
  ∃ (K : Conf n) (tail : Path (standardConf n) K) (p : Path K K),
    (∀ t, ((p t).val : Set ℂ) =
      q '' {a | a ∈ domain d ∧ P.base a = Complex.equivRealProdCLM.symm (unitCircle t)}) ∧
    b = loopValue ((tail.trans p).trans tail.symm)

end Submission.Lib.DiskMeridians
