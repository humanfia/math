module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

/-!
# Coherent straightening of singular simplices

The simplex geometry, homotopy extension operations, and cubical boundary
formula used here are imported from the pinned `LeanPool.HopfProblem` project.
-/



namespace Submission.Obl.hs304_rational_em_homology_detection

open Mathoverflow1973
open SecondHurewicz.SimplyConnected
open scoped unitInterval

noncomputable section

abbrev Simplex (n : ℕ) := FirstHurewicz.Simplex n
abbrev SingularSimplex (Y : Type) [TopologicalSpace Y] (n : ℕ) :=
  FirstHurewicz.SingularSimplex Y n
abbrev simplexFace (n : ℕ) (i : Fin (n + 2)) := FirstHurewicz.simplexFace n i
abbrev SimplexHomotopies (Y : Type) [TopologicalSpace Y] (n : ℕ) :=
  SingularSimplex Y n → C(I × Simplex n, Y)

/-- The homotopy groups in degrees below `r` vanish in a path connected space,
so its fundamental group is trivial as soon as `r ≥ 2`. -/
theorem simplyConnected_of_pi_one_subsingleton (Y : Type) [TopologicalSpace Y]
    [PathConnectedSpace Y] (h : ∀ y : Y, Subsingleton (HomotopyGroup.Pi 1 Y y)) :
    SimplyConnectedSpace Y := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun y p => ?_⟩
  letI := h y
  have hf : Subsingleton (FundamentalGroup Y y) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := y)).symm.injective.subsingleton
  exact Quotient.exact (@Subsingleton.elim (FundamentalGroup Y y) hf
    (FundamentalGroup.fromPath ⟦p⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))

/-- Three consecutive coherent simplex homotopies, the lowest of which ends
at the basepoint. -/
structure StraighteningData {Y : Type} [TopologicalSpace Y] (y : Y) (n : ℕ) where
  lower : SimplexHomotopies Y n
  middle : SimplexHomotopies Y (n + 1)
  upper : SimplexHomotopies Y (n + 2)
  lower_zero : ∀ smp s, lower smp (0, s) = smp s
  middle_zero : ∀ smp s, middle smp (0, s) = smp s
  upper_zero : ∀ smp s, upper smp (0, s) = smp s
  lower_const : lower (ContinuousMap.const _ y) = ContinuousMap.const _ y
  middle_const : middle (ContinuousMap.const _ y) = ContinuousMap.const _ y
  upper_const : upper (ContinuousMap.const _ y) = ContinuousMap.const _ y
  lower_face : FaceCompatibleHomotopies n lower middle
  upper_face : FaceCompatibleHomotopies (n + 1) middle upper
  lower_one : ∀ smp, timeSlice (lower smp) 1 = ContinuousMap.const _ y

/-- Straighten vertices, preserving every face and every constant simplex. -/
def vertexStraightening {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (y : Y) :
    StraighteningData y 0 where
  lower := vertexStraighteningHomotopy y 0
  middle := vertexStraighteningHomotopy y 1
  upper := vertexStraighteningHomotopy y 2
  lower_zero := vertexStraighteningHomotopy_zero y 0
  middle_zero := vertexStraighteningHomotopy_zero y 1
  upper_zero := vertexStraighteningHomotopy_zero y 2
  lower_const := vertexStraighteningHomotopy_const y 0
  middle_const := vertexStraighteningHomotopy_const y 1
  upper_const := vertexStraighteningHomotopy_const y 2
  lower_face := vertexStraighteningHomotopy_face y 0
  upper_face := vertexStraighteningHomotopy_face y 1
  lower_one smp := verticesBased_zero_iff.mp
    (vertexStraighteningHomotopy_one_verticesBased y 0 smp)

/-- Straightening a based simplex fixes its entire boundary; consequently it
is coherent with stationary homotopies on the preceding dimension. -/
theorem simplexStraightening_face {Y : Type} [TopologicalSpace Y] (y : Y) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi (n + 1) Y y)] :
    FaceCompatibleHomotopies n (stationarySimplexHomotopy n)
      (HigherHurewicz.simplexStraighteningHomotopy (n + 1) y) := by
  intro smp i
  ext z
  exact HigherHurewicz.simplexStraighteningHomotopy_boundary (n + 1) y smp z.1
    (FirstHurewicz.simplexFace n i z.2) (simplexFace_mem_boundary n i z.2)

/-- Use vanishing of the next homotopy group to straighten the next skeleton. -/
def StraighteningData.next {Y : Type} [TopologicalSpace Y] {y : Y} {n : ℕ}
    (D : StraighteningData y n) [Subsingleton (HomotopyGroup.Pi (n + 1) Y y)] :
    StraighteningData y (n + 1) := by
  let A := HigherHurewicz.simplexStraighteningHomotopy (n + 1) y
  have hA := HigherHurewicz.simplexStraighteningHomotopy_zero (n + 1) y
  let B := extendCoherentSimplexHomotopy (stationarySimplexHomotopy n) A
    (simplexStraightening_face y n) hA
  have hB := extendCoherentSimplexHomotopy_zero (stationarySimplexHomotopy n) A
    (simplexStraightening_face y n) hA
  have hAB := extendCoherentSimplexHomotopy_face (stationarySimplexHomotopy n) A
    (simplexStraightening_face y n) hA
  let C := extendCoherentSimplexHomotopy A B hAB hB
  have hC := extendCoherentSimplexHomotopy_zero A B hAB hB
  have hBC := extendCoherentSimplexHomotopy_face A B hAB hB
  have hAc : A (ContinuousMap.const _ y) = ContinuousMap.const _ y :=
    HigherHurewicz.simplexStraighteningHomotopy_const (n + 1) y
  have hBc : B (ContinuousMap.const _ y) = ContinuousMap.const _ y :=
    ThirdHurewicz.extendCoherentSimplexHomotopy_const
      (stationarySimplexHomotopy n) A (simplexStraightening_face y n) hA y hAc
  have hCc : C (ContinuousMap.const _ y) = ContinuousMap.const _ y :=
    ThirdHurewicz.extendCoherentSimplexHomotopy_const A B hAB hB y hBc
  refine
    { lower := ThirdHurewicz.composeSimplexHomotopies D.middle A D.middle_zero hA
      middle := ThirdHurewicz.composeSimplexHomotopies D.upper B D.upper_zero hB
      upper := ?_
      lower_zero := ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
      middle_zero := ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
      upper_zero := ?_
      lower_const := ThirdHurewicz.composeSimplexHomotopies_const _ _ _ _ y D.middle_const hAc
      middle_const := ThirdHurewicz.composeSimplexHomotopies_const _ _ _ _ y D.upper_const hBc
      upper_const := ?_
      lower_face := ThirdHurewicz.composeSimplexHomotopies_face
        D.middle A D.upper B D.middle_zero hA D.upper_zero hB D.upper_face hAB
      upper_face := ?_
      lower_one := ?_ }
  · exact ThirdHurewicz.composeSimplexHomotopies
      (extendCoherentSimplexHomotopy D.middle D.upper D.upper_face D.upper_zero) C
      (extendCoherentSimplexHomotopy_zero D.middle D.upper D.upper_face D.upper_zero) hC
  · exact ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
  · exact ThirdHurewicz.composeSimplexHomotopies_const _ _ _ _ y
      (ThirdHurewicz.extendCoherentSimplexHomotopy_const
        D.middle D.upper D.upper_face D.upper_zero y D.upper_const) hCc
  · exact ThirdHurewicz.composeSimplexHomotopies_face D.upper B
      (extendCoherentSimplexHomotopy D.middle D.upper D.upper_face D.upper_zero) C
      D.upper_zero hB
      (extendCoherentSimplexHomotopy_zero D.middle D.upper D.upper_face D.upper_zero) hC
      (extendCoherentSimplexHomotopy_face D.middle D.upper D.upper_face D.upper_zero) hBC
  · intro smp
    rw [ThirdHurewicz.timeSlice_composeSimplexHomotopies_one]
    ext s
    exact HigherHurewicz.simplexStraighteningHomotopy_one (n + 1) y _
      (HigherHurewicz.simplexEndpoint_boundary D.lower D.middle D.lower_face y D.lower_one smp) s

end
end Submission.Obl.hs304_rational_em_homology_detection
