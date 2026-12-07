module

public import Mathlib
import all Submission.Obl.hs304_rational_em_homology_detection.Straightening
import all Submission.Obl.hs304_rational_em_homology_detection.RationalChains
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

/-!
# The rational fundamental cocycle of a rational Eilenberg--Mac Lane target

The cubical boundary relation and its simplex version are imported from
`LeanPool.HopfProblem.Hurewicz.HigherHurewicz2`.
-/

namespace Submission.Obl.hs304_rational_em_homology_detection

open CategoryTheory
open Mathoverflow1973 SecondHurewicz.SimplyConnected
open HigherHurewicz.SimplexGeometry
open scoped unitInterval

noncomputable section

/-- Contract all simplices through degree `n`, with coherent homotopies on
the next two dimensions. -/
def belowStraightening {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (y : Y) (n : ℕ) (h : ∀ m, m ≤ n → Subsingleton (HomotopyGroup.Pi m Y y)) :
    StraighteningData y n :=
  match n with
  | 0 => vertexStraightening y
  | k + 1 =>
    letI := h (k + 1) le_rfl
    (belowStraightening y k (fun m hm => h m (hm.trans (Nat.le_succ k)))).next

/-- The endpoint of the next simplex homotopy is constant on the boundary. -/
def StraighteningData.normalizedSimplex {Y : Type} [TopologicalSpace Y] {y : Y} {n : ℕ}
    (D : StraighteningData y n) (smp : SingularSimplex Y (n + 1)) :
    HigherHurewicz.SimplexGeometry.BasedSimplex (n + 1) y :=
  ⟨timeSlice (D.middle smp) 1,
    HigherHurewicz.simplexEndpoint_boundary D.lower D.middle D.lower_face y D.lower_one smp⟩

/-- The endpoint one dimension higher is based on its codimension-two faces. -/
def StraighteningData.normalizedBoundary {Y : Type} [TopologicalSpace Y] {y : Y} {n : ℕ}
    (D : StraighteningData y n) (smp : SingularSimplex Y (n + 2)) :
    BasedSimplexBoundary (n + 2) y :=
  BasedSimplexBoundary.ofFaces (timeSlice (D.upper smp) 1) (by
    intro i s hs
    have hf := timeSlice_face D.upper_face smp i 1
    change timeSlice (D.upper smp) 1 (FirstHurewicz.simplexFace (n + 1) i s) = y
    exact (ContinuousMap.congr_fun hf s).trans
      ((D.normalizedSimplex (smp.comp (FirstHurewicz.simplexFace (n + 1) i))).property s hs))

@[simp]
theorem StraighteningData.normalizedBoundary_face {Y : Type} [TopologicalSpace Y]
    {y : Y} {n : ℕ} (D : StraighteningData y n) (smp : SingularSimplex Y (n + 2))
    (i : Fin (n + 3)) :
    basedSimplexBoundaryFace (D.normalizedBoundary smp) i =
      D.normalizedSimplex (smp.comp (FirstHurewicz.simplexFace (n + 1) i)) := by
  apply Subtype.ext
  exact timeSlice_face D.upper_face smp i 1

/-- Straightening a based simplex is a homotopy relative to its boundary. -/
def StraighteningData.basedSimplexHomotopy {Y : Type} [TopologicalSpace Y]
    {y : Y} {n : ℕ} (D : StraighteningData y n)
    (τ : HigherHurewicz.SimplexGeometry.BasedSimplex (n + 1) y) :
    τ.val.HomotopyRel (D.normalizedSimplex τ.val).val (simplexBoundary (n + 1)) where
  toContinuousMap := D.middle τ.val
  map_zero_left := D.middle_zero τ.val
  map_one_left _ := rfl
  prop' t s hs := by
    change D.middle τ.val (t, s) = τ.val s
    obtain ⟨i, z, hz⟩ := simplexBoundary_exists_face n ⟨s, hs⟩
    have he : FirstHurewicz.simplexFace n i z = s := congrArg Subtype.val hz
    rw [← he]
    have hf := ContinuousMap.congr_fun (D.lower_face τ.val i) (t, z)
    change D.middle τ.val (t, FirstHurewicz.simplexFace n i z) =
      D.lower (τ.val.comp (FirstHurewicz.simplexFace n i)) (t, z) at hf
    rw [hf, basedSimplex_face τ i, D.lower_const]
    exact (τ.property _ (simplexFace_mem_boundary n i z)).symm

/-- Coherent straightening preserves the based-simplex homotopy class. -/
theorem StraighteningData.normalizedSimplex_class {Y : Type} [TopologicalSpace Y]
    {y : Y} {n : ℕ} (D : StraighteningData y n)
    (τ : HigherHurewicz.SimplexGeometry.BasedSimplex (n + 1) y) :
    basedSimplexClass (D.normalizedSimplex τ.val) = basedSimplexClass τ := by
  let H := D.basedSimplexHomotopy τ
  have hh : GenLoop.Homotopic (basedSimplexLoop τ)
      (basedSimplexLoop (D.normalizedSimplex τ.val)) := by
    refine ⟨{
      toFun := fun z => H (z.1, simplexQuotient (n + 1) z.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk ((simplexQuotient (n + 1)).continuous.comp continuous_snd))
      map_zero_left := fun u => H.apply_zero _
      map_one_left := fun u => H.apply_one _
      prop' := fun t u hu => H.eq_fst t (simplexQuotient_boundary u hu) }⟩
  exact congrArg Additive.ofMul (Quotient.sound hh).symm

/-- The additive version of a rational coordinate on the nonzero homotopy group. -/
def rationalCoordinate {Y : Type} [TopologicalSpace Y] {y : Y} {d : ℕ}
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ) :
    Additive (HomotopyGroup.Pi (d + 2) Y y) ≃+ ℚ := e.toAdditive

/-- The normalized simplex class, extended linearly to rational singular chains. -/
def fundamentalCocycle {Y : Type} [TopologicalSpace Y] {y : Y} {d : ℕ}
    (D : StraighteningData y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ) :
    RationalChains Y (d + 2) →ₗ[ℚ] ℚ :=
  rationalChainLift Y (d + 2) fun smp =>
    rationalCoordinate e (basedSimplexClass (D.normalizedSimplex smp))

@[simp]
theorem fundamentalCocycle_simplex {Y : Type} [TopologicalSpace Y] {y : Y} {d : ℕ}
    (D : StraighteningData y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (smp : SingularSimplex Y (d + 2)) :
    fundamentalCocycle D e (rationalSimplex Y (d + 2) smp) =
      rationalCoordinate e (basedSimplexClass (D.normalizedSimplex smp)) :=
  rationalChainLift_simplex _ _ _ _

/-- The alternating boundary relation makes the fundamental cochain a cocycle. -/
theorem fundamentalCocycle_boundary {Y : Type} [TopologicalSpace Y] {y : Y} {d : ℕ}
    (D : StraighteningData y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ) :
    (fundamentalCocycle D e).comp ((rationalComplex Y).d (d + 3) (d + 2)).hom = 0 := by
  apply rationalChain_ext Y (d + 3)
  intro smp
  simp only [LinearMap.comp_apply, rationalBoundary_simplex, map_sum, map_zsmul,
    fundamentalCocycle_simplex, LinearMap.zero_apply]
  have h := basedSimplexBoundary_signed_relation (n := d) (D.normalizedBoundary smp)
  have he := congrArg (rationalCoordinate e) h
  simpa only [map_sum, map_zsmul, map_zero, StraighteningData.normalizedBoundary_face] using he

/-- On a simplex already constant at the boundary, the cocycle gives the
chosen rational coordinate of its based homotopy class. -/
theorem fundamentalCocycle_basedSimplex {Y : Type} [TopologicalSpace Y] {y : Y} {d : ℕ}
    (D : StraighteningData y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (τ : HigherHurewicz.SimplexGeometry.BasedSimplex (d + 2) y) :
    fundamentalCocycle D e (rationalSimplex Y (d + 2) τ.val) =
      rationalCoordinate e (basedSimplexClass τ) := by
  rw [fundamentalCocycle_simplex, D.normalizedSimplex_class τ]

end
end Submission.Obl.hs304_rational_em_homology_detection
