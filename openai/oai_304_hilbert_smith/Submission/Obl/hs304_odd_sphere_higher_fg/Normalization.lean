/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev

The construction below generalizes the fixed-degree normalizations from
LeanPool.HopfProblem.Hurewicz.HigherHurewicz1 and HigherHurewicz2, using
those modules' imported simplex straightening and extension operations.
-/
module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

namespace Submission.Obl.hs304_odd_sphere_higher_fg

open Mathoverflow1973
open SecondHurewicz.SimplyConnected
open scoped Topology

noncomputable section

private abbrev Homotopies (X : Type) [TopologicalSpace X] (n : ℕ) :=
  FirstHurewicz.SingularSimplex X n → C(↥unitInterval × FirstHurewicz.Simplex n, X)

/-- Two consecutive coherent simplex homotopies, with the lower endpoint
collapsed to the basepoint. -/
private structure NormalizationData (X : Type) [TopologicalSpace X] (x : X) (r : ℕ) where
  lower : Homotopies X r
  upper : Homotopies X (r + 1)
  lower_zero : ∀ smp s, lower smp (0, s) = smp s
  upper_zero : ∀ smp s, upper smp (0, s) = smp s
  face : FaceCompatibleHomotopies r lower upper
  lower_const : lower (ContinuousMap.const _ x) = ContinuousMap.const _ x
  upper_const : upper (ContinuousMap.const _ x) = ContinuousMap.const _ x
  lower_end : ∀ smp, timeSlice (lower smp) 1 = ContinuousMap.const _ x

private def NormalizationData.initial {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) : NormalizationData X x 0 where
  lower := vertexStraighteningHomotopy x 0
  upper := vertexStraighteningHomotopy x 1
  lower_zero := vertexStraighteningHomotopy_zero x 0
  upper_zero := vertexStraighteningHomotopy_zero x 1
  face := vertexStraighteningHomotopy_face x 0
  lower_const := vertexStraighteningHomotopy_const x 0
  upper_const := vertexStraighteningHomotopy_const x 1
  lower_end smp := verticesBased_zero_iff.mp
    (vertexStraighteningHomotopy_one_verticesBased x 0 smp)

private def NormalizationData.next {X : Type} [TopologicalSpace X] {x : X} {r : ℕ}
    (D : NormalizationData X x r) [Subsingleton (HomotopyGroup.Pi (r + 1) X x)] :
    NormalizationData X x (r + 1) := by
  let old := extendCoherentSimplexHomotopy D.lower D.upper D.face D.upper_zero
  have old_zero := extendCoherentSimplexHomotopy_zero D.lower D.upper D.face D.upper_zero
  have old_face := extendCoherentSimplexHomotopy_face D.lower D.upper D.face D.upper_zero
  have old_const := ThirdHurewicz.extendCoherentSimplexHomotopy_const
    D.lower D.upper D.face D.upper_zero x D.upper_const
  let lower := HigherHurewicz.simplexStraighteningHomotopy (r + 1) x
  have lower_zero := HigherHurewicz.simplexStraighteningHomotopy_zero (r + 1) x
  have lower_face := HigherHurewicz.simplexStraighteningHomotopy_face r x
  let upper := extendCoherentSimplexHomotopy
    (stationarySimplexHomotopy r) lower lower_face lower_zero
  have upper_zero := extendCoherentSimplexHomotopy_zero
    (stationarySimplexHomotopy r) lower lower_face lower_zero
  have upper_face := extendCoherentSimplexHomotopy_face
    (stationarySimplexHomotopy r) lower lower_face lower_zero
  have lower_const := HigherHurewicz.simplexStraighteningHomotopy_const (r + 1) x
  have upper_const := ThirdHurewicz.extendCoherentSimplexHomotopy_const
    (stationarySimplexHomotopy r) lower lower_face lower_zero x lower_const
  refine {
    lower := ThirdHurewicz.composeSimplexHomotopies D.upper lower D.upper_zero lower_zero
    upper := ThirdHurewicz.composeSimplexHomotopies old upper old_zero upper_zero
    lower_zero := ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
    upper_zero := ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
    face := ThirdHurewicz.composeSimplexHomotopies_face D.upper lower old upper
      D.upper_zero lower_zero old_zero upper_zero old_face upper_face
    lower_const := ThirdHurewicz.composeSimplexHomotopies_const _ _ _ _ x
      D.upper_const lower_const
    upper_const := ThirdHurewicz.composeSimplexHomotopies_const _ _ _ _ x
      old_const upper_const
    lower_end := ?_ }
  intro smp
  ext s
  rw [ThirdHurewicz.timeSlice_composeSimplexHomotopies_one]
  apply HigherHurewicz.simplexStraighteningHomotopy_one
  intro t ht
  exact HigherHurewicz.simplexEndpoint_boundary
    D.lower D.upper D.face x D.lower_end smp t ht

private def NormalizationData.construct {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) :
    (r : ℕ) → (∀ i < r, Subsingleton (HomotopyGroup.Pi (i + 1) X x)) →
      NormalizationData X x r
  | 0, _ => .initial x
  | r + 1, hπ => by
    let := hπ r (Nat.lt_succ_self r)
    exact (NormalizationData.construct x r (fun i hi => hπ i (Nat.lt_trans hi
      (Nat.lt_succ_self r)))).next

private def normalizedSimplex {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (D : NormalizationData X x (n + 1)) (smp : FirstHurewicz.SingularSimplex X (n + 2)) :
    HigherHurewicz.SimplexGeometry.BasedSimplex (n + 2) x :=
  ⟨timeSlice (D.upper smp) 1,
    HigherHurewicz.simplexEndpoint_boundary D.lower D.upper D.face x D.lower_end smp⟩

private def normalizedBoundarySimplex {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (D : NormalizationData X x (n + 1)) (smp : FirstHurewicz.SingularSimplex X (n + 3)) :
    HigherHurewicz.SimplexGeometry.BasedSimplexBoundary (n + 3) x := by
  let E := extendCoherentSimplexHomotopy D.lower D.upper D.face D.upper_zero
  have hE := extendCoherentSimplexHomotopy_face D.lower D.upper D.face D.upper_zero
  refine HigherHurewicz.SimplexGeometry.BasedSimplexBoundary.ofFaces (timeSlice (E smp) 1) ?_
  intro i s hs
  change ((timeSlice (E smp) 1).comp (FirstHurewicz.simplexFace (n + 2) i)) s = x
  rw [timeSlice_face hE]
  exact (normalizedSimplex D (smp.comp (FirstHurewicz.simplexFace (n + 2) i))).property s hs

private theorem normalizedBoundarySimplex_face {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (D : NormalizationData X x (n + 1)) (smp : FirstHurewicz.SingularSimplex X (n + 3))
    (i : Fin (n + 4)) :
    HigherHurewicz.SimplexGeometry.basedSimplexBoundaryFace (normalizedBoundarySimplex D smp) i =
      normalizedSimplex D (smp.comp (FirstHurewicz.simplexFace (n + 2) i)) := by
  apply Subtype.ext
  exact timeSlice_face (extendCoherentSimplexHomotopy_face
    D.lower D.upper D.face D.upper_zero) smp i 1

private def simplexClassOperator {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (D : NormalizationData X x (n + 1)) :
    FirstHurewicz.Chains X (n + 2) →ₗ[ℤ] Additive (HomotopyGroup.Pi (n + 2) X x) :=
  FirstHurewicz.chainLift X (n + 2) fun smp =>
    HigherHurewicz.SimplexGeometry.basedSimplexClass (normalizedSimplex D smp)

private theorem simplexClassOperator_simplex {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (D : NormalizationData X x (n + 1)) (smp : FirstHurewicz.SingularSimplex X (n + 2)) :
    simplexClassOperator D (FirstHurewicz.simplexChain X (n + 2) smp) =
      HigherHurewicz.SimplexGeometry.basedSimplexClass (normalizedSimplex D smp) :=
  FirstHurewicz.chainLift_simplex X (n + 2) _ smp

private theorem simplexClassOperator_boundary {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (D : NormalizationData X x (n + 1)) (b : FirstHurewicz.Chains X (n + 3)) :
    simplexClassOperator D (((FirstHurewicz.singularComplex X).d (n + 3) (n + 2)).hom b) = 0 := by
  have h : (simplexClassOperator D).comp
      ((FirstHurewicz.singularComplex X).d (n + 3) (n + 2)).hom = 0 := by
    apply FirstHurewicz.chainMap_ext X (n + 3)
    intro smp
    simp only [LinearMap.comp_apply, FirstHurewicz.boundary_simplex, map_sum, map_zsmul,
      simplexClassOperator_simplex, LinearMap.zero_apply]
    simpa only [normalizedBoundarySimplex_face] using
      HigherHurewicz.SimplexGeometry.basedSimplexBoundary_signed_relation
        (normalizedBoundarySimplex D smp)
  exact LinearMap.congr_fun h b

private theorem normalizedSimplex_class_of_based {X : Type} [TopologicalSpace X]
    {x : X} {n : ℕ} (D : NormalizationData X x (n + 1))
    (τ : HigherHurewicz.SimplexGeometry.BasedSimplex (n + 2) x) :
    HigherHurewicz.SimplexGeometry.basedSimplexClass (normalizedSimplex D τ.val) =
      HigherHurewicz.SimplexGeometry.basedSimplexClass τ := by
  have hboundary (t : ↥unitInterval) (s : FirstHurewicz.Simplex (n + 2))
      (hs : s ∈ simplexBoundary (n + 2)) : D.upper τ.val (t, s) = x := by
    obtain ⟨i, b, hb⟩ := simplexBoundary_exists_face (n + 1) ⟨s, hs⟩
    have hv := congrArg Subtype.val hb
    change FirstHurewicz.simplexFace (n + 1) i b = s at hv
    rw [← hv]
    have hf := DFunLike.congr_fun (D.face τ.val i) (t, b)
    change D.upper τ.val (t, FirstHurewicz.simplexFace (n + 1) i b) =
      D.lower (τ.val.comp (FirstHurewicz.simplexFace (n + 1) i)) (t, b) at hf
    rw [hf, HigherHurewicz.SimplexGeometry.basedSimplex_face τ i, D.lower_const]
    rfl
  have h : GenLoop.Homotopic
      (HigherHurewicz.SimplexGeometry.basedSimplexLoop τ)
      (HigherHurewicz.SimplexGeometry.basedSimplexLoop (normalizedSimplex D τ.val)) := by
    refine ⟨{
      toFun := fun z => D.upper τ.val (z.1,
        HigherHurewicz.SimplexGeometry.simplexQuotient (n + 2) z.2)
      continuous_toFun := (D.upper τ.val).continuous.comp
        (continuous_fst.prodMk ((HigherHurewicz.SimplexGeometry.simplexQuotient
          (n + 2)).continuous.comp continuous_snd))
      map_zero_left := fun u => D.upper_zero τ.val _
      map_one_left := fun u => rfl
      prop' := ?_ }⟩
    intro t u hu
    have hb := HigherHurewicz.SimplexGeometry.simplexQuotient_boundary u hu
    exact (hboundary t _ hb).trans (τ.property _ hb).symm
  exact congrArg Additive.ofMul (Quotient.sound h).symm

private theorem simplexClassOperator_const {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (D : NormalizationData X x (n + 1)) :
    simplexClassOperator D (HigherHurewicz.constantSimplexChain (n + 2) x) = 0 := by
  rw [HigherHurewicz.constantSimplexChain, simplexClassOperator_simplex]
  have h : HigherHurewicz.SimplexGeometry.basedSimplexLoop
      (normalizedSimplex D (ContinuousMap.const _ x)) = GenLoop.const := by
    ext u
    change D.upper (ContinuousMap.const _ x)
      (1, HigherHurewicz.SimplexGeometry.simplexQuotient (n + 2) u) = x
    rw [D.upper_const]
    rfl
  unfold HigherHurewicz.SimplexGeometry.basedSimplexClass
  rw [h]
  rfl

private def homologyToHomotopy {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (D : NormalizationData X x (n + 1)) :
    SingularMayerVietoris.SingularHomology X (n + 2) →ₗ[ℤ]
      Additive (HomotopyGroup.Pi (n + 2) X x) :=
  HigherHurewicz.singularHomologyDesc (n + 2) (simplexClassOperator D)
    (simplexClassOperator_boundary D)

private theorem homologyToHomotopy_basedSimplex {X : Type} [TopologicalSpace X]
    {x : X} {n : ℕ} (D : NormalizationData X x (n + 1))
    (τ : HigherHurewicz.SimplexGeometry.BasedSimplex (n + 2) x) :
    homologyToHomotopy D
      (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2)
        (HigherHurewicz.correctedSimplexCycle (n + 1) x τ.val
          (HigherHurewicz.SimplexGeometry.basedSimplex_face τ))) =
      HigherHurewicz.SimplexGeometry.basedSimplexClass τ := by
  rw [homologyToHomotopy, HigherHurewicz.singularHomologyDesc_cycleClass]
  change simplexClassOperator D (HigherHurewicz.correctedSimplexChain (n + 2) x τ.val) = _
  rw [HigherHurewicz.correctedSimplexChain, map_sub, simplexClassOperator_simplex,
    simplexClassOperator_const, sub_zero, normalizedSimplex_class_of_based]

private theorem homologyToHomotopy_surjective {X : Type} [TopologicalSpace X]
    {x : X} {n : ℕ} (D : NormalizationData X x (n + 1)) :
    Function.Surjective (homologyToHomotopy D) := by
  intro a
  change ∃ b, homologyToHomotopy D b = Additive.ofMul (Additive.toMul a)
  refine Quotient.inductionOn (Additive.toMul a) ?_
  intro p
  let q := HigherHurewicz.CubeGluing.coherentCubeEndpoint
    D.lower D.upper D.face D.lower_const p
  have hq := HigherHurewicz.coherentCubeEndpoint_internalBased
    D.lower D.upper D.face D.lower_const D.lower_end p
  let τ := HigherHurewicz.NativeSubdivision.nativeBasedCubeSimplex q hq
  refine ⟨∑ e : Equiv.Perm (Fin (n + 2)),
    HigherHurewicz.CubeTriangulation.cubeOrientation e •
      SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2)
        (HigherHurewicz.correctedSimplexCycle (n + 1) x (τ e).val
          (HigherHurewicz.SimplexGeometry.basedSimplex_face (τ e))), ?_⟩
  rw [map_sum]
  simp_rw [map_zsmul, homologyToHomotopy_basedSimplex]
  calc
    _ = Additive.ofMul (⟦q⟧ : HomotopyGroup.Pi (n + 2) X x) :=
      (HigherHurewicz.NativeSubdivision.nativeCubeSubdivision_class q hq).symm
    _ = Additive.ofMul (⟦p⟧ : HomotopyGroup.Pi (n + 2) X x) :=
      congrArg Additive.ofMul (Quotient.sound
        (show GenLoop.Homotopic q p from
          ⟨(HigherHurewicz.CubeGluing.coherentCubeHomotopy
            D.lower D.upper D.face D.lower_const D.upper_zero p).symm⟩))

/-- In the first possible nonzero homotopy degree, integral homology surjects
onto the homotopy group. This is the part of Hurewicz needed for finite generation. -/
public theorem exists_homology_homotopy_surjection {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (hπ : ∀ i < n, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) :
    ∃ f : SingularMayerVietoris.SingularHomology X (n + 2) →ₗ[ℤ]
      Additive (HomotopyGroup.Pi (n + 2) X x), Function.Surjective f := by
  have hlow : ∀ i < n + 1, Subsingleton (HomotopyGroup.Pi (i + 1) X x) := by
    intro i hi
    cases i with
    | zero => exact (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).injective.subsingleton
    | succ i => exact hπ i (by omega)
  let D := NormalizationData.construct x (n + 1) hlow
  exact ⟨homologyToHomotopy D, homologyToHomotopy_surjective D⟩

/-- The first possible nonzero homotopy group is finitely generated whenever
its integral homology group is finitely generated. -/
public theorem homotopy_fg_of_connected_homology_finite {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (hπ : ∀ i < n, Subsingleton (HomotopyGroup.Pi (i + 2) X x))
    (hH : Module.Finite ℤ (SingularMayerVietoris.SingularHomology X (n + 2))) :
    Group.FG (HomotopyGroup.Pi (n + 2) X x) := by
  obtain ⟨f, hf⟩ := exists_homology_homotopy_surjection n x hπ
  let := hH
  have hfg := Module.Finite.of_surjective f hf
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hfg)

end

end Submission.Obl.hs304_odd_sphere_higher_fg
