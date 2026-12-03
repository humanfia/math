-- General-dimension inverse Hurewicz operator, built from the dimension-generic pieces of
-- `LeanPool.HopfProblem` (Hurewicz/SecondHurewicz.lean, ThirdHurewicz.lean,
-- HigherHurewicz1.lean, HigherHurewicz2.lean), which are imported with `import all`.
-- The stage recursion and the class operator follow the per-dimension template of
-- `FifthHurewicz`/`SixthHurewicz` in LeanPool.HopfProblem (HigherHurewicz2.lean,
-- SixthHurewicz.lean), generalized here to every dimension; the cube cycle `cubeSum` is new.
module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.ThirdHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

open Mathoverflow1973

noncomputable section

namespace Submission.Obl.hs304_odd_sphere_telescope_groups.HurewiczInverse

open SecondHurewicz.SimplyConnected

/-- Homotopy families of singular `m`-simplices. -/
abbrev SimplexHomotopies (X : Type) [TopologicalSpace X] (m : ℕ) :=
  FirstHurewicz.SingularSimplex X m → C(unitInterval × FirstHurewicz.Simplex m, X)

/-- The normalization data after straightening all faces of dimension at most `k`:
`A` acts on `k`-simplices and ends at the constant simplex, `B` acts on `(k+1)`-simplices. -/
structure Stage (X : Type) [TopologicalSpace X] (x : X) (k : ℕ) where
  A : SimplexHomotopies X k
  B : SimplexHomotopies X (k + 1)
  A_zero : ∀ smp s, A smp (0, s) = smp s
  B_zero : ∀ smp s, B smp (0, s) = smp s
  face : FaceCompatibleHomotopies k A B
  A_const : A (ContinuousMap.const (FirstHurewicz.Simplex k) x) =
    ContinuousMap.const (unitInterval × FirstHurewicz.Simplex k) x
  B_const : B (ContinuousMap.const (FirstHurewicz.Simplex (k + 1)) x) =
    ContinuousMap.const (unitInterval × FirstHurewicz.Simplex (k + 1)) x
  A_end : ∀ smp, timeSlice (A smp) 1 = ContinuousMap.const (FirstHurewicz.Simplex k) x

variable {X : Type} [TopologicalSpace X]

/-- Stage zero: move every vertex to the base point. -/
def stageZero [SimplyConnectedSpace X] (x : X) : Stage X x 0 where
  A := vertexStraighteningHomotopy x 0
  B := vertexStraighteningHomotopy x 1
  A_zero := vertexStraighteningHomotopy_zero x 0
  B_zero := vertexStraighteningHomotopy_zero x 1
  face := vertexStraighteningHomotopy_face x 0
  A_const := vertexStraighteningHomotopy_const x 0
  B_const := vertexStraighteningHomotopy_const x 1
  A_end smp := verticesBased_zero_iff.mp (vertexStraighteningHomotopy_one_verticesBased x 0 smp)

/-- One straightening stage, using that `π_(k+1)` vanishes. -/
def Stage.step {x : X} {k : ℕ} (S : Stage X x k) [Subsingleton (HomotopyGroup.Pi (k + 1) X x)] :
    Stage X x (k + 1) where
  A := ThirdHurewicz.composeSimplexHomotopies S.B
    (HigherHurewicz.simplexStraighteningHomotopy (k + 1) x) S.B_zero
    (HigherHurewicz.simplexStraighteningHomotopy_zero (k + 1) x)
  B := ThirdHurewicz.composeSimplexHomotopies
    (extendCoherentSimplexHomotopy S.A S.B S.face S.B_zero)
    (extendCoherentSimplexHomotopy (stationarySimplexHomotopy k)
      (HigherHurewicz.simplexStraighteningHomotopy (k + 1) x)
      (HigherHurewicz.simplexStraighteningHomotopy_face k x)
      (HigherHurewicz.simplexStraighteningHomotopy_zero (k + 1) x))
    (extendCoherentSimplexHomotopy_zero S.A S.B S.face S.B_zero)
    (extendCoherentSimplexHomotopy_zero _ _ _ _)
  A_zero := ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
  B_zero := ThirdHurewicz.composeSimplexHomotopies_zero _ _ _ _
  face := ThirdHurewicz.composeSimplexHomotopies_face S.B
    (HigherHurewicz.simplexStraighteningHomotopy (k + 1) x)
    (extendCoherentSimplexHomotopy S.A S.B S.face S.B_zero)
    (extendCoherentSimplexHomotopy (stationarySimplexHomotopy k)
      (HigherHurewicz.simplexStraighteningHomotopy (k + 1) x)
      (HigherHurewicz.simplexStraighteningHomotopy_face k x)
      (HigherHurewicz.simplexStraighteningHomotopy_zero (k + 1) x))
    S.B_zero (HigherHurewicz.simplexStraighteningHomotopy_zero (k + 1) x)
    (extendCoherentSimplexHomotopy_zero S.A S.B S.face S.B_zero)
    (extendCoherentSimplexHomotopy_zero _ _ _ _)
    (extendCoherentSimplexHomotopy_face S.A S.B S.face S.B_zero)
    (extendCoherentSimplexHomotopy_face _ _ _ _)
  A_const := ThirdHurewicz.composeSimplexHomotopies_const S.B
    (HigherHurewicz.simplexStraighteningHomotopy (k + 1) x) S.B_zero
    (HigherHurewicz.simplexStraighteningHomotopy_zero (k + 1) x) x S.B_const
    (HigherHurewicz.simplexStraighteningHomotopy_const (k + 1) x)
  B_const := ThirdHurewicz.composeSimplexHomotopies_const _ _ _ _ x
    (ThirdHurewicz.extendCoherentSimplexHomotopy_const S.A S.B S.face S.B_zero x S.B_const)
    (ThirdHurewicz.extendCoherentSimplexHomotopy_const _ _ _ _ x
      (HigherHurewicz.simplexStraighteningHomotopy_const (k + 1) x))
  A_end smp := by
    rw [ThirdHurewicz.timeSlice_composeSimplexHomotopies_one]
    ext s
    exact HigherHurewicz.simplexStraighteningHomotopy_one (k + 1) x _
      (HigherHurewicz.simplexEndpoint_boundary S.A S.B S.face x S.A_end smp) s

/-- All stages up to `k`, given the vanishing of `π_1, …, π_N`. -/
def stage [SimplyConnectedSpace X] (x : X) (N : ℕ)
    (hπ : ∀ i, 1 ≤ i → i ≤ N → Subsingleton (HomotopyGroup.Pi i X x)) :
    (k : ℕ) → k ≤ N → Stage X x k
  | 0, _ => stageZero x
  | k + 1, hk =>
    haveI := hπ (k + 1) (by omega) hk
    (stage x N hπ k (by omega)).step

namespace Stage

variable {x : X} {l : ℕ} (S : Stage X x (l + 1))

/-- The normalized form of a singular `(l+2)`-simplex: a based simplex. -/
def normalized (smp : FirstHurewicz.SingularSimplex X (l + 2)) :
    HigherHurewicz.SimplexGeometry.BasedSimplex (l + 2) x :=
  ⟨timeSlice (S.B smp) 1, HigherHurewicz.simplexEndpoint_boundary S.A S.B S.face x S.A_end smp⟩

/-- The class operator from singular chains to the homotopy group. -/
def classOp : FirstHurewicz.Chains X (l + 2) →ₗ[ℤ] Additive (HomotopyGroup.Pi (l + 2) X x) :=
  FirstHurewicz.chainLift X (l + 2) fun smp =>
    HigherHurewicz.SimplexGeometry.basedSimplexClass (S.normalized smp)

@[simp]
theorem classOp_simplex (smp : FirstHurewicz.SingularSimplex X (l + 2)) :
    S.classOp (FirstHurewicz.simplexChain X (l + 2) smp) =
      HigherHurewicz.SimplexGeometry.basedSimplexClass (S.normalized smp) :=
  FirstHurewicz.chainLift_simplex X (l + 2) _ smp

/-- The coherent extension to `(l+3)`-simplices. -/
def C : SimplexHomotopies X (l + 3) :=
  extendCoherentSimplexHomotopy S.A S.B S.face S.B_zero

theorem face_BC : FaceCompatibleHomotopies (l + 2) S.B S.C :=
  extendCoherentSimplexHomotopy_face S.A S.B S.face S.B_zero

/-- A normalized `(l+3)`-simplex: all its faces are based. -/
def normalizedBoundary (smp : FirstHurewicz.SingularSimplex X (l + 3)) :
    HigherHurewicz.SimplexGeometry.BasedSimplexBoundary (l + 3) x :=
  HigherHurewicz.SimplexGeometry.BasedSimplexBoundary.ofFaces (timeSlice (S.C smp) 1)
    (fun i s hs => by
      have hf := congrArg (fun f : C(FirstHurewicz.Simplex (l + 2), X) => f s)
        (timeSlice_face S.face_BC smp i 1)
      exact hf.trans ((S.normalized (smp.comp (FirstHurewicz.simplexFace (l + 2) i))).property
        s hs))

theorem normalizedBoundary_face (smp : FirstHurewicz.SingularSimplex X (l + 3))
    (i : Fin (l + 4)) :
    HigherHurewicz.SimplexGeometry.basedSimplexBoundaryFace (S.normalizedBoundary smp) i =
      S.normalized (smp.comp (FirstHurewicz.simplexFace (l + 2) i)) := by
  apply Subtype.ext
  exact timeSlice_face S.face_BC smp i 1

theorem classOp_boundary (b : FirstHurewicz.Chains X (l + 3)) :
    S.classOp (((FirstHurewicz.singularComplex X).d (l + 3) (l + 2)).hom b) = 0 := by
  have h : S.classOp.comp ((FirstHurewicz.singularComplex X).d (l + 3) (l + 2)).hom = 0 := by
    apply FirstHurewicz.chainMap_ext X (l + 3)
    intro smp
    simp only [LinearMap.comp_apply, FirstHurewicz.boundary_simplex, map_sum, map_zsmul,
      classOp_simplex, LinearMap.zero_apply]
    simpa only [normalizedBoundary_face] using
      HigherHurewicz.SimplexGeometry.basedSimplexBoundary_signed_relation (n := l)
        (S.normalizedBoundary smp)
  exact LinearMap.congr_fun h b

/-- The inverse Hurewicz map in degree `l+2`. -/
def hurewiczInverse :
    SingularMayerVietoris.SingularHomology X (l + 2) →ₗ[ℤ]
      Additive (HomotopyGroup.Pi (l + 2) X x) :=
  HigherHurewicz.singularHomologyDesc (l + 2) S.classOp S.classOp_boundary

theorem hurewiczInverse_cycleClass
    (c : SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (l + 2)) :
    S.hurewiczInverse
        (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X)
          (l + 2) c) =
      S.classOp c.1 :=
  HigherHurewicz.singularHomologyDesc_cycleClass (l + 2) _ _ c

/-- The cube of a based loop, with its normalized simplices. -/
def normalizedCube (p : GenLoop (Fin (l + 2)) X x) : GenLoop (Fin (l + 2)) X x :=
  HigherHurewicz.CubeGluing.coherentCubeEndpoint S.A S.B S.face S.A_const p

theorem normalizedCube_homotopic (p : GenLoop (Fin (l + 2)) X x) :
    GenLoop.Homotopic (S.normalizedCube p) p :=
  ⟨(HigherHurewicz.CubeGluing.coherentCubeHomotopy S.A S.B S.face S.A_const S.B_zero p).symm⟩

theorem normalizedCube_internalBased (p : GenLoop (Fin (l + 2)) X x) :
    HigherHurewicz.NativeSubdivision.NativeCubeInternalBased (S.normalizedCube p) :=
  fun u i j hij hu => HigherHurewicz.coherentCubeEndpoint_internalBased S.A S.B S.face
    S.A_const S.A_end p u i j hij hu

theorem normalizedCube_simplex (p : GenLoop (Fin (l + 2)) X x) (e : Equiv.Perm (Fin (l + 2))) :
    HigherHurewicz.NativeSubdivision.nativeBasedCubeSimplex (S.normalizedCube p)
        (S.normalizedCube_internalBased p) e =
      S.normalized (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)) := by
  apply Subtype.ext
  exact HigherHurewicz.CubeGluing.coherentCubeEndpoint_cell S.A S.B S.face S.A_const p e

end Stage

/-- The signed sum of the simplices of the standard cube subdivision. -/
def cubeSum {x : X} {n : ℕ} (p : GenLoop (Fin n) X x) : FirstHurewicz.Chains X n :=
  ∑ e : Equiv.Perm (Fin n), HigherHurewicz.CubeTriangulation.cubeOrientation e •
    FirstHurewicz.simplexChain X n (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e))

theorem Stage.classOp_cubeSum {x : X} {l : ℕ} (S : Stage X x (l + 1))
    (p : GenLoop (Fin (l + 2)) X x) :
    S.classOp (cubeSum p) = Additive.ofMul (⟦p⟧ : HomotopyGroup.Pi (l + 2) X x) := by
  rw [cubeSum, map_sum]
  simp_rw [map_zsmul, Stage.classOp_simplex]
  calc
    _ = Additive.ofMul (⟦S.normalizedCube p⟧ : HomotopyGroup.Pi (l + 2) X x) := by
      simpa only [S.normalizedCube_simplex] using
        (HigherHurewicz.NativeSubdivision.nativeCubeSubdivision_class (S.normalizedCube p)
            (S.normalizedCube_internalBased p)).symm
    _ = _ := congrArg Additive.ofMul (Quotient.sound (S.normalizedCube_homotopic p))

theorem cubeSum_face_zero {x : X} {l : ℕ} (p : GenLoop (Fin (l + 2)) X x)
    (e : Equiv.Perm (Fin (l + 2))) :
    (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)).comp
        (FirstHurewicz.simplexFace (l + 1) 0) =
      ContinuousMap.const (FirstHurewicz.Simplex (l + 1)) x := by
  ext s
  exact GenLoop.boundary p _
    (HigherHurewicz.CubeTriangulation.cubeSimplex_face_zero_boundary e s)

theorem cubeSum_face_last {x : X} {l : ℕ} (p : GenLoop (Fin (l + 2)) X x)
    (e : Equiv.Perm (Fin (l + 2))) :
    (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)).comp
        (FirstHurewicz.simplexFace (l + 1) (Fin.last (l + 2))) =
      ContinuousMap.const (FirstHurewicz.Simplex (l + 1)) x := by
  ext s
  exact GenLoop.boundary p _
    (HigherHurewicz.CubeTriangulation.cubeSimplex_face_last_boundary e s)

theorem cubeSum_inner_sum_eq_zero {x : X} {l : ℕ} (p : GenLoop (Fin (l + 2)) X x)
    (i : Fin (l + 3)) :
    ∑ e : Equiv.Perm (Fin (l + 2)), HigherHurewicz.CubeTriangulation.cubeOrientation e •
      FirstHurewicz.simplexChain X (l + 1)
        ((p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)).comp
          (FirstHurewicz.simplexFace (l + 1) i)) = 0 := by
  have h01 : (0 : Fin (l + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  induction i using Fin.cases with
  | zero =>
    simp_rw [cubeSum_face_zero]
    exact FourthHurewicz.CubeSubdivision.signed_sum_eq_zero_of_swap_invariant 0 1 h01 _
      (fun _ => rfl)
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      simp_rw [Fin.succ_last, cubeSum_face_last]
      exact FourthHurewicz.CubeSubdivision.signed_sum_eq_zero_of_swap_invariant 0 1 h01 _
        (fun _ => rfl)
    | cast k =>
      rw [Fin.succ_castSucc]
      apply FourthHurewicz.CubeSubdivision.signed_sum_eq_zero_of_swap_invariant k.castSucc k.succ
        (Fin.castSucc_lt_succ (i := k)).ne
      intro e
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
        ← HigherHurewicz.CubeTriangulation.cubeSimplex_face_swap e k]

theorem cubeSum_boundary {x : X} {l : ℕ} (p : GenLoop (Fin (l + 2)) X x) :
    ((FirstHurewicz.singularComplex X).d (l + 2) (l + 1)).hom (cubeSum p) = 0 := by
  rw [cubeSum, map_sum]
  simp_rw [map_zsmul, FirstHurewicz.boundary_simplex X (l + 1)]
  have hdist : ∀ e : Equiv.Perm (Fin (l + 2)),
      HigherHurewicz.CubeTriangulation.cubeOrientation e •
          ∑ i : Fin (l + 3), (-1 : ℤ) ^ (i : ℕ) •
            FirstHurewicz.simplexChain X (l + 1)
              ((p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)).comp
                (FirstHurewicz.simplexFace (l + 1) i)) =
        ∑ i : Fin (l + 3), HigherHurewicz.CubeTriangulation.cubeOrientation e •
          ((-1 : ℤ) ^ (i : ℕ) •
            FirstHurewicz.simplexChain X (l + 1)
              ((p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)).comp
                (FirstHurewicz.simplexFace (l + 1) i))) := fun e => (Finset.sum_zsmul ..).symm
  rw [Finset.sum_congr rfl (fun e _ => hdist e), Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = (-1 : ℤ) ^ (i : ℕ) • ∑ e : Equiv.Perm (Fin (l + 2)),
          HigherHurewicz.CubeTriangulation.cubeOrientation e •
            FirstHurewicz.simplexChain X (l + 1)
              ((p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)).comp
                (FirstHurewicz.simplexFace (l + 1) i)) := by
      rw [← Finset.sum_zsmul]
      apply Finset.sum_congr rfl
      intro e _
      exact zsmul_comm _ _ _
    _ = 0 := by rw [cubeSum_inner_sum_eq_zero, zsmul_zero]

/-- The cube cycle of a based loop. -/
def cubeCycle {x : X} {l : ℕ} (p : GenLoop (Fin (l + 2)) X x) :
    SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (l + 2) :=
  SingularMayerVietoris.ModuleHomology.mkCycle _ (l + 2) (cubeSum p) (cubeSum_boundary p)

/-- Postcomposition of a based loop. -/
@[expose] public def mapLoop {Y : Type} [TopologicalSpace Y] {N : Type} {x : X} (g : C(X, Y))
    (p : GenLoop N X x) : GenLoop N Y (g x) :=
  ⟨g.comp p.val, fun u hu => by
    change g (p u) = g x
    rw [GenLoop.boundary p u hu]⟩

theorem cubeSum_mapLoop {Y : Type} [TopologicalSpace Y] {x : X} {n : ℕ} (g : C(X, Y))
    (p : GenLoop (Fin n) X x) :
    FirstHurewicz.inducedChain g n (cubeSum p) = cubeSum (mapLoop g p) := by
  rw [cubeSum, cubeSum, map_sum]
  simp_rw [map_zsmul, FirstHurewicz.inducedChain_simplex]
  rfl

theorem cubeCycle_class_mapLoop {Y : Type} [TopologicalSpace Y] {x : X} {l : ℕ} (g : C(X, Y))
    (p : GenLoop (Fin (l + 2)) X x) :
    SingularMayerVietoris.singularHomologyMap g (l + 2)
        (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X)
          (l + 2) (cubeCycle p)) =
      SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex Y)
          (l + 2) (cubeCycle (mapLoop g p)) := by
  change
    (HomologicalComplex.homologyMap (FirstHurewicz.singularChainMap g) (l + 2)).hom
        (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X)
          (l + 2) (cubeCycle p)) = _
  rw [SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  rw [SingularMayerVietoris.ModuleHomology.mapCycles_val]
  exact cubeSum_mapLoop g p

/-- Injectivity of the Hurewicz map, in the form needed for spheres: a loop which factors
through a map killing `H_(l+2)` is trivial in `π_(l+2)` of an `(l+1)`-connected target. -/
public theorem mapLoop_trivial_of_homology_zero {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {x : X} {l : ℕ} (g : C(X, Y)) (p : GenLoop (Fin (l + 2)) X x)
    (hπ : ∀ i, 1 ≤ i → i ≤ l + 1 → Subsingleton (HomotopyGroup.Pi i Y (g x)))
    (hg : SingularMayerVietoris.singularHomologyMap g (l + 2) = 0) :
    (⟦mapLoop g p⟧ : HomotopyGroup.Pi (l + 2) Y (g x)) =
      (1 : HomotopyGroup.Pi (l + 2) Y (g x)) := by
  let S : Stage Y (g x) (l + 1) := stage (g x) (l + 1) hπ (l + 1) le_rfl
  have h := S.hurewiczInverse_cycleClass (cubeCycle (mapLoop g p))
  rw [← cubeCycle_class_mapLoop, hg, LinearMap.zero_apply, map_zero] at h
  have h2 := S.classOp_cubeSum (mapLoop g p)
  change S.classOp (cubeSum (mapLoop g p)) = _ at h2
  have h3 : S.classOp (cubeSum (mapLoop g p)) = 0 := h.symm
  rw [h3] at h2
  exact Additive.ofMul.injective
    (h2.symm.trans (ofMul_one (α := HomotopyGroup.Pi (l + 2) Y (g x))).symm)

end Submission.Obl.hs304_odd_sphere_telescope_groups.HurewiczInverse
