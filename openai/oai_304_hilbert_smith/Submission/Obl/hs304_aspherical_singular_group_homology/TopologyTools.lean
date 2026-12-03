module

public import Mathlib
public import Submission.Obl.hs304_polyhedral_primary_obstruction.SimplexQuotient
import all LeanPool.HopfProblem.Recognition.Degree3
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz

/-! Public wrappers for sphere filling and compatible-face gluing, using
the pinned lean-pool geometry through imports. Statements use Mathlib types. -/

public section

noncomputable section

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory Convexity Set Metric Topology Mathoverflow1973
open scoped unitInterval

abbrev SimplexBoundary (n : ℕ) :=
  Submission.Obl.hs304_polyhedral_primary_obstruction.simplexBoundary n

/-- The affine inclusion of a codimension-one face of a standard simplex. -/
abbrev simplexFaceMap (n : ℕ) (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom

theorem simplexFaceMap_mem_boundary (n : ℕ) (i : Fin (n + 2))
    (s : StdSimplex ℝ (Fin (n + 1))) : simplexFaceMap n i s ∈ SimplexBoundary (n + 1) := by
  refine ⟨i, ?_⟩
  change (StdSimplex.map i.succAbove s).weights i = 0
  rw [StdSimplex.weights_map]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j, hj⟩
  exact Fin.succAbove_ne i j hj

/-- Face compatibility in the usual simplicial identity form. -/
def SimplexFacesCompatible {X : Type} [TopologicalSpace X] (n : ℕ)
    (τ : Fin (n + 3) → C(StdSimplex ℝ (Fin (n + 2)), X)) : Prop :=
  ∀ i j : Fin (n + 2), i ≤ j →
    (τ j.succ).comp (simplexFaceMap n i) = (τ i.castSucc).comp (simplexFaceMap n j)

private theorem ofSimplex_face (n : ℕ) (i : Fin (n + 2))
    (s : FirstHurewicz.Simplex n) :
    FirstHurewicz.ofSimplex (n + 1) (FirstHurewicz.simplexFace n i s) =
      simplexFaceMap n i (FirstHurewicz.ofSimplex n s) := by
  have h : FirstHurewicz.toSimplex (n + 1)
      (FirstHurewicz.ofSimplex (n + 1) (FirstHurewicz.simplexFace n i s)) =
      FirstHurewicz.toSimplex (n + 1) (simplexFaceMap n i (FirstHurewicz.ofSimplex n s)) := by
    rw [FirstHurewicz.toSimplex_ofSimplex]
    change FirstHurewicz.simplexFace n i s =
      FirstHurewicz.toSimplex (n + 1) (StdSimplex.map i.succAbove (FirstHurewicz.ofSimplex n s))
    rw [FirstHurewicz.toSimplex_map,
      FirstHurewicz.toSimplex_ofSimplex]
    rfl
  simpa only [FirstHurewicz.ofSimplex_toSimplex] using
    congrArg (FirstHurewicz.ofSimplex (n + 1)) h

private theorem toSimplex_faceMap (n : ℕ) (i : Fin (n + 2)) :
    (FirstHurewicz.toSimplex (n + 1)).comp (simplexFaceMap n i) =
      (FirstHurewicz.simplexFace n i).comp (FirstHurewicz.toSimplex n) := by
  apply ContinuousMap.ext
  intro s
  exact FirstHurewicz.toSimplex_map _ _

private def toCoordinateBoundary (n : ℕ) :
    C(SimplexBoundary n, SecondHurewicz.SimplyConnected.SimplexBoundary n) where
  toFun s := ⟨FirstHurewicz.toSimplex n s.val, s.2⟩
  continuous_toFun := ((FirstHurewicz.toSimplex n).continuous.comp
    continuous_subtype_val).subtype_mk _

/-- Compatible continuous face maps glue on the topological simplex boundary. -/
theorem exists_simplexBoundary_gluing {X : Type} [TopologicalSpace X]
    (n : ℕ) (τ : Fin (n + 3) → C(StdSimplex ℝ (Fin (n + 2)), X))
    (hτ : SimplexFacesCompatible n τ) :
    ∃ f : C(SimplexBoundary (n + 2), X),
      ∀ (i : Fin (n + 3)) (s : StdSimplex ℝ (Fin (n + 2))),
        f ⟨simplexFaceMap (n + 1) i s, simplexFaceMap_mem_boundary (n + 1) i s⟩ = τ i s := by
  let F (i : Fin (n + 3)) : C(unitInterval × FirstHurewicz.Simplex (n + 1), X) :=
    (τ i).comp ((FirstHurewicz.ofSimplex (n + 1)).comp ContinuousMap.snd)
  have hF : SecondHurewicz.SimplyConnected.CofaceCompatible F := by
    intro i j hij r u
    change τ j.succ (FirstHurewicz.ofSimplex (n + 1) (FirstHurewicz.simplexFace n i u)) =
      τ i.castSucc (FirstHurewicz.ofSimplex (n + 1) (FirstHurewicz.simplexFace n j u))
    rw [ofSimplex_face, ofSimplex_face]
    exact ContinuousMap.congr_fun (hτ i j hij) (FirstHurewicz.ofSimplex n u)
  let g := SecondHurewicz.SimplyConnected.glueFaceHomotopies F
    (SecondHurewicz.SimplyConnected.faceCompatible_of_cofaceCompatible F hF)
  refine ⟨g.comp ((ContinuousMap.const _ 0).prodMk (toCoordinateBoundary (n + 2))),
    fun i s => ?_⟩
  change g (0, toCoordinateBoundary (n + 2)
    ⟨simplexFaceMap (n + 1) i s, simplexFaceMap_mem_boundary (n + 1) i s⟩) = τ i s
  have he : toCoordinateBoundary (n + 2)
      ⟨simplexFaceMap (n + 1) i s, simplexFaceMap_mem_boundary (n + 1) i s⟩ =
      SecondHurewicz.SimplyConnected.simplexFaceBoundary (n + 1) i
        (FirstHurewicz.toSimplex (n + 1) s) := by
    apply Subtype.ext
    exact FirstHurewicz.toSimplex_map _ _
  rw [he, SecondHurewicz.SimplyConnected.glueFaceHomotopies_face]
  change τ i (FirstHurewicz.ofSimplex (n + 1) (FirstHurewicz.toSimplex (n + 1) s)) = τ i s
  rw [FirstHurewicz.ofSimplex_toSimplex]

/-- Vanishing of `π_n` fills maps from a unit `n`-sphere. -/
theorem exists_ball_extension {X : Type} [TopologicalSpace X]
    (n : ℕ) (hn : 0 < n) (hπ : ∀ y : X, Subsingleton (HomotopyGroup.Pi n X y))
    (f : C(sphere (0 : Fin (n + 1) → ℝ) 1, X)) :
    ∃ F : C(closedBall (0 : Fin (n + 1) → ℝ) 1, X),
      ∀ z : sphere (0 : Fin (n + 1) → ℝ) 1,
        F ⟨z.val, sphere_subset_closedBall z.2⟩ = f z := by
  classical
  obtain ⟨L⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show Module.finrank ℝ (Fin (n + 1) → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) by simp)
  let e := Degree.UnitSphereEquiv.homeomorph L
  let u : C(Degree.SphereCube.Sphere n, X) := f.comp (e.symm : C(_, _))
  let c := u (Degree.SphereCube.point n)
  letI := hπ c
  obtain ⟨H⟩ := Degree.SphereCube.homotopicRel_const_of_subsingleton hn u
  let G : C(unitInterval × Degree.DiskCylinder.Sphere (E := Fin (n + 1) → ℝ), X) :=
    ⟨fun z => H (unitInterval.symm z.1, e z.2), by fun_prop⟩
  have hG (s : Degree.DiskCylinder.Sphere (E := Fin (n + 1) → ℝ)) : G (0, s) = c := by
    change H (unitInterval.symm 0, e s) = u (Degree.SphereCube.point n)
    simpa only [unitInterval.symm_zero, ContinuousMap.const_apply] using H.apply_one (e s)
  let w := Degree.DiskCone.extension (e.symm (Degree.SphereCube.point n)) G c hG
  refine ⟨w, fun s => ?_⟩
  change w (Degree.DiskCylinder.boundaryToDisk s) = f s
  rw [Degree.DiskCone.extension_boundary]
  change H (unitInterval.symm 1, e s) = f s
  rw [unitInterval.symm_one, H.apply_zero]
  change f (e.symm (e s)) = f s
  rw [e.symm_apply_apply]

/-- A path, viewed as a singular one-simplex. -/
def pathSimplexMap {X : Type} [TopologicalSpace X] {a b : X} (p : Path a b) :
    C(StdSimplex ℝ (Fin 2), X) :=
  p.toContinuousMap.comp (StdSimplex.homeomorphI : C(_, _))

private theorem native_pathSimplexMap {X : Type} [TopologicalSpace X] {a b : X}
    (p : Path a b) :
    (FirstHurewicz.pathSimplex p).comp (FirstHurewicz.toSimplex 1) = pathSimplexMap p := by
  ext s
  change p (SimplexSet.homeomorphUnitInterval (FirstHurewicz.toSimplex 1 s)) =
    p (StdSimplex.homeomorphI s)
  congr 1
  apply Subtype.ext
  simp only [SimplexSet.homeomorphUnitInterval, FirstHurewicz.toSimplex,
    StdSimplex.homeomorphI_apply_coe]
  rfl

private def pathSimplexHomotopy {X : Type} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (H : p.Homotopy q) :
    C(unitInterval × FirstHurewicz.Simplex 1, X) :=
  H.toHomotopy.toContinuousMap.comp
    (ContinuousMap.fst.prodMk
      ((SimplexSet.homeomorphUnitInterval : C(_, _)).comp ContinuousMap.snd))

private theorem pathSimplexHomotopy_zero {X : Type} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (H : p.Homotopy q) (s : FirstHurewicz.Simplex 1) :
    pathSimplexHomotopy H (0, s) = FirstHurewicz.pathSimplex p s :=
  H.apply_zero _

private theorem pathSimplexHomotopy_one {X : Type} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (H : p.Homotopy q) (s : FirstHurewicz.Simplex 1) :
    pathSimplexHomotopy H (1, s) = FirstHurewicz.pathSimplex q s :=
  H.apply_one _

private theorem pathSimplexHomotopy_vertex_zero {X : Type} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (H : p.Homotopy q) (t : unitInterval) :
    pathSimplexHomotopy H (t, SimplexSet.vertex (S := ℝ) (0 : Fin 2)) = a := by
  change H (t, SimplexSet.homeomorphUnitInterval (SimplexSet.vertex (S := ℝ) (0 : Fin 2))) = a
  rw [SimplexSet.homeomorphUnitInterval_zero]
  exact H.source t

private theorem pathSimplexHomotopy_vertex_one {X : Type} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (H : p.Homotopy q) (t : unitInterval) :
    pathSimplexHomotopy H (t, SimplexSet.vertex (S := ℝ) (1 : Fin 2)) = b := by
  change H (t, SimplexSet.homeomorphUnitInterval (SimplexSet.vertex (S := ℝ) (1 : Fin 2))) = b
  rw [SimplexSet.homeomorphUnitInterval_one]
  exact H.target t

private theorem exists_coordinate_triangle {X : Type} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (r : Path a c) (H : (p.trans q).Homotopy r) :
    ∃ S : C(FirstHurewicz.Simplex 2, X),
      S.comp (FirstHurewicz.simplexFace 1 0) = FirstHurewicz.pathSimplex q ∧
      S.comp (FirstHurewicz.simplexFace 1 1) = FirstHurewicz.pathSimplex r ∧
      S.comp (FirstHurewicz.simplexFace 1 2) = FirstHurewicz.pathSimplex p := by
  let F : Fin 3 → C(unitInterval × FirstHurewicz.Simplex 1, X) :=
    ![(FirstHurewicz.pathSimplex q).comp ContinuousMap.snd,
      pathSimplexHomotopy H, (FirstHurewicz.pathSimplex p).comp ContinuousMap.snd]
  have hFco : SecondHurewicz.SimplyConnected.CofaceCompatible F := by
    intro i j hij t u
    fin_cases i <;> fin_cases j
    · change pathSimplexHomotopy H (t, FirstHurewicz.simplexFace 0 0 u) =
        FirstHurewicz.pathSimplex q (FirstHurewicz.simplexFace 0 0 u)
      rw [FirstHurewicz.simplexFace_zero_zero, pathSimplexHomotopy_vertex_one,
        FirstHurewicz.pathSimplex_vertex_one]
    · change FirstHurewicz.pathSimplex p (FirstHurewicz.simplexFace 0 0 u) =
        FirstHurewicz.pathSimplex q (FirstHurewicz.simplexFace 0 1 u)
      rw [FirstHurewicz.simplexFace_zero_zero, FirstHurewicz.simplexFace_zero_one,
        FirstHurewicz.pathSimplex_vertex_one, FirstHurewicz.pathSimplex_vertex_zero]
    · norm_num at hij
    · change FirstHurewicz.pathSimplex p (FirstHurewicz.simplexFace 0 1 u) =
        pathSimplexHomotopy H (t, FirstHurewicz.simplexFace 0 1 u)
      rw [FirstHurewicz.simplexFace_zero_one, pathSimplexHomotopy_vertex_zero,
        FirstHurewicz.pathSimplex_vertex_zero]
  have hF := SecondHurewicz.SimplyConnected.faceCompatible_of_cofaceCompatible F hFco
  have hFzero (i : Fin 3) (s : FirstHurewicz.Simplex 1) :
      F i (0, s) = FirstHurewicz.concatSimplex p q (FirstHurewicz.simplexFace 1 i s) := by
    fin_cases i
    · exact (ContinuousMap.congr_fun (FirstHurewicz.concatSimplex_face_zero p q) s).symm
    · change pathSimplexHomotopy H (0, s) = _
      rw [pathSimplexHomotopy_zero]
      exact (ContinuousMap.congr_fun (FirstHurewicz.concatSimplex_face_one p q) s).symm
    · exact (ContinuousMap.congr_fun (FirstHurewicz.concatSimplex_face_two p q) s).symm
  let G := SecondHurewicz.SimplyConnected.glueFaceHomotopies F hF
  have hGzero (s : SecondHurewicz.SimplyConnected.SimplexBoundary 2) :
      G (0, s) = FirstHurewicz.concatSimplex p q s.val :=
    SecondHurewicz.SimplyConnected.glueFaceHomotopies_zero F hF
      (FirstHurewicz.concatSimplex p q) hFzero s
  let E := SecondHurewicz.SimplyConnected.extendBoundaryHomotopy
    (FirstHurewicz.concatSimplex p q) G hGzero
  have he (i : Fin 3) (s : FirstHurewicz.Simplex 1) :
      E (1, FirstHurewicz.simplexFace 1 i s) = F i (1, s) := by
    change SecondHurewicz.SimplyConnected.extendBoundaryHomotopy _ _ _ _ = _
    rw [SecondHurewicz.SimplyConnected.extendBoundaryHomotopy_face]
    exact SecondHurewicz.SimplyConnected.glueFaceHomotopies_face F hF i 1 s
  refine ⟨SecondHurewicz.SimplyConnected.timeSlice E 1, ?_, ?_, ?_⟩
  · ext s
    exact he 0 s
  · ext s
    exact (he 1 s).trans (pathSimplexHomotopy_one H s)
  · ext s
    exact he 2 s

/-- The triangle filler associated to a relative homotopy from a concatenated
path to its third side. -/
theorem exists_triangle_of_path_homotopy {X : Type} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (r : Path a c) (h : (p.trans q).Homotopic r) :
    ∃ S : C(StdSimplex ℝ (Fin 3), X),
      S.comp (simplexFaceMap 1 0) = pathSimplexMap q ∧
      S.comp (simplexFaceMap 1 1) = pathSimplexMap r ∧
      S.comp (simplexFaceMap 1 2) = pathSimplexMap p := by
  obtain ⟨H⟩ := h
  obtain ⟨S, hS0, hS1, hS2⟩ := exists_coordinate_triangle p q r H
  refine ⟨S.comp (FirstHurewicz.toSimplex 2), ?_, ?_, ?_⟩
  · rw [ContinuousMap.comp_assoc, toSimplex_faceMap, ← ContinuousMap.comp_assoc,
      hS0, native_pathSimplexMap]
  · rw [ContinuousMap.comp_assoc, toSimplex_faceMap, ← ContinuousMap.comp_assoc,
      hS1, native_pathSimplexMap]
  · rw [ContinuousMap.comp_assoc, toSimplex_faceMap, ← ContinuousMap.comp_assoc,
      hS2, native_pathSimplexMap]

end Submission.Obl.hs304_aspherical_singular_group_homology
