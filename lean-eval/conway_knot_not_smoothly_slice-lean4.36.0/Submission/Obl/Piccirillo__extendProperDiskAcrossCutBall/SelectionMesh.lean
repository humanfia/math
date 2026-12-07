-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/SelectionMesh.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/SelectionMesh.lean.
import Submission.Lib.PolyhedralRegions
import Submission.Obl.Piccirillo__parametrizePlanarMultisection.Puncture

open Set Filter Topology Geometry Function LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- The coordinate differences of the competing affine maps separate their
distinct values on each open arrangement cell. -/
theorem selection_planes (F : Finset (R3 →ᵃ[ℝ] R3)) :
    ∃ C : Finset (R3 →ᵃ[ℝ] ℝ), ∀ (A : Arrangement), C ⊆ A.forms →
      ∀ (x y : R3), y ∈ Cc A x → ∀ L ∈ F, ∀ M ∈ F, L y = M y ↔ L x = M x := by
  classical
  let φ (i : F × F × Fin 3) := (EuclideanSpace.proj i.2.2).toLinearMap.toAffineMap.comp
    (i.1.val - i.2.1.val)
  refine ⟨Finset.univ.image φ,?_⟩
  intro A hA x y hy L hL M hM
  have ev {z u : R3} (hu : u ∈ Cc A z) (hz : L z = M z) : L u = M u := by
    apply PiLp.ext
    intro j
    let i : F × F × Fin 3 := (⟨L,hL⟩,⟨M,hM⟩,j)
    have mem := hA (Finset.mem_image_of_mem φ (Finset.mem_univ i))
    have val (w : R3) : φ i w = L w j - M w j := rfl
    have z0 : φ i z = 0 := by rw [val,hz,sub_self]
    have hu₁ := (hu _ mem).mpr z0.ge
    have hu₂ := neg_apply_nonneg.mp ((hu _ (A.neg_mem mem)).mpr (neg_apply_nonneg.mpr z0.le))
    exact sub_eq_zero.mp ((val u).symm.trans (le_antisymm hu₂ hu₁))
  exact ⟨ev (fun ψ hψ => (hy ψ hψ).symm),ev hy⟩

/-- Each marked sign cell carries one affine formula throughout its closure. -/
theorem formula_on_selection_cell {S : Set R3} (cmp : IsClosed S) (f : R3 → R3)
    (cont : ContinuousOn f S) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hF : ∀ x ∈ S, ∃ L ∈ F, f x = L x) (A : Arrangement) (hS : IsUnionOfCells A S)
    (ties : ∀ x y, y ∈ Cc A x → ∀ L ∈ F, ∀ M ∈ F, L y = M y ↔ L x = M x)
    (x : R3) (hx : x ∈ S) : ∃ L ∈ F, EqOn f L (Dc A x) := by
  classical
  let V := F.image (fun L => L x)
  have pre (d : V) : ∃ L ∈ F, L x = d.val := Finset.mem_image.mp d.2
  choose g hg val using pre
  have sep (y : R3) (hy : y ∈ Cc A x) : Injective (fun i : V => g i y) := by
    intro i j eq
    exact Subtype.ext ((val i).symm.trans (((ties x y hy _ (hg i) _ (hg j)).mp eq).trans (val j)))
  have inside : Cc A x ⊆ S := (Cc_subset_Dc x).trans (hS x hx)
  have hit (y : R3) (hy : y ∈ Cc A x) : f y ∈ range (fun i : V => g i y) := by
    obtain ⟨L,hL,eq⟩ := hF y (inside hy)
    let j : V := ⟨L x,Finset.mem_image_of_mem _ hL⟩
    exact ⟨j,((ties x y hy _ (hg j) _ hL).mpr (val j)).trans eq.symm⟩
  obtain ⟨i,hi⟩ := Piccirillo__parametrizePlanarMultisection.connected_selection
    ((convex_open_cell A x).isConnected ⟨x,self_mem_Cc _⟩) (cont.mono inside)
    (fun j : V => (g j : R3 → R3)) (fun j => (g j).continuous_of_finiteDimensional.continuousOn) sep hit
  let Z := {y | y ∈ S ∧ f y = g i y}
  have closedZ : IsClosed Z := cmp.isClosed_eq cont (g i).continuous_of_finiteDimensional.continuousOn
  have sub : Cc A x ⊆ Z := fun y hy => ⟨inside hy,hi hy⟩
  exact ⟨g i,hg i,fun y hy => (closure_minimal sub closedZ (closed_cell_subset_closure A x hy)).2⟩

theorem vertex_of_point_cell {A : Arrangement} {S : Set R3} {p : R3}
    (hp : p ∈ S) (point : IsUnionOfCells A {p}) : p ∈ (complex A S).vertices := by
  classical
  have hp' : rep A p = p := point p rfl (Cc_subset_Dc p (rep_mem_Cc p))
  apply SimplicialComplex.mem_vertices.mpr
  refine ⟨Finset.singleton_nonempty _,⟨?_,?_⟩,p,hp,?_⟩
  · simpa using (hp' ▸ rep_mem_B (T := A) p)
  · intro x hx y hy
    obtain rfl := Finset.mem_singleton.mp hx
    obtain rfl := Finset.mem_singleton.mp hy
    exact Or.inl (self_mem_Dc _)
  · simpa using self_mem_Dc (T := A) p

/-- On a compact polyhedral set of any dimension a continuous finite
selection becomes affine on every simplex of a mesh with a marked vertex. -/
theorem mesh_for_selection {S : Set R3} (cmp : IsCompact S) (cuts : HasCutPlanes S)
    {p : R3} (hp : p ∈ S) (f : R3 → R3) (cont : ContinuousOn f S)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (hF : ∀ x ∈ S, ∃ L ∈ F, f x = L x) :
    ∃ K : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = S ∧ p ∈ K.vertices ∧
      ∀ s ∈ K.faces, ∃ L ∈ F, EqOn f L (convexHull ℝ (s : Set R3)) := by
  classical
  obtain ⟨C,hC⟩ := selection_planes F
  obtain ⟨U,hU⟩ := cuts
  have point : HasCutPlanes ({p} : Set R3) := by simpa using cuts_convexHull ({p} : Finset R3)
  obtain ⟨V,hV⟩ := point
  let A := ofForms (C ∪ (U ∪ V))
  have ties := hC A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have hS := hU A (fun _ h => mem_ofForms (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
  have hP := hV A (fun _ h => mem_ofForms (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
  let K := complex A S
  have vtx := vertex_of_point_cell hp hP
  refine ⟨K,faces_finite _ _,space_eq_of_cells cmp.isBounded hS,vtx,?_⟩
  intro s hs
  obtain ⟨x,hx,bounds⟩ := hull_subset_cell_of_face hs
  obtain ⟨L,hL,eq⟩ := formula_on_selection_cell cmp.isClosed f cont F hF A hS ties x hx
  exact ⟨L,hL,eq.mono bounds⟩

/-- The image of any such polyhedral set has finite affine cuts, including
when the domain is a two-dimensional disk or its rim. -/
theorem cuts_of_finite_selection_image {S : Set R3} (cmp : IsCompact S) (cut : HasCutPlanes S)
    (f : R3 → R3) (cont : ContinuousOn f S) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hF : ∀ x ∈ S, ∃ L ∈ F, f x = L x) : HasCutPlanes (f '' S) := by
  rcases S.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · rw [empty,image_empty]
    simpa using cuts_convexHull (∅ : Finset R3)
  obtain ⟨K,hK,space,_,aff⟩ := mesh_for_selection cmp cut hp f cont F hF
  rw [← space]
  exact cuts_complex_image K hK f (fun s hs => let ⟨L,_,eq⟩ := aff s hs; ⟨L,eq⟩)

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
