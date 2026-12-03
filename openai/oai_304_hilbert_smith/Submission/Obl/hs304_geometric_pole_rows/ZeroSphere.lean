import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304SemialgebraicWitt.Restricted
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolyhedralSets

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_geometric_pole_rows

open Set Topology TopologicalSpace CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image

noncomputable section

local instance zeroSphereDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

abbrev ZeroSphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)

def zeroSphereNorth : ZeroSphere := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem zeroSphere_cases (x : ZeroSphere) :
    x = zeroSphereNorth ∨ x = -zeroSphereNorth := by
  have he : x.val = EuclideanSpace.single 0 (x.val 0) := by
    ext i
    fin_cases i
    simp
  have hn : |x.val 0| = 1 := by
    have h : ‖x.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    rw [he] at h
    simpa using h
  rcases (abs_eq (zero_le_one' ℝ)).mp hn with h | h
  · left
    apply Subtype.ext
    rw [he, h]
    rfl
  · right
    apply Subtype.ext
    rw [he, h]
    ext i
    fin_cases i
    simp [zeroSphereNorth]

local instance zeroSphereFinite : Finite ZeroSphere := by
  apply Finite.of_surjective (fun b : Bool => if b then zeroSphereNorth else -zeroSphereNorth)
  intro x
  rcases zeroSphere_cases x with h | h
  · exact ⟨true, by simpa using h.symm⟩
  · exact ⟨false, by simpa using h.symm⟩

local instance zeroSphereDiscrete : DiscreteTopology ZeroSphere := inferInstance

/-- Every continuous map to the two-point sphere is constant on each face. -/
theorem zeroSphere_constant_on_face {N : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (f : C(↥K.space, ZeroSphere)) (s : Finset (Fin N → ℝ)) (hs : s ∈ K.faces)
    (x y : ↥K.space) (hx : x.val ∈ convexHull ℝ (s : Set (Fin N → ℝ)))
    (hy : y.val ∈ convexHull ℝ (s : Set (Fin N → ℝ))) : f x = f y := by
  let i : C(↥(convexHull ℝ (s : Set (Fin N → ℝ))), ↥K.space) :=
    ⟨fun z => ⟨z.val, K.convexHull_subset_space hs z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  haveI : PreconnectedSpace ↥(convexHull ℝ (s : Set (Fin N → ℝ))) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_convexHull ℝ _).isPreconnected
  exact PreconnectedSpace.constant inferInstance (f.continuous.comp i.continuous)
    (x := ⟨x.val, hx⟩) (y := ⟨y.val, hy⟩)

/-- A continuous map from a finite polyhedron to the zero-sphere has a
Boolean-polynomial graph, since it is constant on every simplex. -/
theorem zeroSphere_graph_polynomial {N : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, ZeroSphere)) :
    PolynomialSet (Fin N ⊕ Fin 1) (sphereGraph K f) := by
  classical
  let c (s : Finset (Fin N → ℝ)) : ZeroSphere :=
    if h : ∃ x : ↥K.space, x.val ∈ convexHull ℝ (s : Set (Fin N → ℝ)) then
      f h.choose else zeroSphereNorth
  have hc (s : Finset (Fin N → ℝ)) (hs : s ∈ K.faces) (x : ↥K.space)
      (hx : x.val ∈ convexHull ℝ (s : Set (Fin N → ℝ))) : f x = c s := by
    have h : ∃ x : ↥K.space, x.val ∈ convexHull ℝ (s : Set (Fin N → ℝ)) := ⟨x, hx⟩
    dsimp only [c]
    rw [dite_eq_left h]
    exact zeroSphere_constant_on_face K f s hs x h.choose hx h.choose_spec
  let piece (s : Finset (Fin N → ℝ)) : Set ((Fin N ⊕ Fin 1) → ℝ) :=
    {z | (fun i => z (Sum.inl i)) ∈ convexHull ℝ (s : Set (Fin N → ℝ))} ∩
      {z | ∀ i, z (Sum.inr i) = (c s).val i}
  have hp : ∀ s ∈ hK.toFinset, PolynomialSet (Fin N ⊕ Fin 1) (piece s) := by
    intro s hs
    apply PolynomialSet.inter
    · exact PolynomialSets.coordinate_preimage Sum.inl
        (polynomialSet_convexHull s (K.indep (hK.mem_toFinset.mp hs)))
    · exact PolynomialSets.all
        (fun i : Fin 1 => {z | z (Sum.inr i) = (c s).val i}) (fun i => by
          simpa only [MvPolynomial.eval_X, MvPolynomial.eval_C] using
            PolynomialSets.equal (MvPolynomial.X (Sum.inr i)) (MvPolynomial.C ((c s).val i)))
  have hg : sphereGraph K f = ⋃ s ∈ hK.toFinset, piece s := by
    ext z
    constructor
    · rintro ⟨x, hx, hf⟩
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp x.property
      refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hK.mem_toFinset.mpr hs, ?_⟩⟩
      constructor
      · change (fun i => z (Sum.inl i)) ∈ convexHull ℝ (s : Set (Fin N → ℝ))
        rwa [show (fun i => z (Sum.inl i)) = x.val from funext hx]
      · intro i
        exact (hf i).trans (congrArg (fun y : ZeroSphere => y.val i) (hc s hs x hxs))
    · intro hz
      obtain ⟨s, hz⟩ := mem_iUnion.mp hz
      obtain ⟨hs, hz⟩ := mem_iUnion.mp hz
      have hface : s ∈ K.faces := hK.mem_toFinset.mp hs
      let x : ↥K.space := ⟨fun i => z (Sum.inl i), K.convexHull_subset_space hface hz.1⟩
      refine ⟨x, fun _ => rfl, ?_⟩
      intro i
      exact (hz.2 i).trans
        (congrArg (fun y : ZeroSphere => y.val i) (hc s hface x hz.1).symm)
  rw [hg]
  exact PolynomialSets.finite_iUnion hK.toFinset piece hp

/-- The semialgebraic and continuous zero-sphere categories have exactly the
same objects, before applying any translated duality or Witt group. -/
theorem zeroSphere_objects_eq :
    semialgebraicObjects 0 = testObjects (TestSpace.sphere 0).top := by
  apply le_antisymm (Submission.Lib.HS304SemialgebraicWitt.semialgebraicObjects_le 0)
  change (generators (TestSpace.sphere 0).top).triangEnvelope ≤
    (semialgebraicGenerators 0).triangEnvelope
  apply ObjectProperty.monotone_triangEnvelope
  intro A hA
  rcases hA with hA | ⟨N, K, hK, f, e⟩
  · exact Or.inl hA
  · exact Or.inr ⟨N, K, hK, f, zeroSphere_graph_polynomial K hK f, e⟩

end
end Submission.Obl.hs304_geometric_pole_rows
