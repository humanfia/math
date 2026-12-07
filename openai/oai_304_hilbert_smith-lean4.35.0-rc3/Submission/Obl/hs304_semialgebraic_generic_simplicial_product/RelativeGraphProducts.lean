import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativePolynomialFamilies
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.GraphGeometry
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.SphereTopology

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- The graph with the actual sphere retained as the parameter type. -/
def relativeSphereGraph {d N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (f : C(↥K.space, (TestSpace.sphere d).top)) :
    Set ((TestSpace.sphere d).top × (Fin N → ℝ)) :=
  {z | z.2 ∈ ambientFibre K f z.1}

theorem relativePolynomialSet_sphereGraph {d N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f)) :
    RelativePolynomialSet (fun b : (TestSpace.sphere d).top => fun i => b.val i)
      (relativeSphereGraph K f) := by
  refine ⟨sphereGraph K f, hf, ?_⟩
  ext z
  change z.2 ∈ ambientFibre K f z.1 ↔ Sum.elim z.2 (fun i => z.1.val i) ∈ sphereGraph K f
  rw [ambientFibre_eq_graph_section]
  rfl

theorem isCompact_relativeSphereGraph {d N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere d).top)) : IsCompact (relativeSphereGraph K f) := by
  let : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N K hK)
  have heq : relativeSphereGraph K f = Set.range (fun x : ↥K.space => (f x, x.val)) := by
    ext z
    constructor
    · rintro ⟨x, hx, hf⟩
      exact ⟨x, Prod.ext hf hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl, rfl⟩
  rw [heq]
  exact isCompact_range (f.continuous.prodMk continuous_subtype_val)

/-- The literal relative graph is exactly the original restricted source,
including empty fibres and an empty source. -/
def relativeSphereGraphSourceHomeomorph {d N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (W : TopologicalSpace.Opens (TestSpace.sphere d).top) :
    {x : ↥K.space // f x ∈ W} ≃ₜ
      relativeFamilyUnion (fun _ : Unit => relativeSphereGraph K f) W where
  toFun x := ⟨(⟨f x.val, x.property⟩, x.val.val), ⟨(), x.val, rfl, rfl⟩⟩
  invFun z := ⟨⟨z.val.2, by
    obtain ⟨_, x, hx, _⟩ := z.property
    exact hx ▸ x.property⟩, by
      obtain ⟨_, x, hx, hf⟩ := z.property
      have heq : (⟨z.val.2, by exact hx ▸ x.property⟩ : ↥K.space) = x :=
        Subtype.ext hx.symm
      simpa only [heq, hf] using z.val.1.property⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      obtain ⟨_, x, hx, hf⟩ := z.property
      have heq : (⟨z.val.2, by exact hx ▸ x.property⟩ : ↥K.space) = x :=
        Subtype.ext hx.symm
      change f ⟨z.val.2, _⟩ = z.val.1.val
      rw [heq]
      exact hf
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((f.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_snd.comp continuous_subtype_val).subtype_mk _

/-- The simultaneous closed-family induction target implies the exact frozen
generic simplicial product statement, without a separate fibre triangulation
or local-triviality assumption. -/
theorem simplicial_product_of_generic_compatible_families {d N : ℕ}
    (htri : GenericCompatibleFamilyTriangulation N)
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere d).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f))
    (V : TopologicalSpace.Opens (TestSpace.sphere d).top)
    (hV : (V : Set (TestSpace.sphere d).top).Nonempty) :
    ∃ W : TopologicalSpace.Opens (TestSpace.sphere d).top,
      W ≤ V ∧ (W : Set (TestSpace.sphere d).top).Nonempty ∧
      ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m))
        (e : {x : ↥K.space // f x ∈ W} ≃ₜ (W × realization L)),
        ∀ x, ((e x).1 : (TestSpace.sphere d).top) = f x.val := by
  let : T2Space (TestSpace.sphere d).top :=
    Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 (TestSpace.sphere d)
  let : LocallyConnectedSpace (TestSpace.sphere d).top := by
    change LocallyConnectedSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) _
  let u : (TestSpace.sphere d).top → (Fin (d + 1) → ℝ) := fun b i => b.val i
  have hu : Continuous u := continuous_pi fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  let S : Unit → Set ((TestSpace.sphere d).top × (Fin N → ℝ)) :=
    fun _ => relativeSphereGraph K f
  have hclosed (i : Unit) : IsClosed (S i) := (isCompact_relativeSphereGraph K hK f).isClosed
  have hbound : ∃ C : Set (Fin N → ℝ), IsCompact C ∧ ∀ i z, z ∈ S i → z.2 ∈ C := by
    refine ⟨K.space, Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N K hK, ?_⟩
    rintro i z ⟨x, hx, _⟩
    exact hx ▸ x.property
  obtain ⟨W, hWV, hW, ⟨M⟩⟩ := htri u hu S
    (fun _ => relativePolynomialSet_sphereGraph K f hf) hclosed hbound V hV
  let e := (relativeSphereGraphSourceHomeomorph K f W).trans M.homeomorph
  refine ⟨W, hWV, hW, M.vertices, M.complex, e, ?_⟩
  intro x
  change ((M.homeomorph (relativeSphereGraphSourceHomeomorph K f W x)).1 :
    (TestSpace.sphere d).top) = f x.val
  rw [M.base_preserved]
  rfl

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
