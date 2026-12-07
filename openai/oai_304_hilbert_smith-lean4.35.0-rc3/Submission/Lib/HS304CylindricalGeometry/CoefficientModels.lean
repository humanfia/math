-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304SimplicialFibreGeometry.Reindex

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- The coefficient map needs no finiteness assumption on the ambient label
types. Only the support of each point is finite. -/
theorem map_mem_realization_any {I J : Type} [DecidableEq J] (f : I → J)
    (K : PreAbstractSimplicialComplex I) (L : PreAbstractSimplicialComplex J)
    (hf : ∀ s ∈ K.faces, s.image f ∈ L.faces)
    {x : StdSimplex ℝ I} (hx : x ∈ realization K) :
    x.map f ∈ realization L := by
  classical
  exact (L.isRelLowerSet_faces (hf x.weights.support hx)).2
    (by simpa only [StdSimplex.weights_map] using Finsupp.mapDomain_support)
    (x.map f).support_weights_nonempty

theorem simplex_map_twice_eq {I J : Type} (f : I → J) (g : J → I)
    (x : StdSimplex ℝ I) (h : ∀ i ∈ x.weights.support, g (f i) = i) :
    (x.map f).map g = x := by
  rw [StdSimplex.map_map]
  apply StdSimplex.ext
  rw [StdSimplex.weights_map]
  have heq : Finsupp.mapDomain (fun i => g (f i)) x.weights =
      Finsupp.mapDomain id x.weights := Finsupp.mapDomain_congr h
  exact heq.trans (Finsupp.mapDomain_id)

/-- Labels outside the vertices of a complex can be removed without changing
its realization. -/
def realizationRetractHomeomorph {I J : Type} [DecidableEq I] [DecidableEq J]
    (K : PreAbstractSimplicialComplex I) (f : I → J) (g : J → I)
    (h : ∀ s ∈ K.faces, ∀ i ∈ s, g (f i) = i) :
    realization K ≃ₜ realization (K.map f) where
  toFun x := ⟨x.val.map f, map_mem_realization_any f K (K.map f)
    (fun s hs => ⟨s, hs, rfl⟩) x.property⟩
  invFun y := ⟨y.val.map g, map_mem_realization_any g (K.map f) K (by
    rintro s ⟨t, ht, rfl⟩
    have himage : (t.image f).image g = t := by
      rw [Finset.image_image]
      calc
        t.image (g ∘ f) = t.image id := Finset.image_congr (fun i hi => h t ht i hi)
        _ = t := Finset.image_id
    rwa [himage]) y.property⟩
  left_inv x := Subtype.ext (simplex_map_twice_eq f g x.val
    (h x.val.weights.support x.property))
  right_inv y := by
    apply Subtype.ext
    apply simplex_map_twice_eq g f y.val
    obtain ⟨s, hs, hsy⟩ := y.property
    intro j hj
    rw [← hsy] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [h s hs i hi]
  continuous_toFun := ((StdSimplex.continuous_map ℝ f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((StdSimplex.continuous_map ℝ g).comp continuous_subtype_val).subtype_mk _

/-- Finitely many faces have a realization on some finite numbered vertex set,
even when the original label type is infinite. -/
theorem exists_finite_coefficient_model {I : Type} (K : PreAbstractSimplicialComplex I)
    (hK : K.faces.Finite) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (realization K ≃ₜ realization L) := by
  classical
  by_cases hfaces : K.faces.Nonempty
  · let V : Set I := ⋃ s ∈ K.faces, (s : Set I)
    have hV : V.Finite := hK.biUnion (fun s _ => s.finite_toSet)
    letI : Fintype V := hV.fintype
    haveI : Nonempty V := by
      obtain ⟨s, hs⟩ := hfaces
      obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hs).1
      exact ⟨⟨i, Set.mem_iUnion₂.mpr ⟨s, hs, hi⟩⟩⟩
    let f : I → V := fun i => if hi : i ∈ V then ⟨i, hi⟩ else Classical.choice ‹Nonempty V›
    let g : V → I := Subtype.val
    have hfg : ∀ s ∈ K.faces, ∀ i ∈ s, g (f i) = i := by
      intro s hs i hi
      have hmem : i ∈ V := Set.mem_iUnion₂.mpr ⟨s, hs, hi⟩
      simp [f, g, hmem]
    let e := Fintype.equivFin V
    exact ⟨Fintype.card V, (K.map f).map e,
      ⟨(realizationRetractHomeomorph K f g hfg).trans
        (Submission.Lib.HS304SimplicialFibreGeometry.reindexHomeomorph e (K.map f))⟩⟩
  · have hempty : K.faces = ∅ := Set.not_nonempty_iff_eq_empty.mp hfaces
    letI : IsEmpty (realization K) := ⟨fun x => by
      have hx := x.property
      change x.val.weights.support ∈ K.faces at hx
      simpa [hempty] using hx⟩
    letI : IsEmpty (realization (⊥ : PreAbstractSimplicialComplex (Fin 0))) :=
      ⟨fun x => x.property⟩
    exact ⟨0, ⊥, ⟨Homeomorph.empty⟩⟩

/-- A complex with finitely many faces has compact coefficient realization,
even if its ambient vertex type is infinite. -/
theorem compactSpace_coefficient_realization {I : Type}
    (K : PreAbstractSimplicialComplex I) (hK : K.faces.Finite) :
    CompactSpace (realization K) := by
  obtain ⟨m, L, ⟨e⟩⟩ := exists_finite_coefficient_model K hK
  haveI : CompactSpace (realization L) :=
    isCompact_iff_compactSpace.mp (isClosed_realization L).isCompact
  exact e.symm.compactSpace

end

end Submission.Lib.HS304CylindricalGeometry
