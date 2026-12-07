-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/PrismSourceModels.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242, session x1074, Submission/Obl/hs304_translated_pole_localization_data/PrismSourceModels.lean.
-- Existing source attribution follows; source-model APIs are imported from accepted o241.
-- Adapted from this LOT tree, o194 session x0978, commit 1a770f83.
-- Source: Submission/Obl/hs304_geometric_pole_rows/PrismSourceModels.lean.
import Submission.Obl.hs304_supported_global_region_contraction.PrismCoordinates
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.CompactPolytopeModels
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.FiniteHalfspaces
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolyhedralSets

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

noncomputable section

/-- Adding a closed interval coordinate preserves finite halfspace
descriptions, including lower-dimensional and empty source cells. -/
theorem hasFiniteHalfspaces_intervalPrismSet {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : HasFiniteHalfspaces s) :
    HasFiniteHalfspaces (intervalPrismSet s) := by
  obtain ⟨ι, hι, a, c, hs⟩ := hs
  letI : Fintype ι := hι
  let p : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i => LinearMap.proj i.succ)
  let b : Bool ⊕ ι → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := Sum.elim
    (fun t => if t then LinearMap.proj 0 else -LinearMap.proj 0)
    (fun i => (a i).comp p)
  let c' : Bool ⊕ ι → ℝ := Sum.elim (fun t => if t then 1 else 0) c
  refine ⟨Bool ⊕ ι, inferInstance, b, c', ?_⟩
  ext x
  have hp : p x = Fin.tail x := rfl
  simp [intervalPrismSet, hs, b, c', hp, Bool.forall_bool]

/-- An actual simplex model of the interval prism whose ambient
parametrization preserves every Boolean-polynomial graph predicate. -/
theorem finite_intervalPrism_model {n : ℕ} (s : Set (Fin n → ℝ))
    (hs : HasFiniteHalfspaces s) (hk : IsCompact s) (hne : s.Nonempty) :
    ∃ (m : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)),
      K.faces.Finite ∧ ∃ (e : ↥K.space ≃ₜ intervalPrismSet s)
        (u : (Fin m → ℝ) → (Fin (n + 1) → ℝ)),
        (∀ x, (e x).val = u x.val) ∧ PreservesPolynomialGraphs u := by
  obtain ⟨ι, hι, a, c, h⟩ := hasFiniteHalfspaces_intervalPrismSet hs
  letI : Fintype ι := hι
  exact finite_halfspace_model (intervalPrismSet s) a c h
    (intervalPrismSet_isCompact hk) (intervalPrismSet_nonempty hne)

/-- A graph-preserving source model acts on any family of target
coordinates. This also applies to graphs on a coordinate prism. -/
theorem polynomialSet_coordinateGraph_parametrize {m n : ℕ} {κ : Type}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (s : Set (Fin n → ℝ)) (f : s → (κ → ℝ))
    (hf : PolynomialSet (Fin n ⊕ κ) (coordinateGraph s f))
    (h : ↥K.space → s) (u : (Fin m → ℝ) → (Fin n → ℝ))
    (hu : ∀ x, (h x).val = u x.val)
    (hpoly : PreservesPolynomialGraphs u) :
    PolynomialSet (Fin m ⊕ κ) (coordinateGraph K.space (f ∘ h)) := by
  have hp := (PolynomialSets.coordinate_preimage Sum.inl
      (polynomialSet_polyhedron K hK)).inter (hpoly κ _ hf)
  convert hp using 1
  ext x
  constructor
  · rintro ⟨y, hy, hz⟩
    have hy' : (fun i => x (Sum.inl i)) = y.val := funext hy
    refine ⟨?_, h y, ?_, hz⟩
    · change (fun i => x (Sum.inl i)) ∈ K.space
      rw [hy']
      exact y.property
    · intro i
      change u (fun k => x (Sum.inl k)) i = (h y).val i
      rw [hy', hu]
  · rintro ⟨hx, y, hy, hz⟩
    let z : ↥K.space := ⟨fun i => x (Sum.inl i), hx⟩
    have hzy : h z = y := by
      apply Subtype.ext
      rw [hu]
      exact funext hy
    refine ⟨z, fun _ => rfl, ?_⟩
    intro i
    change x (Sum.inr i) = f (h z) i
    rw [hzy]
    exact hz i

/-- A literal polynomial graph on a compact finite-halfspace prism has a
finite polyhedral source model with the same polynomial graph property. -/
theorem finite_intervalPrism_model_graph {n d : ℕ}
    (s : Set (Fin n → ℝ)) (hs : HasFiniteHalfspaces s)
    (hk : IsCompact s) (hne : s.Nonempty)
    (g : C(unitInterval × s, (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top))
    (hg : PolynomialSet (Fin (n + 1) ⊕ Fin (d + 1))
      (coordinateGraph (intervalPrismSet s)
        (fun x i => (g (intervalPrismHomeomorph s x)).val i))) :
    ∃ (m : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)),
      K.faces.Finite ∧ ∃ e : ↥K.space ≃ₜ unitInterval × s,
        PolynomialSet (Fin m ⊕ Fin (d + 1))
          (sphereGraph K (g.comp (e : C(↥K.space, unitInterval × s)))) := by
  obtain ⟨m, K, hK, e, u, hu, hpoly⟩ := finite_intervalPrism_model s hs hk hne
  refine ⟨m, K, hK, e.trans (intervalPrismHomeomorph s), ?_⟩
  exact polynomialSet_coordinateGraph_parametrize K hK (intervalPrismSet s)
    (fun x i => (g (intervalPrismHomeomorph s x)).val i) hg e u hu hpoly

end

end Submission.Obl.hs304_supported_global_region_contraction
