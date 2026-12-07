-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/TwoStageModels.lean. Existing attributions below are retained.
import Submission.Obl.hs304_supported_global_region_contraction.TwoStageGraphs
import Submission.Obl.hs304_supported_global_region_contraction.PrismSourceModels
import Submission.Obl.hs304_supported_global_region_contraction.CenteredSphere

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
open scoped InnerProductSpace

noncomputable section

def sphereCylinderAlong {n : ℕ}
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    {S : Type} [TopologicalSpace S] (g : C(S, (TestSpace.sphere n).top)) :
    C(unitInterval × S, (TestSpace.sphere n).top) :=
  H.comp ((ContinuousMap.id unitInterval).prodMap g)

def regionCylinderAlong {n : ℕ}
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    {W : Opens (TestSpace.sphere n).top} {S : Type} [TopologicalSpace S] (g : C(S, W)) :
    C(unitInterval × S, (TestSpace.sphere n).top) :=
  sphereCylinderAlong H ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, _)).comp g)

/-- Only the restriction on the supported region is used in polynomial graphs. -/
def TwoStageOn {n : ℕ} (W : Set (TestSpace.sphere n).top)
    (c p : (TestSpace.sphere n).top)
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top)) : Prop :=
  ∀ (t : unitInterval) (x : (TestSpace.sphere n).top), x ∈ W →
    (H (t, x)).val = twoStageScale c.val p.val (t : ℝ) x.val

/-- The graph of the actual restricted global cylinder is polynomial. -/
theorem polynomialSet_twoStageAlong {m n : ℕ}
    (W : Opens (TestSpace.sphere n).top) (c p : (TestSpace.sphere n).top)
    (hW : (W : Set _) ⊆ centerChart n c) (hp : p ∈ centerChart n c)
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (hH : TwoStageOn W c p H)
    (s : Set (Fin m → ℝ)) (hs : PolynomialSet (Fin m) s) (g : C(s, W))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph s (fun x i => (g x).val.val i))) :
    PolynomialSet (Fin (m + 1) ⊕ Fin (n + 1))
      (coordinateGraph (intervalPrismSet s)
        (fun x i => (regionCylinderAlong H g (intervalPrismHomeomorph s x)).val i)) := by
  have hgraph := polynomialSet_prismCoordinateGraph s
    (fun t y i => (twoStageScale c.val p.val t (g y).val.val) i)
    (polynomialSet_twoStageGraph s hs (fun y => (g y).val.val) hg c.val p.val
      (sphere_norm c) (fun y => hW (g y).property)
      (fun y => real_inner_le_one_of_norm_eq_one (sphere_norm (g y).val) (sphere_norm c))
      hp (real_inner_le_one_of_norm_eq_one (sphere_norm p) (sphere_norm c)))
  have he : (fun x : intervalPrismSet s => fun i =>
      (regionCylinderAlong H g (intervalPrismHomeomorph s x)).val i) =
      (fun x : intervalPrismSet s => fun i =>
        (twoStageScale c.val p.val (x.val 0)
          (g ⟨Fin.tail x.val, x.property.2⟩).val.val) i) := by
    funext x i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i)
      (hH (intervalPrismHomeomorph s x).1 (g (intervalPrismHomeomorph s x).2).val
        (g _).property)
  rw [he]
  exact hgraph

/-- A finite polyhedral model for a compact source-cell cylinder. -/
theorem finite_twoStage_model {m n : ℕ}
    (W : Opens (TestSpace.sphere n).top) (c p : (TestSpace.sphere n).top)
    (hW : (W : Set _) ⊆ centerChart n c) (hp : p ∈ centerChart n c)
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (hH : TwoStageOn W c p H)
    (s : Set (Fin m → ℝ)) (hs : HasFiniteHalfspaces s)
    (hsp : PolynomialSet (Fin m) s) (hk : IsCompact s) (hne : s.Nonempty)
    (g : C(s, W))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph s (fun x i => (g x).val.val i))) :
    ∃ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)),
      K.faces.Finite ∧ ∃ e : ↥K.space ≃ₜ unitInterval × s,
        PolynomialSet (Fin N ⊕ Fin (n + 1))
          (sphereGraph K ((regionCylinderAlong H g).comp
            (e : C(↥K.space, unitInterval × s)))) :=
  finite_intervalPrism_model_graph s hs hk hne (regionCylinderAlong H g)
    (polynomialSet_twoStageAlong W c p hW hp H hH s hsp g hg)

end
end Submission.Obl.hs304_supported_global_region_contraction
