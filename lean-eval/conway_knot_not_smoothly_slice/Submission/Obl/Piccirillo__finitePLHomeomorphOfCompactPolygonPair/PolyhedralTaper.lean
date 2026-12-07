import Submission.Lib.PolyhedralRegions.Polytopes
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Walk

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

/-- A linear inequality with nonnegative right side persists uniformly as its
left side is scaled to zero on a bounded polyhedron. Both sides must vanish
wherever the right side vanishes. -/
theorem small_affine_ratio {S : Set R3} (bound : Bornology.IsBounded S) (cuts : HasCutPlanes S)
    (A B : R3 →ᵃ[ℝ] ℝ) (zero : ∀ x ∈ S, B x = 0 → A x = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ S, 0 ≤ B x → r * A x ≤ B x := by
  classical
  obtain ⟨F,hF⟩ := cuts
  let J := ofForms (insert B F)
  let V := S ∩ {x | 0 ≤ B x}
  have cell : IsUnionOfCells J V := by
    apply (hF J (fun _ h => mem_ofForms (Finset.mem_insert_of_mem h))).inter
    exact fun _ hx _ hy => hy B (mem_ofForms (Finset.mem_insert_self ..)) hx
  let T := complex J V
  have eq : T.space = V := space_eq_of_cells (bound.subset inter_subset_left) cell
  have finite : T.vertices.Finite := T.vertices_eq ▸ (faces_finite _ _).biUnion (fun s _ => s.finite_toSet)
  let := finite.to_subtype
  have vertex (v : T.vertices) : ∀ᶠ r : ℝ in 𝓝 0, r * A v.val ≤ B v.val := by
    have h : v.val ∈ V := eq ▸ T.vertices_subset_space v.property
    rcases (show 0 ≤ B v.val from h.2).eq_or_lt with hb|hb
    · simp [zero v.val h.1 hb.symm,hb.symm]
    · have cont : Continuous (fun r : ℝ => r * A v.val) := continuous_id.mul continuous_const
      have small : ∀ᶠ r : ℝ in 𝓝 0, r * A v.val < B v.val :=
        cont.continuousAt (gt_mem_nhds (by simpa using hb : (0 : ℝ) * A v.val < B v.val))
      exact small.mono (fun _ hr => hr.le)
  filter_upwards [eventually_all.mpr vertex] with r every
  intro x hx sign
  obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp (eq.symm ▸ (show x ∈ V from ⟨hx,sign⟩))
  have all : (s : Set R3) ⊆ (B - r • A) ⁻¹' Ici 0 := by
    intro v hv
    have le := every ⟨v,T.vertices_eq ▸ mem_iUnion₂.mpr ⟨s,hs,hv⟩⟩
    exact sub_nonneg.mpr le
  exact sub_nonneg.mp (convexHull_min all ((convex_Ici (0:ℝ)).affine_preimage (B - r • A)) hxs)

/-- On a finite polyhedral obstacle the absolute height bounds a uniform
multiple of any affine function vanishing on its zero-height slice. -/
theorem small_abs_ratio {S : Set R3} (bounded : Bornology.IsBounded S) (cuts : HasCutPlanes S)
    (A B : R3 →ᵃ[ℝ] ℝ) (zero : ∀ x ∈ S, B x = 0 → A x = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ S, r * A x ≤ |B x| := by
  filter_upwards [small_affine_ratio bounded cuts A B zero,
    small_affine_ratio bounded cuts A (-B) (fun x hx eq => zero x hx (neg_eq_zero.mp eq))] with r pos neg
  intro x hx
  rcases le_total 0 (B x) with h|h
  · simpa only [abs_of_nonneg h] using pos x hx h
  · rw [abs_of_nonpos h]; exact neg x hx (neg_nonneg.mpr h)

theorem polyArc_cuts {a b C} (arc : PolyArc a b C) : HasCutPlanes C := by
  induction arc with
  | @edge a b _ => simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using cuts_convexHull ({a,b} : Finset R3)
  | join _ _ _ l r => exact l.union r

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
