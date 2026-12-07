-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PolytopeBall.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.ConvexPolytope
import Submission.Lib.PolyhedralPairs

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.ConvexPolytope
open Classical

def halfspaces (F : Finset (R3 →ᵃ[ℝ] ℝ)) : Set R3 := {x | ∀ φ ∈ F, 0 ≤ φ x}

private noncomputable def normal (a : R3) (φ : R3 →ᵃ[ℝ] ℝ) : Wall := (-(φ a)⁻¹) • φ.linear

/-- Express a finite system of affine halfspaces by linear walls centered at
any strictly feasible point. The same translation works for every wall. -/
theorem centered_walls (F : Finset (R3 →ᵃ[ℝ] ℝ)) (a : R3) (ha : ∀ φ ∈ F, 0 < φ a) :
    ∃ W : Finset Wall, ∀ x : R3, x ∈ halfspaces F ↔ x-a ∈ body W := by
  refine ⟨F.image (normal a),fun x => ?_⟩
  have test (φ : R3 →ᵃ[ℝ] ℝ) (hm : φ ∈ F) : normal a φ (x-a) ≤ 1 ↔ 0 ≤ φ x := by
    have hv : φ.linear (x-a) = φ x - φ a := φ.linear_apply_vsub x a
    change -(φ a)⁻¹ * φ.linear (x-a) ≤ 1 ↔ _
    rw [hv,neg_mul,← div_eq_inv_mul,neg_le,le_div_iff₀ (ha φ hm)]
    constructor <;> intro h <;> linarith
  constructor
  · intro hx L hL
    obtain ⟨φ,hφ,rfl⟩ := Finset.mem_image.mp hL
    exact (test φ hφ).mpr (hx φ hφ)
  · intro hx φ hφ
    exact (test φ hφ).mp (hx _ (Finset.mem_image_of_mem _ hφ))

private theorem normalize (F : Finset (R3 →ᵃ[ℝ] ℝ)) (a : R3) (ha : ∀ φ ∈ F, 0 < φ a) :
    ∃ (W : Finset Wall) (e : halfspaces F ≃ₜ body W), ChartFormulas e ∧ ChartFormulas e.symm := by
  obtain ⟨W,hW⟩ := centered_walls F a ha
  let T := AffineEquiv.constVAdd ℝ R3 (-a)
  let g := T.toContinuousAffineEquiv.toHomeomorph
  have he (x : R3) : x ∈ halfspaces F ↔ g x ∈ body W := by
    change x ∈ halfspaces F ↔ -a + x ∈ body W
    simpa only [sub_eq_neg_add] using hW x
  have him : g '' halfspaces F = body W := by
    ext y
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [g.injective.mem_set_image]
    exact he x
  let e := (g.image (halfspaces F)).trans (Homeomorph.setCongr him)
  exact ⟨W,e,.of_ambient (.affine T.toAffineMap) (fun _ => rfl),
    .of_ambient (.affine T.symm.toAffineMap) (fun _ => rfl)⟩

private theorem compact_range {S T : Set R3} (e : S ≃ₜ T) (hc : IsCompact S) : IsCompact T := by
  let _ := isCompact_iff_compactSpace.mp hc
  exact isCompact_iff_compactSpace.mpr e.compactSpace

/-- Every compact convex polyhedron specified by finitely many halfspaces and a
strictly feasible point is a PL ball of any prescribed tetrahedral model. -/
theorem ball_chart (b : AffineBasis (Fin 4) ℝ R3) (F : Finset (R3 →ᵃ[ℝ] ℝ)) (a : R3)
    (ha : ∀ φ ∈ F, 0 < φ a) (hc : IsCompact (halfspaces F)) :
    ∃ e : solid b ≃ₜ halfspaces F, ChartFormulas e ∧ ChartFormulas e.symm := by
  let G := Finset.univ.image b.coord
  have hb : solid b = halfspaces G := by
    ext x
    rw [solid,b.convexHull_eq_nonneg_coord]
    change (∀ i, 0 ≤ b.coord i x) ↔ ∀ φ ∈ G, 0 ≤ φ x
    simp [G]
  let s : solid b ≃ₜ halfspaces G := Homeomorph.setCongr hb
  let p := Finset.univ.centroid ℝ b
  have hpos : ∀ φ ∈ G, 0 < φ p := by
    intro φ hφ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hφ
    rw [b.coord_apply_centroid (Finset.mem_univ i)]
    norm_num
  obtain ⟨_,u,hu,hui⟩ := normalize G p hpos
  obtain ⟨_,v,hv,hvi⟩ := normalize F a ha
  have hcG : IsCompact (halfspaces G) := hb ▸ (finite_range b).isCompact_convexHull ℝ
  obtain ⟨d,hd,hdi⟩ := chart _ _ (compact_range u hcG).isBounded (compact_range v hc).isBounded
  have hs : ChartFormulas s := .of_ambient Formulas.id (fun _ => rfl)
  have hsi : ChartFormulas s.symm := .of_ambient Formulas.id (fun _ => rfl)
  exact ⟨((s.trans u).trans d).trans v.symm,((hs.trans hu).trans hd).trans hvi,
    ((hv.trans hdi).trans hui).trans hsi⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.ConvexPolytope
