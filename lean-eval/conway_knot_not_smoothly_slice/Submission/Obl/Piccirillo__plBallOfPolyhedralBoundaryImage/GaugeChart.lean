-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/GaugeChart.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.GaugeMesh

open Set Filter Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

private theorem preserves_closed_halfspace (l : R3 →ₗ[ℝ] ℝ) {u : R3 → R3} (hc : Continuous u)
    (h : ∀ x, 0 < l x → 0 ≤ l (u x)) : ∀ x, 0 ≤ l x → 0 ≤ l (u x) := by
  intro x hx
  by_cases hp : ∃ v, 0 < l v
  · obtain ⟨v,hv⟩ := hp
    have hc' : IsClosed {y | 0 ≤ l (u y)} := isClosed_le continuous_const (l.continuous_of_finiteDimensional.comp hc)
    have hm : openSegment ℝ x v ⊆ {y | 0 ≤ l (u y)} := by
      rintro _ ⟨a,b,ha,hb,_,rfl⟩
      apply h
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx) (mul_pos hb hv)
    exact closure_minimal hm hc' (segment_subset_closure_openSegment (left_mem_segment ℝ x v))
  · exact le_of_not_gt fun hn => hp ⟨-(u x),by simpa using neg_pos.mpr hn⟩

/-- Match a positive homogeneous PL function exactly to the gauge of a
tetrahedron by a global PL homeomorphism preserving a prescribed halfspace. -/
theorem match_gauge (b : AffineBasis (Fin 4) ℝ R3) (hb : (0:R3) ∈ interior (solid b))
    (l : R3 →ₗ[ℝ] ℝ) {f : R3 → ℝ} (hc : Continuous f) (hf : Formulas f)
    (hm : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t * f x) (hp : ∀ x ≠ 0, 0 < f x) :
    ∃ g : R3 ≃ₜ R3, AffineCharts g ∧ (∀ x, f (g x) = gauge (solid b) x) ∧
      (∀ x, 0 ≤ l (g x) ↔ 0 ≤ l x) ∧ ∀ x, l (g x) ≤ 0 ↔ l x ≤ 0 := by
  obtain ⟨K,hK,hS,hd⟩ := adapted_link b hb l hc hf hm
  choose a A hverts hgau hform hsign using (fun s : K.faces => hd s.val s.2)
  let D := solid b
  have Dv : Convex ℝ D := convex_convexHull ℝ _
  have Dcomp : IsCompact D := (finite_range b).isCompact_convexHull ℝ
  have h0 : D ∈ 𝓝 (0:R3) := mem_interior_iff_mem_nhds.mp hb
  have nz (v : R3) (hv : v ∈ K.vertices) : v ≠ 0 :=
    fun he => (hS ▸ K.vertices_subset_space hv).2 (he ▸ hb)
  obtain ⟨g,hg,hs⟩ := interpolate_positive_scaling K hK Dcomp Dv h0 hS
    (fun s h => ⟨_,hverts ⟨s,h⟩⟩) (fun v => (f v)⁻¹) (fun v h => inv_pos.mpr (hp v (nz v h)))
  have he x : f (g x) = gauge D x := by
    obtain ⟨s,hmS,hx⟩ := cells_cover K Dcomp Dv h0 hS x
    let i : K.faces := ⟨s,hmS⟩
    obtain ⟨hgi,_,L,hL,hv⟩ := hs s hmS
    have eqv : EqOn ((A i).comp L) (a i) (s : Set R3) := by
      intro v hvs
      have hpos := hp v (nz v (K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s,hmS,hvs⟩))
      have hmA : f v = A i v := hform i (rays_self (subset_convexHull ℝ _ hvs))
      change A i (L v) = a i v
      rw [hv v hvs,map_smul,smul_eq_mul,← hmA,inv_mul_cancel₀ hpos.ne',hverts i v hvs]
    exact (hform i (hgi hx)).trans ((congrArg (A i) (hL hx)).trans
      ((eq_on_rays eqv hx).trans (hgau i hx).symm))
  have side {u : R3 → R3} (cu : Continuous u) (hu : ∀ s ∈ K.faces, MapsTo u (cell s) (cell s)) :
      ∀ x, 0 ≤ l x → 0 ≤ l (u x) := by
    apply preserves_closed_halfspace l cu
    intro x hx
    obtain ⟨s,hmS,hxs⟩ := cells_cover K Dcomp Dv h0 hS x
    rcases hsign ⟨s,hmS⟩ with hspos | hsneg
    · exact hspos _ (hu s hmS hxs)
    · exact False.elim (hx.not_ge (hsneg _ hxs))
  have lower {u : R3 → R3} (cu : Continuous u) (hu : ∀ s ∈ K.faces, MapsTo u (cell s) (cell s)) :
      ∀ x, l x ≤ 0 → l (u x) ≤ 0 := by
    have hneg : ∀ x, 0 < (-l) x → 0 ≤ (-l) (u x) := by
      intro x hx
      obtain ⟨s,hmS,hxs⟩ := cells_cover K Dcomp Dv h0 hS x
      rcases hsign ⟨s,hmS⟩ with hspos | hsneg
      · exact ((neg_pos.mp hx).not_ge (hspos _ hxs)).elim
      · exact neg_nonneg.mpr (hsneg _ (hu s hmS hxs))
    simpa only [LinearMap.neg_apply,neg_nonneg] using preserves_closed_halfspace (-l) cu hneg
  have hneg := lower g.symm.continuous (fun s h => (hs s h).2.1)
  have hinv := side g.symm.continuous (fun s h => (hs s h).2.1)
  exact ⟨g,hg,he,fun x => ⟨fun hx => g.symm_apply_apply x ▸ hinv (g x) hx,
    side g.continuous (fun s h => (hs s h).1) x⟩,fun x => ⟨fun hx => g.symm_apply_apply x ▸ hneg (g x) hx,
    lower g.continuous (fun s h => (hs s h).1) x⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
