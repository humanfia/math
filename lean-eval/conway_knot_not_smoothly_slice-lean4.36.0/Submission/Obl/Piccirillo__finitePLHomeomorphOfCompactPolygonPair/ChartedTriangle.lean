import Submission.Lib.RelativeDiskApproximation
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

open Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.RelativeDiskApproximation
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ShellDisk

def face (s : Finset R3) := convexHull ℝ (s : Set R3)
noncomputable def rim (s : Finset R3) := ⋃ v ∈ s, face (s.erase v)

/-- Straighten one flat triangle with its boundary marked. -/
def TriangleStraightening : Prop :=
  ∀ (s : Finset R3) (h : R3 ≃ₜ R3) (U : Set R3), s.card = 3 →
    AffineIndependent ℝ ((↑) : s → R3) → IsOpen U → face s \ rim s ⊆ U →
    (∀ x ∈ rim s, Germ h x) →
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ face s, Germ g x

theorem germ_precomp {h : R3 → R3} {e : R3 ≃ₜ R3} {x : R3}
    (hg : Germ h (e x)) (ef : Formulas e) : Germ (h ∘ e) x := by
  classical
  obtain ⟨F,loc⟩ := hg
  obtain ⟨G,sel⟩ := ef
  refine ⟨Finset.image₂ AffineMap.comp F G,?_⟩
  filter_upwards [e.continuous.continuousAt loc] with y hy
  obtain ⟨A,ha,eq⟩ := hy
  obtain ⟨B,hb,eb⟩ := sel y
  exact ⟨A.comp B,Finset.mem_image₂.mpr ⟨_,ha,_,hb,rfl⟩,eq.trans (congrArg A eb)⟩

/-- The relative straightener also applies to the image of the triangle
under an ambient piecewise affine homeomorphism, with the same control
of its support in the given open set. -/
theorem charted_triangle (straighten : TriangleStraightening)
    (s : Finset R3) (card : s.card = 3) (ind : AffineIndependent ℝ ((↑) : s → R3))
    (e : R3 ≃ₜ R3) (ef : AffineCharts e) (h : R3 ≃ₜ R3) {U : Set R3}
    (op : IsOpen U) (body : e '' (face s \ rim s) ⊆ U)
    (good : ∀ x ∈ e '' rim s, Germ h x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ e '' face s, Germ g x := by
  obtain ⟨v,K,ck,sub,off,pl⟩ := straighten s (e.trans h) (e ⁻¹' U) card ind
    (op.preimage e.continuous) (image_subset_iff.mp body)
    (fun x hx => germ_precomp (good _ (mem_image_of_mem e hx)) ef.forward)
  refine ⟨e.symm.trans v,e '' K,ck.image e.continuous,image_subset_iff.mpr sub,?_,?_⟩
  · intro x hx
    have outside : e.symm x ∈ Kᶜ := fun hk => hx ⟨_,hk,e.apply_symm_apply x⟩
    exact (off outside).trans (congrArg h (e.apply_symm_apply x))
  · rintro _ ⟨x,hx,rfl⟩
    exact germ_precomp ((e.symm_apply_apply x).symm ▸ pl x hx) ef.backward

/-- A charted disk can be replaced while retaining prescribed affine germs
on any closed mark disjoint from its open interior. -/
theorem charted_triangle_relative (straighten : TriangleStraightening)
    (s : Finset R3) (card : s.card = 3) (ind : AffineIndependent ℝ ((↑) : s → R3))
    (e : R3 ≃ₜ R3) (ef : AffineCharts e) (h : R3 ≃ₜ R3) {U M : Set R3}
    (op : IsOpen U) (closed : IsClosed M) (body : e '' (face s \ rim s) ⊆ U \ M)
    (good : ∀ x ∈ e '' rim s ∪ M, Germ h x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U \ M ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ e '' face s ∪ M, Germ g x := by
  obtain ⟨g,K,compact,sub,off,pl⟩ := charted_triangle straighten s card ind e ef h
    (op.sdiff closed) body (fun x hx => good x (Or.inl hx))
  refine ⟨g,K,compact,sub,off,fun x hx => hx.elim (pl x) (fun hm => ?_)⟩
  obtain ⟨F,hF⟩ := good x (Or.inr hm)
  refine ⟨F,?_⟩
  have outside : x ∈ Kᶜ := fun hk => (sub hk).2 hm
  filter_upwards [compact.isClosed.isOpen_compl.mem_nhds outside,hF] with y hy hit
  obtain ⟨L,hL,eq⟩ := hit
  exact ⟨L,hL,(off hy).trans eq⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ShellDisk
