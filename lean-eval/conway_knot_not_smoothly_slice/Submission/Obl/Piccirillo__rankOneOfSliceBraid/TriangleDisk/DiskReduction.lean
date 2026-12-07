-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/DiskReduction.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.ThinSection
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.TriangleTrace

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ isOpen_germ)

open Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

private noncomputable abbrev sectionOf (b : Fin 4 → R3) : Set R3 :=
  convexHull ℝ ({midpoint ℝ (b 0) (b 1),b 2,b 3} : Set R3)

/-- Installation on one proper tetrahedron section is sufficient for the entire
relative triangle straightening problem. -/
theorem straighten_of_installed_section
    (install : ∀ (b : Fin 4 → R3) (h : R3 ≃ₜ R3), AffineIndependent ℝ b →
      sectionOf b ⊆ solid b → (∀ x ∈ sectionOf b ∩ frontier (solid b), Germ h x) →
      ∃ e : R3 ≃ₜ R3, EqOn e h (interior (solid b))ᶜ ∧
        ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ sectionOf b, ∃ L ∈ F, e x = L x)
    (s : Finset R3) (h : R3 ≃ₜ R3) (U : Set R3) (hc : s.card = 3)
    (hi : AffineIndependent ℝ ((↑) : s → R3)) (ho : IsOpen U)
    (inside : convexHull ℝ (s : Set R3) \ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)) ⊆ U)
    (rim : ∀ x ∈ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)), Germ h x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ convexHull ℝ (s : Set R3), Germ g x := by
  classical
  let Q := convexHull ℝ (s : Set R3)
  obtain ⟨b,hb,hU,disj,cut,rest⟩ := thin_section s U {x | Germ h x} hc hi ho
    (isOpen_germ h) inside (fun _ hx => rim _ hx)
  have hcut : Q ∩ solid b = sectionOf b := cut
  have cB : IsCompact (solid b) := (finite_range b).isCompact_convexHull ℝ
  obtain ⟨e,off,F,hF⟩ := install b h hb (hcut ▸ inter_subset_right)
    (fun x hx => rest ⟨(hcut.symm ▸ hx.1 : x ∈ Q ∩ solid b).1,hx.2.2⟩)
  let C := Q \ interior (solid b)
  have cC : IsCompact C := (s.finite_toSet.isCompact_convexHull ℝ).diff isOpen_interior
  choose G hG using fun x : C => (rest x.2 : Germ h x)
  obtain ⟨S,hS⟩ := cC.elim_nhds_subcover' (fun x hx => {y | ∃ L ∈ G ⟨x,hx⟩, h y = L y})
    (fun x hx => hG ⟨x,hx⟩)
  have trace : ∀ x ∈ Q, ∃ L ∈ F ∪ S.biUnion G, e x = L x := by
    intro x hx
    by_cases hb : x ∈ solid b
    · obtain ⟨L,hL,he⟩ := hF x (hcut ▸ (show x ∈ Q ∩ solid b from ⟨hx,hb⟩))
      exact ⟨L,Finset.mem_union_left _ hL,he⟩
    · have hn : x ∉ interior (solid b) := fun h => hb (interior_subset h)
      obtain ⟨i,hi,L,hL,he⟩ := mem_iUnion₂.mp (hS (show x ∈ C from ⟨hx,hn⟩))
      exact ⟨L,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hL⟩),(off hn).trans he⟩
  have rim' (x) (hx : x ∈ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3))) : Germ e x := by
    apply (rim x hx).congr
    have outside : x ∈ (solid b)ᶜ := fun hb => disjoint_left.mp disj hb hx
    filter_upwards [cB.isClosed.isOpen_compl.mem_nhds outside] with y hy
    exact (off (fun hp => hy (interior_subset hp))).symm
  obtain ⟨g,K,hK,hKU,hKe,_,pl⟩ := straighten_triangle_of_trace s e U hc hi ho inside rim' ⟨_,trace⟩
  exact ⟨g,K ∪ solid b,hK.union cB,union_subset hKU hU,fun x hx =>
    (hKe (fun hk => hx (Or.inl hk))).trans (off (fun hb => hx (Or.inr (interior_subset hb)))),pl⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
