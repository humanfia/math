import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.AffineInverses
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.LocalizedTranslations

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.CubicalNeighborhood
open Piccirillo__rectangularLinkOfGridReading (finitePL_of_pieces pieces_of_finitePL)
open Piccirillo__collarTriangulatedRegion (Formulas)
open scoped Topology
noncomputable section

/-- The ambient map has finitely many affine formulas on a neighborhood of x. -/
def AffineGerm (h : R3 → R3) (x : R3) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 x, ∃ A ∈ F, h y = A y

theorem affineGerm_open (h : R3 → R3) : IsOpen {x | AffineGerm h x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨F,hF⟩
  exact hF.eventually_nhds.mono (fun _ hy => ⟨F,hy⟩)

theorem formulas_on_compact (h : R3 → R3) {P : Set R3} (hc : IsCompact P)
    (germs : ∀ x ∈ P, AffineGerm h x) :
    ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ P, ∃ A ∈ F, h x = A x := by
  classical
  choose F entry using fun x : P => germs x x.2
  choose V inV opened atx using fun x : P => eventually_nhds_iff.mp (entry x)
  obtain ⟨I,cover⟩ := hc.elim_finite_subcover V opened
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,atx ⟨x,hx⟩⟩)
  refine ⟨I.biUnion F,fun x hx => ?_⟩
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cover hx)
  obtain ⟨A,hA,e⟩ := inV i x mem
  exact ⟨A,Finset.mem_biUnion.mpr ⟨i,hi,hA⟩,e⟩

/-- Conjugating a compactly supported PL map only requires local formulas for
the conjugating homeomorphism on the support. The inverse formulas are obtained
on a regular closed neighborhood before transporting its triangulation. -/
theorem finitePL_conjugate (h k : R3 ≃ₜ R3) (pk : FinitePL k) {K : Set R3}
    (compact : IsCompact K) (fix : EqOn k id Kᶜ) (germ : ∀ x ∈ K, AffineGerm h x) :
    FinitePL (h.symm.trans (k.trans h)) := by
  classical
  let U := {x | AffineGerm h x}
  obtain ⟨C,r,_,kin,pin,hP,reg,_⟩ := exists_boxRegion compact (affineGerm_open h) germ
  let P := boxRegion C r
  obtain ⟨F,forw⟩ := formulas_on_compact h hP (fun x hx => pin hx)
  let q := h.image P
  obtain ⟨G,back⟩ := inverse_formulas_of_regular_source q hP reg F (fun x => forw x x.2)
  obtain ⟨⟨B,bform⟩,_,_,_⟩ := pieces_of_finitePL pk
  let g := h.symm.trans (k.trans h)
  have off : EqOn g id (h '' K)ᶜ := by
    intro y hy
    have out : h.symm y ∉ K := fun bad => hy ⟨_,bad,h.apply_symm_apply _⟩
    change h (k (h.symm y)) = y
    rw [fix out,id_eq,h.apply_symm_apply]
  apply finitePL_of_pieces (f := g) _ (compact.image h.continuous) off
  let T := Finset.image₂ AffineMap.comp F (Finset.image₂ AffineMap.comp B G)
  refine ⟨insert (AffineMap.id ℝ R3) T,fun y => ?_⟩
  by_cases hy : y ∈ h '' K
  · obtain ⟨x,hx,rfl⟩ := hy
    have hk : k x ∈ K := by
      by_contra outside
      have e : k x = x := k.injective (fix outside)
      exact outside (by rwa [e])
    have xP := interior_subset (kin hx)
    obtain ⟨A,ha,ea⟩ := forw _ (interior_subset (kin hk))
    obtain ⟨D,hd,ed⟩ := bform x
    obtain ⟨E,he,ee⟩ := back (q ⟨x,xP⟩)
    rw [q.symm_apply_apply] at ee
    have inv : x = E (h x) := ee
    refine ⟨_,Finset.mem_insert_of_mem (Finset.mem_image₂.mpr ⟨A,ha,D.comp E,
      Finset.mem_image₂.mpr ⟨D,hd,E,he,rfl⟩,rfl⟩),?_⟩
    change h (k (h.symm (h x))) = A (D (E (h x)))
    rw [h.symm_apply_apply,ea,ed,← inv]
  · exact ⟨_,Finset.mem_insert_self ..,off hy⟩

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
