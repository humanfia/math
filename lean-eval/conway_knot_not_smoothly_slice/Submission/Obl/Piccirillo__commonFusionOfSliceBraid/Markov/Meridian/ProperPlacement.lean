import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.PushWall
import Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian

open Set Function Topology LeanEval.KnotTheory
open Lib.PolyhedralPairs Lib.PolyhedralTorus Lib.PolygonalMoves
open Piccirillo__rectangularLinkOfGridReading (pieces_of_finitePL)

/-- A PL disk contained in the closed physical tetrahedron can be made proper
without changing any point of its marked boundary. The wall need only have PL
germs where the new disk meets it. -/
theorem proper_disk_of_wall_contact (b : AffineBasis (Fin 4) ℝ R3) (h : R3 ≃ₜ R3) {D P : Set R3}
    (mid : D = convexHull ℝ ({midpoint ℝ (b 0) (b 1),b 2,b 3} : Set R3))
    (f : D ≃ₜ P) (forms : HasAffineFormulas f D) (into : P ⊆ h '' solid b)
    (rim : ∀ x : D, x.val ∈ frontier (solid b) → (f x).val = h x.val)
    (regular : ∀ y ∈ frontier (solid b), h y ∈ P → AffineGerm h y) :
    ∃ (Q : Set R3) (g : D ≃ₜ Q), HasAffineFormulas g D ∧
      (∀ x : D, x.val ∈ frontier (solid b) → (g x).val = h x.val) ∧
      ∀ x : D, x.val ∉ frontier (solid b) → (g x).val ∈ h '' interior (solid b) := by
  classical
  let B := solid b
  let C := frontier B ∩ h ⁻¹' P
  have cb : IsClosed B := ((finite_range b).isCompact_convexHull ℝ).isClosed
  have dc : IsCompact D := mid ▸ (toFinite ({midpoint ℝ (b 0) (b 1),b 2,b 3} : Set R3)).isCompact_convexHull ℝ
  have : CompactSpace D := isCompact_iff_compactSpace.mp dc
  have : CompactSpace P := f.compactSpace
  have pc : IsCompact P := isCompact_iff_compactSpace.mpr inferInstance
  have cc : IsCompact C := (h.isCompact_preimage.mpr pc).inter_left isClosed_frontier
  obtain ⟨k,K,pl,kc,kg,kfix,flat,mapB,push⟩ := push_off_wall b cc (affineGerm_open h)
    (fun y hy => regular y hy.1 hy.2)
  let H := h.symm.trans (k.trans h)
  have pH : FinitePL H := finitePL_conjugate h k pl kc kfix kg
  let g := f.trans (H.image P)
  have val (x : D) : (g x).val = h (k (h.symm (f x).val)) := rfl
  obtain ⟨⟨A,hA⟩,_,_,_⟩ := pieces_of_finitePL pH
  obtain ⟨F,hF⟩ := forms
  have midmem {y : R3} (hy : y ∈ B) : y ∈ D ↔ b.coord 0 y = b.coord 1 y := mid ▸ mem_midsection_iff b hy
  refine ⟨H '' P,g,⟨Finset.image₂ AffineMap.comp A F,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨L,hL,e⟩ := hF x hx
    obtain ⟨T,hT,d⟩ := hA (f x).val
    exact ⟨T.comp L,Finset.mem_image₂.mpr ⟨T,hT,L,hL,rfl⟩,d.trans (congrArg T e)⟩
  · intro x hy
    rw [val,rim x hy,h.symm_apply_apply,flat x.val ((midmem (cb.frontier_subset hy)).mp x.property)]
  · intro x core
    let y := h.symm (f x).val
    have valY : h y = (f x).val := h.apply_symm_apply _
    have inB : y ∈ B := by
      obtain ⟨z,hz,eq⟩ := into (f x).property
      exact h.injective (valY.trans eq.symm) ▸ hz
    refine ⟨k y,?_,rfl⟩
    by_cases d : y ∈ interior B
    · exact interior_mono (image_subset_iff.mpr mapB) (k.image_interior B ▸ mem_image_of_mem k d)
    · have wy : y ∈ frontier B := ⟨subset_closure inB,d⟩
      have py : h y ∈ P := valY ▸ (f x).property
      apply push y ⟨wy,py⟩ inB
      intro same
      let z : D := ⟨y,(midmem inB).mpr same⟩
      have zx : z = x := f.injective (Subtype.ext ((rim z wy).trans valY))
      exact core ((congrArg Subtype.val zx) ▸ wy)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian
