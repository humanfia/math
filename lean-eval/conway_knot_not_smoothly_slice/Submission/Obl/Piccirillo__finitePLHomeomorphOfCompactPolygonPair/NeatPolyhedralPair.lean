import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FaceRimApproximation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolyhedralDefiningSets

open Set Function Filter Metric Geometry LeanEval.KnotTheory Topology
open Submission.Lib.PolyhedralRegions Submission.Lib.AffineArrangement
open scoped ContDiff Topology NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Defining equations of a surface with boundary. The real part defines
the full sheet. At its rim the imaginary part is a transverse cutoff. -/
structure NeatDefiningPair (S B : Set R3) (p : R3 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ p
  normal : ∀ x ∈ S, Surjective (fderiv ℝ (Complex.re ∘ p) x)
  transverse : ∀ x ∈ B, Surjective (fderiv ℝ p x)
  sheet : ∀ x ∈ S \ B, ∀ᶠ y in 𝓝 x, y ∈ S ↔ (p y).re = 0
  halfSheet : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ S ↔ (p y).re = 0 ∧ (p y).im ≤ 0
  rim : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ B ↔ p y = 0

/-- A compact surface with regular defining equations and transverse rim
has a simultaneous finite triangulation in space after one arbitrarily
small ambient change, supported in any chosen neighborhood of the pair. -/
theorem triangulate_neat_pair {S B W : Set R3} {p : R3 → ℂ} (neat : NeatDefiningPair S B p)
    (cs : IsCompact S) (cb : IsCompact B) (nb : B.Nonempty) (bs : B ⊆ S)
    (ow : IsOpen W) (sw : S ⊆ W) {ε : ℝ≥0} (he : 0 < ε) :
    ∃ (H : R3 ≃ₜ R3) (C : Set R3) (T R : SimplicialComplex ℝ R3),
      IsCompact C ∧ C ⊆ W ∧ EqOn H id Cᶜ ∧ (∀ x, dist (H x) x ≤ ε) ∧
      LipschitzWith ε (fun x => H x-x) ∧ T.faces.Finite ∧ R.faces.Finite ∧ R.faces ⊆ T.faces ∧
      T.space = H ⁻¹' S ∧ R.space = H ⁻¹' B := by
  classical
  obtain ⟨H,q,U,N,C,oU,_,sU,oN,_,bN,cC,cw,off,distH,lip,cq,fq,first,both⟩ :=
    approximate_face_rim_coordinates neat.smooth cs cb nb bs ow sw neat.normal neat.transverse he
  obtain ⟨c0,chl,cz⟩ := cuts_of_complex_selector cq fq
  let S' := H ⁻¹' S
  let B' := H ⁻¹' B
  have cs' : IsCompact S' := H.isCompact_preimage.mpr cs
  have cb' : IsCompact B' := H.isCompact_preimage.mpr cb
  have cutsS : HasCutPlanes S' := by
    apply cuts_of_compact_germs cs'
    intro x hx
    by_cases onRim : H x ∈ B
    · refine ⟨_,chl,?_⟩
      filter_upwards [H.continuous.continuousAt (neat.halfSheet (H x) onRim),
        oN.mem_nhds (bN onRim)] with y hy hn
      change H y ∈ S ↔ (q y).re = 0 ∧ (q y).im ≤ 0
      exact hy.trans (by rw [←show p (H y) = q y from both hn])
    · refine ⟨_,c0,?_⟩
      filter_upwards [H.continuous.continuousAt (neat.sheet (H x) ⟨hx,onRim⟩),
        oU.mem_nhds (sU hx)] with y hy hu
      change H y ∈ S ↔ (q y).re = 0
      exact hy.trans (by rw [←show (p (H y)).re = (q y).re from first hu])
  have cutsB : HasCutPlanes B' := by
    apply cuts_of_compact_germs cb'
    intro x hx
    refine ⟨_,cz,?_⟩
    filter_upwards [H.continuous.continuousAt (neat.rim (H x) hx),
      oN.mem_nhds (bN hx)] with y hy hn
    change H y ∈ B ↔ q y = 0
    exact hy.trans (by rw [←show p (H y) = q y from both hn])
  obtain ⟨F,hF⟩ := cutsS
  obtain ⟨G,hG⟩ := cutsB
  let A := ofForms (F ∪ G)
  have uf : IsUnionOfCells A S' := hF A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have ug : IsUnionOfCells A B' := hG A (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  refine ⟨H,C,complex A S',complex A B',cC,cw,off,distH,lip,faces_finite ..,faces_finite ..,
    fun t ht => ?_,space_eq_of_cells cs'.isBounded uf,space_eq_of_cells cb'.isBounded ug⟩
  obtain ⟨nonempty,chain,x,hx,sub⟩ := ht
  exact ⟨nonempty,chain,x,bs hx,sub⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
