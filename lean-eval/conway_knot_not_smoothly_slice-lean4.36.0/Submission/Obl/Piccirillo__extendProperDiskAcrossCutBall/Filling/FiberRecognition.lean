-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/FiberRecognition.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollapseMap
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.FiberChart
import Submission.Lib.TorusMotion.Bounded
import Submission.Lib.ChartMotion.ChartSupport

/-! A single collapsed set in the sphere is cellular when its image has a Euclidean chart. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Function Topology LeanEval.KnotTheory

private theorem move_in_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    (w : R3 → M) (hw : IsOpenEmbedding w) {a : M} (ha : a ∈ range w) :
    ∃ h : M ≃ₜ M, h a ≠ a := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,hy⟩ := exists_ne x
  let t := Homeomorph.addRight (y-x)
  have ht (z : R3) : ‖t z - z‖ ≤ ‖y-x‖ := by simp [t,add_sub_cancel_left]
  obtain ⟨u,L,hL,hu,he⟩ := Submission.Lib.TorusMotion.localize_bounded_displacement t {x}
    isCompact_singleton ht
  let e := hw.toOpenPartialHomeomorph w
  obtain ⟨h,hh,_⟩ := Submission.Lib.ChartMotion.transport_compact_support e u L hL
    (subset_univ _) hu
  have hux : u x = y := by simpa [t] using he (mem_singleton x)
  have hxy : h (w x) = w y := (hh x (mem_univ x)).trans (congrArg w hux)
  exact ⟨h, fun eq => hy (hw.injective (hxy.symm.trans eq))⟩

private theorem complement_chart {A : Set (OnePoint R3)} (hA : IsClosed A) (hn : A.Nonempty)
    (w : R3 → OnePoint (↥(Aᶜ))) (hw : IsOpenEmbedding w) (ha : OnePoint.infty ∈ range w) :
    ∃ q : OnePoint (↥(Aᶜ)), OnePoint.infty ≠ q ∧
      ∃ j : ↥({q}ᶜ : Set (OnePoint (↥(Aᶜ)))) → R3, IsOpenEmbedding j := by
  let := hA.isOpen_compl.locallyCompactSpace
  let M := OnePoint (↥(Aᶜ))
  obtain ⟨h,hh⟩ := move_in_chart w hw ha
  obtain ⟨z,hz⟩ := hn
  have incl : Aᶜ ⊆ ({z}ᶜ : Set _) := by
    intro x hx e
    exact hx ((mem_singleton_iff.mp e).symm ▸ hz)
  let k := h.symm.subtype (p := fun x => x ∈ ({h OnePoint.infty}ᶜ : Set M))
    (q := fun x => x ∈ ({OnePoint.infty}ᶜ : Set M))
    (fun x => by simp [Homeomorph.symm_apply_eq])
  let d := (Homeomorph.setCongr (OnePoint.compl_infty (X := ↥(Aᶜ)))).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph).symm
  let j := (sphere_puncture z) ∘ inclusion incl ∘ d ∘ k
  refine ⟨_,hh.symm,j,(sphere_puncture z).isOpenEmbedding.comp ?_⟩
  exact (IsOpenEmbedding.inclusion incl (hA.isOpen_compl.preimage continuous_subtype_val)).comp
    (d.isOpenEmbedding.comp k.isOpenEmbedding)

/-- Collapsing the set to one point realizes its quotient as a one-point compactification.
A Euclidean chart about that point gives Euclidean neighborhoods of the full set
inside each open neighborhood in the original sphere. -/
theorem charts_of_collapse {A : Set (OnePoint R3)} (hA : IsClosed A) (hn : A.Nonempty)
    (w : R3 → OnePoint (↥(Aᶜ))) (hw : IsOpenEmbedding w) (ha : OnePoint.infty ∈ range w)
    {W : Set (OnePoint R3)} (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ c : R3 → OnePoint R3, IsOpenEmbedding c ∧ A ⊆ range c ∧ range c ⊆ W := by
  let := hA.isOpen_compl.locallyCompactSpace
  obtain ⟨q,hq,j,hj⟩ := complement_chart hA hn w hw ha
  let p := collapseClosed A hA
  have hsing (x y : OnePoint R3) (h : p x = p y) : p x = OnePoint.infty ∨ x = y := by
    rcases (collapse_closed_eq_iff hA x y).mp h with e|h
    · exact Or.inr e
    · exact Or.inl ((collapse_closed_infty hA x).mpr h.1)
  have he : p ⁻¹' {OnePoint.infty} = A := Set.ext (collapse_closed_infty hA)
  simpa only [he] using chart_of_punctured_quotient p (collapse_closed_surjective hA hn) hq
    hsing j hj hW (by rwa [he])

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
