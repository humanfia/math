-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/RelativeCollapse.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollapseMap
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CutBalls
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.Shrinking
import Submission.Lib.GermLocalization
import ChallengeDeps

/-! Identify a Euclidean cellular quotient with its source, relative to the complement
of any neighborhood of the collapsed set. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Metric Function Topology LeanEval.KnotTheory

private theorem compress_in_chart {X : Type*} [TopologicalSpace X] [T2Space X]
    {A W V : Set X} (hA : IsCompact A) {a : X} (ha : a ∈ A) (hV : IsOpen V) (haV : a ∈ V)
    (c : R3 → X) (hc : IsOpenEmbedding c) (hin : A ⊆ range c) (hout : range c ⊆ W) :
    ∃ h : X ≃ₜ X, h a = a ∧ (∀ x ∉ W, h x = x) ∧ h '' A ⊆ V := by
  obtain ⟨z,rfl⟩ := hin ha
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hV.preimage hc.continuous) z haV
  have hK := hc.isInducing.isCompact_preimage' hA hin
  obtain ⟨u,L,hL,hfix,hz,hu⟩ := Submission.Lib.GermLocalization.squeeze_into_ball z le_rfl hr hK
  let e := hc.toOpenPartialHomeomorph c
  obtain ⟨h,he,hf⟩ := Submission.Lib.ChartMotion.transport_compact_support e u L hL (subset_univ _) hfix
  have hh (x : R3) : h (c x) = c (u x) := he x (mem_univ x)
  refine ⟨h,(hh z).trans (congrArg c (hz (mem_closedBall_self le_rfl))),?_,?_⟩
  · intro x hx
    apply hf
    rintro ⟨z,_,rfl⟩
    exact hx (hout (mem_range_self z))
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := hin hx
    rw [hh]
    exact hball (hu hx)

/-- The quotient homeomorphism can be chosen to preserve the prescribed region
if the collapsed compactum has Euclidean neighborhoods inside every neighborhood
and lies in the interior of the region. -/
theorem relative_collapse_region {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace.MetrizableSpace X] {A U Y : Set X} (hA : IsClosed A) (hn : A.Nonempty)
    (hcell : ∀ W : Set X, IsOpen W → A ⊆ W →
      ∃ c : R3 → X, IsOpenEmbedding c ∧ A ⊆ range c ∧ range c ⊆ W)
    (hU : IsOpen U) (hAU : A ⊆ U) (hUY : U ⊆ Y) :
    ∃ H : OnePoint (↥(Aᶜ)) ≃ₜ X, ∀ x, H (collapseClosed A hA x) ∈ Y ↔ x ∈ Y := by
  let := hA.isOpen_compl.locallyCompactSpace
  obtain ⟨a,ha⟩ := hn
  have compress (W V : Set X) (hW : IsOpen W) (hAW : A ⊆ W) (hV : IsOpen V) (haV : a ∈ V) :
      ∃ h : X ≃ₜ X, h a = a ∧ (∀ x ∉ W, h x = x) ∧ h '' A ⊆ V := by
    obtain ⟨c,hc,hin,hout⟩ := hcell W hW hAW
    exact compress_in_chart hA.isCompact ha hV haV c hc hin hout
  obtain ⟨f,hs,_,hfix,hpre,hfib⟩ :=
    Shrinking.collapse_compactum X A a hA.isCompact ha compress U hU hAU
  let p := collapseClosed A hA
  obtain ⟨H,hH⟩ := descend_cut_homeomorph p f
    (.of_surjective_continuous (collapse_closed_surjective hA ⟨a,ha⟩) p.continuous)
    (.of_surjective_continuous hs f.continuous) (Homeomorph.refl X)
    (fun x y => (collapse_closed_eq_iff hA x y).trans (hfib x y).symm)
  refine ⟨H,fun x => ?_⟩
  change H (p x) ∈ Y ↔ x ∈ Y
  rw [hH]
  change f x ∈ Y ↔ x ∈ Y
  by_cases hx : x ∈ U
  · exact iff_of_true (hUY (show x ∈ f ⁻¹' U from hpre.symm ▸ hx)) (hUY hx)
  · rw [hfix x hx]

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
