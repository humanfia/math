-- Adapted from o046/x0235, commit a35448b, Submission/Obl/Piccirillo__braidRibbonSurface/ThinBand.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.AttachRibbonBand
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.ClearCollars
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.RelativePiercings

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion
open scoped ContDiff Topology Manifold

/-- A narrow embedded band with clean attaching collars extends a marked
ribbon immersion, with the original spatial parametrization on the whole
new frontier. The open collar and the admissible widths are obtained before
the compact new piece is chosen. -/
theorem realize_thin_band {K C : Set Plane} (hK : IsCompact K) (hC : IsCompact C)
    {f Y : Plane → R3} (old : IsRibbon K f) (sY : ContDiff ℝ ∞ Y)
    (marked : EqOn f Y (frontier K))
    (germs : ∀ y ∈ C, y ∈ K → f =ᶠ[𝓝 y] Y)
    (clean : ∀ x ∈ K, ∀ y ∈ C, f x = Y y → x = y)
    {φ : Plane → Plane} (sφ : ContDiff ℝ ∞ φ) {l r : ℝ}
    (core : InjOn (fun t => Y (φ (t,0))) (Icc l r))
    (regular : ∀ t ∈ Icc l r, Injective (fderiv ℝ (Y ∘ φ) (t,0)))
    (avoid : Disjoint ((fun t => Y (φ (t,0))) '' Icc l r) (f '' (frontier K ∪ K ∩ C))) :
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧ ∃ δ > (0:ℝ), ∀ ε ∈ Ioc 0 δ, ∀ N : Set Plane,
      IsCompact N → InjOn Y N → (∀ x ∈ N, Injective (fderiv ℝ Y x)) →
      N ⊆ U ∪ φ '' (Icc l r ×ˢ Icc (-ε) ε) →
      InjOn φ (Icc l r ×ˢ Icc (-ε) ε) →
      (∀ p ∈ Icc l r ×ˢ Icc (-ε) ε, Injective (fderiv ℝ φ p)) →
      MapsTo φ (Icc l r ×ˢ Icc (-ε) ε) (N \ K) →
      (∀ t ∈ interior (Icc l r), ∀ s ∈ Icc (-ε) ε,
        φ (t,s) ∈ frontier (K ∪ N) ↔ s = -ε ∨ s = ε) →
      ∃ G, IsRibbon (K ∪ N) G ∧ EqOn G Y (frontier (K ∪ N)) ∧ ∀ y ∈ N, G =ᶠ[𝓝 y] Y := by
  let J := Icc l r
  let c (t : ℝ) := Y (φ (t,0))
  have sc : Continuous c := (sY.comp sφ).continuous.comp (continuous_id.prodMk continuous_const)
  let D := f '' (frontier K ∪ K ∩ C)
  have hfK : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans hK.isClosed.closure_subset)
  have dD : IsCompact D := (hfK.union (hK.inter_right hC.isClosed)).image old.1.continuous
  have hd : (c '' J)ᶜ ∈ 𝓝ˢ D :=
    (isCompact_Icc.image sc).isClosed.isOpen_compl.mem_nhdsSet.mpr (Set.disjoint_left.mp avoid.symm)
  obtain ⟨W,oW,dW,cW⟩ := dD.exists_isOpen_closure_subset hd
  obtain ⟨U,oU,cU,clearU,τ,hτ,collar⟩ := clear_attaching_collars hK hC old sY.continuous oW germs
    (fun y hy hk => dW (mem_image_of_mem f (Or.inr ⟨hk,hy⟩))) clean
  obtain ⟨H,small,fixW,moved,δ,hδ,rects⟩ := arrange_small_ribbon_piercings hK old (sY.comp sφ)
    core regular isClosed_closure (fun x hx => subset_closure (dW (mem_image_of_mem f (Or.inl hx))))
    (fun t ht hc => cW hc (mem_image_of_mem c ht)) τ hτ
  obtain ⟨same,single⟩ := collar H small (fun z hz => (fixW z (subset_closure hz)).self_of_nhds)
  have doubles : doubleLocus K (H ∘ f) = doubleLocus K f := by
    ext x
    apply and_congr_right
    intro _
    apply exists_congr
    intro y
    exact and_congr_right (fun _ => and_congr_right (fun _ =>
      H.injective.eq_iff (a := f x) (b := f y)))
  refine ⟨U,oU,cU,δ,hδ,?_⟩
  intro ε hε N cN eY dY cover emb reg place edge
  have split {y : Plane} (hy : y ∈ N) (hk : y ∈ K) : y ∈ U := by
    refine (cover hy).resolve_right ?_
    rintro ⟨p,hp,rfl⟩
    exact (place hp).2 hk
  have clear : Disjoint (doubleLocus K (H ∘ f)) N := by
    rw [doubles]
    exact Set.disjoint_left.mpr (fun x hx hn => Set.disjoint_left.mp clearU hx (split hn hx.1))
  obtain ⟨R⟩ := rects ε hε
  rw [← doubles] at R
  obtain ⟨G,rg,gg,gY⟩ := attach_ribbon_band hK.isClosed cN moved sY eY dY clear
    (fun y hy => same y ⟨hy.1,split hy.2 hy.1⟩) hε.1 sφ emb reg place edge (by
      intro x hx y hy ne eq
      exact (cover hy).resolve_left (fun hu => ne (single x hx y hu eq))) R
  refine ⟨G,rg,?_,gY⟩
  intro y hy
  by_cases hn : y ∈ N
  · exact (gY y hn).self_of_nhds
  · have hy' := hy.1
    rw [(hK.isClosed.union cN.isClosed).closure_eq] at hy'
    have hk := hy'.resolve_right hn
    have hf : y ∈ frontier K := ⟨subset_closure hk,fun hi => hy.2
      (interior_mono (subset_union_left (t := N)) hi)⟩
    exact (gg y hk).self_of_nhds.trans (((fixW (f y) (subset_closure (dW
      (mem_image_of_mem f (Or.inl hf))))).self_of_nhds).trans (marked hf))

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
