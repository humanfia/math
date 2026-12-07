-- Adapted from o046/x0235, commit 23a0a58, Submission/Obl/Piccirillo__braidRibbonSurface/RelativePiercings.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.BandRectangles
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.CorePerturbation
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.DoubleLocus
import Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab.RibbonTransport

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Set Function Filter Topology LeanEval.KnotTheory MeasureTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion Submission.Lib.MarkedSuperlevels
open scoped ContDiff Topology Manifold

/-- The middle of a framed attaching arc is disjoint from the marked boundary.
By moving the old ribbon surface relative to a closed protected set, every
intersection with the entire narrow band acquires a pair of embedded unit
rectangles. The old-side rectangles miss every old double arc. -/
theorem arrange_small_ribbon_piercings {K : Set Plane} (compact : IsCompact K) {f : Plane → R3}
    (ribbon : IsRibbon K f) {B : Plane → R3} (smooth : ContDiff ℝ ∞ B)
    {l r : ℝ} (embedded : InjOn (fun t => B (t,0)) (Icc l r))
    (regular : ∀ t ∈ Icc l r, Injective (fderiv ℝ B (t,0)))
    {S : Set R3} (closed : IsClosed S) (boundary : MapsTo f (frontier K) S)
    (clear : ∀ t ∈ Icc l r, B (t,0) ∉ S) :
    ∀ τ > (0:ℝ), ∃ H : R3 ≃ₘ[ℝ] R3, (∀ x, dist (H x) x < τ) ∧ (∀ z ∈ S, (H : R3 → R3) =ᶠ[𝓝 z] id) ∧
      IsRibbon K (H ∘ f) ∧ ∃ δ > 0, ∀ ε ∈ Ioc 0 δ,
        Nonempty (BandRectangles K (doubleLocus K f)ᶜ (Icc l r) (H ∘ f) B ε) := by
  intro τ hτ
  let J := Icc l r
  let c (t : ℝ) := B (t,0)
  have sc : ContDiff ℝ ∞ c := smooth.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨β,sβ,hβ,supp,one⟩ := compact_germ_extension (f := fun _ : R3 => (1:ℝ))
    (isCompact_Icc.image sc.continuous) closed.isOpen_compl
    (show c '' J ⊆ Sᶜ from fun _ ⟨t,ht,eq⟩ => eq ▸ clear t ht) contDiffOn_const
  let T (p : R3 × R3) := p.2 + β p.2 • p.1
  have sT : ContDiff ℝ ∞ T := contDiff_snd.add ((sβ.comp contDiff_snd).smul contDiff_fst)
  let U := {v : R3 | ∃ e : R3 ≃ₘ[ℝ] R3, ∀ z, e z = T (v,z)}
  have u0 : U ∈ 𝓝 0 := eventually_diffeomorph sT (fun z => by simp [T]) hβ (by
    intro v z hz
    simp [T, image_eq_zero_of_notMem_tsupport hz])
  obtain ⟨cd,n,a,sa,cov⟩ := ribbon_double_curves ribbon
  have near : ∀ᶠ v in 𝓝 (0:R3), ∀ z ∈ tsupport β, dist (T (v,z)) z < τ := by
    apply hβ.eventually_forall_of_forall_eventually
    intro z _
    apply (isOpen_lt (sT.continuous.dist continuous_snd) continuous_const).mem_nhds
    simpa [T] using hτ
  let A := {v : R3 | ∀ z, dist (T (v,z)) z < τ}
  have a0 : A ∈ 𝓝 0 := by
    filter_upwards [near] with v hv z
    by_cases hz : z ∈ tsupport β
    · exact hv z hz
    · simpa [T,image_eq_zero_of_notMem_tsupport hz] using hτ
  let bad (t : ℝ) := (fun x => f x - c t) '' K
  have null (t) : volume (bad t) = 0 :=
    Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.null_planar_image
      (fun x _ => (ribbon.1.differentiable (by decide) x).sub_const (c t))
  have pos : volume ((U ∩ A) \ (bad l ∪ bad r)) ≠ 0 := by
    rw [measure_sdiff_null (measure_union_null (null l) (null r))]
    exact (volume.measure_pos_of_mem_nhds (inter_mem u0 a0)).ne'
  obtain ⟨v,⟨⟨⟨e,de⟩,hv⟩,ends⟩,transv,avoid⟩ := perturb_core_in ribbon.1 sc
    (b := fun _ => 1) contDiff_const a (fun i => (sa i).differentiable (by decide)) pos
  have onS (z : R3) (hz : z ∈ S) : (e : R3 → R3) =ᶠ[𝓝 z] id := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport β from
      fun h => supp h hz)] with y hy
    simp [de,T,hy]
  have shift {t : ℝ} (ht : t ∈ J) : (e : R3 → R3) =ᶠ[𝓝 (c t)] fun z => z+v := by
    filter_upwards [one (c t) (mem_image_of_mem c ht)] with y hy
    simp [de,T,hy]
  have shifted {t : ℝ} (ht : t ∈ J) : e (c t) = c t + v := (shift ht).self_of_nhds
  have ordinary {x : Plane} {t : ℝ} (ht : t ∈ J) (he : f x = e (c t)) :
      x ∉ doubleLocus K f := by
    intro h
    obtain ⟨i,s,hs⟩ := mem_iUnion.mp (cov (mem_image_of_mem f h))
    apply avoid t one_ne_zero i
    exact ⟨s, by simpa only [one_smul] using hs.trans (he.trans (shifted ht))⟩
  let B' := (e : R3 → R3) ∘ B
  have core : InjOn (fun t => B' (t,0)) J := fun _ hi _ hj eq => embedded hi hj (e.injective eq)
  have unique : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ J, f x = B' (t,0) → f y = B' (t,0) → x = y := by
    intro x hx y hy t ht h₁ h₂
    by_contra hn
    exact ordinary ht h₁ ⟨hx,y,hy,hn,h₁.trans h₂.symm⟩
  obtain ⟨δ,hδ,rects⟩ := band_rectangles compact isCompact_Icc cd.isClosed.isOpen_compl ribbon.1
    (e.contMDiff.contDiff.comp smooth) core unique (by
      intro x hx t ht hit
      have eq : f x = c t + v := hit.trans (shifted ht)
      have diff : f x - c t = v := by rw [eq]; abel
      have interiorX : x ∈ interior K := by
        by_contra hn
        have hs := boundary (show x ∈ frontier K from ⟨subset_closure hx,hn⟩)
        exact clear t ht (e.injective ((onS _ hs).self_of_nhds.trans hit) ▸ hs)
      have interiorT : t ∈ interior (Icc l r) := by
        rw [interior_Icc]
        exact ⟨ht.1.lt_of_ne (fun eq => ends (Or.inl ⟨x,hx,eq ▸ diff⟩)),
          ht.2.lt_of_ne (fun eq => ends (Or.inr ⟨x,hx,eq ▸ diff⟩))⟩
      have germ : (fun p : Plane × ℝ => f p.1 - B' (p.2,0)) =ᶠ[𝓝 (x,t)]
          fun p => f p.1 - (c p.2 + (1:ℝ) • v) := by
        filter_upwards [((sc.continuous.comp continuous_snd).continuousAt
          (x := (x,t))).eventually (shift ht)] with p hp
        simp only [B',comp_apply,one_smul]
        exact congrArg (f p.1 - ·) hp
      have gb : B' =ᶠ[𝓝 (t,0)] fun p => B p + v :=
        (smooth.continuous.continuousAt (x := (t,0))).eventually (shift ht)
      refine ⟨⟨interiorX,ordinary ht hit⟩,interiorT,?_,?_⟩
      · rw [germ.fderiv_eq]
        exact transv x t one_ne_zero (by simpa only [one_smul] using eq)
      · rw [gb.fderiv_eq, show fderiv ℝ (fun p => B p + v) (t,0) = _ from
          ((smooth.differentiable (by decide) (t,0)).hasFDerivAt.add_const v).fderiv]
        exact regular t ht)
  refine ⟨e.symm,?_,?_,?_,δ,hδ,?_⟩
  · intro x
    have h := hv (e.symm x)
    rw [← de,e.apply_symm_apply,dist_comm] at h
    exact h
  · intro z hz
    filter_upwards [onS z hz] with y hy
    exact e.symm_apply_eq.mpr hy.symm
  · have h := Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab.transport_ribbon ribbon
      (Diffeomorph.refl ..) e.symm
    simpa using h
  · intro ε hε
    obtain ⟨R⟩ := rects ε hε
    exact ⟨{ R with
      collisions := fun x hx t ht s hs => (e.symm_apply_eq).trans (R.collisions x hx t ht s hs) }⟩


/-- Relative ribbon piercings without specifying a displacement bound. -/
theorem arrange_ribbon_piercings {K : Set Plane} (compact : IsCompact K) {f : Plane → R3}
    (ribbon : IsRibbon K f) {B : Plane → R3} (smooth : ContDiff ℝ ∞ B)
    {l r : ℝ} (embedded : InjOn (fun t => B (t,0)) (Icc l r))
    (regular : ∀ t ∈ Icc l r, Injective (fderiv ℝ B (t,0)))
    {S : Set R3} (closed : IsClosed S) (boundary : MapsTo f (frontier K) S)
    (clear : ∀ t ∈ Icc l r, B (t,0) ∉ S) :
    ∃ H : R3 ≃ₘ[ℝ] R3, (∀ z ∈ S, (H : R3 → R3) =ᶠ[𝓝 z] id) ∧
      IsRibbon K (H ∘ f) ∧ ∃ δ > 0, ∀ ε ∈ Ioc 0 δ,
        Nonempty (BandRectangles K (doubleLocus K f)ᶜ (Icc l r) (H ∘ f) B ε) := by
  obtain ⟨H,_,fix,rib,rest⟩ := arrange_small_ribbon_piercings compact ribbon smooth embedded
    regular closed boundary clear 1 zero_lt_one
  exact ⟨H,fix,rib,rest⟩

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
