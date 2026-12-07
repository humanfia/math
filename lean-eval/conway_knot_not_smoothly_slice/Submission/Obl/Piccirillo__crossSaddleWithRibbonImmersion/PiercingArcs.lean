-- Adapted from o046/x0235, commit e16d62d, Submission/Obl/Piccirillo__braidRibbonSurface/PiercingArcs.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.IntersectionSections
import Submission.Lib.RibbonSurface

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Set Function Filter Topology LeanEval.KnotTheory Submission.Lib.RibbonSurface
open scoped ContDiff Topology

/-- A strip whose center line cuts an immersed surface transversely can be
narrowed so that every piercing runs from one long edge to the other. Both
preimage arcs are smoothly marked by the transverse strip coordinate. -/
theorem piercing_arcs {K : Set Plane} {J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J)
    {f B : Plane → R3} (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B)
    (reg : ∀ x ∈ K, ∀ t ∈ J, f x = B (t,0) →
      x ∈ interior K ∧ t ∈ interior J ∧
      Bijective (fderiv ℝ (fun p : Plane × ℝ => f p.1 - B (p.2,0)) (x,t)) ∧
      Injective (fderiv ℝ B (t,0))) :
    ∃ (m : ℕ) (a : Fin m → ℝ → Plane) (b : Fin m → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (a i) ∧ ContDiff ℝ ∞ (b i) ∧ deriv (a i) 0 ≠ 0) ∧
      ∀ᶠ s in 𝓝 0, BijOn (fun i => (a i s,b i s)) univ
        {p ∈ K ×ˢ J | f p.1 = B (p.2,s)} := by
  let H (z : ℝ × Plane × ℝ) := f z.2.1 - B (z.2.2,z.1)
  have smooth : ContDiff ℝ ∞ H :=
    (hf.comp contDiff_snd.fst).sub (hB.comp (contDiff_snd.snd.prodMk contDiff_fst))
  obtain ⟨m,P,sP,parts⟩ := compact_zero_sections smooth (hK.prod hJ) (by
    rintro ⟨x,t⟩ ⟨hx,ht⟩ zero
    have h := reg x hx t ht (sub_eq_zero.mp zero)
    exact ⟨by rw [interior_prod_eq]; exact ⟨h.1,h.2.1⟩,h.2.2.1⟩)
  have covers : ∀ᶠ s in 𝓝 0, BijOn (fun i => P i s) univ {p ∈ K ×ˢ J | f p.1 = B (p.2,s)} := by
    simpa only [H, sub_eq_zero] using parts
  let a i (s : ℝ) := (P i s).1
  let b i (s : ℝ) := (P i s).2
  refine ⟨m,a,b,fun i => ⟨(sP i).fst,(sP i).snd,?_⟩,covers⟩
  let c (z : ℝ) : Plane := (b i z,z)
  have da := ((sP i).fst.differentiable (by decide) 0).hasDerivAt
  have db := ((sP i).snd.differentiable (by decide) 0).hasDerivAt
  have dc : HasDerivAt c (deriv (b i) 0,1) 0 := db.prodMk (hasDerivAt_id 0)
  have left := (hf.differentiable (by decide) (a i 0)).hasFDerivAt.comp_hasDerivAt 0 da
  have right := (hB.differentiable (by decide) (c 0)).hasFDerivAt.comp_hasDerivAt 0 dc
  have eq : (f ∘ a i) =ᶠ[𝓝 0] (B ∘ c) := covers.mono fun s hs => (hs.mapsTo (mem_univ i)).2
  have derEq := left.unique (right.congr_of_eventuallyEq eq)
  have h0 := covers.self_of_nhds.mapsTo (mem_univ i)
  have inj := (reg _ h0.1.1 _ h0.1.2 h0.2).2.2.2
  intro zero
  change fderiv ℝ f (a i 0) (deriv (a i) 0) = fderiv ℝ B (c 0) (deriv (b i) 0,1) at derEq
  rw [zero,map_zero] at derEq
  have e : ((0,0) : Plane) = (deriv (b i) 0,1) := inj ((map_zero _).trans derEq)
  exact zero_ne_one (congrArg Prod.snd e)

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
