import Submission.Lib.MarkedSuperlevels
import Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab.FloorDomain
import Submission.Lib.RibbonImmersion
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates

namespace Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab

open Function Set Filter Topology LeanEval.KnotTheory
open Lib.RibbonSurface Lib.BandedUnlink Lib.RibbonImmersion Lib.MarkedSuperlevels
open Piccirillo__sliceOfTraceEmbedding (RegularAt regularAt_of_leftInverse)
open scoped ContDiff Topology Manifold

private theorem reg_diffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₘ[ℝ] E) (x : E) : RegularAt e x :=
  regularAt_of_leftInverse (g := e.symm) e.contMDiff.contDiff.contDiffAt
    (e.symm.contMDiff.contDiff.differentiable (by decide) _) (Eventually.of_forall e.symm_apply_apply)

/-- Changing both parameters and spatial coordinates transports every double
rectangle, including its incidences with the boundary. -/
theorem transport_ribbon {K : Set Plane} {g : Plane → R3} (hr : IsRibbon K g)
    (p : Plane ≃ₘ[ℝ] Plane) (H : R3 ≃ₘ[ℝ] R3) :
    IsRibbon (p '' K) (H ∘ g ∘ p.symm) := by
  obtain ⟨sg,img,n,q,sq,iq,jq,feet,dbl⟩ := hr
  have jp : Injective (p : Plane → Plane) := p.injective
  have jH : Injective (H : R3 → R3) := H.injective
  refine ⟨H.contMDiff.contDiff.comp (sg.comp p.symm.contMDiff.contDiff),?_,n,fun b i => p ∘ q b i,
    fun b i => p.contMDiff.contDiff.comp (sq b i),?_,jp.comp jq,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hx' : p.symm (p x) ∈ K := by rwa [p.symm_apply_apply]
    have im : RegularAt g (p.symm (p x)) := ⟨sg.contDiffAt,img _ hx'⟩
    exact ((reg_diffeo H _).comp (im.comp (reg_diffeo p.symm _))).inj
  · intro b i u hu
    exact ((reg_diffeo p _).comp (show RegularAt (q b i) u from ⟨(sq b i).contDiffAt,iq b i u hu⟩)).inj
  · intro b i u hu
    obtain ⟨hk,hf⟩ := feet b i u hu
    refine ⟨mem_image_of_mem p hk,?_⟩
    have image : p '' frontier K = frontier (p '' K) := p.toHomeomorph.image_frontier K
    change p (q b i u) ∈ frontier (p '' K) ↔ _
    rwa [← image,jp.mem_set_image]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    have h := dbl x hx y hy (fun e => hxy (congrArg p e))
    simpa only [comp_apply,p.symm_apply_apply,jH.eq_iff,jp.eq_iff] using h

theorem realization_of_superlevel_match {D : Set Plane} {F : Plane → R3 × ℝ} {c e : ℝ}
    (hm : SuperlevelMatch D F c e)
    (hr : ∃ g, IsRibbon {x ∈ D | c ≤ (F x).2} g ∧ EqOn g (Prod.fst ∘ F) {x ∈ D | (F x).2 = c}) :
    ∃ g, IsRibbon {x ∈ D | e ≤ (F x).2} g ∧ EqOn g (Prod.fst ∘ F) {x ∈ D | (F x).2 = e} := by
  obtain ⟨p,H,hp,hl,hh⟩ := hm
  obtain ⟨g,r,ag⟩ := hr
  refine ⟨H ∘ g ∘ p.symm,hp ▸ transport_ribbon r p H,?_⟩
  intro y hy
  rw [← hl] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact (by simpa only [comp_apply,p.symm_apply_apply,ag hx] using hh x hx.1 hx.2)

/-- Propagates a spatial ribbon immersion down any closed interval of regular
heights, keeping its specified parametrization on the entire new boundary. -/
theorem regular_ribbon_step {d : ℕ} {F : Plane → R3 × ℝ} (sF : ContDiff ℝ ∞ F)
    (jF : InjOn F (domain d)) (imF : ∀ x ∈ domain d, Injective (fderiv ℝ F x))
    (floor : ∀ x ∈ domain d, 0 ≤ (F x).2 ∧ ((F x).2 = 0 ↔ x ∈ rim d))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (reg : ∀ x ∈ domain d, (F x).2 ∈ Icc a b → fderiv ℝ (Prod.snd ∘ F) x ≠ 0) :
    RealizedAbove d F b → RealizedAbove d F a :=
  realization_of_superlevel_match (match_regular_superlevels (Lib.BranchedCoverSheets.domain_compact d) sF jF imF
    (fun x hx => reg x hx.1 hx.2) (domain_slab_side sF.snd floor ha hab reg)
    (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab))

end Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab
