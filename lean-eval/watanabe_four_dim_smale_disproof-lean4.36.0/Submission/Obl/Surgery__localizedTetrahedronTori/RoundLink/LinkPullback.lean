-- Adapted from LOT o012/x0027, fe75cf2, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/LinkPullback.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.LinkCharts
import Submission.Obl.Configuration__existsClutchingPropagator.Geometry

/-!
# The normalized product identity for arbitrary moving link coordinates

A smooth map into the circle times the two-sphere pulls the link primitive
back to the difference of the actual chord angular form and the normalized
product form. This includes all parameter directions at both poles.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink

open Set Filter Topology
open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem pull_germ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (α : ThreeForm Y) {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) : pull f α x = pull g α x := by
  simp only [pull,h.eq_of_nhds,h.fderiv_eq]

private theorem pull_zero_at {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {α : ThreeForm Y} {x : X} (h : α (f x) = 0) : pull f α x = 0 := by
  ext w
  simp [pull,h]

private theorem pole_data {p : LinkPair} (hp : p ∈ linkDomain) (h : parallelPhase p = 0) :
    p.2 0^2 = 1 ∧ p.2 1 = 0 ∧ p.2 2 = 0 := by
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  change p.2 1 = 0 at h₁
  change p.2 2 = 0 at h₂
  exact ⟨by simpa [h₁,h₂] using (unit_equations hp).2,h₁,h₂⟩

/-- A smooth ambient three-form whose pullback vanishes in regular link
coordinates vanishes along every smooth family in the link. -/
theorem pull_zero_of_link_chart (α : ThreeForm LinkPair)
    (hα : ∀ p ∈ linkDomain, ContDiffAt ℝ ∞ α p)
    (hc : ∀ u : LinkCoordinates, u 1 ∈ Ioo 0 2 → pull linkParameters α u = 0)
    {U : Set X} (hU : IsOpen U) (G : X → LinkPair) (hG : ContDiffOn ℝ ∞ G U)
    (hmem : MapsTo G U linkDomain) {x : X} (hx : x ∈ U) : pull G α x = 0 := by
  have hs (y : X) (hy : y ∈ U) := hG.contDiffAt (hU.mem_nhds hy)
  have reg (y : X) (hy : y ∈ U) (hr : parallelPhase (G y) ≠ 0) : pull G α y = 0 := by
    let a := linkAnglesAt (G y) ∘ G
    have ha := (linkAnglesAt_smooth (hmem hy) hr).comp y (hs y hy)
    have hh : a y 1 ∈ Ioo 0 2 := height_regular (hmem hy) hr
    have hg : linkParameters ∘ a =ᶠ[𝓝 y] G := by
      filter_upwards [hU.mem_nhds hy, (parallelPhase_smooth.continuous.continuousAt.comp
        (hs y hy).continuousAt).eventually_ne hr] with w hw hrw
      exact linkAnglesAt_param (hmem hy) (hmem hw) hr hrw
    rw [← pull_germ α hg,← pull_compose α (ha.differentiableAt (by simp))
      ((smoothAt_linkParameters hh).differentiableAt (by simp))]
    exact pull_zero_at (hc _ hh)
  by_contra hn
  have hzc := (smoothAt_pull (hα _ (hmem hx)) (hs x hx)).continuousAt.eventually_ne hn
  have hz : ∀ᶠ y in 𝓝 x, parallelPhase (G y) = 0 := by
    filter_upwards [hU.mem_nhds hx,hzc] with y hy hn'
    exact not_ne_iff.mp (fun hr ↦ hn' (reg y hy hr))
  obtain ⟨hx₂,hx₁,hx₀⟩ := pole_data (hmem hx) hz.self_of_nhds
  have hax : (G x).2 0 ≠ -(G x).2 0 := by intro hh; nlinarith
  have hcont : ContinuousAt (fun y ↦ (G y).2 0) x := by
    have hg := (hs x hx).continuousAt
    fun_prop
  let j (c : LinkPlane) : LinkPair := (c,(G x).2)
  let c (y : X) := (G y).1
  have he : G =ᶠ[𝓝 x] j ∘ c := by
    filter_upwards [hU.mem_nhds hx,hz,hcont.eventually_ne hax] with y hy hzy hs'
    obtain ⟨hy₂,hy₁,hy₀⟩ := pole_data (hmem hy) hzy
    refine Prod.ext (by rfl) ?_
    change (G y).2 = (G x).2
    ext i
    fin_cases i
    · exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hy₂.trans hx₂.symm)).resolve_right hs'
    · exact hy₁.trans hx₁.symm
    · exact hy₀.trans hx₀.symm
  have hj : DifferentiableAt ℝ j (c x) := differentiableAt_id.prodMk (differentiableAt_const _)
  have hcz : pull j α (c x) = 0 := by
    ext w
    apply (pull j α (c x)).toAlternatingMap.map_linearDependent
    intro hli
    have hh := hli.fintype_card_le_finrank
    simp at hh
  exact hn (by rw [pull_germ α he,← pull_compose α ((hs x hx).fst.differentiableAt (by simp)) hj];
               exact pull_zero_at hcz)

/-- The intrinsic primitive identity on an entire parametrized family of
circle-sphere pairs, including points mapping to either pole. -/
theorem pull_roundLinkPrimitive {U : Set X} (hU : IsOpen U) (G : X → LinkPair)
    (hG : ContDiffOn ℝ ∞ G U) (hmem : MapsTo G U linkDomain) {x : X} (hx : x ∈ U) :
    extDeriv (fun y ↦ (roundLinkPrimitive (G y)).compContinuousLinearMap (fderiv ℝ G y)) x =
      pull (linkChord 1 ∘ G) normalizedAngular x - pull G linkProductForm x := by
  let α : ThreeForm LinkPair := fun p ↦ extDeriv roundLinkPrimitive p -
    pull (linkChord 1) normalizedAngular p + linkProductForm p
  have hs (p : LinkPair) (hp : p ∈ linkDomain) : ContDiffAt ℝ ∞ α p := by
    have hd := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ LinkPair ℝ).contDiff.contDiffAt.comp p
      ((roundLinkPrimitive_smooth hp).fderiv_right (m := ∞) (by simp))
    exact (hd.sub (smoothAt_pull (smooth_normalizedAngular (linkChord_ne_zero (by norm_num) (by norm_num) hp))
      smooth_linkChord.contDiffAt)).add linkProductForm_smooth.contDiffAt
  have hc (u : LinkCoordinates) (hu : u 1 ∈ Ioo 0 2) : pull linkParameters α u = 0 := by
    rw [show α = _ from rfl,pull_add,pull_sub,link_form_difference hu,
      pull_compose normalizedAngular (differentiableAt_linkParameters hu) (smooth_linkChord.contDiffAt.differentiableAt (by simp))]
    change _ - pull parametrizedChord normalizedAngular u + _ = 0
    abel
  have hz := pull_zero_of_link_chart α hs hc hU G hG hmem hx
  have hGx := hG.contDiffAt (hU.mem_nhds hx)
  rw [show α = _ from rfl,pull_add,pull_sub,pull_compose normalizedAngular
    (hGx.differentiableAt (by simp)) (smooth_linkChord.contDiffAt.differentiableAt (by simp))] at hz
  rw [extDeriv_pullback ((roundLinkPrimitive_smooth (hmem hx)).differentiableAt (by simp)) hGx (by simp)]
  change pull G (extDeriv roundLinkPrimitive) x = _
  calc
    _ = (pull G (extDeriv roundLinkPrimitive) x - pull (linkChord 1 ∘ G) normalizedAngular x +
        pull G linkProductForm x) + (pull (linkChord 1 ∘ G) normalizedAngular x - pull G linkProductForm x) := by abel
    _ = _ := by rw [hz,zero_add]

end

end Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink
