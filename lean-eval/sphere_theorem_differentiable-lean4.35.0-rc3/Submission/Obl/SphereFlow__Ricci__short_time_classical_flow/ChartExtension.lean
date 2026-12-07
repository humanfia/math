import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemAtlas
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SmoothGauge

/-! Extending a compactly supported coordinate diffeomorphism to the manifold. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ChartFlow

variable {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]

/-- Conjugate a coordinate map in a chart, and use the identity elsewhere. -/
noncomputable def chartLift (c : OpenPartialHomeomorph M V) (f : V → V) (x : M) : M :=
  by
  classical
  exact if x ∈ c.source then c.symm (f (c x)) else x

lemma chartLift_of_mem (c : OpenPartialHomeomorph M V) (f : V → V) {x : M}
    (hx : x ∈ c.source) : chartLift c f x = c.symm (f (c x)) := by
  classical
  exact ite_eq_left hx

lemma chartLift_of_notMem (c : OpenPartialHomeomorph M V) (f : V → V) {x : M}
    (hx : x ∉ c.source) : chartLift c f x = x := by
  classical
  exact ite_eq_right hx

lemma chartLift_mapsTo (c : OpenPartialHomeomorph M V) {f : V → V}
    (hf : MapsTo f c.target c.target) : MapsTo (chartLift c f) c.source c.source := by
  intro x hx
  rw [chartLift_of_mem c f hx]
  exact c.map_target (hf (c.map_source hx))

lemma chart_chartLift (c : OpenPartialHomeomorph M V) {f : V → V}
    (hf : MapsTo f c.target c.target) {x : M} (hx : x ∈ c.source) :
    c (chartLift c f x) = f (c x) := by
  rw [chartLift_of_mem c f hx, c.right_inv (hf (c.map_source hx))]

lemma chartLift_leftInverse (c : OpenPartialHomeomorph M V) {f g : V → V}
    (hf : MapsTo f c.target c.target) (hgf : Function.LeftInverse g f) :
    Function.LeftInverse (chartLift c g) (chartLift c f) := by
  intro x
  by_cases hx : x ∈ c.source
  · rw [chartLift_of_mem c g (chartLift_mapsTo c hf hx), chart_chartLift c hf hx,
      hgf, c.left_inv hx]
  · rw [chartLift_of_notMem c f hx, chartLift_of_notMem c g hx]

lemma chartLift_fixed_outside (c : OpenPartialHomeomorph M V) {f : V → V} {K : Set V}
    (hfix : ∀ z, z ∉ K → f z = z) {x : M} (hx : x ∉ c.symm '' K) :
    chartLift c f x = x := by
  by_cases hsource : x ∈ c.source
  · rw [chartLift_of_mem c f hsource, hfix (c x) (by
      intro hz
      exact hx ⟨c x, hz, c.left_inv hsource⟩), c.left_inv hsource]
  · exact chartLift_of_notMem c f hsource

lemma mapsTo_of_injective_fixed_outside (c : OpenPartialHomeomorph M V)
    {f : V → V} (hf : Function.Injective f) {K : Set V} (hK : K ⊆ c.target)
    (hfix : ∀ z, z ∉ K → f z = z) : MapsTo f c.target c.target := by
  intro z hz
  by_contra hnot
  have heq : f (f z) = f z := hfix (f z) (fun h => hnot (hK h))
  have heq' : f z = z := hf heq
  exact hnot (heq'.symm ▸ hz)

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (c : OpenPartialHomeomorph M V)
  (hc : ∀ x ∈ c.source, ContMDiffAt I 𝓘(ℝ, V) ∞ c x)
  (hci : ∀ z ∈ c.target, ContMDiffAt 𝓘(ℝ, V) I ∞ c.symm z)
  {K : Set V} (hK : IsCompact K) (hKt : K ⊆ c.target)

include hc hci hK hKt in
lemma chartLift_contMDiff [T2Space M] {f : V → V} (hf : ContDiff ℝ ∞ f)
    (hmap : MapsTo f c.target c.target) (hfix : ∀ z, z ∉ K → f z = z) :
    ContMDiff I I ∞ (chartLift c f) := by
  have hcompact : IsCompact (c.symm '' K) := hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  intro x
  by_cases hx : x ∈ c.source
  · have hz := hmap (c.map_source hx)
    apply ((hci _ hz).comp x (hf.contMDiff.contMDiffAt.comp x (hc x hx))).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact chartLift_of_mem c f hy
  · have hxK : x ∉ c.symm '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hx (c.map_target (hKt hz))
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact chartLift_fixed_outside c hfix hy

/-- A coordinate diffeomorphism fixed off a compact part of a chart extends smoothly. -/
noncomputable def liftDiffeomorph [T2Space M] (f : V ≃ₘ[ℝ] V)
    (hfix : ∀ z, z ∉ K → f z = z) : M ≃ₘ⟮I, I⟯ M := by
  have hfixi : ∀ z, z ∉ K → f.symm z = z := by
    intro z hz
    apply f.injective
    change f (f.symm z) = f z
    rw [f.apply_symm_apply, hfix z hz]
  have hmap := mapsTo_of_injective_fixed_outside c f.injective hKt hfix
  have hmapi := mapsTo_of_injective_fixed_outside c f.symm.injective hKt hfixi
  exact {
    toFun := chartLift c f
    invFun := chartLift c f.symm
    left_inv := chartLift_leftInverse c hmap f.symm_apply_apply
    right_inv := chartLift_leftInverse c hmapi f.apply_symm_apply
    contMDiff_toFun := chartLift_contMDiff c hc hci hK hKt
      (contMDiff_iff_contDiff.mp f.contMDiff) hmap hfix
    contMDiff_invFun := chartLift_contMDiff c hc hci hK hKt
      (contMDiff_iff_contDiff.mp f.symm.contMDiff) hmapi hfixi }

include hc hci hK hKt in
lemma chartLift_jointlySmooth [T2Space M] {D : Set ℝ} {f : ℝ → V → V}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (D ×ˢ univ))
    (hmap : ∀ t ∈ D, MapsTo (f t) c.target c.target)
    (hfix : ∀ t ∈ D, ∀ z, z ∉ K → f t z = z) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => chartLift c (f p.1) p.2) (D ×ˢ univ) := by
  have hcompact : IsCompact (c.symm '' K) := hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  intro p hp
  by_cases hx : p.2 ∈ c.source
  · have harg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × V) ∞
        (fun q : ℝ × M => (q.1, c q.2)) (D ×ˢ univ) p :=
      contMDiffWithinAt_fst.prodMk_space ((hc p.2 hx).comp_contMDiffWithinAt p contMDiffWithinAt_snd)
    have hf' : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
        (fun q : ℝ × M => f q.1 (c q.2)) (D ×ˢ univ) p :=
      (hf.contMDiffOn (p.1, c p.2) ⟨hp.1, mem_univ _⟩).comp p harg
        (fun (q : ℝ × M) (hq : q ∈ D ×ˢ univ) => ⟨hq.1, mem_univ _⟩)
    apply ((hci _ (hmap p.1 hp.1 (c.map_source hx))).comp_contMDiffWithinAt p hf').congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [continuousWithinAt_snd (c.open_source.mem_nhds hx)] with q hq
    exact chartLift_of_mem c (f q.1) hq
  · have hxK : p.2 ∉ c.symm '' K := by
      rintro ⟨z, hz, hz'⟩
      exact hx (hz' ▸ c.map_target (hKt hz))
    apply contMDiffWithinAt_snd.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [continuousWithinAt_snd (hcompact.isClosed.isOpen_compl.mem_nhds hxK),
      self_mem_nhdsWithin] with q hq hqD
    exact chartLift_fixed_outside c (hfix q.1 hqD.1) hq

include hc hci in
lemma chart_mfderiv_leftInverse {x : M} (hx : x ∈ c.source) (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, V) I c.symm (c x) (mfderiv I 𝓘(ℝ, V) c x v) = v := by
  have hchain := mfderiv_comp x
    ((hci _ (c.map_source hx)).mdifferentiableAt (by simp))
    ((hc x hx).mdifferentiableAt (by simp))
  have heq : c.symm ∘ c =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact c.left_inv hy
  rw [heq.mfderiv_eq, mfderiv_id] at hchain
  exact congrArg (fun L : E →L[ℝ] E => L v) hchain.symm

end Smooth
end ChartFlow
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
