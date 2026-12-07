import Submission.P2M.Context_09dd7c0305064f63b408fef20fd2fe98
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
                                         
                                            

open Topology Filter Set

theorem _root_.P2M_Sol_5cb7e5d068334b0e8f3c551db6c2d57d.solution {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    (f : X → Z) (g : Y → Z) (a : X) (b : Y) (K : Set Y)
    (hK : IsCompact K) (hKb : K ∈ 𝓝 b)
    (hg : ContinuousOn g K) (hginj : InjOn g K)
    (hf : ∀ᶠ x in 𝓝 a, ContinuousAt f x) (hcenter : f a = g b)
    (himage : Filter.map f (𝓝 a) ≤ Filter.map g (𝓝 b)) :
    ∃ h : X → Y, h a = b ∧ (∀ᶠ x in 𝓝 a, ContinuousAt h x) ∧
      (g ∘ h =ᶠ[𝓝 a] f) ∧
      ∀ k : X → Y, k a = b → ContinuousAt k a →
        (g ∘ k =ᶠ[𝓝 a] f) → k =ᶠ[𝓝 a] h := by
  classical
  let gK : K → Z := fun y => g y
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hgK : Continuous gK := hg.domRestrict
  have hgi : Function.Injective gK := by
    intro y z hyz
    exact Subtype.ext (hginj y.property z.property hyz)
  let e : K ≃ₜ range gK := (hgK.isClosedEmbedding hgi).isEmbedding.toHomeomorph
  let j : Z → Y := fun z => if hz : z ∈ range gK then (e.symm ⟨z, hz⟩ : Y) else b
  have hjleft (y : Y) (hy : y ∈ K) : j (g y) = y := by
    have hyR : g y ∈ range gK := ⟨⟨y, hy⟩, rfl⟩
    dsimp only [j]
    rw [dif_pos hyR]
    change ((e.symm (e ⟨y, hy⟩) : K) : Y) = y
    rw [e.symm_apply_apply]
  have hjright (z : Z) (hz : z ∈ range gK) : g (j z) = z := by
    dsimp only [j]
    rw [dif_pos hz]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
  have hjcont : ContinuousOn j (range gK) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (fun z : range gK => j z) = fun z => ((e.symm z : K) : Y) := by
      funext z
      exact dif_pos z.property
    change Continuous (fun z : range gK => j z)
    rw [hfun]
    exact continuous_subtype_val.comp e.symm.continuous
  have hR : ∀ᶠ x in 𝓝 a, f x ∈ range gK := by
    apply himage
    change ∀ᶠ y in 𝓝 b, g y ∈ range gK
    filter_upwards [hKb] with y hy
    exact ⟨⟨y, hy⟩, rfl⟩
  let h : X → Y := j ∘ f
  have hh0 : h a = b := by
    change j (f a) = b
    rw [hcenter]
    exact hjleft b (mem_of_mem_nhds hKb)
  have hhcont : ∀ᶠ x in 𝓝 a, ContinuousAt h x := by
    filter_upwards [hf, hR.eventually_nhds] with x hfx hRx
    exact (hjcont (f x) hRx.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hfx, hRx⟩)
  have hheq : g ∘ h =ᶠ[𝓝 a] f := hR.mono fun x hx => hjright (f x) hx
  refine ⟨h, hh0, hhcont, hheq, ?_⟩
  intro k hk0 hkc hkeq
  have hkK : ∀ᶠ x in 𝓝 a, k x ∈ K := by
    exact (show Tendsto k (𝓝 a) (𝓝 b) from hk0 ▸ hkc).eventually hKb
  have hhK : ∀ᶠ x in 𝓝 a, h x ∈ K := by
    exact (show Tendsto h (𝓝 a) (𝓝 b) from hh0 ▸ hhcont.self_of_nhds).eventually hKb
  filter_upwards [hkK, hhK, hkeq, hheq] with x hkx hhx hek heh
  exact hginj hkx hhx (hek.trans heh.symm)

