import Submission.P2M.Context_a88a6bb259a1463ba64f1228887a1d7d
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Bases
                                                   
                                            
                             

open Topology TopologicalSpace Filter Set

theorem _root_.P2M_Sol_fc217c4373094855b44b006cd8d7b7e1.solution {H I : Type*} [TopologicalSpace H]
    (U : I → Set H) (hU : ∀ i, IsOpen (U i))
    (R : Setoid (Σ i, U i))
    (hinj : ∀ i (z w : U i), R.r ⟨i, z⟩ ⟨i, w⟩ → z = w)
    (hlocal : ∀ (p q : Σ i, U i), R.r p q →
      ∃ e : OpenPartialHomeomorph H H,
        p.2.1 ∈ e.source ∧ e p.2.1 = q.2.1 ∧
        ∃ hs : e.source ⊆ U p.1, ∃ ht : e.target ⊆ U q.1,
          ∀ z (hz : z ∈ e.source),
            R.r ⟨p.1, ⟨z, hs hz⟩⟩ ⟨q.1, ⟨e z, ht (e.map_source hz)⟩⟩) :
    IsOpenMap (Quotient.mk R) ∧
      (∀ i, IsOpenEmbedding (fun z : U i => Quotient.mk R ⟨i, z⟩)) ∧
      (T2Space (Quotient R) ↔
        IsClosed {p : (Σ i, U i) × (Σ i, U i) | R.r p.1 p.2}) ∧
      (SecondCountableTopology (Σ i, U i) → SecondCountableTopology (Quotient R)) := by
  have hopen : IsOpenMap (Quotient.mk R) := by
    intro S hS
    apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
    rw [isOpen_sigma_iff]
    intro i
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨q, hq, hqz⟩ := hz
    have hrel : R.r ⟨i, z⟩ q := Quotient.exact hqz.symm
    obtain ⟨e, hez, heq, hs, ht, heR⟩ := hlocal ⟨i, z⟩ q hrel
    let W : Set H := (Subtype.val : U q.1 → H) ''
      ((fun w : U q.1 => (⟨q.1, w⟩ : Σ i, U i)) ⁻¹' S)
    have hW : IsOpen W :=
      (hU q.1).isOpenMap_subtype_val _ (hS.preimage continuous_sigmaMk)
    have hqW : q.2.1 ∈ W := ⟨q.2, hq, rfl⟩
    have hecont : ContinuousAt e z.1 := e.continuousOn.continuousAt (e.open_source.mem_nhds hez)
    have hnear : ∀ᶠ t in 𝓝 z.1, t ∈ e.source ∧ e t ∈ W :=
      inter_mem (e.open_source.mem_nhds hez)
        (hecont (show W ∈ 𝓝 (e z.1) by simpa only [heq] using hW.mem_nhds hqW))
    have hnear' := continuous_subtype_val.continuousAt hnear
    filter_upwards [hnear'] with t htnear
    obtain ⟨w, hw, hew⟩ := htnear.2
    refine ⟨⟨q.1, w⟩, hw, ?_⟩
    apply Quotient.sound
    have hrel' := R.symm (heR t.1 htnear.1)
    simpa only [← hew] using hrel'
  refine ⟨hopen, ?_, ?_, ?_⟩
  · intro i
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (show Continuous (fun z : U i => Quotient.mk R ⟨i, z⟩) from
        continuous_quotient_mk'.comp continuous_sigmaMk)
      (fun z w h => hinj i z w (Quotient.exact h)) ?_
    exact hopen.comp (show IsOpenMap (fun z : U i => (⟨i, z⟩ : Σ i, U i)) from
      isOpenMap_sigmaMk (σ := fun i => U i) (i := i))
  · have hq : IsOpenQuotientMap (Quotient.mk R) :=
      IsOpenQuotientMap.of_isOpenMap_isQuotientMap hopen isQuotientMap_quotient_mk'
    simpa only [Quotient.eq] using t2Space_iff_of_isOpenQuotientMap hq
  · intro hcount
    let := hcount
    exact isQuotientMap_quotient_mk'.secondCountableTopology hopen

