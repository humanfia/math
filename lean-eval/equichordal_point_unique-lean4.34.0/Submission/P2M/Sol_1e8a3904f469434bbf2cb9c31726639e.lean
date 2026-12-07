import Submission.P2M.Context_00cece4c5cd14423a6941bb45761c74b
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGerm_relation_isClosed_of_analytic_charts
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.OpenPartialHomeomorph.Composition
                                                                  
                                                                                              
                                                        
                                                         

open Geometry.Equichordal
open Topology Filter Set

theorem _root_.P2M_Sol_1e8a3904f469434bbf2cb9c31726639e.solution {I M E : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : I → Set ℂ) (f : I → ℂ → M)
    (hU : ∀ i, IsOpen (U i)) (hf : ∀ i, ContinuousOn (f i) (U i))
    (c : M → OpenPartialHomeomorph M E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ i z, z ∈ U i → AnalyticAt ℂ ((c (f i z)) ∘ f i) z)
    (hinj : ∀ i, InjOn (f i) (U i)) :
    IsClosed {p : (Σ i, U i) × (Σ i, U i) | (imageGermSetoid U f).r p.1 p.2} := by
  classical
  let X := Σ i, U i
  let F : X → M := fun p => f p.1 p.2.1
  have hF : Continuous F := continuous_sigma (fun i => (hf i).domRestrict)
  let s : X → OpenPartialHomeomorph ℂ X := fun p => by
    letI : Nonempty (U p.1) := ⟨p.2⟩
    exact ((hU p.1).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : U p.1 → ℂ)).symm.trans
        ((IsOpenEmbedding.sigmaMk (σ := fun i => U i) (i := p.1)).toOpenPartialHomeomorph
          (fun z : U p.1 => (⟨p.1, z⟩ : X)))
  have hsource : ∀ p, (s p).source = U p.1 := by
    intro p
    simp [s]
  have hparam : ∀ p (z : U p.1), s p z.1 = (⟨p.1, z⟩ : X) := by
    intro p z
    simp only [s, OpenPartialHomeomorph.trans_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hs : ∀ p, p ∈ (s p).target := by
    intro p
    simpa only [hparam] using (s p).map_source
      (show p.2.1 ∈ (s p).source by rw [hsource]; exact p.2.2)
  have hinverse : ∀ p, (s p).symm p = p.2.1 := by
    intro p
    simpa only [hparam] using
      (s p).left_inv (show p.2.1 ∈ (s p).source by rw [hsource]; exact p.2.2)
  have hnear : ∀ p, F ∘ s p =ᶠ[𝓝 p.2.1] f p.1 := by
    intro p
    filter_upwards [(hU p.1).mem_nhds p.2.2] with z hz
    change F (s p z) = f p.1 z
    rw [hparam p ⟨z, hz⟩]
  have hcoord : ∀ p, (c (F p) ∘ F ∘ s p) =ᶠ[𝓝 p.2.1] (c (F p) ∘ f p.1) := by
    intro p
    exact (hnear p).fun_comp (c (F p))
  have hanalytic : ∀ p, AnalyticAt ℂ (c (F p) ∘ F ∘ s p) ((s p).symm p) := by
    intro p
    rw [hinverse]
    exact (han p.1 p.2.1 p.2.2).congr (hcoord p).symm
  have hnon : ∀ p, ¬ ∀ᶠ z in 𝓝 ((s p).symm p),
      c (F p) (F (s p z)) = c (F p) (F p) := by
    intro p h
    rw [hinverse] at h
    have hcnear : ∀ᶠ z in 𝓝 p.2.1, f p.1 z ∈ (c (F p)).source :=
      ((hf _).continuousAt ((hU _).mem_nhds p.2.2))
        ((c (F p)).open_source.mem_nhds (hc (F p)))
    have heq : ∀ᶠ z in 𝓝 p.2.1, z = p.2.1 := by
      filter_upwards [h, hcoord p, hcnear, (hU p.1).mem_nhds p.2.2] with z hz hcz hcZ hzU
      exact hinj p.1 hzU p.2.2
        ((c (F p)).injOn hcZ (hc (F p)) (hcz.symm.trans hz))
    obtain ⟨z, hz, hzne⟩ :=
      ((heq.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] p.2.1, z ≠ p.2.1)).exists
    exact hzne hz
  have hgerm : ∀ p, Filter.map F (𝓝 p) = Filter.map (f p.1) (𝓝 p.2.1) := by
    intro p
    have hp : p.2.1 ∈ (s p).source := by rw [hsource]; exact p.2.2
    have hm : Filter.map (s p) (𝓝 p.2.1) = 𝓝 p := by
      simpa only [hparam] using (s p).map_nhds_eq hp
    rw [← hm, Filter.map_map]
    exact Filter.map_congr (hnear p)
  have hclosed := currentImageGerm_relation_isClosed_of_analytic_charts
    F hF s hs c hc hanalytic hnon
  convert hclosed using 1
  ext ⟨p, q⟩
  change (pointedImageGerm (f p.1) p.2.1 = pointedImageGerm (f q.1) q.2.1) ↔ _
  simp only [Prod.ext_iff, pointedImageGerm, hgerm]
  rfl

