import Submission.P2M.Context_a2f01cbbff024d8b9d1ab0eef39186a1
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Submission.Theorems.Thm_Geometry_Equichordal_contMDiffOn_openPartialHomeomorph_symm
                                                                    
                                                                               

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_09f04d4d4d9547198a088a345db33007.solution {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ω (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    [ChartedSpace ℂ (DirectLimit X f)] [IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f)]
    (hq : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)))
    {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ω N]
    (u : ∀ i, X i → N) (hu : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (u i))
    (hcompat : ∀ i j h x, u i x = u j (f i j h x)) :
    ∃! g : DirectLimit X f → N,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g ∧
      ∀ i (x : X i), g ⟦⟨i, x⟩⟧ = u i x := by
  let q : ∀ i, X i → DirectLimit X f := fun i x => ⟦⟨i, x⟩⟧
  let g := DirectLimit.lift f u hcompat
  have hqo := directLimit_open_embeddings X f hf
  refine ⟨g, ⟨?_, fun _ _ => rfl⟩, ?_⟩
  · intro z
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk f z
    let : Nonempty (X i) := ⟨x⟩
    let e := (hqo i).toOpenPartialHomeomorph (q i)
    have he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source := (hq i).contMDiffOn
    have hi := contMDiffOn_openPartialHomeomorph_symm e he
    have hy : q i x ∈ e.target := by
      change q i x ∈ q i '' univ
      exact mem_image_of_mem _ (mem_univ x)
    have hx : e.symm (q i x) = x := (hqo i).toOpenPartialHomeomorph_left_inv
    have hc := (hu i x).comp_of_eq (hi.contMDiffAt (e.open_target.mem_nhds hy)) hx
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with y hy
    change g y = u i (e.symm y)
    have heq : q i (e.symm y) = y := e.right_inv hy
    rw [← heq]
    change u i (e.symm y) = u i (e.symm (q i (e.symm y)))
    rw [(hqo i).toOpenPartialHomeomorph_left_inv]
  · intro v hv
    funext z
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk f z
    exact hv.2 i x

