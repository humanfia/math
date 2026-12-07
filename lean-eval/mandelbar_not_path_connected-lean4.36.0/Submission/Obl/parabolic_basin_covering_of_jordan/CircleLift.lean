import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_covering_of_jordan.RealDynamics

open Set Filter Topology Function

namespace Submission.Obl.parabolic_basin_covering_of_jordan

/-- The exponential parameterization is injective in a neighborhood of every real point. -/
lemma circle_exp_locally_injective (t : ℝ) : ∃ s ∈ 𝓝 t, InjOn Circle.exp s := by
  refine ⟨Icc (t - 1) (t + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  apply Circle.exp_injOn_Icc
  linarith [Real.pi_gt_three]

/-- A boundary self-map admits a real lift fixing a chosen lift of its fixed point. -/
lemma jordan_real_lift {F : ℂ → ℂ} {γ : Circle → ℂ} (hF : Continuous F)
    (hγ : Continuous γ) (hi : Injective γ) (hm : MapsTo F (range γ) (range γ))
    {t₀ : ℝ} (hfix : F (γ (Circle.exp t₀)) = γ (Circle.exp t₀))
    (hloc : ∀ w ∈ range γ, ∃ s ∈ 𝓝 w, InjOn F s) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f t₀ = t₀ ∧
      Semiconj (γ ∘ Circle.exp) f F ∧ StrictMono (f^[2]) := by
  let e : Circle ≃ₜ range γ := (hγ.isClosedEmbedding hi).isEmbedding.toHomeomorph
  let H : Circle → Circle := fun v => e.symm ⟨F (γ v), hm (mem_range_self v)⟩
  have hH : Continuous H := e.symm.continuous.comp
    ((hF.comp hγ).subtype_mk fun v => hm (mem_range_self v))
  have hHe (v : Circle) : γ (H v) = F (γ v) := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨F (γ v), hm (mem_range_self v)⟩)
  let K : C(ℝ, Circle) := ⟨H ∘ Circle.exp, hH.comp Circle.exp.continuous⟩
  obtain ⟨f, ⟨hf0, hfe⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    K t₀ t₀ (hi (by change γ (Circle.exp t₀) = γ (H (Circle.exp t₀)); rw [hHe]; exact hfix.symm))
  have hsemi : Semiconj (γ ∘ Circle.exp) f F := by
    intro t
    change γ (Circle.exp (f t)) = F (γ (Circle.exp t))
    rw [show Circle.exp (f t) = H (Circle.exp t) from congrFun hfe t, hHe]
  refine ⟨f, f.continuous, hf0, hsemi, strictMono_square_of_locally_injective f.continuous ?_⟩
  intro t
  obtain ⟨s, hs, hsi⟩ := hloc (γ (Circle.exp t)) (mem_range_self _)
  obtain ⟨r, hr, hri⟩ := circle_exp_locally_injective t
  refine ⟨r ∩ (γ ∘ Circle.exp) ⁻¹' s,
    inter_mem hr ((hγ.comp Circle.exp.continuous).continuousAt.preimage_mem_nhds hs), ?_⟩
  intro a ha b hb hab
  apply hri ha.1 hb.1
  apply hi
  apply hsi ha.2 hb.2
  rw [← hsemi a, ← hsemi b, hab]

end Submission.Obl.parabolic_basin_covering_of_jordan
