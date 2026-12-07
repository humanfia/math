import Submission.P2M.Context_0e69141650e64a8686c3b26b4efdeba7
import Submission.Theorems.Thm_Geometry_Equichordal_proper_compatible_normalization_homeomorph_lift
                                                                                        

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_b930359806884783b3859f056e06d929.solution {M X Y : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : M → Y) (J : Y → Y) (hJ : Involutive J)
    (hfn : ∀ a, ¬ ∀ᶠ b in 𝓝 a, f b = f a)
    (π : X → M × M)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hproper : IsProperMap π) (hfinite : ∀ y, (π ⁻¹' {y}).Finite)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, InjOn π U)
    (hsep : Injective (pointedImageGerm π))
    (hrange : range π = {p : M × M | f p.1 = J (f p.2) ∧
      map f (𝓝 p.1) = map (J ∘ f) (𝓝 p.2)}) :
    ∃ R : X ≃ₜ X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω R ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω R.symm ∧
      Involutive R ∧ (∀ x, π (R x) = (π x).swap) ∧
      ∀ k : X → X, Continuous k → (∀ x, π (k x) = (π x).swap) → k = R := by
  let H := {p : M × M // f p.1 = J (f p.2)}
  let flip : H → H := fun p => ⟨p.val.swap, by
    have h := congrArg J p.property
    rw [hJ] at h
    exact h.symm⟩
  have hflip : Involutive flip := by
    intro p
    apply Subtype.ext
    exact Prod.swap_swap p.val
  have hflipc : Continuous flip :=
    (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
  let S : H ≃ₜ H :=
    { toFun := flip
      invFun := flip
      left_inv := hflip
      right_inv := hflip
      continuous_toFun := hflipc
      continuous_invFun := hflipc }
  have hgn : ∀ a, ¬ ∀ᶠ b in 𝓝 a, (J ∘ f) b = (J ∘ f) a := by
    intro a h
    exact hfn a (h.mono fun b hb => hJ.injective hb)
  have hrel (x) : f (π x).1 = J (f (π x).2) := by
    have h : π x ∈ range π := mem_range_self x
    exact (hrange ▸ h).1
  have hS : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun x => (S ⟨π x, hrel x⟩).val) := hπ.snd.prodMk hπ.fst
  have hSi : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun x => (S.symm ⟨π x, hrel x⟩).val) := hπ.snd.prodMk hπ.fst
  obtain ⟨R, hR, hRi, hRp, hRip, huniq⟩ :=
    proper_compatible_normalization_homeomorph_lift f (J ∘ f) hfn hgn π hπ
      hproper hfinite hlocal hsep hrange hrel S hS hSi
  have hsymm : (R.symm : X → X) = R :=
    huniq R.symm R.symm.continuous hRip
  refine ⟨R, hR, hRi, ?_, hRp, huniq⟩
  intro x
  rw [← congrFun hsymm (R x), R.symm_apply_apply]

