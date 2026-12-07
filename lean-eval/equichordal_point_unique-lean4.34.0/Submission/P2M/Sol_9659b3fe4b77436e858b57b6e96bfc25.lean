import Submission.P2M.Context_a3d0b46d24b54bcb82ae68ab77dfd448
import Submission.Theorems.Thm_Geometry_Equichordal_proper_compatible_normalization_lift
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                             
                                                        
                                                      

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_9659b3fe4b77436e858b57b6e96bfc25.solution {M N X Y : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : M → Y) (g : N → Y)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (π : X → M × N)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hproper : IsProperMap π)
    (hfinite : ∀ p : M × N, (π ⁻¹' {p}).Finite)
    (hlocal : ∀ x, ∃ W ∈ 𝓝 x, InjOn π W)
    (hsep : Function.Injective (pointedImageGerm π))
    (hrange : range π = {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)})
    (hrel : ∀ x, f (π x).1 = g (π x).2)
    (S : {p : M × N // f p.1 = g p.2} ≃ₜ {p : M × N // f p.1 = g p.2})
    (hS : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun x => (S ⟨π x, hrel x⟩).val))
    (hSi : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun x => (S.symm ⟨π x, hrel x⟩).val)) :
    ∃ e : X ≃ₜ X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm ∧
      (∀ x, π (e x) = (S ⟨π x, hrel x⟩).val) ∧
      (∀ x, π (e.symm x) = (S.symm ⟨π x, hrel x⟩).val) ∧
      ∀ k : X → X, Continuous k →
        (∀ x, π (k x) = (S ⟨π x, hrel x⟩).val) → k = e := by
  have hπn (x : X) : ¬ ∀ᶠ y in 𝓝 x, π y = π x := by
    intro h
    let c := extChartAt 𝓘(ℂ, ℂ) x
    have hc : c '' (π ⁻¹' {π x}) ∈ 𝓝 (c x) := by
      rw [← map_extChartAt_nhds_of_boundaryless (I := 𝓘(ℂ, ℂ)) x]
      exact Filter.image_mem_map h
    exact (infinite_of_mem_nhds (c x) hc) ((hfinite (π x)).image c)
  let F : X → M × N := fun x => (S ⟨π x, hrel x⟩).val
  let G : X → M × N := fun x => (S.symm ⟨π x, hrel x⟩).val
  have hFn (x : X) : ¬ ∀ᶠ y in 𝓝 x, F y = F x := by
    intro h
    apply hπn x
    filter_upwards [h] with y hy
    exact congrArg Subtype.val (S.injective (Subtype.ext hy))
  have hGn (x : X) : ¬ ∀ᶠ y in 𝓝 x, G y = G x := by
    intro h
    apply hπn x
    filter_upwards [h] with y hy
    exact congrArg Subtype.val (S.symm.injective (Subtype.ext hy))
  obtain ⟨r, hra, _, hrπ, _, _, hru⟩ := proper_compatible_normalization_lift
    f g hfn hgn π hπ hproper hfinite hlocal hsep hrange F hS hFn
      (fun x => (S ⟨π x, hrel x⟩).property)
  obtain ⟨s, hsa, _, hsπ, _, _, _⟩ := proper_compatible_normalization_lift
    f g hfn hgn π hπ hproper hfinite hlocal hsep hrange G hSi hGn
      (fun x => (S.symm ⟨π x, hrel x⟩).property)
  obtain ⟨u, _, _, _, _, _, hu⟩ := proper_compatible_normalization_lift
    f g hfn hgn π hπ hproper hfinite hlocal hsep hrange π hπ hπn hrel
  have huid : id = u := hu id continuous_id rfl
  have hrsπ : π ∘ (r ∘ s) = π := by
    funext x
    change π (r (s x)) = π x
    rw [show π (r (s x)) = F (s x) from congrFun hrπ (s x)]
    have hsx : (⟨π (s x), hrel (s x)⟩ : {p : M × N // f p.1 = g p.2}) =
        S.symm ⟨π x, hrel x⟩ := Subtype.ext (congrFun hsπ x)
    change (S ⟨π (s x), hrel (s x)⟩).val = π x
    rw [hsx, S.apply_symm_apply]
  have hsrπ : π ∘ (s ∘ r) = π := by
    funext x
    change π (s (r x)) = π x
    rw [show π (s (r x)) = G (r x) from congrFun hsπ (r x)]
    have hrx : (⟨π (r x), hrel (r x)⟩ : {p : M × N // f p.1 = g p.2}) =
        S ⟨π x, hrel x⟩ := Subtype.ext (congrFun hrπ x)
    change (S.symm ⟨π (r x), hrel (r x)⟩).val = π x
    rw [hrx, S.symm_apply_apply]
  have hrs : r ∘ s = id := (hu _ (hra.continuous.comp hsa.continuous) hrsπ).trans huid.symm
  have hsr : s ∘ r = id := (hu _ (hsa.continuous.comp hra.continuous) hsrπ).trans huid.symm
  let e : X ≃ₜ X := {
    toFun := r
    invFun := s
    left_inv := congrFun hsr
    right_inv := congrFun hrs
    continuous_toFun := hra.continuous
    continuous_invFun := hsa.continuous }
  exact ⟨e, hra, hsa, congrFun hrπ, congrFun hsπ,
    fun k hk heq => hru k hk (funext heq)⟩

