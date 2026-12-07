import Submission.P2M.Context_5d18f9f6a5b446aa98fa8571aa3cf435
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_reciprocal_product_obstruction
import Submission.Theorems.Thm_Geometry_Equichordal_complex_scaling_coordinate_proper_of_compact_band
import Submission.Theorems.Thm_Geometry_Equichordal_hasLocalHolomorphicProjectiveLifts_comp
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.ConstMulAction
                                                                                                    
                                                                                          
                                                                                
                                         
                                              

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_e63304a43a7141d79743a5ceba851a6e.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (p r : X → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hp : Continuous p) (hr : Continuous r)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ p))
    (hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ p))
    (hsn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (p y) = T.parameter (p x))
    (S : X ≃ₜ X) (hshift : ∀ x, p (S x) = T.shift (p x))
    (hinv : ∀ x, T.parameter (p (S x)) * T.parameter (r (S x)) =
      T.parameter (p x) * T.parameter (r x))
    (J : CP2 → CP2)
    (hJ : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (hmatch : ∀ x, T.phase (p x) = J (T.phase (r x)))
    (A : ℂ) (hA : A ≠ 0)
    (hmem : A ∈ range (fun x => T.parameter (p x) * T.parameter (r x)))
    (hopen : IsOpen {x | T.parameter (p x) * T.parameter (r x) = A})
    (a : ℝ) (ha : 0 < a) :
    ¬ IsCompact {x | T.parameter (p x) * T.parameter (r x) = A ∧
      a ≤ ‖T.parameter (p x)‖ ∧ ‖T.parameter (p x)‖ ≤ a / D.B.μ} := by
  intro hband
  let U : TopologicalSpace.Opens X :=
    ⟨{x | T.parameter (p x) * T.parameter (r x) = A}, hopen⟩
  let : Nonempty U := let ⟨x, hx⟩ := hmem; ⟨⟨x, hx⟩⟩
  let p' : U → DirectLimit (BoundaryAnchoredHistory D) T.transition := fun x => p x.val
  let r' : U → DirectLimit (BoundaryAnchoredHistory D) T.transition := fun x => r x.val
  let s : U → ℂ := fun x => T.parameter (p' x)
  have hs0 (x : U) : s x ≠ 0 := by
    intro hx
    have he := x.property
    change s x * T.parameter (r' x) = A at he
    rw [hx, zero_mul] at he
    exact hA he.symm
  have hsa' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s :=
    hsa.comp contMDiff_subtype_val
  have hsn' : ∀ x : U, ¬∀ᶠ y in 𝓝 x, s y = s x := by
    intro x hx
    apply hsn x.val
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x]
    exact hx
  have hphase' : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ p') :=
    hasLocalHolomorphicProjectiveLifts_comp 2 (T.phase ∘ p) hphase
      (Subtype.val : U → X) ((contMDiff_subtype_val (n := 1)).mdifferentiable (by simp))
  let S' : U ≃ₜ U := S.subtype (fun x => by
    change (T.parameter (p x) * T.parameter (r x) = A) ↔
      (T.parameter (p (S x)) * T.parameter (r (S x)) = A)
    rw [hinv x])
  have hshift' (x : U) : p' (S' x) = T.shift (p' x) := hshift x.val
  let : AddAction ℤ U := {
    vadd := fun n x => (S' ^ n) x
    zero_vadd := by
      intro x
      change (S' ^ (0 : ℤ)) x = x
      simp
    add_vadd := by
      intro m n x
      change (S' ^ (m + n)) x = (S' ^ m) ((S' ^ n) x)
      rw [zpow_add, Homeomorph.mul_apply] }
  have hscale (x : U) : s ((1 : ℤ) +ᵥ x) = (D.B.μ : ℂ) * s x := by
    change T.parameter (p' ((S' ^ (1 : ℤ)) x)) = _
    rw [zpow_one, hshift', T.parameter_shift]
  have hact (n : ℤ) : Continuous (fun x : U => n +ᵥ x) := (S' ^ n).continuous
  have hband' : IsCompact {x : U | a ≤ ‖s x‖ ∧ ‖s x‖ ≤ a / D.B.μ} := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_iff.mpr
    convert hband using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hsproper := complex_scaling_coordinate_proper_of_compact_band s hsa'.continuous hs0
    D.B.μ a D.B.μ_mem.1 D.B.μ_mem.2 ha hscale hact hband'
  exact rawBoundaryTrajectory_proper_reciprocal_product_obstruction cfg D T p' r'
    (hp.comp continuous_subtype_val) (hr.comp continuous_subtype_val) hphase' hsa' hs0 hsn'
    hsproper S' hshift' J hJ (fun x => hmatch x.val) A hA (fun x => x.property)

