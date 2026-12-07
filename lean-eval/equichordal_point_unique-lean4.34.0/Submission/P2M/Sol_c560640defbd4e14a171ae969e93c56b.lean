import Submission.P2M.Context_56fce02097a7449aa4e97a21cad2066d
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_manifold_quotient_of_analytic_action
import Submission.Theorems.Thm_Geometry_Equichordal_invariant_analytic_map_descends
import Submission.Theorems.Thm_Geometry_Equichordal_equivariant_quotient_covering_pullback
                                                                                      
                                                                        
                                                                               

open Geometry.Equichordal Topology Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_c560640defbd4e14a171ae969e93c56b.solution {X Y A B G : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [AddGroup G] [AddAction G X] [AddAction G Y]
    (p : X → A) (hp : IsAddQuotientCoveringMap p G)
    (q : Y → B) (hq : IsAddQuotientCoveringMap q G)
    (hX : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => g +ᵥ x))
    (hY : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : Y => g +ᵥ y))
    (f : X → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hequiv : ∀ (g : G) (x : X), f (g +ᵥ x) = g +ᵥ f x) :
    letI : ChartedSpace ℂ A :=
      hp.isCoveringMap.isLocalHomeomorph.chartedSpace hp.surjective
    letI : ChartedSpace ℂ B :=
      hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
    IsManifold 𝓘(ℂ, ℂ) ω A ∧ IsManifold 𝓘(ℂ, ℂ) ω B ∧
    ∃! F : A → B,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F ∧
      (∀ x, F (p x) = q (f x)) ∧
      (IsLocalHomeomorph F ↔ IsLocalHomeomorph f) ∧
      ∃ e : X ≃ₜ {v : A × Y // F v.1 = q v.2},
        ∀ x, (e x).val = (p x, f x) := by
  letI : ChartedSpace ℂ A :=
    hp.isCoveringMap.isLocalHomeomorph.chartedSpace hp.surjective
  letI : ChartedSpace ℂ B :=
    hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
  obtain ⟨hA, hpA, _⟩ := analytic_manifold_quotient_of_analytic_action p hp hX
  obtain ⟨hB, hqA, _⟩ := analytic_manifold_quotient_of_analytic_action q hq hY
  letI : IsManifold 𝓘(ℂ, ℂ) ω A := hA
  letI : IsManifold 𝓘(ℂ, ℂ) ω B := hB
  obtain ⟨F, hFc, hFp, hFu, he⟩ :=
    equivariant_quotient_covering_pullback p hp q hq f hf.continuous hequiv
  have hInv (g : G) (x : X) : (q ∘ f) (g +ᵥ x) = (q ∘ f) x := by
    simp only [comp_apply, hequiv, hq.map_vadd]
  obtain ⟨H, ⟨hHa, hHp⟩, _⟩ := invariant_analytic_map_descends p hp hX
    (q ∘ f) (hqA.comp hf) hInv
  have hHF : H = F := hFu H hHp
  have hFa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F := hHF ▸ hHa
  have hcomm : F ∘ p = q ∘ f := funext hFp
  have hlocal : IsLocalHomeomorph F ↔ IsLocalHomeomorph f := by
    constructor
    · intro h
      have hcomp : IsLocalHomeomorph (q ∘ f) :=
        hcomm ▸ h.comp hp.isCoveringMap.isLocalHomeomorph
      exact hcomp.of_comp hq.isCoveringMap.isLocalHomeomorph hf.continuous
    · intro h
      have hcomp : IsLocalHomeomorph (F ∘ p) :=
        hcomm.symm ▸ hq.isCoveringMap.isLocalHomeomorph.comp h
      have hOn := (hcomp.isLocalHomeomorphOn (s := univ)).of_comp_right
        hp.isCoveringMap.isLocalHomeomorph.isLocalHomeomorphOn
      rw [image_univ, hp.surjective.range_eq] at hOn
      exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hOn
  refine ⟨hA, hB, F, ⟨hFa, hFp, hlocal, he⟩, ?_⟩
  intro F' hF'
  exact hFu F' hF'.2.1

