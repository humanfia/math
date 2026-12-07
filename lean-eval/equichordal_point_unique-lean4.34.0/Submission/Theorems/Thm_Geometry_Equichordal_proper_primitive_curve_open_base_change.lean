import Submission.P2M.Sol_da0ce1d8b29a42d18fc45790cee57037
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Topology Filter Set Function TopologicalSpace
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_primitive_curve_open_base_change {X Y A B M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [TopologicalSpace A] [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (i : A → M) (hi : IsClosedEmbedding i)
    (t : A → B) (ht : IsOpenEmbedding t)
    (p : X → A) (q : Y → B) (hp : IsProperMap p) (hq : IsProperMap q)
    (hpn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, p z = p x)
    (hqn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, q z = q y)
    (hplocal : ∀ x, ∃ W ∈ 𝓝 x, InjOn p W)
    (hqlocal : ∀ y, ∃ W ∈ 𝓝 y, InjOn q W)
    (hpsep : Injective (pointedImageGerm p))
    (hqsep : Injective (pointedImageGerm q))
    (hpa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p))
    (himage : range p = t ⁻¹' range q) :
    let V : Opens Y := ⟨q ⁻¹' range t, ht.isOpen_range.preimage hq.continuous⟩
    ∀ (r : V → A) (_hr : ∀ y, q y.val = t (r y)),
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ r) →
      ∃ e : X ≃ₜ V,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm ∧
        IsOpenEmbedding (fun x => (e x).val) ∧
        r ∘ e = p ∧ (∀ x, q (e x).val = t (p x)) ∧
        range (fun x => (e x).val) = q ⁻¹' range t ∧
        (∀ x, pointedImageGerm q (e x).val = pointedImageGerm (t ∘ p) x) ∧
        (∀ k : X → Y, Continuous k → (∀ x, q (k x) = t (p x)) →
          k = fun x => (e x).val) ∧
        (∀ a : A, ∃ d : {x : X // p x = a} ≃ₜ {y : Y // q y = t a},
          ∀ x, (d x).val = (e x.val).val) ∧
        ∃ d : X ≃ₜ {z : A × Y // t z.1 = q z.2},
          ∀ x, (d x).val = (p x, (e x).val) := by
  first
    | (revert X Y A B M E i hi t ht p q hp hq hpn hqn hplocal hqlocal hpsep hqsep hpa himage; exact @_root_.P2M_Sol_da0ce1d8b29a42d18fc45790cee57037.solution)
    | (revert X Y A B M E i hi t ht p q hp hq hpn hqn hplocal hqlocal hpsep hqsep hpa himage; exact no_implicit_lambda% _root_.P2M_Sol_da0ce1d8b29a42d18fc45790cee57037.solution)
    | (revert X Y A B M E i hi t ht p q hp hq hpn hqn hplocal hqlocal hpsep hqsep hpa himage; exact _root_.P2M_Sol_da0ce1d8b29a42d18fc45790cee57037.solution)
    | (apply _root_.P2M_Sol_da0ce1d8b29a42d18fc45790cee57037.solution <;> assumption)
    | exact _root_.P2M_Sol_da0ce1d8b29a42d18fc45790cee57037.solution
    | (intros; apply _root_.P2M_Sol_da0ce1d8b29a42d18fc45790cee57037.solution <;> assumption)
