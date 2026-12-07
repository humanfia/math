import Submission.P2M.Context_9e9b609e52ae49fc8d66f1785e026884
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryTubes
import Submission.Theorems.Thm_Geometry_Equichordal_proper_primitive_curve_open_base_change
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_open_precompact_history_append
                                                                
                                                                                
                                                                                       

open Geometry.Equichordal Topology Filter Set Function TopologicalSpace
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false in
theorem _root_.P2M_Sol_25ec1f167f2f4ffeac385594b660d5ab.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
      (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)))
    {X Y M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (i : BoundaryAnchoredHistory D n → M) (hi : IsClosedEmbedding i)
    (p : X → BoundaryAnchoredHistory D n)
    (q : Y → BoundaryAnchoredHistory D (n + 1))
    (hp : IsProperMap p) (hq : IsProperMap q)
    (hpn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, p z = p x)
    (hqn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, q z = q y)
    (hplocal : ∀ x, ∃ W ∈ 𝓝 x, InjOn p W)
    (hqlocal : ∀ y, ∃ W ∈ 𝓝 y, InjOn q W)
    (hpsep : Injective (pointedImageGerm p))
    (hqsep : Injective (pointedImageGerm q))
    (hpa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p))
    (O : Set (BoundaryAnchoredHistory D n))
    (P : Set (BoundaryAnchoredHistory D (n + 1)))
    (hpimage : range p = closure O) (hqimage : range q = closure P)
    (hordinary : anchoredHistoryAppend (boundaryHistoryScale D) h n ⁻¹' P = O) :
    ∃ ht : IsOpenEmbedding (anchoredHistoryAppend (boundaryHistoryScale D) h n),
      let t : BoundaryAnchoredHistory D n → BoundaryAnchoredHistory D (n + 1) :=
        anchoredHistoryAppend (boundaryHistoryScale D) h n
      let V : Opens Y := ⟨q ⁻¹' range t, ht.isOpen_range.preimage hq.continuous⟩
      ∀ (r : V → BoundaryAnchoredHistory D n) (_hr : ∀ y, q y.val = t (r y)),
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
          (∀ a : BoundaryAnchoredHistory D n,
            ∃ d : {x : X // p x = a} ≃ₜ {y : Y // q y = t a},
              ∀ x, (d x).val = (e x.val).val) ∧
          (∃ d : X ≃ₜ {z : BoundaryAnchoredHistory D n × Y // t z.1 = q z.2},
            ∀ x, (d x).val = (p x, (e x).val)) ∧
          (∀ x, (anchoredHistoryParameter (q (e x).val)).val =
            (D.B.μ : ℂ) * (anchoredHistoryParameter (p x)).val) ∧
          (∀ x (j : Fin (n + 1)), anchoredHistoryPhase (q (e x).val) j.castSucc =
            anchoredHistoryPhase (p x) j) ∧
          (∀ x, anchoredHistoryPhase (q (e x).val) (Fin.last (n + 1)) =
            boundaryHistoryAnchor D (boundaryHistoryScale D (anchoredHistoryParameter (p x)))) ∧
          ∀ x, boundaryHistoryCoordinate D (n + 1) (q (e x).val) =
            boundaryHistoryCoordinate D n (p x) := by
  obtain ⟨-, h0, ht0, -⟩ := boundaryFanData_open_precompact_history_append cfg D
  have ht : IsOpenEmbedding (anchoredHistoryAppend (boundaryHistoryScale D) h n) := ht0 n
  refine ⟨ht, ?_⟩
  dsimp only
  let t : BoundaryAnchoredHistory D n → BoundaryAnchoredHistory D (n + 1) :=
    anchoredHistoryAppend (boundaryHistoryScale D) h n
  let V : Opens Y := ⟨q ⁻¹' range t, ht.isOpen_range.preimage hq.continuous⟩
  intro r hr hra
  have himage : range p = t ⁻¹' range q := by
    rw [hpimage, hqimage, ht.isOpenMap.preimage_closure_eq_closure_preimage ht.continuous P]
    exact congrArg closure hordinary.symm
  obtain ⟨e, hea, heia, heo, her, heq, heimage, heg, heu, hef, hepb⟩ :=
    proper_primitive_curve_open_base_change i hi t ht p q hp hq hpn hqn
      hplocal hqlocal hpsep hqsep hpa himage r hr hra
  have heparam (x : X) : (anchoredHistoryParameter (q (e x).val)).val =
      (D.B.μ : ℂ) * (anchoredHistoryParameter (p x)).val := by
    rw [heq x]
    rfl
  refine ⟨e, hea, heia, heo, her, heq, heimage, heg, heu, hef, hepb,
    heparam, ?_, ?_, ?_⟩
  · intro x j
    rw [heq x]
    simp only [t, anchoredHistoryPhase, anchoredHistoryAppend, Fin.snoc_castSucc]
  · intro x
    rw [heq x]
    simp only [t, anchoredHistoryPhase, anchoredHistoryAppend, anchoredHistoryParameter,
      Fin.snoc_last]
  · intro x
    have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt D.B.μ_mem.1)
    unfold boundaryHistoryCoordinate
    rw [heparam x, pow_succ]
    field_simp

