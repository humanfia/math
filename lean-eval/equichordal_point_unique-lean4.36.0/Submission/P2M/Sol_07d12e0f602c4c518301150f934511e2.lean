import Submission.P2M.Context_b7f9353a93c247088f0bcb094acb347e
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_analytic_ambient
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_normalized_open_append
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_ordinary_append_horizontal_closure
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_open_precompact_history_append
import Submission.Theorems.Thm_Geometry_Equichordal_hasLocalHolomorphicProjectiveLifts_comp
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_punctured_neighborhoods
                                                                                 
                                                                                       
                                                                                                   
                                                                                       
                                                                                
                                                                              

open Geometry.Equichordal Topology Filter Set Function TopologicalSpace Metric
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false in
theorem _root_.P2M_Sol_07d12e0f602c4c518301150f934511e2.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
      (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)))
    {X Y : Type}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    (p : X → BoundaryAnchoredHistory D n)
    (q : Y → BoundaryAnchoredHistory D (n + 1))
    (hp : IsProperMap p) (hq : IsProperMap q)
    (hplocal : ∀ x, ∃ W ∈ 𝓝 x, InjOn p W)
    (hqlocal : ∀ y, ∃ W ∈ 𝓝 y, InjOn q W)
    (hpsep : Injective (pointedImageGerm p))
    (hqsep : Injective (pointedImageGerm q))
    (hpimage : range p = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary})
    (hqimage : range q = closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary})
    (hpparam : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x => (anchoredHistoryParameter (p x)).val))
    (hqparam : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun y => (anchoredHistoryParameter (q y)).val))
    (hpphase : ∀ j : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
      (fun x => anchoredHistoryPhase (p x) j))
    (hqphase : ∀ j : Fin (n + 2), HasLocalHolomorphicProjectiveLifts 2
      (fun y => anchoredHistoryPhase (q y) j)) :
    ∃ ht : IsOpenEmbedding (anchoredHistoryAppend (boundaryHistoryScale D) h n),
      let t := anchoredHistoryAppend (boundaryHistoryScale D) h n
      let V : Opens Y := ⟨q ⁻¹' range t, ht.isOpen_range.preimage hq.continuous⟩
      ∃ e : X ≃ₜ V,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm ∧
        IsOpenEmbedding (fun x => (e x).val) ∧
        IsCompact (closure (range (fun x => (e x).val))) ∧
        (∀ x, q (e x).val = t (p x)) ∧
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
  classical
  have hnon {Z A : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z]
      (f : Z → A) (hf : ∀ z, ∃ W ∈ 𝓝 z, InjOn f W) (z : Z) :
      ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
    intro he
    let : (𝓝[≠] z).NeBot := (complex_curve_punctured_neighborhoods z).1
    obtain ⟨W, hW, hi⟩ := hf z
    have hcontra : ∀ᶠ w in 𝓝[≠] z, False := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with w hew hw hn
      exact hn (hi hw (mem_of_mem_nhds hW) hew)
    exact (Filter.Eventually.exists hcontra).elim fun _ hf => hf
  obtain ⟨E, eN, eV, eC, M, mT, mH, mC, mA, i, hi, hitest⟩ :=
    boundaryAnchoredHistory_analytic_ambient cfg D n
  let := eN
  let := eV
  let := eC
  let := mT
  let := mH
  let := mC
  let := mA
  have hpa := (hitest X p).mpr ⟨hpparam, hpphase⟩
  have hord := (boundaryAnchoredHistory_ordinary_append_horizontal_closure cfg D).2 h n
  obtain ⟨ht, hres⟩ := boundaryAnchoredHistory_normalized_open_append cfg D n h i hi p q
    hp hq (hnon p hplocal) (hnon q hqlocal) hplocal hqlocal hpsep hqsep hpa
    {H | H.IsOrdinary} {H | H.IsOrdinary} hpimage hqimage (Set.ext hord.1)
  refine ⟨ht, ?_⟩
  dsimp only
  let t := anchoredHistoryAppend (boundaryHistoryScale D) h n
  let V : Opens Y := ⟨q ⁻¹' range t, ht.isOpen_range.preimage hq.continuous⟩
  let r : V → BoundaryAnchoredHistory D n := fun y => Classical.choose y.property
  have hr (y : V) : q y.val = t (r y) := (Classical.choose_spec y.property).symm
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt D.B.μ_mem.1)
  have hparam (y : V) : (anchoredHistoryParameter (r y)).val =
      (D.B.μ : ℂ)⁻¹ * (anchoredHistoryParameter (q y.val)).val := by
    rw [hr y]
    change _ = (D.B.μ : ℂ)⁻¹ * ((D.B.μ : ℂ) * _)
    simp [hμ, anchoredHistoryParameter]
  have hphase (k : Fin (n + 1)) :
      (fun y : V => anchoredHistoryPhase (r y) k) =
        (fun y : V => anchoredHistoryPhase (q y.val) k.castSucc) := by
    funext y
    rw [hr y]
    simp [t, anchoredHistoryPhase, anchoredHistoryAppend]
  have hra : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ r) := by
    apply (hitest V r).mpr
    constructor
    · simp_rw [hparam]
      exact contMDiff_const.mul (hqparam.comp contMDiff_subtype_val)
    · intro k
      rw [hphase k]
      exact hasLocalHolomorphicProjectiveLifts_comp 2 _ (hqphase k.castSucc)
        (Subtype.val : V → Y) ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp))
  obtain ⟨e, hea, heia, heo, her, heq, heimage, heg, heu, hef, hepb,
    heparam, hephase, helast, hecoord⟩ := hres r hr hra
  obtain ⟨-, h0, -, hcompact⟩ := boundaryFanData_open_precompact_history_append cfg D
  have hK : IsCompact (closure (range t)) := hcompact n
  have hecompact : IsCompact (closure (range (fun x => (e x).val))) := by
    apply (hq.isCompact_preimage hK).of_isClosed_subset isClosed_closure
    apply closure_minimal
    · rintro _ ⟨x, rfl⟩
      exact subset_closure ⟨p x, (heq x).symm⟩
    · exact isClosed_closure.preimage hq.continuous
  exact ⟨e, hea, heia, heo, hecompact, heq, heimage, heg, heu, hef, hepb,
    heparam, hephase, helast, hecoord⟩

