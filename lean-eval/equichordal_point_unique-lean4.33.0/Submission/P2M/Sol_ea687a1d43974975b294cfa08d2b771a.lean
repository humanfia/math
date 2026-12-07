import Submission.P2M.Context_7fdd3d8e69304ca684a2aafeabb881bc
import Submission.Theorems.Thm_Geometry_Equichordal_proper_primitive_curve_lift_proper_finite
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_horizontal_drop_image
                                                                                  
                                                                                      

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff

private theorem finiteHistoryMap_no_constant_germ {X A : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] (f : X → A)
    (hfinite : ∀ a, (f ⁻¹' {a}).Finite) (x : X) :
    ¬ ∀ᶠ z in 𝓝 x, f z = f x := by
  intro he
  have hmem : f ⁻¹' {f x} ∈ 𝓝 x := he
  have himage := (chartAt ℂ x).image_mem_nhds (mem_chart_source ℂ x) hmem
  exact (infinite_of_mem_nhds _ himage) ((hfinite (f x)).image (chartAt ℂ x))

theorem _root_.P2M_Sol_ea687a1d43974975b294cfa08d2b771a.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    {X Y M E : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (i : BoundaryAnchoredHistory D n → M) (hi : IsClosedEmbedding i)
    (p : X → BoundaryAnchoredHistory D n)
    (q : Y → BoundaryAnchoredHistory D (n + 1))
    (hpc : Continuous p) (hqc : Continuous q)
    (hpproper : IsProperMap (fun x => anchoredHistoryParameter (p x)))
    (hqproper : IsProperMap (fun y => anchoredHistoryParameter (q y)))
    (hpfinite : ∀ z, {x | anchoredHistoryParameter (p x) = z}.Finite)
    (hqfinite : ∀ z, {y | anchoredHistoryParameter (q y) = z}.Finite)
    (hplocal : ∀ x, ∃ U ∈ 𝓝 x, InjOn p U)
    (hpsep : Injective (pointedImageGerm p))
    (hpa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p))
    (hqa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
      (fun y => i (anchoredHistoryDrop n (q y))))
    (hpimage : range p = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary})
    (hqimage : range q = closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary}) :
    ∃ δ : Y → X,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω δ ∧ IsOpenMap δ ∧ IsProperMap δ ∧
      (∀ x, (δ ⁻¹' {x}).Finite) ∧ Surjective δ ∧
      (∀ y, p (δ y) = anchoredHistoryDrop n (q y)) ∧
      (∀ y, anchoredHistoryParameter (p (δ y)) = anchoredHistoryParameter (q y)) ∧
      (∀ y (j : Fin (n + 1)),
        anchoredHistoryPhase (p (δ y)) j = anchoredHistoryPhase (q y) j.succ) ∧
      (∀ y, pointedImageGerm p (δ y) =
        pointedImageGerm (fun z => (anchoredHistoryDrop n (q z) : BoundaryAnchoredHistory D n)) y) ∧
      ∀ k : Y → X, Continuous k →
        (∀ y, p (k y) = anchoredHistoryDrop n (q y)) → k = δ := by
  letI : T2Space (BoundaryAnchoredHistory D n) := hi.isEmbedding.t2Space
  let d : BoundaryAnchoredHistory D (n + 1) → BoundaryAnchoredHistory D n :=
    anchoredHistoryDrop n
  have hdc : Continuous d := by
    dsimp only [d, anchoredHistoryDrop]
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_subtype_val
    · apply Continuous.subtype_mk
      exact continuous_pi fun j => (continuous_apply j.succ).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hparameter : Continuous (fun H : BoundaryAnchoredHistory D n =>
      anchoredHistoryParameter H) := continuous_fst.comp continuous_subtype_val
  have hp : IsProperMap p :=
    isProperMap_of_comp_of_t2 hpc hparameter hpproper
  have hf : IsProperMap (d ∘ q) :=
    isProperMap_of_comp_of_t2 (hdc.comp hqc) hparameter hqproper
  have hpf : ∀ H : BoundaryAnchoredHistory D n, (p ⁻¹' {H}).Finite := by
    intro H
    apply (hpfinite (anchoredHistoryParameter H)).subset
    intro x hx
    exact congrArg anchoredHistoryParameter hx
  have hff : ∀ H : BoundaryAnchoredHistory D n, ((d ∘ q) ⁻¹' {H}).Finite := by
    intro H
    apply (hqfinite (anchoredHistoryParameter H)).subset
    intro y hy
    exact congrArg anchoredHistoryParameter hy
  have himage : range (d ∘ q) = range p := by
    calc
      range (d ∘ q) = d '' range q := range_comp d q
      _ = d '' closure {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary} :=
        congrArg (fun S => d '' S) hqimage
      _ = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} :=
        boundaryAnchoredHistory_horizontal_drop_image cfg D n
      _ = range p := hpimage.symm
  obtain ⟨δ, hδa, hδo, hδproper, hδfinite, hδeq, hδgerm, hδsurj, hδunique, _⟩ :=
    proper_primitive_curve_lift_proper_finite i hi (d ∘ q) p hqa hpa hf hp hff
      (finiteHistoryMap_no_constant_germ (d ∘ q) hff)
      (finiteHistoryMap_no_constant_germ p hpf) hplocal hpsep himage.subset
  have hformula (y : Y) : p (δ y) = anchoredHistoryDrop n (q y) := congrFun hδeq y
  refine ⟨δ, hδa, hδo, hδproper, hδfinite, hδsurj.mpr himage, hformula, ?_, ?_,
    hδgerm, ?_⟩
  · intro y
    rw [hformula]
    rfl
  · intro y j
    rw [hformula]
    rfl
  · intro k hkc hk
    exact hδunique k hkc (funext hk)

