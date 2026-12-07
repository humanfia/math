import Submission.P2M.Context_2ad0705a5ec5417fa1299b5bf2fa916c
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_scalar_fiber_product_proper_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_proper_holomorphic_punctured_plane_finite_components
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_punctured_neighborhoods
import Submission.Theorems.Thm_Geometry_Equichordal_contMDiff_eq_of_eventuallyEq
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Tactic
                                                                                              
                                                                                             
                                                                              
                                                                     
                                                      
                                        
                     

open Geometry.Equichordal Set Topology Filter Function TopologicalSpace Metric
open scoped Manifold ContDiff

private theorem noConstantGermOfFiniteFibers
    {X Y : Type*} [TopologicalSpace X] [T1Space X] [ChartedSpace ℂ X]
    (f : X → Y) (hf : ∀ y, (f ⁻¹' {y}).Finite) (x : X) :
    ¬ ∀ᶠ z in 𝓝 x, f z = f x := by
  intro hh
  haveI := (complex_curve_punctured_neighborhoods x).1
  exact (infinite_of_mem_nhds x hh) (hf (f x))

theorem _root_.P2M_Sol_2be42b4c57524f5eb350e0526b6a8602.solution
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (s : M → ℂ) (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s)
    (hs0 : ∀ x, s x ≠ 0)
    (hproper : IsProperMap (fun x => (⟨s x, hs0 x⟩ : {z : ℂ // z ≠ 0})))
    (hfinite : ∀ z, (s ⁻¹' {z}).Finite)
    (F : M → Y) (hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F)
    (V : Set ℂ) (hV : IsOpen V) (hv : ∃ z ∈ V, z ≠ 0)
    (hseed : ∀ x y, s x ∈ V → s x = s y → F x = F y) :
    ∀ x y, s x = s y → F x = F y := by
  have hsn := noConstantGermOfFiniteFibers s hfinite
  obtain ⟨X, tX, hX2, hXsc, cX, hXa, π, hπa, hπrange, _, _, hπfinite,
    hπproper, _, _⟩ := holomorphic_scalar_fiber_product_proper_normalization
      s s hs hs hsn hsn
  letI := tX
  letI := hX2
  letI := hXsc
  letI := cX
  letI := hXa
  have hπeq (x : X) : s (π x).1 = s (π x).2 := by
    have hh : π x ∈ range π := mem_range_self x
    rw [hπrange] at hh
    exact hh
  let q : X → ℂ := fun x => s (π x).1
  have hqa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q := hs.comp hπa.fst
  have hq0 (x : X) : q x ≠ 0 := hs0 _
  let qs : X → {z : ℂ // z ≠ 0} := fun x => ⟨q x, hq0 x⟩
  have hqsc : Continuous qs := hqa.continuous.subtype_mk _
  have hqfinite (z : ℂ) : (q ⁻¹' {z}).Finite := by
    have hprod : ((s ⁻¹' {z}) ×ˢ (s ⁻¹' {z})).Finite :=
      (hfinite z).prod (hfinite z)
    have hpre : (π ⁻¹' ((s ⁻¹' {z}) ×ˢ (s ⁻¹' {z}))).Finite :=
      hprod.preimage' (fun y _ => hπfinite y)
    apply hpre.subset
    intro x hx
    exact ⟨hx, (hπeq x).symm.trans hx⟩
  have hqn := noConstantGermOfFiniteFibers q hqfinite
  letI : LocallyCompactSpace {z : ℂ // z ≠ 0} :=
    (isOpen_ne_fun continuous_id continuous_const).locallyCompactSpace
  have hqp : IsProperMap qs := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hqsc, ?_⟩
    intro K hK
    let B : Set M := (fun x => (⟨s x, hs0 x⟩ : {z : ℂ // z ≠ 0})) ⁻¹' K
    have hB : IsCompact B := hproper.isCompact_preimage hK
    have hC : IsCompact (π ⁻¹' (B ×ˢ B)) := hπproper.isCompact_preimage (hB.prod hB)
    apply hC.of_isClosed_subset (hK.isClosed.preimage hqsc)
    intro x hx
    refine ⟨hx, ?_⟩
    change (⟨s (π x).2, hs0 _⟩ : {z : ℂ // z ≠ 0}) ∈ K
    have he : (⟨s (π x).2, hs0 _⟩ : {z : ℂ // z ≠ 0}) = qs x :=
      Subtype.ext (hπeq x).symm
    rw [he]
    exact hx
  intro a b hab
  obtain ⟨x, hx⟩ : ∃ x : X, π x = (a, b) := by
    apply hπrange.symm ▸ (show (a, b) ∈ {p : M × M | s p.1 = s p.2} from hab)
  letI : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let C : Opens X := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let xC : C := ⟨x, mem_connectedComponent⟩
  letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hi : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : C => (z : X)) :=
    contMDiff_subtype_val
  have hqCp : IsProperMap (fun z : C => (⟨q z, hq0 z⟩ : {z : ℂ // z ≠ 0})) :=
    hqp.comp isClosed_connectedComponent.isClosedEmbedding_subtypeVal.isProperMap
  have hqCn : ∀ z : C, ¬ ∀ᶠ w : C in 𝓝 z, q w = q z := by
    apply noConstantGermOfFiniteFibers
    intro z
    change (Subtype.val ⁻¹' (q ⁻¹' {z}) : Set C).Finite
    exact (hqfinite z).preimage Subtype.val_injective.injOn
  obtain ⟨hrange, _, _, _⟩ := proper_holomorphic_punctured_plane_finite_components
    (fun z : C => q z) ((hqa.comp hi).mdifferentiable (by simp))
      (fun z => hq0 z) hqCn hqCp
  obtain ⟨z, hzV, hz0⟩ := hv
  obtain ⟨zC, hzC⟩ : ∃ zC : C, q zC = z := by
    change z ∈ range (fun z : C => q z)
    rw [hrange]
    exact hz0
  have hseedC : (fun z : C => F (π z).1) =ᶠ[𝓝 zC] (fun z : C => F (π z).2) := by
    have hmem : ∀ᶠ w : C in 𝓝 zC, q w ∈ V :=
      (hqa.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
        (hV.mem_nhds (by simpa only [comp_apply, hzC] using hzV))
    filter_upwards [hmem] with w hw
    exact hseed _ _ hw (hπeq w)
  have hEq := contMDiff_eq_of_eventuallyEq
    (fun z : C => F (π z).1) (fun z : C => F (π z).2)
    (hF.comp (hπa.fst.comp hi)) (hF.comp (hπa.snd.comp hi)) zC hseedC
  have hh := congrFun hEq xC
  simpa only [xC, hx] using hh

