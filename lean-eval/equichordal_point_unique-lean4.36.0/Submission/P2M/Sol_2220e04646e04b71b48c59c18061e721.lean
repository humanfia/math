import Submission.P2M.Context_32b7ea82dddd46e8818ab7a43abcc680
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryKoenigsPair
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts
import Submission.Theorems.Thm_Geometry_Equichordal_invariant_boundary_germ_holomorphic_graph
import Submission.Theorems.Thm_Geometry_Equichordal_koenigs_invariant_graph_exists
import Submission.Theorems.Thm_Geometry_Equichordal_centeredEndpointMap_complex_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complexCenteredEndpointMap_fixed_points_multipliers
import Submission.Theorems.Thm_Geometry_Equichordal_complexCenteredEndpointMap_reverse_parametrization
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_analyticOnNhd
                                                               
                                                                  
                                                                                  
                                                                       
                                                                          
                                                                                            
                                                                                           
                                                                   

open Geometry.Equichordal LeanEval.Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_2220e04646e04b71b48c59c18061e721.solution {C : Set Plane} {b : ℝ} (hb : 0 < b) (hbhalf : b < 1 / 2)
    (R : RegularBoundaryGermAt C (axisPoint (-1 / 2)))
    (hp : axisPoint (-1 / 2) ∈ C)
    (hdomain : C ⊆ flipDomain (axisPoint b))
    (hflip : MapsTo (endpointFlip (axisPoint b)) C C)
    (hneg : MapsTo (fun p : Plane => -p) C C) :
    Nonempty (BoundaryKoenigsPair C b) := by
  obtain ⟨J⟩ := centeredEndpointMap_complex_chart (axisPoint b)
  let U : Plane → Plane := centeredEndpointMap (axisPoint b)
  let T : AffinePoint → AffinePoint := complexCenteredEndpointMap (axisPoint b)
  let μ : ℝ := (1 - 2 * b) / (1 + 2 * b)
  obtain ⟨hμ, hA₁, hA₂, hfix₁, hfix₂, hder₁, hder₂⟩ :=
    complexCenteredEndpointMap_fixed_points_multipliers hb hbhalf
  have hJ : (J.equiv : AffinePoint → AffinePoint) = T := funext J.formula
  have hJsource : complexifyPoint (axisPoint (-1 / 2)) ∈ J.equiv.source := by
    rwa [J.source_eq]
  have hD : complexEndpointFlipDomain (axisPoint b) ∈
      𝓝 (complexifyPoint (axisPoint (-1 / 2))) := by
    rw [← J.source_eq]
    exact J.equiv.open_source.mem_nhds hJsource
  have hT : AnalyticAt ℂ T (complexifyPoint (axisPoint (-1 / 2))) := by
    rw [← hJ]
    exact J.analytic _ hJsource
  have hU : ContinuousAt U (axisPoint (-1 / 2)) := by
    exact ((endpointFlip_analyticOnNhd (axisPoint b)) _ (hdomain hp)).continuousAt.neg
  have hcompat : ∀ p ∈ C, T (complexifyPoint p) = complexifyPoint (U p) := by
    intro p hp
    rw [← hJ]
    exact J.real_agrees p (hdomain hp)
  have hfix : U (axisPoint (-1 / 2)) = axisPoint (-1 / 2) := by
    have h := (hcompat _ hp).symm.trans hfix₁
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i
    · exact Complex.ofReal_injective (congrArg Prod.fst h)
    · exact Complex.ofReal_injective (congrArg Prod.snd h)
  have hmap : MapsTo U C C := fun _ hp => hneg (hflip hp)
  have hder : ∀ v : AffinePoint,
      (fderiv ℂ T (complexifyPoint (axisPoint (-1 / 2))) v).2 = (μ : ℂ) * v.2 := by
    intro v
    exact congrArg Prod.snd (hder₁ v)
  obtain ⟨r, hr, f, g, hf, hf0, hg, hg0, hgder, hsource, hreal, hgReal, heq⟩ :=
    invariant_boundary_germ_holomorphic_graph R hp hD hT hU hfix hmap hcompat hder
  obtain ⟨ε, hε, Φs, hsAnalytic, hs0, hsInj, hsJet, hsSource, hsReal, hsEquation⟩ :=
    koenigs_invariant_graph_exists hr hf hf0 hg hg0 hgder hμ
      (show (-1 / 2 : ℝ) ≠ b by linarith) hsource hreal hgReal heq
  let Φu : ℂ → AffinePoint := fun z => -Φs (-z)
  obtain ⟨huAnalytic, huInj, huTarget, huScaled, huSource, huEquation⟩ :=
    complexCenteredEndpointMap_reverse_parametrization hsAnalytic hsInj hsSource hsEquation
  have hsCenter : Φs 0 = complexifyPoint (axisPoint (-1 / 2)) := by
    simpa [complexifyPoint, axisPoint] using hs0
  have huCenter : Φu 0 = complexifyPoint (axisPoint (1 / 2)) := by
    norm_num [Φu, hsCenter, complexifyPoint, axisPoint]
  refine ⟨{
    μ := μ
    μ_eq := rfl
    μ_mem := hμ
    ε := ε
    ε_pos := hε
    Φs := Φs
    Φu := Φu
    Φs_analytic := hsAnalytic
    Φu_analytic := huAnalytic
    Φs_center := hsCenter
    Φu_center := huCenter
    Φs_normalized_jet := hsJet
    Φu_from_Φs := fun _ _ => rfl
    Φs_injective := hsInj
    Φu_injective := huInj
    Φs_real_boundary := ?_
    Φu_real_boundary := ?_
    Φs_maps_source := hsSource
    Φu_maps_target := huTarget
    Φu_scaled_maps_source := huSource
    stable_equation := hsEquation
    unstable_equation := huEquation }⟩
  · intro t ht
    obtain ⟨p, hp, heq⟩ := hsReal t ht
    exact ⟨p, hp, heq.symm⟩
  · intro t ht
    have hnegparam : ((-t : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
      simpa [Metric.mem_ball, dist_zero_right] using ht
    obtain ⟨p, hp, heq⟩ := hsReal (-t) hnegparam
    refine ⟨-p, hneg hp, ?_⟩
    change -Φs (-(t : ℂ)) = complexifyPoint (-p)
    rw [← Complex.ofReal_neg, ← heq]
    simp [complexifyPoint]

