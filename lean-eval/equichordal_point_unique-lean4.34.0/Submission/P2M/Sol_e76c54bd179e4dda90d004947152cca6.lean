import Submission.P2M.Context_74c6d743d314420292adc4b24eb10099
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_complex_analytic_ambient
import Submission.Theorems.Thm_Geometry_Equichordal_proper_holomorphic_normalization_over_embedding
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_horizontal_image
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_nonzero_germs
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_vector_projectivization_extension
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Maps.OpenQuotient
                                                                                         
                                                                                        
                                                                                    
                                                                                 
                                                                                      
                                                                          
                                                
                                         

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_e76c54bd179e4dda90d004947152cca6.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (M : FiniteBoundaryHistoryModel cfg D n) :
    ∃ N : PrimitiveBoundaryHistoryModel cfg D n, ∃ ν : M.carrier → N.carrier,
      IsOpenQuotientMap ν ∧ IsProperMap ν ∧
      (∀ z : N.carrier, (ν ⁻¹' {z}).Finite) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ν ∧
      N.history ∘ ν = M.history ∧
      ∀ x, pointedImageGerm N.history (ν x) = pointedImageGerm M.history x := by
  classical
  obtain ⟨hproper, _, hdense, himage⟩ := finiteBoundaryHistoryModel_horizontal_image cfg D n M
  obtain ⟨hbasenon, hvnon⟩ := finiteBoundaryHistoryModel_nonzero_germs cfg D n M
  have hphase (j : Fin (n + 1)) : HasLocalHolomorphicProjectiveLifts 2
      (fun x : M.carrier => anchoredHistoryPhase (M.history x) j) := by
    have hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, M.vector j y = 0 := by
      intro x he
      exact (hvnon j x).1 (he.mono fun y hy => congrFun hy 2)
    obtain ⟨_, _, q, _, hq, _, hqunique⟩ :=
      holomorphic_vector_projectivization_extension 2 (M.vector j) (M.vector_analytic j) hn
    have hraw : Continuous (fun H : BoundaryAnchoredHistory D n =>
        (anchoredHistoryParameter H, anchoredHistoryPhase H)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hc := (continuous_apply j).comp (hraw.comp M.history_continuous).snd
    have hqeq := hqunique (fun x => anchoredHistoryPhase (M.history x) j) hc (M.vector_represents j)
    rwa [hqeq]
  obtain ⟨E, hE, hEℂ, hEc, A, hA, hA2, hAC, hAM, i, hi, hia⟩ :=
    boundaryAnchoredHistory_complex_analytic_ambient cfg D n
  letI := hE
  letI := hEℂ
  letI := hEc
  letI := hA
  letI := hA2
  letI := hAC
  letI := hAM
  have hMa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ M.history) :=
    (hia M.carrier M.history).mpr ⟨M.parameter_analytic, hphase⟩
  have hMn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, M.history y = M.history x := by
    intro x hh
    exact hbasenon x (hh.mono fun y hy =>
      congrArg (fun H => (anchoredHistoryParameter H).val) hy)
  obtain ⟨hN2, hNSC, hν, hνproper, hνfinite, p, hpν, hpproper, hpfinite,
    hprange, hplocal, hpgerms, hpnon, hgerm, c, hN, hνa, hpa⟩ :=
    proper_holomorphic_normalization_over_embedding i hi.isEmbedding M.history hproper hMa hMn
  let Q := CurrentImageGermQuotient (i ∘ M.history)
  let ν := currentImageGermQuotientMap (i ∘ M.history)
  letI := hN2
  letI := hNSC
  letI := c
  letI := hN
  have hpx (x : M.carrier) : p (ν x) = M.history x := congrFun hpν x
  let r : Q → Metric.ball (0 : ℂ) D.r := fun x => anchoredHistoryParameter (p x)
  have hrc : Continuous r :=
    continuous_fst.comp (continuous_subtype_val.comp hpproper.continuous)
  have hrν : r ∘ ν = fun x => anchoredHistoryParameter (M.history x) := by
    funext x
    exact congrArg anchoredHistoryParameter (hpx x)
  have hrproper : IsProperMap r :=
    isProperMap_of_comp_of_surj hν.continuous hrc
      (hrν.symm ▸ M.parameter_proper) hν.surjective
  have hrsurj : Function.Surjective r := by
    intro z
    obtain ⟨x, hx⟩ := M.parameter_surjective z
    exact ⟨ν x, (congrFun hrν x).trans hx⟩
  have hrfinite (z) : (r ⁻¹' {z}).Finite := by
    apply ((M.parameter_finite z).image ν).subset
    intro y hy
    obtain ⟨x, rfl⟩ := hν.surjective y
    exact mem_image_of_mem ν ((congrFun hrν x).symm.trans hy)
  have hropen : IsOpenMap r := by
    intro S hS
    have heq : r '' S = (fun x => anchoredHistoryParameter (M.history x)) '' (ν ⁻¹' S) := by
      rw [← hrν, Set.image_comp, Set.image_preimage_eq S hν.surjective]
    rw [heq]
    exact M.parameter_open _ (hS.preimage hν.continuous)
  have hdenseQ : Dense {x : Q | (p x).IsOrdinary} := by
    apply (hν.surjective.denseRange.dense_image hν.continuous hdense).mono
    rintro _ ⟨x, hx, rfl⟩
    change (p (ν x)).IsOrdinary
    rw [hpx]
    exact hx
  obtain ⟨hparamA, hphaseA⟩ := (hia Q p).mp hpa
  let N : PrimitiveBoundaryHistoryModel cfg D n :=
    { carrier := Q
      history := p
      history_proper := hpproper
      history_finite := hpfinite
      history_image := hprange.trans himage
      history_local := hplocal
      history_germs := hpgerms
      history_nonconstant := hpnon
      ordinary_dense := hdenseQ
      parameter_proper := hrproper
      parameter_surjective := hrsurj
      parameter_open := hropen
      parameter_finite := hrfinite
      parameter_analytic := hparamA
      phase_lifts := hphaseA }
  exact ⟨N, ν, hν, hνproper, hνfinite, hνa, hpν, hgerm⟩

