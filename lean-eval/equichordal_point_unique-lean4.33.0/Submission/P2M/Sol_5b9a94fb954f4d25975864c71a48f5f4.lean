import Submission.P2M.Context_9851c0b7dd8448448809646037b377a1
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_prepend
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_horizontal_image
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_nonzero_germs
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_vector_projectivization_extension
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
                                                                       
                                                                           
                                                                                    
                                                                                 
                                                                                      
                                                                          
                                                        
                                                
                                       
                              

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff

private theorem zero_model (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    Nonempty (FiniteBoundaryHistoryModel cfg D 0) := by
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) D.r, isOpen_ball⟩
  let H : U → BoundaryAnchoredHistory D 0 := anchoredHistoryZero (boundaryHistoryAnchor D)
  let V : Fin 1 → U → Fin 3 → ℂ := fun _ z => ![(D.B.Φs z.val).1, (D.B.Φs z.val).2, 1]
  have hc : Continuous (boundaryHistoryAnchor D) := by
    have hp : Continuous (fun z : U => D.B.Φs z.val) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (D.B.Φs_analytic z.val (ball_subset_ball D.r_lt_pair.le z.property)).continuousAt.comp
        continuous_subtype_val.continuousAt
    exact (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp hp
  have hHc : Continuous H := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_id
    apply Continuous.subtype_mk
    exact continuous_pi fun _ => hc
  have hΦ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fun z : U => D.B.Φs z.val) := by
    intro z
    exact ((D.B.Φs_analytic z.val (ball_subset_ball D.r_lt_pair.le z.property)).contDiffAt.contMDiffAt).comp
      z (contMDiff_subtype_val (U := U) z)
  have hV : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (V i) := by
    intro i
    apply contMDiff_pi_space.mpr
    intro j
    fin_cases j
    · exact contDiff_fst.comp_contMDiff hΦ
    · exact contDiff_snd.comp_contMDiff hΦ
    · exact contMDiff_const
  refine ⟨{
    carrier := U
    history := H
    history_continuous := hHc
    parameter_proper := isProperMap_id
    parameter_surjective := Function.surjective_id
    parameter_open := IsOpenMap.id
    parameter_finite := fun z => by simpa [H, anchoredHistoryZero, anchoredHistoryParameter] using finite_singleton z
    parameter_analytic := contMDiff_subtype_val (U := U)
    vector := V
    vector_analytic := hV
    vector_represents := fun _ _ _ => rfl
    height_ordinary := fun _ _ _ => one_ne_zero
    covers_ordinary := ?_ }⟩
  intro K hK
  refine ⟨anchoredHistoryParameter K, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  funext i
  have hi : i = Fin.last 0 := Fin.ext (by omega)
  subst i
  exact K.property.symm


theorem _root_.P2M_Sol_5b9a94fb954f4d25975864c71a48f5f4.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ M : FiniteBoundaryHistoryModel cfg D n,
      IsProperMap M.history ∧
      (∀ H : BoundaryAnchoredHistory D n, (M.history ⁻¹' {H}).Finite) ∧
      Dense {x : M.carrier | (M.history x).IsOrdinary} ∧
      range M.history = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} ∧
      ∀ i : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
        (fun x : M.carrier => anchoredHistoryPhase (M.history x) i) := by
  have hmodels : ∀ k, Nonempty (FiniteBoundaryHistoryModel cfg D k) := by
    intro k
    induction k with
    | zero => exact zero_model cfg D
    | succ k ih =>
      obtain ⟨M⟩ := ih
      obtain ⟨N, _⟩ := finiteBoundaryHistoryModel_prepend cfg D k M
      exact ⟨N⟩
  obtain ⟨M⟩ := hmodels n
  obtain ⟨hp, hf, hd, hi⟩ := finiteBoundaryHistoryModel_horizontal_image cfg D n M
  refine ⟨M, hp, hf, hd, hi, fun i => ?_⟩
  have hcont : Continuous (fun x : M.carrier => anchoredHistoryPhase (M.history x) i) :=
    (continuous_apply i).comp M.history_continuous.subtype_val.snd.subtype_val
  have hnon (x : M.carrier) : ¬ ∀ᶠ y in 𝓝 x, M.vector i y = 0 := by
    intro h
    exact ((finiteBoundaryHistoryModel_nonzero_germs cfg D n M).2 i x).1
      (h.mono fun y hy => congrFun hy 2)
  obtain ⟨_, _, p, _, hpl, _, huniq⟩ :=
    holomorphic_vector_projectivization_extension 2 (M.vector i) (M.vector_analytic i) hnon
  have he := huniq (fun x => anchoredHistoryPhase (M.history x) i) hcont
    (M.vector_represents i)
  simpa only [← he] using hpl

