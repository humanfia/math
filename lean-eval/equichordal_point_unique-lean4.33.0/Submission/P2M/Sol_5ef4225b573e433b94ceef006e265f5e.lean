import Submission.P2M.Context_8dfaa44e63ef44cca6197c63e58d064a
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryHistoryModel_predecessor
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_vector_projectivization_extension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                         
                                                                          
                                                                                      
                                                      

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_5ef4225b573e433b94ceef006e265f5e.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ A : BoundaryHistoryModel cfg D n,
      ∀ H : BoundaryAnchoredHistory D n,
        (∀ i : Fin (n + 1), ∃ p : ℂ × ℂ,
          anchoredHistoryPhase H i = affineToCP2 p ∧
          affineDiscriminant (cfg.b : ℂ) p ≠ 0 ∧
          affineDiscriminant (-(cfg.b : ℂ)) p ≠ 0) →
        ∃ x, A.history x = H := by
  classical
  induction n with
  | zero =>
    let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) D.r, isOpen_ball⟩
    let P : U → Fin 3 → ℂ := fun x => ![(D.B.Φs x.val).1, (D.B.Φs x.val).2, 1]
    let H : U → BoundaryAnchoredHistory D 0 := fun x =>
      anchoredHistoryZero (boundaryHistoryAnchor D) x
    have hΦ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fun x : U => D.B.Φs x.val) := by
      intro x
      apply contMDiffAt_subtype_iff.mpr
      exact (D.B.Φs_analytic x.val (ball_subset_ball D.r_lt_pair.le x.property)).contDiffAt.contMDiffAt
    have hP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω P := by
      apply contMDiff_pi_space.mpr
      intro i
      fin_cases i
      · exact contDiff_fst.contMDiff.comp hΦ
      · exact contDiff_snd.contMDiff.comp hΦ
      · exact contMDiff_const
    have hP0 (x : U) : P x ≠ 0 := by
      intro h
      have he := congrFun h 2
      simp [P] at he
    have hheight (x : U) : ¬ ∀ᶠ y in 𝓝 x, P y 2 = 0 := by
      intro he
      have hh := he.self_of_nhds
      simp [P] at hh
    have hphase (i : Fin 1) (x : U) (h : P x ≠ 0) :
        anchoredHistoryPhase (H x) i = projectivizeVector 2 (P x) h := by
      fin_cases i
      rfl
    have ha : Continuous (fun x : U => boundaryHistoryAnchor D x) :=
      (cartesian_projective_affine_chart 0).1.continuous.comp hΦ.continuous
    have hH : Continuous H := by
      apply Continuous.subtype_mk
      apply Continuous.prodMk continuous_id
      apply Continuous.subtype_mk
      exact continuous_pi fun _ => ha
    have hn (x : U) : ¬ ∀ᶠ y in 𝓝 x, P y = 0 := by
      intro he
      exact hP0 x he.self_of_nhds
    obtain ⟨C, hC, p, hp, hl, he, hu⟩ :=
      holomorphic_vector_projectivization_extension 2 P hP hn
    have hlift (i : Fin 1) :
        HasLocalHolomorphicProjectiveLifts 2 (fun x => anchoredHistoryPhase (H x) i) := by
      fin_cases i
      have hsame := hu (fun x : U => boundaryHistoryAnchor D x) ha (hphase 0)
      exact hsame ▸ hl
    let A : BoundaryHistoryModel cfg D 0 := {
      Carrier := U
      parameter := fun x => x
      parameter_proper := isProperMap_id
      parameter_surjective := surjective_id
      parameter_open := fun _ h => by simpa using h
      parameter_finite := fun z => by simp
      parameter_analytic := contMDiff_subtype_val
      history := H
      history_continuous := hH
      history_parameter := fun _ => rfl
      homogeneous := fun _ => P
      homogeneous_analytic := fun _ => hP
      height_no_zero_germ := fun _ => hheight
      projectivizes := hphase
      phase_lifts := hlift }
    refine ⟨A, ?_⟩
    intro h _
    refine ⟨anchoredHistoryParameter h, ?_⟩
    change anchoredHistoryZero (boundaryHistoryAnchor D) (anchoredHistoryParameter h) = h
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      fin_cases i
      exact h.property.symm
  | succ n ih =>
    obtain ⟨A, hAcov⟩ := ih
    obtain ⟨B, r, _hrp, _hrs, _hro, _hrf, _hra, _hparam, hdrop, _hW, hcov⟩ :=
      boundaryHistoryModel_predecessor cfg D n A
    refine ⟨B, ?_⟩
    intro h hreg
    have htail : ∀ i : Fin (n + 1), ∃ p : ℂ × ℂ,
        anchoredHistoryPhase (anchoredHistoryDrop n h) i = affineToCP2 p ∧
        affineDiscriminant (cfg.b : ℂ) p ≠ 0 ∧
        affineDiscriminant (-(cfg.b : ℂ)) p ≠ 0 := fun i => hreg i.succ
    obtain ⟨a, ha⟩ := hAcov (anchoredHistoryDrop n h) htail
    have haf : anchoredHistoryPhase (A.history a) 0 =
        anchoredHistoryPhase h (0 : Fin (n + 1)).succ := by rw [ha]; rfl
    have hregular : ∃ p : ℂ × ℂ, anchoredHistoryPhase (A.history a) 0 = affineToCP2 p ∧
        affineDiscriminant (-(cfg.b : ℂ)) p ≠ 0 := by
      obtain ⟨p, hp, _, hpm⟩ := hreg (0 : Fin (n + 1)).succ
      exact ⟨p, haf.trans hp, hpm⟩
    have hrel : CartesianProjectiveRelation (cfg.b : ℂ)
        (anchoredHistoryPhase h 0) (anchoredHistoryPhase (A.history a) 0) := by
      rw [haf]
      exact h.val.2.property 0
    obtain ⟨x, hxa, hxhead⟩ := hcov a (anchoredHistoryPhase h 0) hregular hrel
    refine ⟨x, ?_⟩
    have hxtail : anchoredHistoryDrop n (B.history x) = anchoredHistoryDrop n h := by
      rw [hdrop x, hxa, ha]
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun t : BoundaryAnchoredHistory D n => anchoredHistoryParameter t) hxtail
    · apply Subtype.ext
      funext i
      induction i using Fin.cases with
      | zero => exact hxhead
      | succ i => exact congrArg (fun t => anchoredHistoryPhase t i) hxtail

