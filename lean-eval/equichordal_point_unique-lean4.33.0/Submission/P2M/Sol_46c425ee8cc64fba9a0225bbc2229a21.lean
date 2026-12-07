import Submission.P2M.Context_a2289e3447924f25a969e4733ba6d91e
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_raw_trajectory_limit
import Submission.Theorems.Thm_Geometry_Equichordal_sequential_directLimit_continuous_rescaled_coordinate
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_proper_projections
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_open_precompact_history_append
                                                                   
                                                                             
                                                                                              
                                                                                       
                                                                                       

open Geometry.Equichordal Metric Set Topology

theorem _root_.P2M_Sol_46c425ee8cc64fba9a0225bbc2229a21.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ T : RawBoundaryTrajectory cfg D, Continuous T.arrow ∧
      ∀ n (x : BoundaryAnchoredHistory D (n + 1)),
        (T.arrow ⟦⟨n + 1, x⟩⟧).val =
          (anchoredHistoryPhase x 0, anchoredHistoryPhase x 1) := by
  obtain ⟨h, f, ds, hf, H⟩ := boundaryFanData_raw_trajectory_limit cfg D
  let := ds
  obtain ⟨hT2, hcount, hlc, hq, hpre, hK, σ, hproper, hsurj, hσ, hfiber⟩ := H
  let X := BoundaryAnchoredHistory D
  let p : ∀ n, X n → ℂ := fun _ x => (anchoredHistoryParameter x).val
  have hp (n : ℕ) : Continuous (p n) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hstep : ∀ n x, p (n + 1) (f n (n + 1) (Nat.le_succ n) x) =
      (D.B.μ : ℂ) * p n x := by
    intro n x
    erw [hf, Nat.leRecOn_succ']
    rfl
  obtain ⟨hφ, _⟩ := boundaryFanData_open_precompact_history_append cfg D
  have hcover (n : ℕ) : ball (0 : ℂ) D.r ⊆ range (p n) := by
    intro z hz
    obtain ⟨x, hx⟩ := (anchored_projective_history_proper_projections (cfg.b : ℂ)
      (boundaryHistoryAnchor D) hφ n).2.1 ⟨z, hz⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'
  have hμlt : ‖(D.B.μ : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.B.μ_mem.1] using D.B.μ_mem.2
  obtain ⟨Ψ, hΨ, _⟩ := sequential_directLimit_continuous_rescaled_coordinate
    X f (D.B.μ : ℂ) hμ hμlt p hp hstep D.r D.r_pos hcover
  have hsem : ∀ x, Ψ (σ x) = (D.B.μ : ℂ) * Ψ x :=
    hΨ.2.2.2 anchoredHistoryDrop σ (fun _ _ => rfl) hσ
  let u : ∀ n, X n → CP2 := fun _ x => anchoredHistoryPhase x 0
  have huc (n : ℕ) : Continuous (u n) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))
  have hu : ∀ n x, u n x = u (n + 1) (f n (n + 1) (Nat.le_succ n) x) := by
    intro n x
    erw [hf, Nat.leRecOn_succ']
    exact (Fin.snoc_castSucc (α := fun _ : Fin (n + 2) => CP2)
      (boundaryHistoryAnchor D (boundaryHistoryScale D x.val.1))
      x.val.2.val (0 : Fin (n + 1))).symm
  have hcompat : ∀ i j hij x, u i x = u j (f i j hij x) := by
    intro i j hij x
    induction j, hij using Nat.le_induction with
    | base => rw [DirectedSystem.map_self']
    | succ j hij ih =>
        rw [← DirectedSystem.map_map' f hij (Nat.le_succ j)]
        exact ih.trans (hu j _)
  let Sh := DirectLimit.lift f u hcompat
  have hShc : Continuous Sh := continuous_coinduced_dom.mpr
    (continuous_sigma_iff.mpr huc)
  have hSh : ∀ n (x : X n), Sh ⟦⟨n, x⟩⟧ = anchoredHistoryPhase x 0 :=
    fun _ _ => rfl
  have hrel : ∀ x, CartesianProjectiveRelation (cfg.b : ℂ) (Sh x) (Sh (σ x)) := by
    intro x
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk f x
    rw [← DirectLimit.mk_apply n (n + 1) a (Nat.le_succ n)]
    erw [hσ, hSh, hSh]
    exact (f n (n + 1) (Nat.le_succ n) a).val.2.property 0
  let T : RawBoundaryTrajectory cfg D := {
    anchor_arrow := h
    transition := f
    system := ds
    transition_eq := hf
    hausdorff := hT2
    secondCountable := hcount
    locallyCompact := hlc
    stage_open := hq
    stage_precompact := hpre
    compact_exhaustion := hK
    shift := σ
    shift_proper := hproper
    shift_surjective := hsurj
    shift_formula := hσ
    shift_fiber := hfiber
    parameter := Ψ
    parameter_continuous := hΨ.1
    parameter_surjective := hΨ.2.2.1
    parameter_formula := hΨ.2.1
    parameter_shift := hsem
    phase := Sh
    phase_continuous := hShc
    phase_formula := hSh
    phase_relation := hrel }
  refine ⟨T, ?_, ?_⟩
  · exact Continuous.subtype_mk
      (T.phase_continuous.prodMk (T.phase_continuous.comp T.shift_proper.continuous)) _
  · intro n x
    apply Prod.ext
    · exact T.phase_formula (n + 1) x
    · change T.phase (T.shift ⟦⟨n + 1, x⟩⟧) = anchoredHistoryPhase x 1
      erw [T.shift_formula, T.phase_formula]
      rfl

