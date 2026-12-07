import Submission.P2M.Context_c4c5bd59906349d097a4714e6d4b1aea
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_phase_itinerary
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Mathlib.Tactic
                                                                              
                                                                            
                     

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_3de54a0a3af947578382d42621e008ef.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ e : DirectLimit (BoundaryAnchoredHistory D) T.transition ≃ₜ
        {px : CP2 × DirectLimit (BoundaryAnchoredHistory D) T.transition //
          CartesianProjectiveRelation (cfg.b : ℂ) px.1 (T.phase px.2)},
      (∀ x, (e x).val = (T.phase x, T.shift x)) ∧
      (∀ px, T.phase (e.symm px) = px.val.1 ∧ T.shift (e.symm px) = px.val.2) ∧
      ∀ px, T.parameter (e.symm px) = (D.B.μ : ℂ)⁻¹ * T.parameter px.val.2 := by
  classical
  let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
  letI : T2Space W := T.hausdorff
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  let P := {px : CP2 × W // CartesianProjectiveRelation (cfg.b : ℂ) px.1 (T.phase px.2)}
  let F : W → P := fun x => ⟨(T.phase x, T.shift x), T.phase_relation x⟩
  have hFc : Continuous F := (T.phase_continuous.prodMk T.shift_proper.continuous).subtype_mk _
  have hFi : Function.Injective F := by
    intro x y h
    have h0 : T.phase x = T.phase y := congrArg (fun p : P => p.val.1) h
    have hs : T.shift x = T.shift y := congrArg (fun p : P => p.val.2) h
    apply (rawBoundaryTrajectory_phase_itinerary cfg D T).2
    funext n
    cases n with
    | zero => exact h0
    | succ n => simp only [Function.iterate_succ_apply, hs]
  have hFs : Function.Surjective F := by
    rintro ⟨⟨p, y⟩, hp⟩
    induction y using Quotient.inductionOn with
    | h a =>
      rcases a with ⟨n, x⟩
      have hp' : CartesianProjectiveRelation (cfg.b : ℂ) p (anchoredHistoryPhase x 0) := by
        simpa only [T.phase_formula] using hp
      let z : BoundaryAnchoredHistory D (n + 1) := anchoredHistoryPrepend x p hp'
      refine ⟨(⟦⟨n + 1, z⟩⟧ : W), ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change T.phase ⟦⟨n + 1, z⟩⟧ = p
        rw [T.phase_formula]
        rfl
      · change T.shift ⟦⟨n + 1, z⟩⟧ = ⟦⟨n, x⟩⟧
        rw [T.shift_formula]
        rfl
  have hFp : IsProperMap F :=
    isProperMap_of_comp_of_t2 hFc (continuous_snd.comp continuous_subtype_val) T.shift_proper
  let e : W ≃ₜ P := (Equiv.ofBijective F ⟨hFi, hFs⟩).toHomeomorphOfContinuousClosed
    hFc hFp.isClosedMap
  have he : ∀ x, (e x).val = (T.phase x, T.shift x) := fun _ => rfl
  have hinv : ∀ px, T.phase (e.symm px) = px.val.1 ∧ T.shift (e.symm px) = px.val.2 := by
    intro px
    have hh := congrArg Subtype.val (e.apply_symm_apply px)
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  refine ⟨e, he, hinv, ?_⟩
  intro px
  have hm : (D.B.μ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt D.B.μ_mem.1
  have hs := T.parameter_shift (e.symm px)
  rw [(hinv px).2] at hs
  rw [hs, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

