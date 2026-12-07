import Submission.P2M.Context_ec5224f9cf694b2e8c2928d3efa481d6
import Submission.Theorems.Thm_Geometry_Equichordal_primitiveBoundaryHistoryModel_analytic_continuation
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_finite_curve_model
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_open_precompact_history_append
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_holomorphic_phases_discrete_fibers
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_finite_horizontal_model
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_primitive_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_primitiveBoundaryHistoryModel_deletion_system
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_curve_model_shift
                                                                                            
                                                                                        
                                                                                       
                                                                                                   
                                                                                        
                                                                                           
                                                                                      
                                                                                       

open Geometry.Equichordal Set Topology Filter Metric Function
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false in
theorem _root_.P2M_Sol_d6e29671ca054d8993d82511c8a2b899.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ N : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n,
    ∃ step : ∀ n, (N n).carrier → (N (n + 1)).carrier,
      (∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (step n) ∧
        IsOpenEmbedding (step n) ∧ IsCompact (closure (range (step n))) ∧
        (∀ x, (N (n + 1)).history (step n x) =
          anchoredHistoryAppend (boundaryHistoryScale D) T.anchor_arrow n ((N n).history x)) ∧
        range (step n) = (N (n + 1)).history ⁻¹'
          range (anchoredHistoryAppend (boundaryHistoryScale D) T.anchor_arrow n)) ∧
      ∃ f : ∀ i j, i ≤ j → C((N i).carrier, (N j).carrier),
        ∃ ds : DirectedSystem (fun n => (N n).carrier) (f · · ·),
          (∀ i j hij x, f i j hij x = Nat.leRecOn hij (fun {n} => step n) x) ∧
          (letI := ds;
            let X := DirectLimit (fun n => (N n).carrier) f
            ∃ c : ChartedSpace ℂ X, letI := c;
              IsManifold 𝓘(ℂ, ℂ) ω X ∧ T2Space X ∧ SecondCountableTopology X ∧
              (∀ n, IsOpenEmbedding (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) ∧
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                  (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) ∧
                IsCompact (closure (range (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X))))) ∧
              ∃ P : X → DirectLimit (BoundaryAnchoredHistory D) T.transition,
                IsProperMap P ∧ (∀ y, (P ⁻¹' {y}).Finite) ∧
                (∀ n (x : (N n).carrier), P ⟦⟨n, x⟩⟧ = ⟦⟨n, (N n).history x⟩⟧) ∧
                range P = ⋃ n, (fun H : BoundaryAnchoredHistory D n =>
                  (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ''
                    closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} ∧
                (∀ n (S : Set (BoundaryAnchoredHistory D n)),
                  P ⁻¹' ((fun H : BoundaryAnchoredHistory D n =>
                    (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) '' S) =
                    (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) '' ((N n).history ⁻¹' S)) ∧
                (∀ n (H : BoundaryAnchoredHistory D n),
                  (P ⁻¹' {(⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)}).ncard =
                    ((N n).history ⁻¹' {H}).ncard) ∧
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) ∧
                Surjective (T.parameter ∘ P) ∧
                HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) ∧
                (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) ∧
                (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition), IsCompact K →
                  ∃ n, ∃ L : Set (N n).carrier, IsCompact L ∧
                    (fun x : (N n).carrier => (⟦⟨n, x⟩⟧ : X)) '' L = P ⁻¹' K) ∧
                (∀ Q : X → DirectLimit (BoundaryAnchoredHistory D) T.transition,
                  (∀ n (x : (N n).carrier), Q ⟦⟨n, x⟩⟧ = ⟦⟨n, (N n).history x⟩⟧) → Q = P) ∧
                ∃ σ : X → X, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧
                  IsProperMap σ ∧ (∀ x, (σ ⁻¹' {x}).Finite) ∧ Surjective σ ∧
                  P ∘ σ = T.shift ∘ P ∧
                  (∀ x, T.parameter (P (σ x)) = (D.B.μ : ℂ) * T.parameter (P x)) ∧
                  ∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
                    (T.phase (P x)) (T.phase (P (σ x)))) := by
  classical
  have hmodels (n : ℕ) : Nonempty (PrimitiveBoundaryHistoryModel cfg D n) := by
    obtain ⟨M, -⟩ := boundaryAnchoredHistory_finite_horizontal_model cfg D n
    obtain ⟨N, -⟩ := finiteBoundaryHistoryModel_primitive_normalization cfg D n M
    exact ⟨N⟩
  let N : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n :=
    fun n => Classical.choice (hmodels n)
  refine ⟨N, ?_⟩
  obtain ⟨step, hstep, f, ds, hf, hT2, hcount, hlc, hj, hcompact, -⟩ :=
    primitiveBoundaryHistoryModel_analytic_continuation cfg D N T.anchor_arrow
  let := ds
  have hfo : ∀ i j hij, IsOpenEmbedding (f i j hij) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      have he : (f i i le_rfl : _ → _) = id := by
        funext x
        simpa only [Nat.leRecOn_self, id_eq] using hf i i le_rfl x
      rw [he]
      exact IsOpenEmbedding.id
    | succ j hij ih =>
      have he : (f i (j + 1) (Nat.le_succ_of_le hij) : _ → _) = step j ∘ f i j hij := by
        funext x
        simp only [hf, Nat.leRecOn_succ hij, Function.comp_apply]
      rw [he]
      exact (hstep j).2.1.comp ih
  have hfa : ∀ i j hij, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f i j hij) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      have he : (f i i le_rfl : _ → _) = id := by
        funext x
        simpa only [Nat.leRecOn_self, id_eq] using hf i i le_rfl x
      rw [he]
      exact contMDiff_id
    | succ j hij ih =>
      have he : (f i (j + 1) (Nat.le_succ_of_le hij) : _ → _) = step j ∘ f i j hij := by
        funext x
        simp only [hf, Nat.leRecOn_succ hij, Function.comp_apply]
      rw [he]
      exact (hstep j).1.comp ih
  have hfstep (n : ℕ) : (f n (n + 1) (Nat.le_succ n) : _ → _) = step n := by
    funext x
    simpa only [Nat.leRecOn_succ'] using hf n (n + 1) (Nat.le_succ n) x
  have htstep (n : ℕ) (H : BoundaryAnchoredHistory D n) :
      T.transition n (n + 1) (Nat.le_succ n) H =
        anchoredHistoryAppend (boundaryHistoryScale D) T.anchor_arrow n H := by
    simpa only [Nat.leRecOn_succ'] using T.transition_eq n (n + 1) (Nat.le_succ n) H
  have hcomm (n : ℕ) (x : (N n).carrier) :
      T.transition n (n + 1) (Nat.le_succ n) ((N n).history x) =
        (N (n + 1)).history (f n (n + 1) (Nat.le_succ n) x) := by
    rw [hfstep, htstep]
    exact ((hstep n).2.2.2.1 x).symm
  have hpull (n : ℕ) (H : BoundaryAnchoredHistory D n) (x : (N (n + 1)).carrier)
      (hx : (N (n + 1)).history x = T.transition n (n + 1) (Nat.le_succ n) H) :
      ∃ z : (N n).carrier, (N n).history z = H ∧ f n (n + 1) (Nat.le_succ n) z = x := by
    have hxrange : x ∈ range (step n) := by
      rw [(hstep n).2.2.2.2]
      exact ⟨H, (htstep n H).symm.trans hx.symm⟩
    obtain ⟨z, rfl⟩ := hxrange
    refine ⟨z, ?_, congrFun (hfstep n) z⟩
    obtain ⟨-, h0, hopen, -⟩ := boundaryFanData_open_precompact_history_append cfg D
    apply (hopen n).injective
    exact ((hstep n).2.2.2.1 z).symm.trans (hx.trans (htstep n H))
  have hnon (n : ℕ) (x : (N n).carrier) : ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryPhase ((N n).history y) 0 = anchoredHistoryPhase ((N n).history x) 0 :=
    ((boundaryAnchoredHistory_holomorphic_phases_discrete_fibers cfg D n
      (fun x => anchoredHistoryParameter ((N n).history x))
      (N n).parameter_proper.isClosedMap (N n).parameter_open
      (N n).history (N n).history_proper.continuous (fun _ => rfl)
      (N n).phase_lifts).2 0).1 x
  obtain ⟨c, hm, ht2, hsc, hja, P, hP, hsurj, hfinite, hformula, hpreimage,
    hfiber, hparam, hparamSurj, hphase, hphaseNon, hK, huniq⟩ :=
    rawBoundaryTrajectory_proper_finite_curve_model cfg D T (fun n => (N n).carrier)
      f hfo hfa (fun n => (N n).history) (fun n => (N n).history_proper)
      (fun n => (N n).history_finite) (fun n => (N n).parameter_surjective)
      hcomm hpull (fun n => (N n).parameter_analytic) (fun n => (N n).phase_lifts 0) hnon
  let := c
  let := hm
  let := ht2
  obtain ⟨δ, hδa, hδo, hδp, hδf, hδs, hδraw, hδsquare, -⟩ :=
    primitiveBoundaryHistoryModel_deletion_system cfg D T.anchor_arrow N step
      (fun n => (hstep n).1) (fun n => (hstep n).2.1.isOpenMap)
      (fun n => (hstep n).2.2.2.1)
  have hδsquare' (n : ℕ) (x : (N (n + 1)).carrier) :
      δ (n + 1) (f (n + 1) (n + 2) (Nat.le_succ (n + 1)) x) =
        f n (n + 1) (Nat.le_succ n) (δ n x) := by
    rw [hfstep, hfstep]
    exact hδsquare n x
  obtain ⟨σ, hσa, hσp, hσf, hσstage, hσproj, hσparam, hσphase, hσinj, hσsurj, -⟩ :=
    rawBoundaryTrajectory_proper_curve_model_shift cfg D T (fun n => (N n).carrier)
      f hfo (hfa 0 1 (Nat.le_succ 0)) hja (fun n => (N n).history)
      P hP hformula δ hδa hδf hδsquare' hδraw
  refine ⟨step, hstep, f, ds, hf, c, hm, ht2, hsc,
    (fun n => ⟨(hj n).1, hja n, (hj n).2⟩),
    P, hP, hfinite, hformula, ?_, hpreimage, hfiber, hparam, hparamSurj, hphase,
    hphaseNon, hK, huniq, σ, hσa, hσp, hσf, hσsurj hδs, hσproj, hσparam, hσphase⟩
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk f x
    exact mem_iUnion.mpr ⟨n, (N n).history a,
      (N n).history_image.subset ⟨a, rfl⟩, (hformula n a).symm⟩
  · intro hw
    obtain ⟨n, H, hH, heq⟩ := mem_iUnion.mp hw
    obtain ⟨x, hx⟩ := (N n).history_image.symm.subset hH
    refine ⟨⟦⟨n, x⟩⟧, ?_⟩
    rw [hformula, hx]
    exact heq

