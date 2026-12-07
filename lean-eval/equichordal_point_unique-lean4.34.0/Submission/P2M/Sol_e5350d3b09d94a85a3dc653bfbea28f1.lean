import Submission.P2M.Context_561c331579734ad18d39115d84e1c56a
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_orbit_analyticAt_affine
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_open
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_phase_itinerary
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_initialPhase_locally_injective
import Submission.Theorems.Thm_Geometry_Equichordal_cartesianProjectiveArrow_source_localHomeomorph_affine
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
                                                                                     
                                                                                      
                                                                              
                                                                                                   
                                                                                               
                                                                          

open Geometry.Equichordal LeanEval.Geometry.Equichordal Set Topology Filter Metric

private theorem phase_locally_injective (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (x : DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hx : x ∈ T.regularAffineLocus) :
    ∃ U : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition),
      IsOpen U ∧ x ∈ U ∧ InjOn T.phase U := by
  let X := DirectLimit (BoundaryAnchoredHistory D) T.transition
  have hφ : Function.Injective (boundaryHistoryAnchor D) := by
    intro z w h
    apply Subtype.ext
    apply D.B.Φs_injective (ball_subset_ball D.r_lt_pair.le z.property)
      (ball_subset_ball D.r_lt_pair.le w.property)
    exact (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective h
  obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk T.transition x
  let S := {a : CartesianProjectiveArrow (cfg.b : ℂ) |
    ∃ p : ℂ × ℂ, a.val.1 = affineToCP2 p ∧ affineDiscriminant (cfg.b : ℂ) p ≠ 0}
  have ha : ∀ i : Fin n,
      (⟨(anchoredHistoryPhase a i.castSucc, anchoredHistoryPhase a i.succ),
        a.val.2.property i⟩ : CartesianProjectiveArrow (cfg.b : ℂ)) ∈ S := by
    intro i
    obtain ⟨p, hp, hD, -⟩ := hx i.castSucc.val
    rw [(rawBoundaryTrajectory_phase_itinerary cfg D T).1] at hp
    exact ⟨p, hp, hD⟩
  obtain ⟨U, hU, haU, hinj⟩ :=
    anchored_projective_history_initialPhase_locally_injective (cfg.b : ℂ)
      (boundaryHistoryAnchor D) hφ S
      (cartesianProjectiveArrow_source_localHomeomorph_affine (cfg.b : ℂ)) n a ha
  let q : BoundaryAnchoredHistory D n → X := fun a => ⟦⟨n, a⟩⟧
  refine ⟨q '' U, (T.stage_open n).isOpenMap U hU, ⟨a, haU, rfl⟩, ?_⟩
  rintro y ⟨v, hv, rfl⟩ z ⟨w, hw, rfl⟩ heq
  apply congrArg q
  apply hinj hv hw
  simpa only [q, T.phase_formula] using heq

theorem _root_.P2M_Sol_e5350d3b09d94a85a3dc653bfbea28f1.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (x : DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hx : x ∈ T.regularAffineLocus) :
    ∃ e : OpenPartialHomeomorph
        (DirectLimit (BoundaryAnchoredHistory D) T.transition) ℂ,
      x ∈ e.source ∧ (e : _ → ℂ) = T.parameter ∧
      e.source ⊆ T.regularAffineLocus ∧ InjOn T.phase e.source ∧
      ∃ P : ℕ → ℂ → ℂ × ℂ,
        (∀ k, AnalyticAt ℂ (P k) (T.parameter x)) ∧
        (∀ k, affineToCP2 (P k (T.parameter x)) = T.phase (T.shift^[k] x)) ∧
        ∀ k, ∀ᶠ z in 𝓝 (T.parameter x),
          affineToCP2 (P k z) = T.phase (T.shift^[k] (e.symm z)) := by
  let X := DirectLimit (BoundaryAnchoredHistory D) T.transition
  obtain ⟨e₀, hxe₀, he₀⟩ :=
    (rawBoundaryTrajectory_regularAffineLocus_open cfg D T).2.2.2.2.1 x hx
  obtain ⟨U, hU, hxU, hphase⟩ := phase_locally_injective cfg D T x hx
  let e := e₀.restrOpen (U ∩ T.regularAffineLocus)
    (hU.inter (rawBoundaryTrajectory_regularAffineLocus_open cfg D T).1)
  have hxe : x ∈ e.source := ⟨hxe₀, hxU, hx⟩
  have he : T.parameter = (e : X → ℂ) := he₀
  have hesub : e.source ⊆ T.regularAffineLocus := fun _ h => h.2.2
  have heinj : InjOn T.phase e.source := hphase.mono (fun _ h => h.2.1)
  have hex : e x = T.parameter x := congrFun he.symm x
  have hei : e.symm (T.parameter x) = x := by rw [← hex]; exact e.left_inv hxe
  have htarget : T.parameter x ∈ e.target := hex ▸ e.map_source hxe
  have hec : ContinuousAt e.symm (T.parameter x) :=
    e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds htarget)
  choose p hp hs ht using hx
  let H : ℕ → ℂ → CP2 := fun k z => T.phase (T.shift^[k] (e.symm z))
  have hH (k) : ContinuousAt (H k) (T.parameter x) :=
    (T.phase_continuous.comp (T.shift_proper.continuous.iterate k)).continuousAt.comp hec
  have hpoint (k) : H k (T.parameter x) = affineToCP2 (p k) := by
    simpa only [H, hei] using hp k
  have hrel (k) : ∀ᶠ z in 𝓝 (T.parameter x),
      CartesianProjectiveRelation (cfg.b : ℂ) (H k z) (H (k + 1) z) := by
    apply Eventually.of_forall
    intro z
    simpa only [H, Function.iterate_succ_apply'] using
      T.phase_relation (T.shift^[k] (e.symm z))
  obtain ⟨n, a, ha⟩ := DirectLimit.exists_eq_mk T.transition x
  let j : BoundaryAnchoredHistory D n → X := fun a => ⟦⟨n, a⟩⟧
  have hxj : x ∈ range j := ⟨a, ha.symm⟩
  have hterminal : ∀ᶠ z in 𝓝 (T.parameter x),
      H n z = affineToCP2 (D.B.Φs ((D.B.μ : ℂ)^n * z)) := by
    have hj : ∀ᶠ z in 𝓝 (T.parameter x), e.symm z ∈ range j :=
      hec.eventually (by rw [hei]; exact (T.stage_open n).isOpen_range.mem_nhds hxj)
    filter_upwards [hj, e.open_target.mem_nhds htarget] with z hz hze
    obtain ⟨a', ha'⟩ := hz
    have hparam : (D.B.μ : ℂ)^n * z = (anchoredHistoryParameter a').val := by
      have hzparam : T.parameter (j a') = z := by
        rw [ha', he, e.right_inv hze]
      rw [T.parameter_formula] at hzparam
      rw [← hzparam]
      have hμ : (D.B.μ : ℂ)^n ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne')
      exact mul_inv_cancel_left₀ hμ _
    dsimp [H]
    rw [← ha']
    have hh := (rawBoundaryTrajectory_phase_itinerary cfg D T).1 n a' (Fin.last n)
    change T.phase (T.shift^[n] (j a')) = _ at hh
    rw [hh, hparam]
    exact a'.property
  have hparam0 : (D.B.μ : ℂ)^n * T.parameter x = (anchoredHistoryParameter a).val := by
    rw [ha, T.parameter_formula]
    have hμ : (D.B.μ : ℂ)^n ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne')
    exact mul_inv_cancel_left₀ hμ _
  have hqa : AnalyticAt ℂ (fun z => D.B.Φs ((D.B.μ : ℂ)^n * z)) (T.parameter x) := by
    apply (D.B.Φs_analytic _ ?_).comp (analyticAt_const.mul analyticAt_id)
    change (D.B.μ : ℂ)^n * T.parameter x ∈ ball 0 D.B.ε
    rw [hparam0]
    exact ball_subset_ball D.r_lt_pair.le (anchoredHistoryParameter a).property
  obtain ⟨P, hPa, hP0, hPe⟩ := cartesian_projective_orbit_analyticAt_affine (cfg.b : ℂ)
    H (T.parameter x) p hH hpoint hs hrel
    n (fun z => D.B.Φs ((D.B.μ : ℂ)^n * z)) hqa hterminal (fun i => ht i.succ.val)
  refine ⟨e, hxe, he.symm, hesub, heinj, P, hPa, ?_, hPe⟩
  intro k
  rw [hP0]
  exact (hp k).symm

