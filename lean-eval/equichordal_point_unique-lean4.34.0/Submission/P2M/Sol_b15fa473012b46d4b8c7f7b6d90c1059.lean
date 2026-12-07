import Submission.P2M.Context_c77ced1c29704b0eb12fb5a8eec246c7
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_scalar_family_finite_fan_cover
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_uniform_attraction
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic
                                                                                                    
                                                                                 
                                                     
                                               
                                                      
                     

open Geometry.Equichordal Metric Set Topology Filter Function TopologicalSpace

private theorem puncturedUnitBallConnected :
    IsConnected {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ < 1} := by
  let e := Homeomorph.unitBall (E := ℂ)
  have hconn : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; norm_num) 0
  have hzero : (e 0 : ℂ) = 0 := by
    exact Homeomorph.coe_unitBall_apply_zero
  let f : {z : ℂ // z ≠ 0} → {z : ℂ // z ≠ 0} := fun z =>
    ⟨e z, by
      intro h
      have : e z.val = e 0 := Subtype.ext (h.trans hzero.symm)
      exact z.property (e.injective this)⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
  have hr : range f = {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ < 1} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      simpa only [mem_setOf_eq, mem_ball, dist_zero_right] using (e w.val).property
    · intro hz
      let w : ball (0 : ℂ) 1 := ⟨z, by simpa using hz⟩
      have hw : e.symm w ≠ 0 := by
        intro hh
        have hh' := congrArg (fun a => (e a : ℂ)) hh
        rw [e.apply_symm_apply, hzero] at hh'
        exact z.property hh'
      refine ⟨⟨e.symm w, hw⟩, ?_⟩
      apply Subtype.ext
      change (e (e.symm w) : ℂ) = z.val
      exact congrArg Subtype.val (e.apply_symm_apply w)
  letI : ConnectedSpace {z : ℂ // z ≠ 0} :=
    isConnected_iff_connectedSpace.mp (show IsConnected ({z : ℂ | z ≠ 0}) from hconn)
  rw [← hr]
  exact isConnected_range hf

theorem _root_.P2M_Sol_b15fa473012b46d4b8c7f7b6d90c1059.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    (p : M → DirectLimit (BoundaryAnchoredHistory D) T.transition) (hp : Continuous p)
    (q : M → {z : ℂ // z ≠ 0}) (hq : IsProperMap q) (hqopen : IsOpenMap q)
    (hqfinite : ∀ z, (q ⁻¹' {z}).Finite)
    (hpq : ∀ m, T.parameter (p m) = (q m).val)
    (S : M ≃ₜ M) (hshift : ∀ m, p (S m) = T.shift (p m)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < D.r ∧
      ∀ m, ‖(q m).val‖ < ε →
        p m ∈ range (fun H : BoundaryAnchoredHistory D 0 =>
          (⟦⟨0, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
        T.phase (p m) = affineToCP2 (D.B.Φs (q m).val) := by
  let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let U : Opens {z : ℂ // z ≠ 0} :=
    ⟨{z | ‖(z : ℂ)‖ < 1}, isOpen_lt continuous_subtype_val.norm continuous_const⟩
  have hUne : (U : Set {z : ℂ // z ≠ 0}).Nonempty := by
    refine ⟨⟨(1 / 2 : ℂ), by norm_num⟩, ?_⟩
    norm_num [U]
  have hUb : Bornology.IsBounded (Subtype.val '' (U : Set {z : ℂ // z ≠ 0})) := by
    apply (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset
    rintro _ ⟨z, hz, rfl⟩
    simpa [U] using hz
  obtain ⟨_, _, hK, _⟩ := rawBoundaryTrajectory_proper_scalar_family_finite_fan_cover
    cfg D T p hp q hq hqopen hqfinite hpq U
      puncturedUnitBallConnected.isPreconnected hUne hUb
  let K : Set W := closure (p '' (q ⁻¹' (U : Set {z : ℂ // z ≠ 0})))
  let V : Set W := range (fun H : BoundaryAnchoredHistory D 0 => (⟦⟨0, H⟩⟧ : W))
  let a : W := ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
    ⟨0, by simpa using D.r_pos⟩⟩⟧
  have hVa : V ∈ 𝓝 a := (T.stage_open 0).isOpen_range.mem_nhds ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := ((rawBoundaryTrajectory_uniform_attraction cfg D T).2.1 K hK V hVa).exists
  have hiterate (n : ℕ) (m : M) : p ((S^[n]) m) = (T.shift^[n]) (p m) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hshift, ih, iterate_succ_apply']
  have hscale (n : ℕ) (m : M) :
      (q ((S^[n]) m)).val = (D.B.μ : ℂ)^n * (q m).val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ← hpq, hshift, T.parameter_shift, hpq, ih, pow_succ]
      ring
  let ε : ℝ := min (D.B.μ ^ n) (D.r / 2)
  have he0 : 0 < ε := lt_min (pow_pos D.B.μ_mem.1 n) (half_pos D.r_pos)
  refine ⟨ε, he0, (min_le_right _ _).trans_lt (by linarith [D.r_pos]), ?_⟩
  intro m hm
  let v := (S.symm^[n]) m
  have hv : (S^[n]) v = m := by
    exact (S.symm.leftInverse_symm.iterate n) m
  have hqn : (q m).val = (D.B.μ : ℂ)^n * (q v).val := by
    simpa only [hv] using hscale n v
  have hvsmall : ‖(q v).val‖ < 1 := by
    have hnorm : ‖(q m).val‖ = D.B.μ ^ n * ‖(q v).val‖ := by
      rw [hqn, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos D.B.μ_mem.1]
    have hh := hm.trans_le (min_le_left (D.B.μ ^ n) (D.r / 2))
    rw [hnorm] at hh
    nlinarith [pow_pos D.B.μ_mem.1 n]
  have hmV : p m ∈ V := by
    rw [← hv, hiterate]
    exact hn (subset_closure (mem_image_of_mem p hvsmall))
  refine ⟨hmV, ?_⟩
  obtain ⟨H, hH⟩ := hmV
  have hparam : (anchoredHistoryParameter H).val = (q m).val := by
    simpa [← hH, T.parameter_formula] using hpq m
  rw [← hH, T.phase_formula]
  change H.val.2.val (Fin.last 0) = _
  rw [H.property]
  change affineToCP2 (D.B.Φs (anchoredHistoryParameter H).val) = _
  rw [hparam]

