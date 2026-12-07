import Submission.P2M.Context_ae0548dc4ff745678c8b65191376a958
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_curve_horizontal_model_ordinary_height
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_relation_reverse_parameter
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_finiteBoundaryHistoryModel_nonzero_germs
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic.FinCases
                                                                       
                                                                                                    
                                                                                        
                                                                                  
                                                                                 
                                                        
                              

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff

private theorem step_discriminant_ne (b : ℂ) (P : Fin 3 → ℂ) (p : ℂ × ℂ)
    (hP : P ≠ 0) (hp : projectivizeVector 2 P hP = affineToCP2 p)
    (hd : (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0) :
    (P 0 - b * P 2) ^ 2 + P 1 ^ 2 ≠ 0 := by
  have hstd : (![p.1, p.2, 1] : Fin 3 → ℂ) ≠ 0 := by
    intro h
    have hh := congrFun h 2
    simpa using hh
  obtain ⟨c, hc, hPc⟩ :=
    ((complexProjective_homogeneous_coordinates 2).2.2 _ _ hstd hP).mp hp.symm
  rw [hPc]
  change (c * p.1 - b * (c * 1)) ^ 2 + (c * p.2) ^ 2 ≠ 0
  rw [mul_one]
  have he : (c * p.1 - b * c) ^ 2 + (c * p.2) ^ 2 =
      c ^ 2 * ((p.1 - b) ^ 2 + p.2 ^ 2) := by ring
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hc) hd

theorem _root_.P2M_Sol_86371d52d77d4ca9bd79187daf6d47b7.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (M : FiniteBoundaryHistoryModel cfg D n) :
    ∃ N : FiniteBoundaryHistoryModel cfg D (n + 1),
      ∃ q : N.carrier → M.carrier,
        IsProperMap q ∧ Function.Surjective q ∧ IsOpenMap q ∧
        (∀ x : M.carrier, (q ⁻¹' {x}).Finite) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧
        (∀ x, anchoredHistoryDrop n (N.history x) = M.history (q x)) ∧
        ∀ i x, N.vector i.succ x = M.vector i (q x) := by
  classical
  let τ : M.carrier → ℂ := fun x => (anchoredHistoryParameter (M.history x)).val
  let s : M.carrier → CP2 := fun x => anchoredHistoryPhase (M.history x) 0
  have hphasec (i : Fin (n + 1)) :
      Continuous (fun x : M.carrier => anchoredHistoryPhase (M.history x) i) := by
    exact (continuous_apply i).comp M.history_continuous.subtype_val.snd.subtype_val
  have hsc : Continuous s := hphasec 0
  obtain ⟨hτn, hnon⟩ := finiteBoundaryHistoryModel_nonzero_germs cfg D n M
  have hD : ∀ x, ¬ ∀ᶠ y in 𝓝 x,
      (M.vector 0 y 0 - (-(cfg.b : ℂ)) * M.vector 0 y 2) ^ 2 + M.vector 0 y 1 ^ 2 = 0 := by
    simpa only [neg_mul, sub_neg_eq_add] using fun x => (hnon 0 x).2.2
  obtain ⟨X, t, hT2, hSC, c, hM, C, hC, q, p, V, hqp, hqs, hqo, hqf,
    hqa, hsa, hpa, hVa, hVZ, hVs, hpairp, hrange, hpairf, hrel, hord⟩ :=
    cartesian_projective_curve_horizontal_model_ordinary_height (-(cfg.b : ℂ))
      (M.vector 0) s τ (M.vector_analytic 0) M.parameter_analytic hτn hsc
      (fun x h => M.vector_represents 0 x h) (fun x => (hnon 0 x).1) hD
  letI := t
  letI := hT2
  letI := hSC
  letI := c
  letI := hM
  letI := C
  let H : X → BoundaryAnchoredHistory D (n + 1) := fun x =>
    anchoredHistoryPrepend (M.history (q x)) (p x)
      ((cartesian_projective_relation_reverse_parameter (cfg.b : ℂ) _ _).mpr (hrel x))
  let W : Fin (n + 2) → X → Fin 3 → ℂ := Fin.cons V (fun i x => M.vector i (q x))
  have htail (x : X) : anchoredHistoryDrop n (H x) = M.history (q x) := rfl
  have hHc : Continuous H := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact M.parameter_proper.continuous.comp hqa.continuous
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      induction i using Fin.cases with
      | zero => exact hpa.continuous
      | succ i => exact (hphasec i).comp hqa.continuous
  have htailord (x : X) (hx : (H x).IsOrdinary) : (M.history (q x)).IsOrdinary :=
    fun i => hx i.succ
  have hhead (x : M.carrier) (hx : (M.history x).IsOrdinary) :
      M.vector 0 x 2 ≠ 0 ∧
      (M.vector 0 x 0 - (-(cfg.b : ℂ)) * M.vector 0 x 2) ^ 2 + M.vector 0 x 1 ^ 2 ≠ 0 := by
    refine ⟨M.height_ordinary x hx 0, ?_⟩
    have hv : M.vector 0 x ≠ 0 := fun h => M.height_ordinary x hx 0 (congrFun h 2)
    obtain ⟨v, hvp, _, hvD⟩ := hx 0
    exact step_discriminant_ne _ _ _ hv
      ((M.vector_represents 0 x hv).symm.trans hvp) (by simpa using hvD)
  have hWheight (x : X) (hx : (H x).IsOrdinary) (i : Fin (n + 2)) : W i x 2 ≠ 0 := by
    induction i using Fin.cases with
    | zero => exact (hord x).mpr (hhead (q x) (htailord x hx))
    | succ i => exact M.height_ordinary (q x) (htailord x hx) i
  have hcover : ∀ K : BoundaryAnchoredHistory D (n + 1), K.IsOrdinary → ∃ x, H x = K := by
    intro K hK
    let Kd : BoundaryAnchoredHistory D n := anchoredHistoryDrop n K
    have hKd : Kd.IsOrdinary := fun i => hK i.succ
    obtain ⟨x, hx⟩ := M.covers_ordinary Kd hKd
    have hxo : (M.history x).IsOrdinary := by simpa only [hx] using hKd
    have hpoint : (x, anchoredHistoryPhase K 0) ∈ closure {v : M.carrier × CP2 |
        M.vector 0 v.1 2 ≠ 0 ∧
        (M.vector 0 v.1 0 - (-(cfg.b : ℂ)) * M.vector 0 v.1 2) ^ 2 + M.vector 0 v.1 1 ^ 2 ≠ 0 ∧
        CartesianProjectiveRelation (-(cfg.b : ℂ)) (s v.1) v.2} := by
      apply subset_closure
      refine ⟨(hhead x hxo).1, (hhead x hxo).2, ?_⟩
      apply (cartesian_projective_relation_reverse_parameter (cfg.b : ℂ) _ _).mp
      change CartesianProjectiveRelation (cfg.b : ℂ) (anchoredHistoryPhase K 0)
        (anchoredHistoryPhase (M.history x) 0)
      rw [hx]
      exact K.val.2.property 0
    rw [← hrange] at hpoint
    obtain ⟨y, hy⟩ := hpoint
    have hqyx : q y = x := congrArg Prod.fst hy
    have hpy : p y = anchoredHistoryPhase K 0 := congrArg Prod.snd hy
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change anchoredHistoryParameter (M.history (q y)) = anchoredHistoryParameter K
      rw [hqyx, hx]
      rfl
    · apply Subtype.ext
      funext i
      induction i using Fin.cases with
      | zero => exact hpy
      | succ i =>
        change anchoredHistoryPhase (M.history (q y)) i = anchoredHistoryPhase K i.succ
        rw [hqyx, hx]
        rfl
  let N : FiniteBoundaryHistoryModel cfg D (n + 1) := {
    carrier := X
    history := H
    history_continuous := hHc
    parameter_proper := M.parameter_proper.comp hqp
    parameter_surjective := M.parameter_surjective.comp hqs
    parameter_open := M.parameter_open.comp hqo
    parameter_finite := fun z => (M.parameter_finite z).preimage' (fun x _ => hqf x)
    parameter_analytic := M.parameter_analytic.comp hqa
    vector := W
    vector_analytic := fun i => by
      induction i using Fin.cases with
      | zero => exact hVa
      | succ i => exact (M.vector_analytic i).comp hqa
    vector_represents := fun i x h => by
      induction i using Fin.cases with
      | zero => exact hVs x h
      | succ i => exact M.vector_represents i (q x) h
    height_ordinary := hWheight
    covers_ordinary := hcover }
  exact ⟨N, q, hqp, hqs, hqo, hqf, hqa, htail, fun _ _ => rfl⟩

