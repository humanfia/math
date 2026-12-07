import Submission.P2M.Context_20dc8f483bb74ced866a7db495b08439
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_zero_parameter_axial_phases
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_no_constant_germ_of_fiber_avoidance
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic.FinCases
                                                                       
                                                                                            
                                                                                  
                                                                                            
                                       
                                                        
                              

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff

private theorem discriminant_ne_of_rep (b : ℂ) (P : Fin 3 → ℂ) (p : ℂ × ℂ)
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

private theorem zero_ordinary (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (H : BoundaryAnchoredHistory D n)
    (hH : (anchoredHistoryParameter H).val = 0) : H.IsOrdinary := by
  intro i
  obtain ⟨k, hk, hl, hr⟩ := boundaryAnchoredHistory_zero_parameter_axial_phases cfg D n H hH i
  have hpos : 0 < 1 / 2 - cfg.b := sub_pos.mpr cfg.b_lt_half
  refine ⟨(fanHalfCenter k, 0), hk, ?_, ?_⟩
  · simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
      pow_ne_zero 2 (norm_pos_iff.mp (hpos.trans_le hl))
  · simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
      pow_ne_zero 2 (norm_pos_iff.mp (hpos.trans_le hr))

theorem _root_.P2M_Sol_fa0c3e78aaf04a05a1b4c986ee810ef6.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (M : FiniteBoundaryHistoryModel cfg D n) :
    (∀ x : M.carrier, ¬ ∀ᶠ y in 𝓝 x,
      (anchoredHistoryParameter (M.history y)).val =
        (anchoredHistoryParameter (M.history x)).val) ∧
    ∀ i : Fin (n + 1), ∀ x : M.carrier,
      (¬ ∀ᶠ y in 𝓝 x, M.vector i y 2 = 0) ∧
      (¬ ∀ᶠ y in 𝓝 x,
        (M.vector i y 0 - (cfg.b : ℂ) * M.vector i y 2) ^ 2 + M.vector i y 1 ^ 2 = 0) ∧
      (¬ ∀ᶠ y in 𝓝 x,
        (M.vector i y 0 + (cfg.b : ℂ) * M.vector i y 2) ^ 2 + M.vector i y 1 ^ 2 = 0) := by
  let q : M.carrier → ball (0 : ℂ) D.r := fun x => anchoredHistoryParameter (M.history x)
  let τ : M.carrier → ℂ := fun x => (q x).val
  have hτo : IsOpenMap τ := isOpen_ball.isOpenMap_subtype_val.comp M.parameter_open
  have hτn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, τ y = τ x := by
    intro x hh
    have he : ∀ᶠ z in 𝓝 (τ x), z = τ x := by
      rw [← hτo.map_nhds_eq (M.parameter_analytic x).continuousAt]
      exact hh
    have he' : ∀ᶠ z in 𝓝[≠] (τ x), z = τ x := he.filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hze, hzne⟩ := (he'.and self_mem_nhdsWithin).exists
    exact hzne hze
  have hbase : PreconnectedSpace (ball (0 : ℂ) D.r) :=
    Subtype.preconnectedSpace (convex_ball (0 : ℂ) D.r).isPreconnected
  letI := hbase
  let z : ball (0 : ℂ) D.r := ⟨0, mem_ball_self D.r_pos⟩
  have hz (x : M.carrier) (hx : q x = z) : (M.history x).IsOrdinary :=
    zero_ordinary cfg D n (M.history x) (congrArg Subtype.val hx)
  refine ⟨hτn, fun i => ?_⟩
  have hcoord (j : Fin 3) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => M.vector i x j) :=
    ((contDiff_apply ℂ (fun _ : Fin 3 => ℂ) j).contMDiff.comp (M.vector_analytic i) :)
  have hDa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x =>
      (M.vector i x 0 - (cfg.b : ℂ) * M.vector i x 2) ^ 2 + M.vector i x 1 ^ 2) := by
    have hf : ContDiff ℂ ω (fun v : Fin 3 → ℂ => (v 0 - (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2) := by fun_prop
    exact hf.contMDiff.comp (M.vector_analytic i)
  have hDb : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x =>
      (M.vector i x 0 + (cfg.b : ℂ) * M.vector i x 2) ^ 2 + M.vector i x 1 ^ 2) := by
    have hf : ContDiff ℂ ω (fun v : Fin 3 → ℂ => (v 0 + (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2) := by fun_prop
    exact hf.contMDiff.comp (M.vector_analytic i)
  have hheight := mdifferentiable_no_constant_germ_of_fiber_avoidance q
    M.parameter_proper.isClosedMap M.parameter_open _ ((hcoord 2).mdifferentiable (by simp))
    z 0 (fun x hx => M.height_ordinary x (hz x hx) i)
  have hav (x : M.carrier) (hx : q x = z) :
      (M.vector i x 0 - (cfg.b : ℂ) * M.vector i x 2) ^ 2 + M.vector i x 1 ^ 2 ≠ 0 ∧
      (M.vector i x 0 + (cfg.b : ℂ) * M.vector i x 2) ^ 2 + M.vector i x 1 ^ 2 ≠ 0 := by
    have hh : M.vector i x ≠ 0 := fun hh =>
      M.height_ordinary x (hz x hx) i (congrFun hh 2)
    obtain ⟨p, hp, ha, hb⟩ := hz x hx i
    have hr := (M.vector_represents i x hh).symm.trans hp
    refine ⟨discriminant_ne_of_rep _ _ _ hh hr ha, ?_⟩
    simpa only [neg_mul, sub_neg_eq_add] using
      discriminant_ne_of_rep (-(cfg.b : ℂ)) _ _ hh hr (by simpa using hb)
  have hleft := mdifferentiable_no_constant_germ_of_fiber_avoidance q
    M.parameter_proper.isClosedMap M.parameter_open _ (hDa.mdifferentiable (by simp))
    z 0 (fun x hx => (hav x hx).1)
  have hright := mdifferentiable_no_constant_germ_of_fiber_avoidance q
    M.parameter_proper.isClosedMap M.parameter_open _ (hDb.mdifferentiable (by simp))
    z 0 (fun x hx => (hav x hx).2)
  exact fun x => ⟨hheight x, hleft x, hright x⟩

