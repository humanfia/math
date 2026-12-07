import Submission.P2M.Context_818cad2b7cee499ebf7117b572d8851d
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_phase_itinerary
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_iterate_stage_formula
import Mathlib.Analysis.SpecificLimits.Basic
                                                                              
                                                                                    
                                            

open Geometry.Equichordal Metric Set Topology Filter

private def scalingCurveHistory (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (H : ℝ → CP2)
    (hrel : ∀ t, CartesianProjectiveRelation (cfg.b : ℂ) (H t) (H (D.B.μ * t)))
    (hlocal : ∀ t : ℝ, ‖(t : ℂ)‖ < D.r → H t = affineToCP2 (D.B.Φs (t : ℂ)))
    (n : ℕ) (t : ℝ) (ht : ‖((D.B.μ ^ n * t : ℝ) : ℂ)‖ < D.r) :
    BoundaryAnchoredHistory D n :=
  ⟨(⟨((D.B.μ ^ n * t : ℝ) : ℂ), by simpa using ht⟩,
    ⟨fun i => H (D.B.μ ^ i.val * t), by
      intro i
      change CartesianProjectiveRelation (cfg.b : ℂ)
        (H (D.B.μ ^ i.val * t)) (H (D.B.μ ^ (i.val + 1) * t))
      rw [pow_succ', mul_assoc]
      exact hrel _⟩), hlocal _ ht⟩

theorem _root_.P2M_Sol_3c06724624ae4831909c034d448fd6f9.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (H : ℝ → CP2) (hH : Continuous H)
    (hrel : ∀ t, CartesianProjectiveRelation (cfg.b : ℂ) (H t) (H (D.B.μ * t)))
    (hlocal : ∀ t : ℝ, ‖(t : ℂ)‖ < D.r → H t = affineToCP2 (D.B.Φs (t : ℂ))) :
    ∃ L : ℝ → DirectLimit (BoundaryAnchoredHistory D) T.transition,
      IsClosedEmbedding L ∧
      (∀ t, T.parameter (L t) = (t : ℂ)) ∧
      (∀ t, T.phase (L t) = H t) ∧
      (∀ t, T.shift (L t) = L (D.B.μ * t)) ∧
      (∀ t : ℝ, ∀ ht : ‖(t : ℂ)‖ < D.r,
        L t = ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
          ⟨(t : ℂ), by simpa using ht⟩⟩⟧) ∧
      ∀ G : ℝ → DirectLimit (BoundaryAnchoredHistory D) T.transition,
        (∀ t, T.phase (G t) = H t) →
        (∀ t, T.shift (G t) = G (D.B.μ * t)) → G = L := by
  classical
  let X := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let : T2Space X := T.hausdorff
  let q : ∀ n, BoundaryAnchoredHistory D n → X := fun n x => ⟦⟨n, x⟩⟧
  let F := scalingCurveHistory cfg D H hrel hlocal
  obtain ⟨hphase, hinj⟩ := rawBoundaryTrajectory_phase_itinerary cfg D T
  obtain ⟨hj, hbase, hiter, hscale⟩ := rawBoundaryTrajectory_iterate_stage_formula cfg D T
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'
  have hval (n k : ℕ) (t : ℝ) (ht : ‖((D.B.μ ^ n * t : ℝ) : ℂ)‖ < D.r) :
      ((boundaryHistoryScale D)^[k] (anchoredHistoryParameter (F n t ht))).val =
        ((D.B.μ ^ (n + k) * t : ℝ) : ℂ) := by
    rw [hscale]
    change (D.B.μ : ℂ)^k * ((D.B.μ^n * t : ℝ) : ℂ) = _
    push_cast
    rw [pow_add]
    ring
  have hit (n : ℕ) (t : ℝ) (ht : ‖((D.B.μ ^ n * t : ℝ) : ℂ)‖ < D.r)
      (k : ℕ) : T.phase (T.shift^[k] (q n (F n t ht))) = H (D.B.μ ^ k * t) := by
    by_cases hk : k ≤ n
    · exact hphase n (F n t ht) ⟨k, by omega⟩
    · have hkn : k = n + (k - n) := by omega
      rw [hkn]
      erw [hiter, T.phase_formula]
      change affineToCP2 (D.B.Φs
        (((boundaryHistoryScale D)^[k - n] (anchoredHistoryParameter (F n t ht))).val)) = _
      rw [hval]
      apply (hlocal _ _).symm
      have hz := ((boundaryHistoryScale D)^[k - n]
        (anchoredHistoryParameter (F n t ht))).property
      rw [mem_ball, dist_zero_right, hval] at hz
      exact hz
  have hex (t : ℝ) : ∃ n : ℕ, ‖((D.B.μ ^ n * t : ℝ) : ℂ)‖ < D.r := by
    have hp : Tendsto (fun n : ℕ => D.B.μ^n * |t|) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.B.μ_mem.1.le
        D.B.μ_mem.2).mul_const |t|
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hp).2 D.r D.r_pos).exists
    refine ⟨n, ?_⟩
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos D.B.μ_mem.1] using hn
  choose N hN using hex
  let L : ℝ → X := fun t => q (N t) (F (N t) t (hN t))
  have hLit (t : ℝ) (k : ℕ) : T.phase (T.shift^[k] (L t)) = H (D.B.μ ^ k * t) :=
    hit (N t) t (hN t) k
  have hagree (n : ℕ) (t : ℝ) (ht : ‖((D.B.μ ^ n * t : ℝ) : ℂ)‖ < D.r) :
      L t = q n (F n t ht) := by
    apply hinj
    exact funext fun k => (hLit t k).trans (hit n t ht k).symm
  have hL : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let n := N t
    have hn := hN t
    let U := {t : ℝ | ‖((D.B.μ ^ n * t : ℝ) : ℂ)‖ < D.r}
    have hU : IsOpen U := isOpen_lt
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).norm continuous_const
    have hF : Continuous (fun t : U => F n t.val t.property) := by
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_subtype_val)).subtype_mk _
      · apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        exact hH.comp (continuous_const.mul continuous_subtype_val)
    have hc : Continuous (fun t : U => L t.val) := by
      have heq : (fun t : U => L t.val) = fun t : U => q n (F n t.val t.property) :=
        funext fun t => hagree n t.val t.property
      rw [heq]
      exact (T.stage_open n).continuous.comp hF
    exact ((continuousOn_iff_continuous_domRestrict.mpr hc) t hn).continuousAt (hU.mem_nhds hn)
  have hparam (t : ℝ) : T.parameter (L t) = (t : ℂ) := by
    rw [hagree (N t) t (hN t), T.parameter_formula]
    change ((D.B.μ : ℂ) ^ N t)⁻¹ * ((D.B.μ ^ N t * t : ℝ) : ℂ) = _
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hμ), one_mul]
  have hshift (t : ℝ) : T.shift (L t) = L (D.B.μ * t) := by
    apply hinj
    funext k
    dsimp only
    rw [← Function.iterate_succ_apply, hLit, hLit]
    congr 1
    rw [pow_succ, mul_assoc]
  have hclosed : IsClosedEmbedding L := by
    have hleft : Function.LeftInverse (fun x : X => (T.parameter x).re) L := by
      intro t
      dsimp only
      rw [hparam, Complex.ofReal_re]
    exact hleft.isClosedEmbedding (Complex.continuous_re.comp T.parameter_continuous) hL
  refine ⟨L, hclosed, hparam, ?_, hshift, ?_, ?_⟩
  · intro t
    simpa using hLit t 0
  · intro t ht
    rw [hagree 0 t (by simpa using ht)]
    apply congrArg (q 0)
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simp [F, scalingCurveHistory, anchoredHistoryZero]
    · apply Subtype.ext
      funext i
      have hi : i.val = 0 := by omega
      simpa [F, scalingCurveHistory, anchoredHistoryZero, boundaryHistoryAnchor, hi] using
        hlocal t ht
  · intro G hGp hGs
    funext t
    apply hinj
    funext k
    dsimp only
    have hGiter : ∀ k : ℕ, T.shift^[k] (G t) = G (D.B.μ^k * t) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih, hGs, pow_succ', mul_assoc]
    rw [hGiter, hGp, hLit]

