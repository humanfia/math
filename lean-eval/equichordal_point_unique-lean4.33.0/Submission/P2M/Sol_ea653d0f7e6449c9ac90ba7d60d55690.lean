import Submission.P2M.Context_af4c9f642008484cba12b0076da616bc
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_history_compact
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_finite_horizontal_model
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_stage_regular_loci
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalEndpointMatches
import Mathlib.Topology.Sequences
import Mathlib.Topology.DerivedSet
                                                                             
                                                                          
                                                                            
                                                                                        
                                                                                 
                                                                     
                                 
                                  

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff

private theorem zero_history_ext {cfg : GeneralizedConfig} {D : BoundaryFanData cfg}
    (H K : BoundaryAnchoredHistory D 0)
    (hp : anchoredHistoryParameter H = anchoredHistoryParameter K) : H = K := by
  apply Subtype.ext
  apply Prod.ext hp
  apply Subtype.ext
  funext i
  have hi : i = Fin.last 0 := Fin.ext (by omega)
  subst i
  exact H.property.trans ((congrArg (boundaryHistoryAnchor D) hp).trans K.property.symm)

theorem _root_.P2M_Sol_ea653d0f7e6449c9ac90ba7d60d55690.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (N : ℕ)
    (J : CP2 → CP2) (hJa : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (w : ball (0 : ℂ) D.r × ball (0 : ℂ) D.r)
    (hw : w ∈ derivedSet (boundaryHorizontalEndpointMatches D N)) :
    ∃ y : DirectLimit (BoundaryAnchoredHistory D) T.transition ×
        DirectLimit (BoundaryAnchoredHistory D) T.transition,
      y ∈ derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
        y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} ∧
      T.parameter y.1 = w.1.val ∧
      T.parameter y.2 = ((D.B.μ : ℂ)^N)⁻¹ * w.2.val := by
  classical
  let : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  let : T2Space (DirectLimit (BoundaryAnchoredHistory D) T.transition) := T.hausdorff
  obtain ⟨hcomp, hhaus, hsecond, _⟩ := cartesian_projective_history_compact (cfg.b : ℂ) N
  let := hcomp
  let := hhaus
  let := hsecond
  let j (n : ℕ) (H : BoundaryAnchoredHistory D n) :
      DirectLimit (BoundaryAnchoredHistory D) T.transition := ⟦⟨n, H⟩⟧
  let Z : ball (0 : ℂ) D.r → BoundaryAnchoredHistory D 0 :=
    anchoredHistoryZero (boundaryHistoryAnchor D)
  have ha : Continuous (boundaryHistoryAnchor D) :=
    (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp
      (D.B.Φs_analytic.continuousOn.mono (ball_subset_ball D.r_lt_pair.le)).domRestrict
  have hZ : Continuous Z := by
    exact (continuous_id.prodMk
      ((continuous_pi (fun _ => ha)).subtype_mk _)).subtype_mk _
  have hZord (z : ball (0 : ℂ) D.r) :
      Z z ∈ closure {H : BoundaryAnchoredHistory D 0 | H.IsOrdinary} := by
    obtain ⟨A, _, _, _, hArange, _⟩ := boundaryAnchoredHistory_finite_horizontal_model cfg D 0
    obtain ⟨x, hx⟩ := A.parameter_surjective z
    rw [← hArange]
    exact ⟨x, zero_history_ext _ _ hx⟩
  have hwcl : w ∈ closure (boundaryHorizontalEndpointMatches D N \ {w}) :=
    mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hw)
  obtain ⟨v, hv, hvl⟩ := mem_closure_iff_seq_limit.mp hwcl
  choose K hKord hKpar hKphase using (fun n => (hv n).1)
  obtain ⟨H, σ, hσ, hHl⟩ := CompactSpace.tendsto_subseq
    (fun n => (K n : BoundaryAnchoredHistory D N).val.2)
  have hvl' := hvl.comp hσ.tendsto_atTop
  have hpar : Tendsto (fun n => anchoredHistoryParameter (K (σ n))) atTop (𝓝 w.2) := by
    simpa only [hKpar, Function.comp_def] using (continuous_snd.tendsto w).comp hvl'
  have hlast : H.val (Fin.last N) = boundaryHistoryAnchor D w.2 := by
    apply tendsto_nhds_unique
      (((continuous_apply (Fin.last N)).comp continuous_subtype_val).tendsto H |>.comp hHl)
    change Tendsto (fun n => (K (σ n)).val.2.val (Fin.last N)) atTop
      (𝓝 (boundaryHistoryAnchor D w.2))
    have he : (fun n => (K (σ n)).val.2.val (Fin.last N)) =
        (fun n => boundaryHistoryAnchor D (anchoredHistoryParameter (K (σ n)))) :=
      funext fun n => (K (σ n)).property
    rw [he]
    exact (ha.tendsto w.2).comp hpar
  let L : BoundaryAnchoredHistory D N := ⟨(w.2, H), hlast⟩
  have hKl : Tendsto (fun n => K (σ n)) atTop (𝓝 L) :=
    tendsto_subtype_rng.mpr (hpar.prodMk_nhds hHl)
  have hLord : L ∈ closure {H : BoundaryAnchoredHistory D N | H.IsOrdinary} :=
    isClosed_closure.mem_of_tendsto hKl (Eventually.of_forall fun n => hKord (σ n))
  let P (n : ℕ) := (j 0 (Z (v (σ n)).1), j N (K (σ n)))
  let y := (j 0 (Z w.1), j N L)
  have hPl : Tendsto P atTop (𝓝 y) :=
    (((T.stage_open 0).continuous.comp hZ).tendsto w.1 |>.comp
      ((continuous_fst.tendsto w).comp hvl')).prodMk_nhds
      (((T.stage_open N).continuous.tendsto L).comp hKl)
  have hreg (n : ℕ) (H : BoundaryAnchoredHistory D n)
      (hH : H ∈ closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary}) :
      j n H ∈ closure T.regularAffineLocus := by
    change H ∈ (j n) ⁻¹' closure T.regularAffineLocus
    rw [(rawBoundaryTrajectory_stage_regular_loci cfg D T n).2.1]
    exact hH
  have hmem (n : ℕ) :
      (P n).1 ∈ closure T.regularAffineLocus ∧
      (P n).2 ∈ closure T.regularAffineLocus ∧
      T.phase (P n).1 = J (T.phase (P n).2) := by
    refine ⟨hreg 0 _ (hZord _), hreg N _ (hKord _), ?_⟩
    change T.phase (j 0 (Z (v (σ n)).1)) = J (T.phase (j N (K (σ n))))
    rw [T.phase_formula, T.phase_formula, hKphase]
    simp only [Z, anchoredHistoryZero, anchoredHistoryPhase, boundaryHistoryAnchor, hJa, neg_neg]
  have hne (n : ℕ) : P n ≠ y := by
    intro heq
    have he1 := congrArg (fun p => T.parameter p.1) heq
    have he2 := congrArg (fun p => T.parameter p.2) heq
    change T.parameter (j 0 (Z (v (σ n)).1)) = T.parameter (j 0 (Z w.1)) at he1
    change T.parameter (j N (K (σ n))) = T.parameter (j N L) at he2
    rw [T.parameter_formula, T.parameter_formula] at he1
    simp only [pow_zero, inv_one, one_mul] at he1
    rw [T.parameter_formula, T.parameter_formula, hKpar] at he2
    have hμ : (D.B.μ : ℂ) ≠ 0 := by exact_mod_cast D.B.μ_mem.1.ne'
    have he2' : (v (σ n)).2.val = w.2.val :=
      mul_left_cancel₀ (inv_ne_zero (pow_ne_zero N hμ)) he2
    exact (hv (σ n)).2 (Prod.ext (Subtype.ext he1) (Subtype.ext he2'))
  refine ⟨y, ?_, ?_, ?_⟩
  · apply accPt_principal_iff_clusterPt.mpr
    apply mem_closure_iff_clusterPt.mp
    exact mem_closure_of_tendsto hPl (Eventually.of_forall fun n => ⟨hmem n, hne n⟩)
  · change T.parameter (j 0 (Z w.1)) = w.1.val
    rw [T.parameter_formula]
    simp only [pow_zero, inv_one, one_mul, Z, anchoredHistoryZero, anchoredHistoryParameter]
  · exact T.parameter_formula N L

