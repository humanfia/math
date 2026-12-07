import Submission.P2M.Context_d7ce960c44a64c1dba991c11c3ef33db
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_uniformly_attracting_map_open_invariant_core
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_uniform_attraction
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_parameter_localHomeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_cartesianProjectiveArrow_target_localHomeomorph_affine
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_phase_itinerary
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
                                                                     
                                                                                     
                                                                                 
                                                                                              
                                                                                               
                                                                              
                                                                          
                              
                              

open Geometry.Equichordal LeanEval.Geometry.Equichordal Set Topology Filter Metric

private theorem real_discriminant_ne_zero (K : Set Plane) (c : ℝ)
    (hc : axisPoint c ∈ interior K) (p : Plane) (hp : p ∈ frontier K) :
    affineDiscriminant (c : ℂ) (complexifyPoint p) ≠ 0 := by
  intro h
  have hreal : (p 0 - c)^2 + (p 1)^2 = 0 := by
    have hh := congrArg Complex.re h
    simpa [affineDiscriminant, complexifyPoint,
      ← Complex.ofReal_sub, ← Complex.ofReal_pow] using hh
  have hx : p 0 = c := by nlinarith [sq_nonneg (p 1)]
  have hy : p 1 = 0 := by nlinarith [sq_nonneg (p 0 - c)]
  have heq : p = axisPoint c := by
    ext i
    fin_cases i
    · exact hx
    · exact hy
  exact (disjoint_interior_frontier.notMem_of_mem_right hp) (heq.symm ▸ hc)

private def historyArrow {B : Type*} {b : ℂ} {φ : B → CP2} {n : ℕ}
    (x : AnchoredProjectiveHistory b φ n) (i : Fin n) : CartesianProjectiveArrow b :=
  ⟨(anchoredHistoryPhase x i.castSucc, anchoredHistoryPhase x i.succ), x.val.2.property i⟩

theorem _root_.P2M_Sol_da64e1bfeb56486f93bf89899b355866.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    IsOpen T.regularAffineLocus ∧ T.realLocus ⊆ T.regularAffineLocus ∧
      MapsTo T.shift T.regularAffineLocus T.regularAffineLocus ∧
      (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition), IsCompact K →
        ∀ᶠ n : ℕ in atTop, MapsTo (T.shift^[n]) K T.regularAffineLocus) ∧
      IsLocalHomeomorphOn T.parameter T.regularAffineLocus ∧
      IsLocalHomeomorphOn T.shift T.regularAffineLocus := by
  let X := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let : LocallyCompactSpace X := T.locallyCompact
  let A : Set (ℂ × ℂ) := {p | affineDiscriminant (cfg.b : ℂ) p ≠ 0 ∧
    affineDiscriminant (-(cfg.b : ℂ)) p ≠ 0}
  have hdisc (b : ℂ) : Continuous (affineDiscriminant b) :=
    ((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)
  have hA : IsOpen A := (isOpen_ne.preimage (hdisc _)).inter
    (isOpen_ne.preimage (hdisc _))
  let U := T.phase ⁻¹' (affineToCP2 '' A)
  have hU : IsOpen U := ((cartesian_projective_affine_chart (cfg.b : ℂ)).1.isOpenMap
    _ hA).preimage T.phase_continuous
  let a : X := ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
    ⟨0, by simpa using D.r_pos⟩⟩⟧
  have haU : a ∈ U := by
    obtain ⟨p, hpK, hp⟩ := D.B.Φs_real_boundary 0 (by simpa using D.B.ε_pos)
    refine ⟨complexifyPoint p, ⟨real_discriminant_ne_zero cfg.K cfg.b
      cfg.chord_right.1 p hpK, ?_⟩, ?_⟩
    · simpa only [Complex.ofReal_neg] using
        real_discriminant_ne_zero cfg.K (-cfg.b) cfg.chord_left.1 p hpK
    · dsimp only [a]
      erw [T.phase_formula]
      change affineToCP2 (complexifyPoint p) = affineToCP2 (D.B.Φs 0)
      rw [← hp, Complex.ofReal_zero]
  obtain ⟨hafix, hattract, -, -⟩ := rawBoundaryTrajectory_uniform_attraction cfg D T
  have hcore := uniformly_attracting_map_open_invariant_core T.shift
    T.shift_proper.continuous a hafix hattract U hU haU
  have hcoreeq : {x : X | ∀ n : ℕ, T.shift^[n] x ∈ U} = T.regularAffineLocus := by
    ext x
    simp only [RawBoundaryTrajectory.regularAffineLocus, mem_ofPred_eq, U,
      mem_preimage, mem_image, A]
    exact forall_congr' fun n => ⟨fun ⟨p, hp, he⟩ => ⟨p, he.symm, hp⟩,
      fun ⟨p, he, hp⟩ => ⟨p, hp, he.symm⟩⟩
  rw [hcoreeq] at hcore
  have hreal : T.realLocus ⊆ T.regularAffineLocus := by
    intro x hx k
    obtain ⟨p, hpK, hp⟩ := hx k
    refine ⟨complexifyPoint p, hp, real_discriminant_ne_zero cfg.K cfg.b
      cfg.chord_right.1 p hpK, ?_⟩
    simpa only [Complex.ofReal_neg] using
      real_discriminant_ne_zero cfg.K (-cfg.b) cfg.chord_left.1 p hpK
  have hφ : Continuous (boundaryHistoryAnchor D) :=
    (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp
        (D.B.Φs_analytic.continuousOn.mono (ball_subset_ball D.r_lt_pair.le)))
  let s := {a : CartesianProjectiveArrow (cfg.b : ℂ) |
    ∃ p q : ℂ × ℂ, a.val = (affineToCP2 p, affineToCP2 q) ∧
      affineDiscriminant (-(cfg.b : ℂ)) q ≠ 0}
  have hp (n : ℕ) := anchored_projective_history_parameter_localHomeomorph (cfg.b : ℂ)
    (boundaryHistoryAnchor D) hφ s (cartesianProjectiveArrow_target_localHomeomorph_affine
      (cfg.b : ℂ)) n
  have hphase := (rawBoundaryTrajectory_phase_itinerary cfg D T).1
  have hparameter : IsLocalHomeomorphOn T.parameter T.regularAffineLocus := by
    intro x hx
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk T.transition x
    have ha : ∀ i : Fin n, historyArrow a i ∈ s := by
      intro i
      obtain ⟨p, hp, -, -⟩ := hx i.castSucc.val
      obtain ⟨q, hq, -, hqD⟩ := hx i.succ.val
      rw [hphase] at hp hq
      exact ⟨p, q, Prod.ext hp hq, hqD⟩
    let q : BoundaryAnchoredHistory D n → X := fun y => ⟦⟨n, y⟩⟧
    have hμ : ((D.B.μ : ℂ)^n)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'))
    have hcomp : IsLocalHomeomorphOn (T.parameter ∘ q) {a} := by
      have hh := (Homeomorph.mulLeft₀ (((D.B.μ : ℂ)^n)⁻¹) hμ).isLocalHomeomorph
        |>.isLocalHomeomorphOn.comp
          (isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn.comp
            ((hp n).mono (singleton_subset_iff.mpr ha)) (fun _ _ => mem_univ _))
          (fun _ _ => mem_univ _)
      have heq : T.parameter ∘ q =
          (fun z : ℂ => ((D.B.μ : ℂ)^n)⁻¹ * z) ∘
            (Subtype.val : ball (0 : ℂ) D.r → ℂ) ∘ anchoredHistoryParameter :=
        funext fun y => T.parameter_formula n y
      rw [heq]
      exact hh
    exact (hcomp.of_comp_right (T.stage_open n).isLocalHomeomorph.isLocalHomeomorphOn)
      (q a) ⟨a, rfl, rfl⟩
  have hshiftR := hcore.2.2.2.1
  refine ⟨hcore.1, hreal, hshiftR, hcore.2.2.2.2, hparameter, ?_⟩
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'
  have hcomp : IsLocalHomeomorphOn (T.parameter ∘ T.shift) T.regularAffineLocus := by
    have heq : T.parameter ∘ T.shift = (fun z : ℂ => (D.B.μ : ℂ) * z) ∘ T.parameter :=
      funext T.parameter_shift
    rw [heq]
    exact (Homeomorph.mulLeft₀ (D.B.μ : ℂ) hμ).isLocalHomeomorph.isLocalHomeomorphOn.comp
      hparameter (fun _ _ => mem_univ _)
  exact hcomp.of_comp_left (hparameter.mono (image_subset_iff.mpr hshiftR))
    (fun _ _ => T.shift_proper.continuous.continuousAt)

