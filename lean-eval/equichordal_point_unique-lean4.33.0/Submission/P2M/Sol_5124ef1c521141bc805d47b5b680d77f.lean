import Submission.P2M.Context_fd0b9ede2de34382bd23f996683da1f8
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_horizontal_analytic_continuation
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_primitive_projection
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_primitive_model_ordinary_identification
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_stage_regular_loci
import Mathlib.Topology.Algebra.ConstMulAction
                                                                                               
                                                                                   
                                                                                                      
                                                                                 
                                              

open Geometry.Equichordal Set Filter Topology Function Metric
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_5124ef1c521141bc805d47b5b680d77f.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      T2Space M ∧ SecondCountableTopology M ∧
      ∃ c : ChartedSpace ℂ M, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω M ∧
        ∃ P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition,
          IsProperMap P ∧ (∀ y, (P ⁻¹' {y}).Finite) ∧
          range P = closure T.regularAffineLocus ∧
          Injective (pointedImageGerm P) ∧
          (∀ x, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ InjOn P U) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) ∧
          Surjective (T.parameter ∘ P) ∧ IsOpenMap (T.parameter ∘ P) ∧
          HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) ∧
          (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) ∧
          (∃ e : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus,
            ∀ x, (e x).val = P x.val) ∧
          IsLocalHomeomorphOn P (P ⁻¹' T.regularAffineLocus) ∧
          IsLocalHomeomorphOn (T.parameter ∘ P) (P ⁻¹' T.regularAffineLocus) ∧
          ∃ σ : M → M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧
            IsProperMap σ ∧ (∀ x, (σ ⁻¹' {x}).Finite) ∧ Surjective σ ∧
            P ∘ σ = T.shift ∘ P ∧
            (∀ x, T.parameter (P (σ x)) = (D.B.μ : ℂ) * T.parameter (P x)) ∧
            ∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
              (T.phase (P x)) (T.phase (P (σ x))) := by
  obtain ⟨N, step, hstep, f, ds, hf, c, hman, hT2, hcount, hj,
      P, hP, hPf, hPj, hPrange, hPpre, hPcard, hq, hqsur, hphase, hphaseN,
      hcompact, huniq, σ, hσ, hσp, hσf, hσsur, hσcomm, hσq, hσrel⟩ :=
    rawBoundaryTrajectory_horizontal_analytic_continuation cfg D T
  letI := ds
  let M := DirectLimit (fun n => (N n).carrier) f
  letI := c
  letI := hman
  have hprim := rawBoundaryTrajectory_primitive_projection cfg D T N f
    (fun n => (hj n).1) P hPj
  obtain ⟨hregcover, he, hPlocal, hqlocal⟩ :=
    rawBoundaryTrajectory_primitive_model_ordinary_identification cfg D T N P hP hPcard
  have hrange : range P = closure T.regularAffineLocus := by
    rw [hPrange]
    ext y
    constructor
    · intro hy
      obtain ⟨n, H, hH, rfl⟩ := mem_iUnion.mp hy
      have h := (rawBoundaryTrajectory_stage_regular_loci cfg D T n).2.1
      exact (show H ∈ (fun H : BoundaryAnchoredHistory D n =>
          (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ⁻¹'
          closure T.regularAffineLocus from h.symm ▸ hH)
    · intro hy
      obtain ⟨n, H, rfl⟩ := DirectLimit.exists_eq_mk T.transition y
      apply mem_iUnion.mpr
      refine ⟨n, H, ?_, rfl⟩
      have h := (rawBoundaryTrajectory_stage_regular_loci cfg D T n).2.1
      exact h ▸ hy
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'
  have hqo : IsOpenMap (T.parameter ∘ P) := by
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨n, a, rfl⟩ := DirectLimit.exists_eq_mk f x
    let j : (N n).carrier → M := fun x => ⟦⟨n, x⟩⟧
    let q : (N n).carrier → ℂ := fun x => ((D.B.μ : ℂ)^n)⁻¹ *
      (anchoredHistoryParameter ((N n).history x)).val
    have hqopen : IsOpenMap q := by
      have hm : IsOpenMap (fun z : ℂ => ((D.B.μ : ℂ)^n)⁻¹ * z) := by
        simpa only [smul_eq_mul] using
          (isOpenMap_smul₀ (α := ℂ) (inv_ne_zero (pow_ne_zero n hμ)))
      exact hm.comp (isOpen_ball.isOpenMap_subtype_val.comp (N n).parameter_open)
    have heq (a : (N n).carrier) : (T.parameter ∘ P) (j a) = q a := by
      dsimp only [Function.comp_def, j, q]
      rw [hPj, T.parameter_formula]
    have hmem : q '' (j ⁻¹' U) ∈ 𝓝 (q a) :=
      (hqopen _ (hU.preimage (hj n).1.continuous)).mem_nhds (mem_image_of_mem q hx)
    rw [heq]
    apply mem_of_superset hmem
    rintro z ⟨b, hb, rfl⟩
    exact ⟨j b, hb, heq b⟩
  exact ⟨M, inferInstance, hT2, hcount, c, hman, P, hP, hPf, hrange,
    hprim.1, hprim.2.1, hq, hqsur, hqo, hphase, hphaseN, he,
    hPlocal, hqlocal, σ, hσ, hσp, hσf, hσsur, hσcomm, hσq, hσrel⟩

