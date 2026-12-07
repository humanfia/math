import Submission.P2M.Context_b0b29820a3254b17830e41d0e96ad17b
import Submission.Theorems.Thm_Geometry_Equichordal_proper_finite_reciprocal_biholomorphic_extension
import Submission.Theorems.Thm_Geometry_Equichordal_cyclic_action_scaling_coordinate
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
                                                                                         
                                                                         
                                                                     

open Geometry.Equichordal Set Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_76b31451dfb24ec484d18cc2b0202148.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type*} [TopologicalSpace M]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hPunique : ∀ a b : M, P a ∈ T.regularAffineLocus → P a = P b → a = b)
    (σ : M → M) (hσ : IsProperMap σ) (hσf : ∀ y, (σ ⁻¹' {y}).Finite)
    (hσP : ∀ y, P (σ y) = T.shift (P y))
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (π : X → M × M) (hπ : IsProperMap π) (hπf : ∀ y, (π ⁻¹' {y}).Finite)
    (e : OpenPartialHomeomorph X X)
    (hsource : IsDiscrete e.sourceᶜ) (htarget : IsDiscrete e.targetᶜ)
    (he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source)
    (hsourceOrd : ∀ x ∈ e.source, P (π x).2 ∈ T.regularAffineLocus)
    (htargetOrd : ∀ x ∈ e.target, P (π x).1 ∈ T.regularAffineLocus)
    (hrecip : ∀ x ∈ e.source,
      P (π (e x)).1 = T.shift (P (π x).1) ∧
      T.shift (P (π (e x)).2) = P (π x).2) :
    ∃! E : X ≃ₜ X,
      (EqOn E e e.source ∧ EqOn E.symm e.symm e.target ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E.symm ∧
        (∀ x, (π (E x)).1 = σ (π x).1 ∧ σ (π (E x)).2 = (π x).2) ∧
        E '' e.sourceᶜ = e.targetᶜ) ∧
      (∀ x, P (π (E x)).1 = T.shift (P (π x).1) ∧
        T.shift (P (π (E x)).2) = P (π x).2) ∧
      (∀ (n : ℤ) (x : X),
        T.parameter (P (π ((E ^ n) x)).1) =
          (D.B.μ : ℂ) ^ n * T.parameter (P (π x).1) ∧
        T.parameter (P (π ((E ^ n) x)).2) =
          (D.B.μ : ℂ) ^ (-n) * T.parameter (P (π x).2)) ∧
      (∀ (n : ℤ) (x : X),
        T.parameter (P (π ((E ^ n) x)).1) * T.parameter (P (π ((E ^ n) x)).2) =
          T.parameter (P (π x).1) * T.parameter (P (π x).2)) ∧
      ∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
        (T.phase (P (π x).1)) (T.phase (P (π (E x)).1)) := by
  have hnormalized (x : X) (hx : x ∈ e.source) :
      (π (e x)).1 = σ (π x).1 ∧ σ (π (e x)).2 = (π x).2 := by
    constructor
    · apply hPunique _ _ (htargetOrd (e x) (e.map_source hx))
      rw [hσP]
      exact (hrecip x hx).1
    · symm
      apply hPunique _ _ (hsourceOrd x hx)
      rw [hσP]
      exact (hrecip x hx).2.symm
  obtain ⟨E, hE, hEu⟩ := proper_finite_reciprocal_biholomorphic_extension
    π π hπ hπ hπf hπf σ σ hσ hσ hσf hσf
    e hsource htarget he hnormalized
  have hshift (x : X) : P (π (E x)).1 = T.shift (P (π x).1) ∧
      T.shift (P (π (E x)).2) = P (π x).2 := by
    constructor
    · rw [(hE.2.2.2.2.1 x).1, hσP]
    · rw [← hσP, (hE.2.2.2.2.1 x).2]
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'
  let s : X → ℂ := fun x => T.parameter (P (π x).1)
  let u : X → ℂ := fun x => T.parameter (P (π x).2)
  have hs (x : X) : s (E x) = (D.B.μ : ℂ) * s x := by
    change T.parameter (P (π (E x)).1) = _
    rw [(hshift x).1, T.parameter_shift]
  have hu (x : X) : u (E x) = (D.B.μ : ℂ)⁻¹ * u x := by
    have hh := congrArg T.parameter (hshift x).2
    rw [T.parameter_shift] at hh
    change (D.B.μ : ℂ) * u (E x) = u x at hh
    rw [← hh]
    exact (inv_mul_cancel_left₀ hμ _).symm
  let : AddAction ℤ X := {
    vadd := fun n x => (E ^ n) x
    zero_vadd := fun x => by
      change (E ^ (0 : ℤ)) x = x
      simp
    add_vadd := fun a b x => by
      change (E ^ (a + b)) x = (E ^ a) ((E ^ b) x)
      rw [zpow_add]
      rfl }
  have hsall := cyclic_action_scaling_coordinate s (D.B.μ : ℂ) hμ
    (fun x => by
      change s ((E ^ (1 : ℤ)) x) = _
      simpa only [zpow_one] using hs x)
  have huall := cyclic_action_scaling_coordinate u (D.B.μ : ℂ)⁻¹ (inv_ne_zero hμ)
    (fun x => by
      change u ((E ^ (1 : ℤ)) x) = _
      simpa only [zpow_one] using hu x)
  have hparameters (n : ℤ) (x : X) :
      s ((E ^ n) x) = (D.B.μ : ℂ) ^ n * s x ∧
      u ((E ^ n) x) = (D.B.μ : ℂ) ^ (-n) * u x := by
    refine ⟨hsall n x, ?_⟩
    have hh : u ((E ^ n) x) = ((D.B.μ : ℂ)⁻¹) ^ n * u x := huall n x
    simpa only [inv_zpow, zpow_neg] using hh
  refine ⟨E, ⟨hE, hshift, hparameters, ?_, ?_⟩, ?_⟩
  · intro n x
    change s ((E ^ n) x) * u ((E ^ n) x) = s x * u x
    rw [(hparameters n x).1, (hparameters n x).2]
    calc
      ((D.B.μ : ℂ) ^ n * s x) * ((D.B.μ : ℂ) ^ (-n) * u x) =
          ((D.B.μ : ℂ) ^ n * (D.B.μ : ℂ) ^ (-n)) * (s x * u x) := by ring
      _ = s x * u x := by rw [← zpow_add₀ hμ]; simp
  · intro x
    rw [(hshift x).1]
    exact T.phase_relation _
  · intro E' hE'
    exact hEu E' hE'.1

