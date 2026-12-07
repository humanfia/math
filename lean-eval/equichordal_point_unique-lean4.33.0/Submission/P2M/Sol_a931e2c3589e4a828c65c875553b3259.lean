import Submission.P2M.Context_1c625384ab924566963bc3cb2904dd4d
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineMatching
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Ring
                                                                 
                                                      
                                                
                          

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff

private theorem scaling_zpow {R : Type*} [TopologicalSpace R]
    (S : R ≃ₜ R) (p : R → ℂ) (μ : ℂ) (hμ : μ ≠ 0)
    (hS : ∀ x, p (S x) = μ * p x)
    (hSi : ∀ x, p (S.symm x) = μ⁻¹ * p x) :
    ∀ (n : ℤ) (x : R), p ((S ^ n) x) = μ ^ n * p x := by
  intro n
  induction n using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, hS, ih,
      zpow_add₀ hμ, zpow_one, mul_assoc]
  | pred n ih =>
    intro x
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one,
      Homeomorph.mul_apply]
    change p (S.symm ((S ^ (-(n : ℤ))) x)) = _
    rw [hSi, ih, zpow_add₀ hμ, zpow_neg_one, mul_assoc]

private theorem holomorphic_of_global_coordinate
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    (p : Y → ℂ) (hp : ∀ y, (chartAt ℂ y : Y → ℂ) = p)
    (f : X → Y) (hf : Continuous f)
    (hpf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (p ∘ f)) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := by
  intro x
  apply contMDiffAt_iff_target.mpr
  refine ⟨hf.continuousAt, ?_⟩
  change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ((chartAt ℂ (f x) : Y → ℂ) ∘ f) x
  rw [hp]
  exact hpf.contMDiffAt

theorem _root_.P2M_Sol_a931e2c3589e4a828c65c875553b3259.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    [ChartedSpace ℂ T.regularAffineLocus]
    [IsManifold 𝓘(ℂ, ℂ) ω T.regularAffineLocus]
    (hcharts : ∀ u, (chartAt ℂ u : T.regularAffineLocus → ℂ) =
      fun v => T.parameter v.val)
    (hparameter : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun u : T.regularAffineLocus => T.parameter u.val))
    (S : T.RegularAffineMatching ≃ₜ T.RegularAffineMatching)
    (hS : ∀ x,
      T.parameter (S x).val.1.val = (D.B.μ : ℂ) * T.parameter x.val.1.val ∧
      T.parameter (S x).val.2.val = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.2.val)
    (hSi : ∀ x,
      T.parameter (S.symm x).val.1.val = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.1.val ∧
      T.parameter (S.symm x).val.2.val = (D.B.μ : ℂ) * T.parameter x.val.2.val)
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X]
    (F : X → T.RegularAffineMatching) (hF : Continuous F)
    (h₁ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (F x).val.1))
    (h₂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (F x).val.2)) :
    ∀ n : ℤ,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => ((S ^ n) (F x)).val.1) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => ((S ^ n) (F x)).val.2) ∧
      (∀ x,
        T.parameter ((S ^ n) (F x)).val.1.val =
          (D.B.μ : ℂ) ^ n * T.parameter (F x).val.1.val ∧
        T.parameter ((S ^ n) (F x)).val.2.val =
          (D.B.μ : ℂ) ^ (-n) * T.parameter (F x).val.2.val) ∧
      ∀ x,
        T.parameter ((S ^ n) (F x)).val.1.val *
          T.parameter ((S ^ n) (F x)).val.2.val =
        T.parameter (F x).val.1.val * T.parameter (F x).val.2.val := by
  let p : T.regularAffineLocus → ℂ := fun u => T.parameter u.val
  have hμ : (D.B.μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.B.μ_mem.1.ne'
  have hs := scaling_zpow S (fun x => p x.val.1) (D.B.μ : ℂ) hμ
    (fun x => (hS x).1) (fun x => (hSi x).1)
  have ht := scaling_zpow S (fun x => p x.val.2) (D.B.μ : ℂ)⁻¹ (inv_ne_zero hμ)
    (fun x => (hS x).2) (fun x => by simpa using (hSi x).2)
  have ht' (n : ℤ) (x : T.RegularAffineMatching) :
      p ((S ^ n) x).val.2 = (D.B.μ : ℂ) ^ (-n) * p x.val.2 := by
    simpa only [inv_zpow, zpow_neg] using ht n x
  intro n
  have hc : Continuous (fun x => (S ^ n) (F x)) := (S ^ n).continuous.comp hF
  have ha₁ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x => ((S ^ n) (F x)).val.1) := by
    apply holomorphic_of_global_coordinate p hcharts _
      (continuous_fst.comp (continuous_subtype_val.comp hc))
    have heq : (fun x => p ((S ^ n) (F x)).val.1) =
        fun x => (D.B.μ : ℂ) ^ n * p (F x).val.1 := funext fun x => hs n (F x)
    change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => p ((S ^ n) (F x)).val.1)
    rw [heq]
    exact contMDiff_const.mul (hparameter.comp h₁)
  have ha₂ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x => ((S ^ n) (F x)).val.2) := by
    apply holomorphic_of_global_coordinate p hcharts _
      (continuous_snd.comp (continuous_subtype_val.comp hc))
    have heq : (fun x => p ((S ^ n) (F x)).val.2) =
        fun x => (D.B.μ : ℂ) ^ (-n) * p (F x).val.2 := funext fun x => ht' n (F x)
    change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => p ((S ^ n) (F x)).val.2)
    rw [heq]
    exact contMDiff_const.mul (hparameter.comp h₂)
  refine ⟨ha₁, ha₂, (fun x => ⟨hs n (F x), ht' n (F x)⟩), ?_⟩
  intro x
  change p ((S ^ n) (F x)).val.1 * p ((S ^ n) (F x)).val.2 = _
  rw [hs, ht']
  calc
    _ = ((D.B.μ : ℂ)^n * (D.B.μ : ℂ)^(-n)) * (p (F x).val.1 * p (F x).val.2) := by ring
    _ = _ := by rw [← zpow_add₀ hμ]; simp [p]

