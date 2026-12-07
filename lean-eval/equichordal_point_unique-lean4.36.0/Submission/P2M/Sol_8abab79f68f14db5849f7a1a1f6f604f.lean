import Submission.P2M.Context_a1a10d9823084f229701a6ad86cdcf49
import Submission.Theorems.Thm_Geometry_Equichordal_continuous_exponential_twist_countable_exceptions
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
                                                                                          
                                                                                  
                                                      
                                                        
                                                 
                          

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_8abab79f68f14db5849f7a1a1f6f604f.solution {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (b : ℂ) (P : M → Fin 3 → ℂ) (τ : M → ℂ)
    (hP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω P)
    (hτ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ)
    (hτn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, τ y = τ x)
    (hD : ∀ x, ¬ ∀ᶠ y in 𝓝 x, (P y 0 - b * P y 2) ^ 2 + P y 1 ^ 2 = 0) :
    ∃ c : ℂ, let Q : M → Fin 3 → ℂ := fun x => Complex.exp (c * τ x) • P x;
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω Q ∧
      (∀ x i, Q x i = 0 ↔ P x i = 0) ∧
      (∀ x, Q x = 0 ↔ P x = 0) ∧
      (∀ x, (Q x 0 - b * Q x 2) ^ 2 + Q x 1 ^ 2 =
        Complex.exp (2 * c * τ x) * ((P x 0 - b * P x 2) ^ 2 + P x 1 ^ 2)) ∧
      (∀ x, ¬ ∀ᶠ y in 𝓝 x, (Q y 0 - b * Q y 2) ^ 2 + Q y 1 ^ 2 =
        (Q x 0 - b * Q x 2) ^ 2 + Q x 1 ^ 2) ∧
      ∀ x (hpx : P x ≠ 0) (hqx : Q x ≠ 0),
        projectivizeVector 2 (Q x) hqx = projectivizeVector 2 (P x) hpx := by
  classical
  let D : M → ℂ := fun x => (P x 0 - b * P x 2) ^ 2 + P x 1 ^ 2
  obtain ⟨d, hd⟩ := (continuous_exponential_twist_countable_exceptions τ D
    hτ.continuous hτn hD).2
  let c := d / 2
  have h2c : 2 * c = d := by dsimp [c]; ring
  let u : M → ℂ := fun x => Complex.exp (c * τ x)
  let Q : M → Fin 3 → ℂ := fun x => u x • P x
  have hua : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u := by
    have he : ContDiff ℂ ω (fun z : ℂ => Complex.exp (c * z)) := by fun_prop
    exact he.contMDiff.comp hτ
  have hu0 (x : M) : u x ≠ 0 := Complex.exp_ne_zero _
  have hQa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω Q := by
    have hh : ContDiff ℂ ω (fun z : ℂ × (Fin 3 → ℂ) => z.1 • z.2) :=
      contDiff_fst.smul contDiff_snd
    exact hh.contMDiff.comp (hua.prodMk_space hP)
  have hQzero (x : M) : Q x = 0 ↔ P x = 0 := by
    simp only [Q, smul_eq_zero, hu0 x, false_or]
  have hcoord (x : M) (i : Fin 3) : Q x i = 0 ↔ P x i = 0 := by
    change u x * P x i = 0 ↔ P x i = 0
    simp only [mul_eq_zero, hu0 x, false_or]
  have hDeq (x : M) : (Q x 0 - b * Q x 2) ^ 2 + Q x 1 ^ 2 =
      Complex.exp (2 * c * τ x) * D x := by
    have he : u x ^ 2 = Complex.exp (2 * c * τ x) := by
      dsimp only [u]
      rw [pow_two, ← Complex.exp_add]
      congr 1
      ring
    calc
      (Q x 0 - b * Q x 2) ^ 2 + Q x 1 ^ 2 = u x ^ 2 * D x := by
        dsimp [Q, D]
        ring
      _ = Complex.exp (2 * c * τ x) * D x := by rw [he]
  have hDn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, (Q y 0 - b * Q y 2) ^ 2 + Q y 1 ^ 2 =
      (Q x 0 - b * Q x 2) ^ 2 + Q x 1 ^ 2 := by
    intro x hx
    apply hd x
    simpa only [hDeq, h2c] using hx
  refine ⟨c, hQa, hcoord, hQzero, hDeq, hDn, ?_⟩
  intro x hpx hqx
  symm
  apply ((complexProjective_homogeneous_coordinates 2).2.2 (P x) (Q x) hpx hqx).mpr
  exact ⟨u x, hu0 x, rfl⟩

