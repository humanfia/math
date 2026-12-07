import Submission.P2M.Context_dd37fc30ccfe418199a09944b4849eed
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_curve_homogeneous_exponential_gauge
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_curve_horizontal_model
                                                                                      
                                                                                    

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_d45f9ee3690e47b7a4da33b567776575.solution {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (b : ℂ) (P : M → Fin 3 → ℂ) (s : M → CP2) (τ : M → ℂ)
    (hP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω P)
    (hτ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ)
    (hτn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, τ y = τ x)
    (hs : Continuous s)
    (hsource : ∀ a (h : P a ≠ 0), s a = projectivizeVector 2 (P a) h)
    (hZ : ∀ a, ¬ ∀ᶠ w in 𝓝 a, P w 2 = 0)
    (hD : ∀ a, ¬ ∀ᶠ w in 𝓝 a,
      (P w 0 - b * P w 2) ^ 2 + P w 1 ^ 2 =
        0) :
    let T : Set (M × CP2) := closure {v : M × CP2 |
      P v.1 2 ≠ 0 ∧ (P v.1 0 - b * P v.1 2) ^ 2 + P v.1 1 ^ 2 ≠ 0 ∧
        CartesianProjectiveRelation b (s v.1) v.2}
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ c : ChartedSpace ℂ X, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧
        ∃ C : ChartedSpace (Fin 2 → ℂ) CP2, letI := C;
          IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω CP2 ∧
          ∃ (q : X → M) (p : X → CP2) (V : X → Fin 3 → ℂ),
            IsProperMap q ∧ Function.Surjective q ∧ IsOpenMap q ∧
            (∀ a : M, (q ⁻¹' {a}).Finite) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (s ∘ q) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω p ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω V ∧
            (∀ x, ¬ ∀ᶠ y in 𝓝 x, V y 2 = 0) ∧
            (∀ x (h : V x ≠ 0), p x = projectivizeVector 2 (V x) h) ∧
            IsProperMap (fun x => (q x, p x)) ∧
            range (fun x => (q x, p x)) = T ∧
            (∀ v : M × CP2, {x | (q x, p x) = v}.Finite) ∧
            ∀ x, CartesianProjectiveRelation b (s (q x)) (p x) := by
  classical
  obtain ⟨c, hQa, hcoord, hzero, hDeq, hDn, hphase⟩ :=
    cartesian_curve_homogeneous_exponential_gauge b P τ hP hτ hτn hD
  let Q : M → Fin 3 → ℂ := fun x => Complex.exp (c * τ x) • P x
  have hQs : ∀ a (h : Q a ≠ 0), s a = projectivizeVector 2 (Q a) h := by
    intro a h
    have hp : P a ≠ 0 := fun he => h ((hzero a).mpr he)
    exact (hsource a hp).trans (hphase a hp h).symm
  have hQZ : ∀ a, ¬ ∀ᶠ w in 𝓝 a, Q w 2 = 0 := by
    intro a ha
    exact hZ a (ha.mono fun w hw => (hcoord w 2).mp hw)
  have hZzero (a : M) : Q a 2 = 0 ↔ P a 2 = 0 := hcoord a 2
  have hDzero (a : M) : (Q a 0 - b * Q a 2) ^ 2 + Q a 1 ^ 2 = 0 ↔
      (P a 0 - b * P a 2) ^ 2 + P a 1 ^ 2 = 0 := by
    rw [hDeq a]
    simp only [mul_eq_zero, Complex.exp_ne_zero, false_or]
  have hres := cartesian_projective_curve_horizontal_model b Q s hQa hs hQs hQZ hDn
  dsimp only at hres ⊢
  simpa only [ne_eq, hZzero, hDzero] using hres

