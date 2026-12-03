import Submission.Lib.K4ChartLifting.PolyAlgebra
import Submission.Lib.K4QuadraticSheets.QuadTest

/-!
# Exact polynomial coordinates of a native core

Only the three base variables are translated and scaled; the original hidden variable is
preserved. The same polynomial identities apply over the reals and the complexes.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MvPolynomial
open Submission.Lib.K4ChartLifting

noncomputable section

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def coreSubstitution (c : Fin 3 → 𝕜) (h : 𝕜) : Fin 4 → MvPolynomial (Fin 4) 𝕜 :=
  Fin.snoc (fun i => C (c i) + C h * X i.castSucc) (X 3)

def corePolynomial (P : MvPolynomial (Fin 4) 𝕜) (c : Fin 3 → 𝕜) (h : 𝕜) :
    MvPolynomial (Fin 4) 𝕜 := bind₁ (coreSubstitution c h) P

private theorem eval_core_bind {σ τ : Type*} (x : τ → 𝕜)
    (g : σ → MvPolynomial τ 𝕜) (P : MvPolynomial σ 𝕜) :
    eval x (bind₁ g P) = eval (fun i => eval x (g i)) P := by
  simpa only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_id] using eval₂Hom_bind₁ (RingHom.id 𝕜) x g P

theorem coreSubstitution_degree (c : Fin 3 → 𝕜) (h : 𝕜) (i : Fin 4) :
    (coreSubstitution c h i).totalDegree ≤ 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change (X (3 : Fin 4) : MvPolynomial (Fin 4) 𝕜).totalDegree ≤ 1
    simp
  · simp only [coreSubstitution, Fin.snoc_castSucc]
    change (C (c i) + C h * X i.castSucc).totalDegree ≤ 1
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    exact (totalDegree_mul _ _).trans (by simp)

theorem corePolynomial_degree (P : MvPolynomial (Fin 4) 𝕜) (c : Fin 3 → 𝕜) (h : 𝕜) :
    (corePolynomial P c h).totalDegree ≤ P.totalDegree :=
  totalDegree_bind₁_le_of_le_one _ (coreSubstitution_degree c h) _

theorem eval_corePolynomial (P : MvPolynomial (Fin 4) 𝕜) (c : Fin 3 → 𝕜) (h : 𝕜)
    (x : Fin 3 → 𝕜) (w : 𝕜) :
    eval (Fin.snoc x w) (corePolynomial P c h) =
      eval (Fin.snoc (fun i => c i + h * x i) w) P := by
  rw [corePolynomial, eval_core_bind]
  apply congrArg (fun z : Fin 4 → 𝕜 => eval z P)
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change eval (Fin.snoc x w) (X (3 : Fin 4)) = w
    rw [eval_X]
    rfl
  · simp only [coreSubstitution, Fin.snoc_castSucc, map_add, map_mul, eval_C, eval_X]

theorem pderiv_coreSubstitution (c : Fin 3 → 𝕜) (h : 𝕜) (i : Fin 4) :
    pderiv 3 (coreSubstitution c h i) = if i = 3 then 1 else 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change pderiv 3 (X (3 : Fin 4) : MvPolynomial (Fin 4) 𝕜) = 1
    simp
  · have hi : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
    simp [coreSubstitution, hi, pderiv_X]

theorem pderiv_corePolynomial (P : MvPolynomial (Fin 4) 𝕜) (c : Fin 3 → 𝕜) (h : 𝕜) :
    pderiv 3 (corePolynomial P c h) = corePolynomial (pderiv 3 P) c h := by
  exact pderiv_bind₁_of_diagonal (coreSubstitution c h) 3
    (by simp [pderiv_coreSubstitution])
    (fun i hi => by simp [pderiv_coreSubstitution, hi]) P

/-- The exact core substitution commutes with scalar extension. -/
theorem map_corePolynomial {𝕝 : Type*} [Field 𝕝] [CharZero 𝕝] (φ : 𝕜 →+* 𝕝)
    (P : MvPolynomial (Fin 4) 𝕜) (c : Fin 3 → 𝕜) (h : 𝕜) :
    map φ (corePolynomial P c h) = corePolynomial (map φ P) (fun i => φ (c i)) (φ h) := by
  have hsub : (fun i => map φ (coreSubstitution c h i)) =
      coreSubstitution (fun i => φ (c i)) (φ h) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change map φ (X (3 : Fin 4)) = X (3 : Fin 4)
      simp
    · simp only [coreSubstitution, Fin.snoc_castSucc, map_add, map_mul, map_C, map_X]
  rw [corePolynomial, map_bind₁, hsub]
  rfl

/-- Restriction to hidden coordinate zero, over either scalar field. -/
def zeroHidden (P : MvPolynomial (Fin 4) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  bind₁ (Fin.lastCases 0 X) P

theorem zeroHidden_degree (P : MvPolynomial (Fin 4) 𝕜) :
    (zeroHidden P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_bind₁_le_of_le_one
  intro i
  refine Fin.lastCases ?_ (fun i => by simp) i
  change (0 : MvPolynomial (Fin 3) 𝕜).totalDegree ≤ 1
  simp

theorem eval_zeroHidden (P : MvPolynomial (Fin 4) 𝕜) (x : Fin 3 → 𝕜) :
    eval x (zeroHidden P) = eval (Fin.snoc x 0) P := by
  rw [zeroHidden, eval_core_bind]
  apply congrArg (fun z : Fin 4 → 𝕜 => eval z P)
  funext i
  refine Fin.lastCases ?_ (fun i => by simp) i
  change eval x (0 : MvPolynomial (Fin 3) 𝕜) = 0
  simp

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
