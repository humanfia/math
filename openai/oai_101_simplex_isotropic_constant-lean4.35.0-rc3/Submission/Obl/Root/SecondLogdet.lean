import Submission.Obl.Root.WeakTransportDifferentiation
import Submission.Obl.Root.GaussianWeakProduct

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

set_option synthInstance.maxHeartbeats 200000 in
lemma weak_gradient_coordinate (i : Fin m) :
    HasWeakGradient (fun x : E => x i) (fun r x => if i=r then 1 else 0) := by
  have hh := hasWeakGradient_of_locallyLipschitz (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitz.locallyLipschitz
  convert! hh using 1
  funext r x
  erw [(EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]
  simp [PiLp.single_apply,eq_comm]

/-- The second logarithmic derivative uses the weak product rule. Its source
contains a product of L2 fields, and is therefore only integrable. -/
theorem second_logdet_identity
    {J : E → Mat} {H : Fin m → E → Mat}
    {score : Fin m → E → ℝ} {S : Fin m → Fin m → E → ℝ} {p : E → ℝ}
    (hJ : ∀ k i, MemLp (fun x => J x k i) ⊤ γ)
    (hH : ∀ r k i, MemLp (fun x => H r x k i) 2 γ)
    (hwJ : ∀ k i, HasWeakGradient (fun x => J x k i) (fun r x => H r x k i))
    (hscore : ∀ k, MemLp (score k) 2 γ) (hS : ∀ r k, MemLp (S r k) 2 γ)
    (hwscore : ∀ k, HasWeakGradient (score k) (fun r => S r k)) (i : Fin m)
    (hfirst : p =ᵐ[γ] (fun x => (∑ k, score k x*J x k i)-x i)) :
    HasWeakGradient p (fun r x =>
      (∑ k, (H r x k i*score k x+J x k i*S r k x))-(if i=r then 1 else 0)) := by
  classical
  have hprod (k : Fin m) := weak_gradient_mul (hJ k i) (fun r => hH r k i)
    (hwJ k i) (hscore k) (fun r => hS r k) (hwscore k)
  have hterm (r k : Fin m) : Integrable (fun x => H r x k i*score k x+J x k i*S r k x) γ := by
    apply ((hH r k i).integrable_mul (hscore k)).add
    have hh : MemLp (fun x => J x k i*S r k x) 2 γ := (hJ k i).mul (hS r k)
    exact hh.integrable (by norm_num)
  have hprod2 (k : Fin m) : MemLp (fun x => J x k i*score k x) 2 γ := (hJ k i).mul (hscore k)
  have hxi : MemLp (fun x : E => x i) 2 γ := by
    simpa using coordinate_mul_memLp (memLp_const (1 : ℝ) (p := ⊤) (μ := γ)) i
  intro r z hz hzc
  have hzL : MemLp z ⊤ γ := hz.continuous.memLp_of_hasCompactSupport hzc
  have hz2 := hzL.mono_exponent (p := 2) le_top
  have hAdj : MemLp (adjointTest r z) 2 γ :=
    (contDiff_adjointTest hz r).continuous.memLp_of_hasCompactSupport (hasCompactSupport_adjointTest hzc r)
  have htermz (k : Fin m) : Integrable (fun x => (H r x k i*score k x+J x k i*S r k x)*z x) γ :=
    (hterm r k).mul_of_top_left hzL
  have hprodAdj (k : Fin m) : Integrable (fun x => (J x k i*score k x)*adjointTest r z x) γ :=
    (hprod2 k).integrable_mul hAdj
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => hprod k r z hz hzc
  have hcoord := weak_gradient_coordinate (m := m) i r z hz hzc
  have hconst : Integrable (fun x => (if i=r then (1 : ℝ) else 0)*z x) γ :=
    (integrable_const _).mul_of_top_left hzL
  calc
    (∫ x, ((∑ k, (H r x k i*score k x+J x k i*S r k x))-(if i=r then 1 else 0))*z x ∂γ) =
        (∑ k, ∫ x, (H r x k i*score k x+J x k i*S r k x)*z x ∂γ)-
          ∫ x, (if i=r then (1 : ℝ) else 0)*z x ∂γ := by
      simp only [sub_mul,Finset.sum_mul]
      rw [integral_sub (integrable_finsetSum _ (fun k _ => htermz k)) hconst,
        integral_finsetSum _ (fun k _ => htermz k)]
    _ = (∑ k, ∫ x, (J x k i*score k x)*adjointTest r z x ∂γ)-
          ∫ x, x i*adjointTest r z x ∂γ := by
      rw [hsum,hcoord]
      rfl
    _ = ∫ x, ((∑ k, score k x*J x k i)-x i)*adjointTest r z x ∂γ := by
      simp only [sub_mul,Finset.sum_mul]
      have he : (fun x => ∑ k, score k x*J x k i*adjointTest r z x) =
          fun x => ∑ k, (J x k i*score k x)*adjointTest r z x := by
        funext x
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [mul_comm (score _ _) (J _ _ i)]
      erw [integral_sub (integrable_finsetSum _ (fun k _ => hprodAdj k)) (hxi.integrable_mul hAdj),
        integral_finsetSum _ (fun k _ => hprodAdj k)]
      rfl
    _ = ∫ x, p x*adjointTest r z x ∂γ := by
      apply integral_congr_ae
      filter_upwards [hfirst] with x hx
      rw [hx]

end Submission.Obl.Root.GaussianH1Duality
