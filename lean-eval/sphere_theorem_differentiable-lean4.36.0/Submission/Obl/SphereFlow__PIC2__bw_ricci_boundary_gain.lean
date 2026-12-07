import Mathlib
import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Parameters
import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Gain
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Contraction
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.bw_ricci_boundary_gain`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__bw_ricci_boundary_gain/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PIC2.bw_ricci_boundary_gain : ∀ n:ℕ, 4≤n→ (fun (alg:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ Prop)=>(fun (round:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (ric:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ ℝ))=>(fun (scal:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ ℝ)=>(fun (Q:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (frame:(Fin 4→ Fin n→ ℝ)→ Prop)=>(fun (test:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin 4→ Fin n→ ℝ)→ ℝ→ ℝ→ ℝ)=>(fun (pic:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ Prop)=>(fun (b:ℝ→ ℝ)=>(fun (a:ℝ→ ℝ)=>(fun (p:ℝ→ ℝ)=>(fun (kn:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (deform:ℝ→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (undo:ℝ→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (X:ℝ→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (gap:ℝ→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ ℝ)→ ℝ)=>(fun (pinch:ℝ→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ Prop)=>(fun (ricciGain:Prop)=>ricciGain) (∀ s:ℝ, 0<s→ ∀ R:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ), pic R→ pinch s R→ R≠0→ ∀ v:(Fin n→ ℝ), (∑ i, v i*v i)=1→ gap s R v=0→ 0<gap s (X s R) v)) (fun s R=>∀ v:(Fin n→ ℝ), p s*scal R/(n:ℝ)*(∑ i, v i*v i)≤∑ i, ∑ j, ric R i j*v i*v j)) (fun s R v=>(∑ i, ∑ j, ric R i j*v i*v j) - p s*scal R/(n:ℝ)*(∑ i, v i*v i))) (fun s R=>undo s (Q (deform s R)))) (fun s R i j k l=>R i j k l - (b s/(1+((n:ℝ) - 2)*b s))*kn R i j k l+(2*(b s/(1+((n:ℝ) - 2)*b s) - a s/(1+2*((n:ℝ) - 1)*a s))*scal R/(n:ℝ))*round i j k l)) (fun s R i j k l=>R i j k l+b s*kn R i j k l+(2*(a s - b s)*scal R/(n:ℝ))*round i j k l)) (fun R i j k l=>ric R i k*(if j=l then 1 else 0) - ric R i l*(if j=k then 1 else 0) - ric R j k*(if i=l then 1 else 0)+ric R j l*(if i=k then 1 else 0))) (fun s=>if s≤(1:ℝ)/2 then 1 - 1/(1+((n:ℝ) - 2)*s ^ 2) else 1 - 4/((n:ℝ) - 2+8*s))) (fun s=>if s≤(1:ℝ)/2 then (2*s+((n:ℝ) - 2)*s ^ 2)/(2*(1+((n:ℝ) - 2)*s ^ 2)) else s)) (fun s=>if s≤(1:ℝ)/2 then s else 1/2)) (fun R=>alg R∧∀ e:(Fin 4→ Fin n→ ℝ), frame e→ ∀ a b:ℝ, a ∈ Set.Icc (-1:ℝ) 1→ b ∈ Set.Icc (-1:ℝ) 1→ 0≤test R e a b)) (fun R e a b=>(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 0 i*e 2 j*e 0 k*e 2 l)+a ^ 2*(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 0 i*e 3 j*e 0 k*e 3 l)+b ^ 2*(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 1 i*e 2 j*e 1 k*e 2 l)+a ^ 2*b ^ 2*(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 1 i*e 3 j*e 1 k*e 3 l) - 2*a*b*(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 0 i*e 1 j*e 2 k*e 3 l))) (fun e=>∀ a b, ∑ i, e a i*e b i=if a=b then 1 else 0)) (fun R i j k l=>∑ p, ∑ q, (R i j p q*R k l p q+2*R i p k q*R j p l q - 2*R i p l q*R j p k q))) (fun R=>∑ i, ∑ j, R i j i j)) (fun R i j=>∑ k, R i k j k)) (fun i j k l=>(if i=k then 1 else 0)*(if j=l then 1 else 0) - (if i=l then 1 else 0)*(if j=k then 1 else 0))) (fun R=>(∀ i j k l, R i j k l=-R j i k l)∧(∀ i j k l, R i j k l=R k l i j)∧∀ i j k l, R i j k l+R j k i l+R k i j l=0) := by
  intro n hn s hs R hR hp hne v hv he
  have hPIC : Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.PIC R := by
    refine ⟨hR.1, ?_⟩
    intro e he a b ha hb
    simpa only [Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.test,
      Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.form_apply] using
      hR.2 e he a b ha hb
  change ∀ w : Fin n → ℝ,
    Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.paramP n s *
      Submission.Obl.SphereFlow__PIC2__shifted_cone_step.scal R / (n : ℝ) *
      (∑ i, w i*w i) ≤ Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.qform
        (Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.ric R) w at hp
  change Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.qform
      (Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.ric R) v -
    Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.paramP n s *
      Submission.Obl.SphereFlow__PIC2__shifted_cone_step.scal R / (n : ℝ) *
      (∑ i, v i*v i) = 0 at he
  rw [hv, mul_one] at he
  have h := Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.boundary_gain
    hn hs hPIC hp hne hv (sub_eq_zero.mp he)
  let T := Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.inverse
    (Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.paramA n s)
    (Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.paramB s)
    (Submission.Obl.SphereFlow__PIC2__shifted_cone_step.Q
      (Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.deformation
        (Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.paramA n s)
        (Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.paramB s) R))
  change 0 < Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.qform
      (Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.ric T) v -
    Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.paramP n s *
      Submission.Obl.SphereFlow__PIC2__shifted_cone_step.scal T / (n : ℝ) *
      (∑ i, v i*v i)
  rw [hv, mul_one]
  exact h
