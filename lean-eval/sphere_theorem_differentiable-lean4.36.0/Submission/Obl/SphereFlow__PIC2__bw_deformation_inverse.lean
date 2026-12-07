import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.Continuity
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.bw_deformation_inverse`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__bw_deformation_inverse/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

theorem Submission.SphereFlow.PIC2.bw_deformation_inverse : ∀ n:ℕ, 4≤n→ (fun (alg:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ Prop)=>(fun (round:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (ric:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ ℝ))=>(fun (scal:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ ℝ)=>(fun (Q:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (b:ℝ→ ℝ)=>(fun (a:ℝ→ ℝ)=>(fun (kn:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (deform:ℝ→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (undo:ℝ→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (linearFacts:Prop)=>linearFacts) ((∀ s:ℝ, 0<s→ ∀ R:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ), alg R→ alg (deform s R)∧alg (undo s R)∧undo s (deform s R)=R∧deform s (undo s R)=R)∧(∀ R:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ), alg R→ alg (Q R))∧ContinuousOn (fun z:ℝ × (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)=>deform z.1 z.2) (Set.prod (Set.Ioi 0) Set.univ)∧ContinuousOn (fun z:ℝ × (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)=>undo z.1 z.2) (Set.prod (Set.Ioi 0) Set.univ))) (fun s R i j k l=>R i j k l - (b s/(1+((n:ℝ) - 2)*b s))*kn R i j k l+(2*(b s/(1+((n:ℝ) - 2)*b s) - a s/(1+2*((n:ℝ) - 1)*a s))*scal R/(n:ℝ))*round i j k l)) (fun s R i j k l=>R i j k l+b s*kn R i j k l+(2*(a s - b s)*scal R/(n:ℝ))*round i j k l)) (fun R i j k l=>ric R i k*(if j=l then 1 else 0) - ric R i l*(if j=k then 1 else 0) - ric R j k*(if i=l then 1 else 0)+ric R j l*(if i=k then 1 else 0))) (fun s=>if s≤(1:ℝ)/2 then (2*s+((n:ℝ) - 2)*s ^ 2)/(2*(1+((n:ℝ) - 2)*s ^ 2)) else s)) (fun s=>if s≤(1:ℝ)/2 then s else 1/2)) (fun R i j k l=>∑ p, ∑ q, (R i j p q*R k l p q+2*R i p k q*R j p l q - 2*R i p l q*R j p k q))) (fun R=>∑ i, ∑ j, R i j i j)) (fun R i j=>∑ k, R i k j k)) (fun i j k l=>(if i=k then 1 else 0)*(if j=l then 1 else 0) - (if i=l then 1 else 0)*(if j=k then 1 else 0))) (fun R=>(∀ i j k l, R i j k l=-R j i k l)∧(∀ i j k l, R i j k l=R k l i j)∧∀ i j k l, R i j k l+R j k i l+R k i j l=0) := by
  intro n hn
  change (∀ s : ℝ, 0 < s → ∀ R : Tensor n, Alg R →
      Alg (deformation (paramA n s) (paramB s) R) ∧
      Alg (inverse (paramA n s) (paramB s) R) ∧
      inverse (paramA n s) (paramB s) (deformation (paramA n s) (paramB s) R) = R ∧
      deformation (paramA n s) (paramB s) (inverse (paramA n s) (paramB s) R) = R) ∧
    (∀ R : Tensor n, Alg R → Alg (Q R)) ∧
    ContinuousOn (fun z : ℝ × Tensor n => deformation (paramA n z.1) (paramB z.1) z.2)
      (Set.prod (Set.Ioi 0) Set.univ) ∧
    ContinuousOn (fun z : ℝ × Tensor n => inverse (paramA n z.1) (paramB z.1) z.2)
      (Set.prod (Set.Ioi 0) Set.univ)
  refine ⟨?_, fun _ hR => hR.Q, (continuous_deformation hn).continuousOn,
    continuousOn_inverse hn⟩
  intro s hs R hR
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  exact ⟨alg_deformation _ _ hR, alg_inverse _ _ hR,
    inverse_deformation _ _ hn0 (denomB_pos hn hs).ne' (denomA_pos hn hs).ne' R,
    deformation_inverse _ _ hn0 (denomB_pos hn hs).ne' (denomA_pos hn hs).ne' R⟩
