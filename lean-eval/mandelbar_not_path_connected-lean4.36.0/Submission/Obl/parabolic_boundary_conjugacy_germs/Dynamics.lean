import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.SecondIterate

namespace Submission.Obl.parabolic_boundary_conjugacy_germs

open Set Function Filter Topology
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

lemma continuous_tantibar_iterate (c : ℂ) (n : ℕ) : Continuous (Tantibar c)^[n] := by
  exact ((Complex.continuous_conj.pow 2).add continuous_const).iterate n

lemma differentiable_tantibar_ten_mul (c : ℂ) (n : ℕ) :
    Differentiable ℂ (Tantibar c)^[10 * n] := by
  rw [show 10 * n = 2 * (5 * n) by omega,
    Submission.Seed.Mandelbar.iterate_two_mul]
  exact (Submission.Seed.Mandelbar.secondIterate c).differentiable.iterate _

lemma analytic_tantibar_ten_mul (c : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (Tantibar c)^[10 * n] univ := by
  intro w _
  exact (differentiable_tantibar_ten_mul c n).analyticAt w

lemma conj_tantibar_iterate (c : ℂ) (n : ℕ) (w : ℂ) :
    (Tantibar (conj c))^[n] (conj w) = conj ((Tantibar c)^[n] w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, Submission.Seed.Mandelbar.tantibar_conj]

lemma deriv_conj_tantibar_iterate (c : ℂ) (n : ℕ) (w : ℂ) :
    deriv (Tantibar (conj c))^[n] (conj w) = conj (deriv (Tantibar c)^[n] w) := by
  have hfun : (Tantibar (conj c))^[n] = conj ∘ (Tantibar c)^[n] ∘ conj := by
    funext u
    simpa using conj_tantibar_iterate c n (conj u)
  rw [hfun, deriv_conj_conj]
  simp

lemma mapsTo_tantibar_ten_mul {c : ℂ} {S : Set ℂ}
    (h : MapsTo (Tantibar c)^[10] S S) (n : ℕ) :
    MapsTo (Tantibar c)^[10 * n] S S := by
  rw [Function.iterate_mul]
  exact h.iterate n

lemma conjugacy_tantibar_ten_mul {c : ℂ} {U : Set ℂ} {e : ℂ → ℂ}
    (hU : MapsTo (Tantibar c)^[10] U U)
    (he : ∀ w ∈ U, e ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (e w))
    (n : ℕ) :
    ∀ w ∈ U, e ((Tantibar c)^[10 * n] w) = (Tantibar (conj c))^[10 * n] (e w) := by
  simp only [Function.iterate_mul]
  induction n with
  | zero => intro w _; rfl
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply' (f := (Tantibar c)^[10]),
      Function.iterate_succ_apply' (f := (Tantibar (conj c))^[10]),
      he _ (hU.iterate n hw), ih w hw]

lemma eqOn_closure_inter_open {U V : Set ℂ} {f g : ℂ → ℂ}
    (hV : IsOpen V) (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g V)
    (hfg : EqOn f g (U ∩ V)) : EqOn f g (closure U ∩ V) := by
  apply hfg.of_subset_closure (hf.mono inter_subset_left) (hg.mono inter_subset_right)
  · exact inter_subset_inter_left _ subset_closure
  · simpa only [inter_comm] using (hV.inter_closure (t := U))

lemma closure_conjugacy {c : ℂ} {U : Set ℂ} {e b : ℂ → ℂ}
    (hU : MapsTo (Tantibar c)^[10] U U)
    (he : ∀ w ∈ U, e ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (e w))
    (hb : ContinuousOn b (closure U)) (hbe : EqOn b e U) (n : ℕ) :
    ∀ w ∈ closure U,
      b ((Tantibar c)^[10 * n] w) = (Tantibar (conj c))^[10 * n] (b w) := by
  have hF := continuous_tantibar_iterate c (10 * n)
  have hFn := mapsTo_tantibar_ten_mul hU n
  have hFcl : MapsTo (Tantibar c)^[10 * n] (closure U) (closure U) :=
    hFn.closure hF
  have hEq : EqOn (fun w => b ((Tantibar c)^[10 * n] w))
      (fun w => (Tantibar (conj c))^[10 * n] (b w)) U := by
    intro w hw
    dsimp only
    rw [hbe (hFn hw), hbe hw]
    exact conjugacy_tantibar_ten_mul hU he n w hw
  exact hEq.of_subset_closure (hb.comp hF.continuousOn hFcl)
    ((continuous_tantibar_iterate (conj c) (10 * n)).continuousOn.comp hb
      (mapsTo_univ _ _)) subset_closure Subset.rfl

end Submission.Obl.parabolic_boundary_conjugacy_germs
