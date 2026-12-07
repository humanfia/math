import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ScalarIco
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BundleCalculus

/-! Evaluation of local differential-algebra identities at spatial extrema. -/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

namespace ScalarChart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Evaluation of a smooth local function as an algebra homomorphism. -/
def evalAt (U : Set X) (q : U) : LocAlg.smoothAlg U →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : U => ℝ) q).comp (LocAlg.smoothAlg U).val

lemma evalAt_apply (U : Set X) (q : U) (F : LocAlg.smoothAlg U) : evalAt U q F = F.val q := rfl

/-- A coordinate formula remains a coordinate formula after differentiation. -/
lemma val_derivative_of_eq {U s : Set X} (hU : IsOpen U) (hUs : U ⊆ s)
    (F : LocAlg.smoothAlg U) (f : X → ℝ)
    (hF : (LocAlg.smoothAlg U).val F = LocAlg.resU U f) (v : X) :
    (LocAlg.smoothAlg U).val (LocAlg.dDer hU v F) = LocAlg.resU U (pd s v f) := by
  rw [LocAlg.val_dDer, hF, ← LocAlg.resU_pd hU hUs v f]

lemma eval_derivative_of_eq {U s : Set X} (hU : IsOpen U) (hUs : U ⊆ s)
    (F : LocAlg.smoothAlg U) (f : X → ℝ)
    (hF : (LocAlg.smoothAlg U).val F = LocAlg.resU U f) (v : X) (q : U) :
    evalAt U q (LocAlg.dDer hU v F) = pd s v f q :=
  congrFun (val_derivative_of_eq hU hUs F f hF v) q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time derivation of a local representative is the ordinary time derivative. -/
lemma hasDerivAt_of_val_eq {D : Set ℝ} {V : Set E} {U : Set (ℝ × E)}
    (hU : IsOpen U) (hUs : U ⊆ D ×ˢ V)
    (F : LocAlg.smoothAlg U) (f : ℝ × E → ℝ)
    (hF : (LocAlg.smoothAlg U).val F = LocAlg.resU U f)
    (hf : ContDiffOn ℝ ∞ f (D ×ˢ V)) (q : U) (ht : D ∈ 𝓝 q.val.1) :
    HasDerivAt (fun t => f (t, q.val.2))
      (evalAt U q (LocAlg.dDer hU ((1 : ℝ), (0 : E)) F)) q.val.1 := by
  rw [eval_derivative_of_eq hU hUs F f hF]
  exact hasDerivAt_time_D hf ht (hUs q.2).2

/-- At a spatial maximum, every positive metric contraction of the local scalar
Hessian is nonpositive. The connection correction vanishes at the maximum. -/
lemma scalarLap_nonpos_of_val_eq {D : Set ℝ} (hD : UniqueDiffOn ℝ D)
    {V : Set E} (hV : IsOpen V) {U : Set (ℝ × E)} (hU : IsOpen U) (hUs : U ⊆ D ×ˢ V)
    {n : ℕ} (b : Fin n → E)
    (Γ : Fin n → Fin n → Fin n → LocAlg.smoothAlg U)
    (P : Fin n → Fin n → LocAlg.smoothAlg U)
    (F : LocAlg.smoothAlg U) (f : ℝ × E → ℝ)
    (hF : (LocAlg.smoothAlg U).val F = LocAlg.resU U f)
    (hf : ContDiffOn ℝ ∞ f (D ×ˢ V)) (q : U)
    (hP : (Matrix.of fun i j => evalAt U q (P i j)).PosDef)
    (hmax : IsLocalMax (fun y => f (q.val.1, y)) q.val.2) :
    evalAt U q (scalarLap (fun i => LocAlg.dDer hU ((0 : ℝ), b i)) Γ P F) ≤ 0 := by
  have hp := hUs q.2
  have hfirst (i : Fin n) := eval_derivative_of_eq hU hUs F f hF ((0 : ℝ), b i) q
  have hsecond (i j : Fin n) :
      evalAt U q (LocAlg.dDer hU ((0 : ℝ), b i) (LocAlg.dDer hU ((0 : ℝ), b j) F)) =
        pd (D ×ˢ V) ((0 : ℝ), b i) (pd (D ×ˢ V) ((0 : ℝ), b j) f) q :=
    eval_derivative_of_eq hU hUs _ _ (val_derivative_of_eq hU hUs F f hF ((0 : ℝ), b j)) _ q
  have hzero (i : Fin n) : pd (D ×ˢ V) ((0 : ℝ), b i) f q = 0 :=
    pd_eq_zero_of_isLocalExtr_D hV hf hp.1 hp.2 (Or.inr hmax) (b i)
  have hess (a : Fin n → ℝ) :
      ∑ i, ∑ j, a i * a j * pd (D ×ˢ V) ((0 : ℝ), b i)
        (pd (D ×ˢ V) ((0 : ℝ), b j) f) q ≤ 0 :=
    hessian_nonpos_of_isLocalMax_D hD hV b hf hp.1 hp.2 hmax a
  simp only [scalarLap, map_sum, map_mul, map_sub, hfirst, hsecond, hzero,
    mul_zero, Finset.sum_const_zero, sub_zero]
  exact sum_mul_nonpos_of_posDef _ _ hP hess

end ScalarChart
end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
