import Submission.Obl.Root.VectorWeakDerivative

/-! Composition and linear observation of intrinsic weak chain rules. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma HasWeakDeriv.congr_ae {f g f' g' : E → ℝ} {v : E}
    (h : HasWeakDeriv f g v) (hf : f =ᵐ[γ] f') (hg : g =ᵐ[γ] g') :
    HasWeakDeriv f' g' v := by
  intro z hz hzK
  rw [← integral_congr_ae (hg.mono fun x hx => congrArg (fun a => a*z x) hx), h z hz hzK]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- One vector derivative satisfies every scalar C2 chain rule on a set. -/
def HasSmoothWeakChain (F G : E → H) (S : Set H) (v : E) : Prop :=
  ∀ Φ : H → ℝ, (∀ A ∈ S, ContDiffAt ℝ 2 Φ A) →
    MemLp (fun x => fderiv ℝ Φ (F x) (G x)) 2 γ ∧
      HasWeakDeriv (fun x => Φ (F x)) (fun x => fderiv ℝ Φ (F x) (G x)) v

lemma HasSmoothWeakChain.congr_ae {F G F' G' : E → H} {S : Set H} {v : E}
    (h : HasSmoothWeakChain F G S v) (hF : F =ᵐ[γ] F') (hG : G =ᵐ[γ] G') :
    HasSmoothWeakChain F' G' S v := by
  intro Φ hΦ
  have he : (fun x => fderiv ℝ Φ (F x) (G x)) =ᵐ[γ]
      (fun x => fderiv ℝ Φ (F' x) (G' x)) := by
    filter_upwards [hF,hG] with x hx hg
    rw [hx,hg]
  exact ⟨(h Φ hΦ).1.ae_eq he,(h Φ hΦ).2.congr_ae (hF.mono fun x hx => congrArg Φ hx) he⟩

lemma HasSmoothWeakChain.mono {F G : E → H} {S T : Set H} {v : E}
    (h : HasSmoothWeakChain F G S v) (hST : S ⊆ T) : HasSmoothWeakChain F G T v :=
  fun Φ hΦ => h Φ (fun A hA => hΦ A (hST hA))

lemma HasSmoothWeakChain.linear {F G : E → H} {S : Set H} {v : E}
    (h : HasSmoothWeakChain F G S v) (l : H →L[ℝ] ℝ) :
    MemLp (fun x => l (G x)) 2 γ ∧ HasWeakDeriv (fun x => l (F x)) (fun x => l (G x)) v := by
  simpa only [l.fderiv] using h l (fun _ _ => l.contDiff.contDiffAt)

variable {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The same intrinsic derivative can be passed through a smooth map before
applying any further scalar observable. The image set need not be convex. -/
theorem HasSmoothWeakChain.comp {F G : E → H} {S : Set H} {v : E}
    (h : HasSmoothWeakChain F G S v) (hFS : ∀ᵐ x ∂γ, F x ∈ S)
    {Ψ : H → H'} (hΨ : ∀ A ∈ S, ContDiffAt ℝ 2 Ψ A) :
    HasSmoothWeakChain (fun x => Ψ (F x))
      (fun x => fderiv ℝ Ψ (F x) (G x)) (Ψ '' S) v := by
  intro Φ hΦ
  have hc := h (fun A => Φ (Ψ A)) (fun A hA =>
    (hΦ (Ψ A) (mem_image_of_mem Ψ hA)).comp A (hΨ A hA))
  have he : (fun x => fderiv ℝ (fun A => Φ (Ψ A)) (F x) (G x)) =ᵐ[γ]
      (fun x => fderiv ℝ Φ (Ψ (F x)) (fderiv ℝ Ψ (F x) (G x))) := by
    filter_upwards [hFS] with x hx
    have hD := ((hΦ (Ψ (F x)) (mem_image_of_mem Ψ hx)).differentiableAt (by norm_num)).hasFDerivAt.comp
      (F x) ((hΨ (F x) hx).differentiableAt (by norm_num)).hasFDerivAt
    exact congrArg (fun D : H →L[ℝ] ℝ => D (G x)) hD.fderiv
  exact ⟨hc.1.ae_eq he, hc.2.congr_ae (Eventually.of_forall fun _ => rfl) he⟩

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Linear observations recover L2 integrability of the whole derivative. -/
theorem HasSmoothWeakChain.memLp {F G : E → H} {S : Set H} {v : E}
    (h : HasSmoothWeakChain F G S v) : MemLp G 2 γ := by
  classical
  let b := Module.finBasis ℝ H
  have he (x : E) : G x = ∑ i, b.repr (G x) i • b i := (b.sum_repr (G x)).symm
  have he' : G = fun x => ∑ i, b.repr (G x) i • b i := funext he
  rw [he']
  apply memLp_finsetSum
  intro i _
  have hi := (h.linear (b.coord i).toContinuousLinearMap).1
  exact hi.continuousLinearMap_comp ((1 : ℝ →L[ℝ] ℝ).smulRight (b i))

end Submission.Obl.Root.WeakL2Derivative
