import Submission.Obl.Root.WeakInverseLog
import Submission.Obl.Root.GaussianWeakGradient

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "Sym" => selfAdjoint Mat
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

open WeakL2Derivative GaussianH1Duality

lemma weakGradient_of_directional {f : E → ℝ} {D : Fin m → E → ℝ}
    (h : ∀ r, HasWeakDeriv f (D r) (e r)) : HasWeakGradient f D := by
  intro r z hz hzc
  have hz1 : ContDiff ℝ 1 z := hz.of_le
    (WithTop.coe_le_coe.mpr (le_top : (1 : ENat) ≤ ⊤))
  simpa only [EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] using h r z hz1 hzc

/-- One Jacobian weak derivative simultaneously differentiates the entries,
log determinant and inverse. -/
structure WeakJacobianCalculus (J : E → Mat) where
  derivative : Fin m → E → Mat
  symmetric : ∀ r x, (derivative r x).IsHermitian
  memLp : ∀ r i j, MemLp (fun x => derivative r x i j) 2 γ
  weak : ∀ i j, HasWeakGradient (fun x => J x i j) (fun r x => derivative r x i j)
  log_memLp : ∀ r, MemLp (fun x => ((J x)⁻¹*derivative r x).trace) 2 γ
  log_weak : HasWeakGradient (fun x => Real.log (J x).det)
    (fun r x => ((J x)⁻¹*derivative r x).trace)
  inverse_memLp : ∀ r i j, MemLp (fun x => (-((J x)⁻¹*derivative r x*(J x)⁻¹)) i j) 2 γ
  inverse_weak : ∀ i j, HasWeakGradient (fun x => (J x)⁻¹ i j)
    (fun r x => (-((J x)⁻¹*derivative r x*(J x)⁻¹)) i j)

/-- A chosen simultaneous spectral chain retains its exact symmetric derivative
in the compatible inverse/logdet calculus. -/
theorem weakJacobianCalculus_of_chain {J : E → Mat} {G : Fin m → E → Sym}
    {c L : ℝ} (hc : 0<c)
    (hJ : ∀ᵐ x ∂γ, (J x).PosDef ∧ c • (1 : Mat)≤J x ∧ ‖J x‖≤L)
    (hchain' : ∀ r, HasSmoothWeakChain (fun x => symPart (J x)) (G r) (spectralInterval c L) (e r)) :
    ∃ C : WeakJacobianCalculus J, C.derivative=fun r x => (G r x : Mat) := by
  classical
  have hJeq : (fun x => (symPart (J x) : Mat)) =ᵐ[γ] J := by
    filter_upwards [hJ] with x hx
    exact symPart_coe hx.1.isHermitian
  have hJS : ∀ᵐ x ∂γ, symPart (J x) ∈ spectralInterval c L := by
    filter_upwards [hJ] with x hx
    change c • (1 : Mat)≤(symPart (J x) : Mat) ∧ _
    rw [symPart_coe hx.1.isHermitian]
    exact ⟨hx.2.1,le_scalar_of_norm_le hx.1.isHermitian hx.2.2⟩
  have hlin (r i j : Fin m) := (hchain' r).linear (symEntry i j)
  have hlog (r : Fin m) := (hchain' r).logdet hc hJS
  have hinv (r i j : Fin m) := (hchain' r).inverse_entry hc hJS i j
  refine ⟨{
    derivative := fun r x => (G r x : Mat)
    symmetric := fun r x => (G r x).property
    memLp := fun r i j => (hlin r i j).1
    weak := ?_
    log_memLp := ?_
    log_weak := ?_
    inverse_memLp := ?_
    inverse_weak := ?_
  },rfl⟩
  · intro i j
    apply weakGradient_of_directional
    intro r
    exact (hlin r i j).2.congr_ae (hJeq.mono fun x hx => congrArg (fun A : Mat => A i j) hx)
      Filter.EventuallyEq.rfl
  · intro r
    apply (hlog r).1.ae_eq
    filter_upwards [hJeq] with x hx
    rw [hx]
  · apply weakGradient_of_directional
    intro r
    apply (hlog r).2.congr_ae
    · filter_upwards [hJeq] with x hx
      rw [hx]
    · filter_upwards [hJeq] with x hx
      rw [hx]
  · intro r i j
    apply (hinv r i j).1.ae_eq
    filter_upwards [hJeq] with x hx
    simp only [hx,Matrix.neg_mul]
  · intro i j
    apply weakGradient_of_directional
    intro r
    apply (hinv r i j).2.congr_ae
    · filter_upwards [hJeq] with x hx
      rw [hx]
    · filter_upwards [hJeq] with x hx
      simp only [hx,Matrix.neg_mul]

/-- The exact bi-Lipschitz transport law produces compatible weak Jacobian
calculus; none of these derivatives is an extra assumption. -/
theorem exists_weakJacobianCalculus (F : E ≃ₜ E) {K D B : NNReal}
    (hF : LipschitzWith K F) (hFi : LipschitzWith D F.symm)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hVc : ConvexOn ℝ univ V)
    (hDV : LipschitzWith B (fderiv ℝ V))
    (hlaw : Measure.map F γ=volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {J : E → Mat} (hJm : AEStronglyMeasurable J volume)
    {c L : ℝ} (hc : 0<c) (hL : 0≤L)
    (hJ : ∀ᵐ x ∂volume,
      HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (J x)) x ∧
      (J x).PosDef ∧ c • (1 : Mat)≤J x ∧ ‖J x‖≤L) :
    Nonempty (WeakJacobianCalculus J) := by
  classical
  choose G hG hchain using fun r : Fin m => gaussian_spectral_derivative_and_chain
    F hF hFi hV hVc hDV hlaw hJm hc hL hJ (e r)
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  obtain ⟨C,_⟩ := weakJacobianCalculus_of_chain (J := J) hc
    (by filter_upwards [hac.ae_le hJ] with x hx; exact hx.2) hchain
  exact ⟨C⟩

end Submission.Obl.Root
