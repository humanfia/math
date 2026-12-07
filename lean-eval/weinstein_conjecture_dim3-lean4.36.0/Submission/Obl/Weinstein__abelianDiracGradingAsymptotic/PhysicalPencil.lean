import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.FlowSmoothing
import Submission.Lib.FramedHessianL2
import Submission.Lib.SpinorFrame
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy

/-! # The straight connection pencil in physical real L² -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.SpinorFrame
open MeasureTheory Set Filter
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private def axisPotential (j : Fin 3) : Variation →L[ℝ] Variation :=
  (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).prodMap
    (((Complex.I • cliffL j).restrictScalars ℝ).prodMap (0 : ℝ →L[ℝ] ℝ))

def potentialAction (P : OneForm I (M := M)) (x : M) : Variation →L[ℝ] Variation :=
  ∑ j, g.frame.components P x j • axisPotential j

theorem potentialAction_apply (P : OneForm I (M := M)) (x : M) (v : Variation) :
    potentialAction g P x v = (0, ∑ j, g.frame.components P x j •
      (Complex.I • cliff j v.2.1), 0) := by
  rcases v with ⟨v, ψ, z⟩
  simp [potentialAction, axisPotential, Fin.sum_univ_three, Prod.smul_mk, Prod.mk_add_mk]

private theorem dirac_affine (P : OneForm I (M := M)) (s t : ℝ) (v : M → Spinor) (x : M) :
    g.frame.dirac (fun y j => t * g.frame.components P y j) v x =
      g.frame.dirac (fun y j => s * g.frame.components P y j) v x +
        (t-s) • ∑ j, g.frame.components P x j • (Complex.I • cliff j (v x)) := by
  delta Frame.dirac
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← cliffL_apply, map_add, map_smul, Complex.ofReal_mul,
    ← Complex.coe_smul (t-s), ← Complex.coe_smul (g.frame.components P x j), Complex.ofReal_sub]
  module

/-- At zero spinor, changing the connection parameter acts by Clifford
multiplication on the spinor component of the variation. -/
theorem hessian_affine (r s t : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    (v : M → Variation) (x : M) :
    hessian g r ⟨P,F,0⟩ t v x = hessian g r ⟨P,F,0⟩ s v x +
      (t-s) • potentialAction g P x (v x) := by
  rw [potentialAction_apply]
  simp only [hessian, Pi.zero_apply, smul_zero, ← cliffL_apply, map_zero, Finset.sum_const_zero,
    add_zero, Prod.smul_mk, Prod.mk_add_mk]
  rw [dirac_affine g P s t]
  simp only [cliffL_apply]

def fiberPotential (P : OneForm I (M := M)) : C(M, Fiber →L[ℝ] Fiber) where
  toFun x := fiberEquiv.arrowCongr fiberEquiv (potentialAction g P x)
  continuous_toFun := by
    apply (fiberEquiv.arrowCongr fiberEquiv).continuous.comp
    exact continuous_finsetSum _ fun j _ =>
      (Submission.Obl.Weinstein__framedPrimitivePairing.continuous_frame_component g P j).smul
        continuous_const

theorem fiberPotential_apply (P : OneForm I (M := M)) (x : M) (v : Variation) :
    fiberPotential g P x (fiberEquiv v) = fiberEquiv (potentialAction g P x v) := by
  simp [fiberPotential]

variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol]

/-- Multiplication by the derivative of the Hessian along the straight connection path. -/
def connectionVariation (P : OneForm I (M := M)) : SectionL2 g →L[ℝ] SectionL2 g :=
  (ContinuousLinearMap.id ℝ (Fiber →L[ℝ] Fiber)).holderL g.vol ∞ 2 2
    (ContinuousMap.toLp ∞ g.vol ℝ (fiberPotential g P))

theorem connectionVariation_apply (P : OneForm I (M := M)) (v : SectionL2 g) :
    ⇑(connectionVariation g P v) =ᵐ[g.vol] fun x => fiberPotential g P x (v x) := by
  let W := ContinuousMap.toLp ∞ g.vol ℝ (fiberPotential g P)
  have he := (ContinuousLinearMap.id ℝ (Fiber →L[ℝ] Fiber)).coeFn_holder (r := 2) W v
  filter_upwards [he, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) g.vol (fiberPotential g P)]
    with x hx hx'
  exact hx.trans (congrArg (fun L : Fiber →L[ℝ] Fiber => L (v x)) hx')

/-- The insertion on the actual physical Hilbert space has the pointwise
spinor pairing as its diagonal matrix element. -/
theorem connectionVariation_diagonal (P : OneForm I (M := M)) {v : M → Variation} {u : SectionL2 g}
    (hu : ⇑u =ᵐ[g.vol] fun x => fiberEquiv (v x)) :
    ⟪connectionVariation g P u, u⟫ =
      ∫ x, realPair (∑ j, g.frame.components P x j • (Complex.I • cliff j (v x).2.1))
        (v x).2.1 ∂g.vol := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [connectionVariation_apply g P u, hu] with x h₁ h₂
  rw [h₁, h₂, fiberPotential_apply, potentialAction_apply]
  let ψ := ∑ j, g.frame.components P x j • (Complex.I • cliff j (v x).2.1)
  change ⟪(0 : EuclideanSpace ℝ (Fin 3)), _⟫ +
    ((⟪ψ.1, (v x).2.1.1⟫ + ⟪ψ.2, (v x).2.1.2⟫) + ⟪(0 : ℝ), (v x).2.2⟫) = realPair ψ (v x).2.1
  simp [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply, realPair, Complex.add_re, mul_comm]

/-- Testing the new weak eigenfunction against the old smooth mode gives the
two-basis equation required by the trace derivative. -/
theorem eigen_overlap {r s t e l : ℝ} {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    {v : M → Variation} {u z : SectionL2 g}
    (hv : Eigen g r ⟨P,F,0⟩ s e v) (hu : ⇑u =ᵐ[g.vol] fun x => fiberEquiv (v x))
    (hz : WeakEigen g r ⟨P,F,0⟩ t l z) :
    (l-e) * ⟪u,z⟫ = (t-s) * ⟪connectionVariation g P u,z⟫ := by
  let D := connectionVariation g P u
  have hD : ⇑(e • u + (t-s) • D) =ᵐ[g.vol] fun x =>
      fiberEquiv (hessian g r ⟨P,F,0⟩ t v x) := by
    filter_upwards [Lp.coeFn_add (e • u) ((t-s) • D), Lp.coeFn_smul e u, Lp.coeFn_smul (t-s) D,
        connectionVariation_apply g P u, hu] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply]
    dsimp only [D]
    rw [h₄, h₅, fiberPotential_apply, hessian_affine g r s t, hv.2 x]
    simp
  have hL : ⟪z, e • u + (t-s) • D⟫ =
      ∫ x, ⟪z x, fiberEquiv (hessian g r ⟨P,F,0⟩ t v x)⟫ ∂g.vol := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact hD.mono fun _ h => congrArg _ h
  have hR : ⟪z,u⟫ = ∫ x, ⟪z x, fiberEquiv (v x)⟫ ∂g.vol := by
    rw [L2.inner_def]
    exact integral_congr_ae (hu.mono fun _ h => congrArg _ h)
  have he := (hL.trans (hz v hv.1)).trans (congrArg (l * ·) hR.symm)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm u z,
    real_inner_comm D z] at he
  change (l-e) * ⟪u,z⟫ = (t-s) * ⟪D,z⟫
  linarith only [he]

/-- Independent smooth representatives of physical eigenbases generate the
pencil, with eigenvalues divided by the positive smoothing width. -/
def physicalPencil {r : ℝ} {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (W : ℝ) {J : ℝ → Type*} (b : ∀ s, HilbertBasis (J s) ℝ (SectionL2 g))
    (e : ∀ s, J s → ℝ)
    (v : ∀ s, J s → M → Variation)
    (hs : ∀ s i, Eigen g r ⟨P,F,0⟩ s (e s i) (v s i))
    (hr : ∀ s i, ⇑(b s i) =ᵐ[g.vol] fun x => fiberEquiv (v s i x))
    (hw : ∀ s i, WeakEigen g r ⟨P,F,0⟩ s (e s i) (b s i)) :
    SpectralPencil (SectionL2 g) where
  Index := J
  basis := b
  ev s i := e s i / W
  variation := W⁻¹ • connectionVariation g P
  overlap s t i j := by
    simp only [smul_apply, real_inner_smul_left, div_eq_mul_inv]
    linear_combination W⁻¹ * eigen_overlap g (hs s i) (hr s i) (hw t j)

end Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
