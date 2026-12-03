import Submission.Obl.Root.WeakContinuousJacobianLimit
import Submission.Obl.Root.GaussianWeakJacobianLimit
import Submission.Obl.Entropy__linear_transport_limit.Compactness

/-! Equality compactness with Lipschitz approximating maps and a.e. Jacobians. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakLinearTransportLimit

open Submission.Obl.Entropy__linear_transport_limit

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- The nonexpansive matrix calculus turns parameter-field L2 convergence into
weak-Jacobian L2 convergence without a continuous parameter field. -/
theorem jacobian_limit {q : ℝ → ℝ}
    (hq : ∀ U V : Mat, U.IsHermitian → V.IsHermitian →
      (∑ i, ∑ j, (cfc q U i j-cfc q V i j)^2) ≤ ∑ i, ∑ j, (U i j-V i j)^2)
    {F : ℕ → E → E} {A : ℕ → E → Mat} {Xseq : ℕ → Fin m → Mat}
    {X : Fin m → Mat} {K : ℕ → NNReal}
    (hF : ∀ n, LipschitzWith (K n) (F n))
    (hA : ∀ n, (∀ x, (A n x).IsHermitian) ∧ ∀ i j, MemLp (fun x => A n x i j) 2 γ)
    (hD : ∀ n, ∀ᵐ x ∂γ, ∀ v i,
      (fderiv ℝ (F n) x v) i=∑ j, cfc q (A n x) i j*v j)
    (hrem : Tendsto (fun n => ∫ x, ∑ i, ∑ j,
      (A n x i j-∑ r, x r*Xseq n r i j)^2 ∂γ) atTop (𝓝 0))
    (hX : Tendsto Xseq atTop (𝓝 X)) (hXh : ∀ r, (X r).IsHermitian) :
    let J := fun x : E => entriesCLM m (entries (cfc q (linearField X x)))
    Continuous J ∧ MemLp J 2 γ ∧
      Tendsto (fun n => ∫ x, ‖fderiv ℝ (F n) x-J x‖^2 ∂γ) atTop (𝓝 0) := by
  have hcoord (n : ℕ) : ∀ᵐ x ∂γ, ∀ i j,
      cfc q (A n x) i j=(fderiv ℝ (F n) x (PiLp.single 2 j (1:ℝ))) i := by
    filter_upwards [hD n] with x hx i j
    rw [hx]
    simp
  have hAlp (n : ℕ) := memLp_entries (hA n).2
  have hJlp (n : ℕ) : MemLp (fun x => entries (cfc q (A n x))) 2 γ :=
    memLp_entries (GaussianWeakJacobianLimit.memLp_jacobian_entry (hF n) (hcoord n))
  have hlimmem := memLp_cfc_linearField hq hXh
  have hfield : Tendsto (fun n => ∫ x,
      ‖entries (A n x)-entries (linearField X x)‖^2 ∂γ) atTop (𝓝 0) := by
    apply tendsto_energy_triangle hAlp (fun n => memLp_linearField (Xseq n))
      (memLp_linearField X) _ (tendsto_linearField_energy hX)
    simpa only [← entries_sub,norm_entries_sq,Matrix.sub_apply,linearField_apply] using hrem
  have hcfc : Tendsto (fun n => ∫ x,
      ‖entries (cfc q (A n x))-entries (cfc q (linearField X x))‖^2 ∂γ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hfield
    exact fun n => integral_cfc_energy_le hq (hA n).1 (linearField_hermitian hXh)
      (hAlp n) (memLp_linearField X) (hJlp n) hlimmem
  refine ⟨(entriesCLM m).continuous.comp (lipschitz_cfc_linearField hq hXh).continuous,
    hlimmem.continuousLinearMap_comp (entriesCLM m),?_⟩
  have hc := tendsto_energy_clm (entriesCLM m) hJlp hlimmem hcfc
  have he (n : ℕ) :
      (∫ x, ‖entriesCLM m (entries (cfc q (A n x)))-
        entriesCLM m (entries (cfc q (linearField X x)))‖^2 ∂γ) =
      ∫ x, ‖fderiv ℝ (F n) x-entriesCLM m (entries (cfc q (linearField X x)))‖^2 ∂γ := by
    apply integral_congr_ae
    filter_upwards [hD n] with x hx
    have heq : entriesCLM m (entries (cfc q (A n x)))=fderiv ℝ (F n) x := by
      ext v i
      exact (hx v i).symm
    rw [heq]
  simpa only [he] using hc

/-- The equality-limit conclusion of o010, allowing Lipschitz approximants and
an almost-everywhere derivative identity. -/
theorem linear_transport_limit {q : ℝ → ℝ}
    (hq : ∀ U V : Mat, U.IsHermitian → V.IsHermitian →
      (∑ i, ∑ j, (cfc q U i j-cfc q V i j)^2) ≤ ∑ i, ∑ j, (U i j-V i j)^2)
    {F : ℕ → E → E} {A : ℕ → E → Mat} {Xseq : ℕ → Fin m → Mat} {K : ℕ → NNReal}
    (hF : ∀ n, LipschitzWith (K n) (F n)) (hmean : ∀ n, (∫ x, F n x ∂γ)=0)
    (hA : ∀ n, (∀ x, (A n x).IsHermitian) ∧ ∀ i j, MemLp (fun x => A n x i j) 2 γ)
    (hXh : ∀ n r, (Xseq n r).IsHermitian)
    (hD : ∀ n, ∀ᵐ x ∂γ, ∀ v i,
      (fderiv ℝ (F n) x v) i=∑ j, cfc q (A n x) i j*v j)
    (hrem : Tendsto (fun n => ∫ x, ∑ i, ∑ j,
      (A n x i j-∑ r, x r*Xseq n r i j)^2 ∂γ) atTop (𝓝 0))
    (hnorm : Tendsto (fun n => ∑ r, Xseq n r*Xseq n r) atTop (𝓝 (1:Mat))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ G : E → E, ∃ X : Fin m → Mat,
      ContDiff ℝ 1 G ∧ MemLp G 2 γ ∧ (∫ x, G x ∂γ)=0 ∧
      (∀ r, (X r).IsHermitian) ∧ ∑ r, X r*X r=(1:Mat) ∧
      (∀ x v i, (fderiv ℝ G x v) i=∑ j, cfc q (linearField X x) i j*v j) ∧
      Tendsto (fun n => ∫ x, ‖F (σ n) x-G x‖^2 ∂γ) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,X,hX,hXherm,hXnorm⟩ := normalized_coefficient_subsequence Xseq hXh hnorm
  obtain ⟨hJc,hJmem,hJlim⟩ := jacobian_limit hq (fun n => hF (σ n)) (fun n => hA (σ n))
    (fun n => hD (σ n)) (hrem.comp hσ.tendsto_atTop) hX hXherm
  obtain ⟨G,hGc,hGmem,hGmean,hDG,hGlim⟩ := WeakContinuousJacobianLimit.centered_C1_limit
    (fun n => hF (σ n)) (fun n => hmean (σ n)) hJmem hJc hJlim
  refine ⟨σ,hσ,G,X,hGc,hGmem,hGmean,hXherm,hXnorm,?_,hGlim⟩
  intro x v i
  rw [hDG x]
  rfl

end Submission.Obl.Root.WeakLinearTransportLimit
