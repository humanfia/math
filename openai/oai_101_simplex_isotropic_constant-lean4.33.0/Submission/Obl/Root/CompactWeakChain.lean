import Submission.Obl.Root.WeakChainRule
import Submission.Obl.Root.CompactTaylor

/-! Smooth maps on compact convex ranges preserve Gaussian weak derivatives. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Fintype ι]

/-- Composition with a continuous function on an almost-everywhere compact
range is essentially bounded and measurable, including for infinite measures. -/
theorem memLp_top_comp_of_compact {μ : Measure E} {F : E → H} {S : Set H}
    (hF : AEStronglyMeasurable F μ) (hS : IsCompact S) (hFS : ∀ᵐ x ∂μ, F x ∈ S)
    {Φ : H → ℝ} (hΦ : ContinuousOn Φ S) : MemLp (fun x => Φ (F x)) ⊤ μ := by
  classical
  let p : H → ℝ := S.piecewise Φ (fun _ => 0)
  have hp : Measurable p := hΦ.measurable_piecewise continuousOn_const hS.measurableSet
  have hm : AEStronglyMeasurable (fun x => Φ (F x)) μ := by
    apply (hp.comp_aemeasurable hF.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [hFS] with x hx
    simp [p,hx]
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hΦ
  exact memLp_top_of_bound hm B (hFS.mono fun x hx => hB (F x) hx)

/-- A fixed finite basis controls the ambient squared norm by coordinate
square sums. -/
lemma norm_sq_le_basis_squares (b : Module.Basis ι ℝ H) (x : H) :
    ‖x‖^2 ≤ (∑ i, ‖b i‖^2)*(∑ i, (b.repr x i)^2) := by
  have hn : ‖x‖ ≤ ∑ i, |b.repr x i| *‖b i‖ := by
    conv_lhs => rw [← b.sum_repr x]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_smul,Real.norm_eq_abs])
  have hp := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |b.repr x i|) (fun i => ‖b i‖)
  simp only [sq_abs] at hp
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (hp.trans_eq (mul_comm _ _))

/-- Smooth composition on a compact convex range has the expected weak
chain rule. All coefficient measurability, boundedness, and Taylor-remainder
hypotheses are derived from C2 regularity on that range. -/
theorem chain_rule_on_compact_convex (b : Module.Basis ι ℝ H)
    {F G : E → H} (v : E) (hF : AEStronglyMeasurable F volume)
    {S : Set H} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hFS : ∀ᵐ x ∂volume, F x ∈ S)
    {Φ : H → ℝ} (hΦ : ∀ x ∈ S, ContDiffAt ℝ 2 Φ x)
    (hG : ∀ i, MemLp (fun x => b.repr (G x) i) 2 γ)
    (hweak : ∀ i, HasWeakDeriv (fun x => b.repr (F x) i) (fun x => b.repr (G x) i) v)
    {C : ι → ℝ} (hC : ∀ i, 0 ≤ C i)
    (hL : ∀ i (t : ℝ), t ≠ 0 →
      MemLp (fun x => (b.repr (F (x+t • v)) i-b.repr (F x) i)/t) 2 γ)
    (hbound : ∀ i (t : ℝ), t ≠ 0 →
      (∫ x, ((b.repr (F (x+t • v)) i-b.repr (F x) i)/t)^2 ∂γ) ≤ C i) :
    MemLp (fun x => fderiv ℝ Φ (F x) (G x)) 2 γ ∧
      HasWeakDeriv (fun x => Φ (F x)) (fun x => fderiv ℝ Φ (F x) (G x)) v := by
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  have hPhi : ContinuousOn Φ S := fun x hx => (hΦ x hx).continuousAt.continuousWithinAt
  have hf (i : ι) : LocallyIntegrable (fun x => b.repr (F x) i) volume := by
    apply (memLp_top_comp_of_compact hF hS hFS (Φ := fun y => b.repr y i) ?_).locallyIntegrable le_top
    exact (b.coord i).toContinuousLinearMap.continuous.continuousOn
  have hg : LocallyIntegrable (fun x => Φ (F x)) volume :=
    (memLp_top_comp_of_compact hF hS hFS hPhi).locallyIntegrable le_top
  have ha (i : ι) : MemLp (fun x => fderiv ℝ Φ (F x) (b i)) ⊤ γ := by
    apply memLp_top_comp_of_compact (hF.mono_ac hac) hS (hac hFS) (Φ := fun y => fderiv ℝ Φ y (b i))
    intro x hx
    exact (((hΦ x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨R,hR,_,hTaylor⟩ := CompactTaylor.exists_uniform_bound hS hSc hΦ
  have he (x : H) (D : H →L[ℝ] ℝ) : D x = ∑ i, D (b i)*b.repr x i := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  have hT (t : ℝ) (_ht : t ≠ 0) : ∀ᵐ x ∂γ,
      |Φ (F (x+t • v))-Φ (F x)-∑ i, fderiv ℝ Φ (F x) (b i)*
        (b.repr (F (x+t • v)) i-b.repr (F x) i)| ≤
      (R*(∑ i, ‖b i‖^2))*∑ i, (b.repr (F (x+t • v)) i-b.repr (F x) i)^2 := by
    filter_upwards [hac hFS, hac ((measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae hFS)] with x hx hx'
    have hh := hTaylor (F x) hx (F (x+t • v)) hx'
    rw [he (F (x+t • v)-F x)] at hh
    simp only [map_sub, Finsupp.sub_apply, Real.norm_eq_abs] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (norm_sq_le_basis_squares b (F (x+t • v)-F x)) hR).trans_eq (by
        simp only [map_sub,Finsupp.sub_apply,mul_assoc]))
  have hh := chain_rule_of_quadratic_remainder v hf hg hG ha hweak hC hL hbound
    (mul_nonneg hR (Finset.sum_nonneg fun i _ => sq_nonneg ‖b i‖)) hT
  have heq : (fun x => ∑ i, fderiv ℝ Φ (F x) (b i)*b.repr (G x) i) =
      (fun x => fderiv ℝ Φ (F x) (G x)) := by
    funext x
    exact (he (G x) _).symm
  rwa [heq] at hh

end Submission.Obl.Root.WeakL2Derivative
