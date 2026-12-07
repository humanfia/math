import Submission.Obl.Root.CompactWeakChain

/-! Finite-dimensional weak derivatives with their nonlinear chain rules. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Fintype ι]

/-- Linear scalar observations inherit a vector square-integral bound. -/
lemma integral_linear_sq_le {Q : E → H} (hQ : MemLp Q 2 γ)
    (l : H →L[ℝ] ℝ) {M : ℝ} (hb : (∫ x, ‖Q x‖^2 ∂γ) ≤ M) :
    (∫ x, (l (Q x))^2 ∂γ) ≤ ‖l‖^2*M := by
  have hi : Integrable (fun x => ‖Q x‖^2) γ :=
    (memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).mp hQ
  calc
    _ ≤ ∫ x, ‖l‖^2*‖Q x‖^2 ∂γ :=
      integral_mono (hQ.continuousLinearMap_comp l).integrable_sq (hi.const_mul _) fun x => by
        have hh := pow_le_pow_left₀ (norm_nonneg (l (Q x))) (l.le_opNorm (Q x)) 2
        simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using hh
    _ = ‖l‖^2*(∫ x, ‖Q x‖^2 ∂γ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg _)

/-- Bounded directional difference quotients of a finite-dimensional field
produce one vector-valued weak derivative. This same derivative satisfies the
chain rule for every scalar C2 map on the field's compact convex range. -/
theorem exists_vector_derivative_and_chain (b : Module.Basis ι ℝ H)
    {F : E → H} (v : E) (hF : AEStronglyMeasurable F volume)
    {S : Set H} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hFS : ∀ᵐ x ∂volume, F x ∈ S)
    {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ t : ℝ, t ≠ 0 → MemLp (fun x => t⁻¹ • (F (x+t • v)-F x)) 2 γ)
    (hbound : ∀ t : ℝ, t ≠ 0 →
      (∫ x, ‖t⁻¹ • (F (x+t • v)-F x)‖^2 ∂γ) ≤ M) :
    ∃ G : E → H, MemLp G 2 γ ∧
      (∀ i, HasWeakDeriv (fun x => b.repr (F x) i) (fun x => b.repr (G x) i) v) ∧
      ∀ Φ : H → ℝ, (∀ x ∈ S, ContDiffAt ℝ 2 Φ x) →
        MemLp (fun x => fderiv ℝ Φ (F x) (G x)) 2 γ ∧
          HasWeakDeriv (fun x => Φ (F x)) (fun x => fderiv ℝ Φ (F x) (G x)) v := by
  classical
  let l (i : ι) : H →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let f (i : ι) (x : E) : ℝ := b.repr (F x) i
  have hf (i : ι) : LocallyIntegrable (f i) volume :=
    (memLp_top_comp_of_compact hF hS hFS (l i).continuous.continuousOn).locallyIntegrable le_top
  have hq (i : ι) (t : ℝ) (x : E) :
      l i (t⁻¹ • (F (x+t • v)-F x)) = (f i (x+t • v)-f i x)/t := by
    simp only [map_smul,map_sub,smul_eq_mul,div_eq_mul_inv]
    change t⁻¹*(f i (x+t • v)-f i x) = (f i (x+t • v)-f i x)*t⁻¹
    ring
  have hLi (i : ι) (t : ℝ) (ht : t ≠ 0) :
      MemLp (fun x => (f i (x+t • v)-f i x)/t) 2 γ := by
    simpa only [hq] using (hL t ht).continuousLinearMap_comp (l i)
  have hbi (i : ι) (t : ℝ) (ht : t ≠ 0) :
      (∫ x, ((f i (x+t • v)-f i x)/t)^2 ∂γ) ≤ ‖l i‖^2*M := by
    simpa only [hq] using integral_linear_sq_le (hL t ht) (l i) (hbound t ht)
  have hex (i : ι) : ∃ gi : E → ℝ, MemLp gi 2 γ ∧
      (∫ x, (gi x)^2 ∂γ) ≤ ‖l i‖^2*M ∧ HasWeakDeriv (f i) gi v :=
    exists_of_difference_quotients (hf i) v (mul_nonneg (sq_nonneg _) hM) (hLi i) (hbi i)
  choose gi hgi hgb hgw using hex
  let G (x : E) : H := ∑ i, gi i x • b i
  have hGc (x : E) (i : ι) : b.repr (G x) i = gi i x := by
    simp [G,Finsupp.single_apply]
  have hGL : MemLp G 2 γ := by
    apply memLp_finsetSum
    intro i _
    simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply] using
      (hgi i).continuousLinearMap_comp ((1 : ℝ →L[ℝ] ℝ).smulRight (b i))
  have hGweak (i : ι) : HasWeakDeriv (fun x => b.repr (F x) i)
      (fun x => b.repr (G x) i) v := by
    simpa only [hGc] using hgw i
  refine ⟨G,hGL,hGweak, ?_⟩
  intro Φ hΦ
  exact chain_rule_on_compact_convex b v hF hS hSc hFS hΦ
    (fun i => by simpa only [hGc] using hgi i) hGweak
    (fun i => mul_nonneg (sq_nonneg _) hM) hLi hbi

end Submission.Obl.Root.WeakL2Derivative
