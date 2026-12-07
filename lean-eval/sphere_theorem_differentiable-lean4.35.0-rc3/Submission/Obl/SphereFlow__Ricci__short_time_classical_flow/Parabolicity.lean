import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.DeTurckSymbol

/-! Uniform ellipticity of the Ricci-DeTurck principal symbol on compact
sets of positive-definite inverse metrics. -/

open scoped BigOperators

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace DeTurck

variable {ι : Type*} [Fintype ι]

lemma continuous_joint_quadraticSymbol :
    Continuous (fun p : Matrix ι ι ℝ × (ι → ℝ) => quadraticSymbol p.1 p.2) := by
  unfold quadraticSymbol
  fun_prop

/-- Compact families of positive-definite inverse metrics have a common
ellipticity constant. This includes the empty-family and zero-dimensional cases. -/
theorem compact_quadraticSymbol_coercive
    {K : Set (Matrix ι ι ℝ)} (hK : IsCompact K) (hpos : ∀ a ∈ K, a.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ K, ∀ ξ : ι → ℝ,
      c * ‖ξ‖ ^ 2 ≤ quadraticSymbol a ξ := by
  obtain ⟨c, hc, hmin⟩ := (hK.prod (isCompact_sphere (0 : ι → ℝ) 1)).exists_forall_le'
    continuous_joint_quadraticSymbol.continuousOn (a := (0 : ℝ)) (by
      intro p hp
      apply quadraticSymbol_pos (hpos p.1 hp.1)
      intro hz
      have hs := hp.2
      simp [hz] at hs)
  refine ⟨c, hc, fun a ha ξ => ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let z : ι → ℝ := ‖ξ‖⁻¹ • ξ
  have hz : z ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    simp [z, norm_smul, inv_mul_cancel₀ hn.ne']
  have hscale : ‖ξ‖ • z = ξ := by
    simp [z, smul_smul, mul_inv_cancel₀ hn.ne']
  calc
    c * ‖ξ‖ ^ 2 ≤ quadraticSymbol a z * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hmin (a, z) ⟨ha, hz⟩) (sq_nonneg _)
    _ = quadraticSymbol a (‖ξ‖ • z) := by rw [quadraticSymbol_smul a ‖ξ‖ z]; ring
    _ = quadraticSymbol a ξ := by rw [hscale]

/-- In particular, a continuous positive-definite inverse metric on a compact
parameter space has a uniform ellipticity constant. -/
theorem continuous_family_uniform_parabolicity
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a : X → Matrix ι ι ℝ) (ha : Continuous a) (hpos : ∀ x, (a x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : X) (ξ : ι → ℝ) (h : Matrix ι ι ℝ),
      (∀ i j, h i j = h j i) →
      c * ‖ξ‖ ^ 2 * (∑ i, ∑ j, (h i j) ^ 2) ≤
        ∑ i, ∑ j, h i j *
          (-2 * ricciSecond (a x) (symbolJet ξ h) i j +
            deTurckSecond (a x) (symbolJet ξ h) i j) := by
  obtain ⟨c, hc, hbound⟩ := compact_quadraticSymbol_coercive
    (isCompact_range ha) (by rintro b ⟨x, rfl⟩; exact hpos x)
  refine ⟨c, hc, fun x ξ h hh => ?_⟩
  have hsym : ∀ p q, a x p q = a x q p := by
    intro p q
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrArg (fun A : Matrix ι ι ℝ => A q p) (hpos x).isHermitian
  rw [principal_symbol_energy (a x) hsym ξ h hh]
  exact mul_le_mul_of_nonneg_right (hbound (a x) ⟨x, rfl⟩ ξ)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (h i j))

end DeTurck
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
