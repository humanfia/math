import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PlaneCover

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Two real-linearly independent periods force an entire function to be
constant, by reduction to a bounded fundamental parallelogram. -/
theorem entire_eq_const_of_period_one_of_nonreal_period {f : ℂ → ℂ} {τ : ℂ}
    (hf : Differentiable ℂ f) (h1 : Periodic f 1) (hτ : Periodic f τ)
    (hτi : τ.im ≠ 0) : ∀ z : ℂ, f z = f 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 + ‖τ‖)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hb : ∀ z : ℂ, ‖f z‖ ≤ M := by
    intro z
    let t : ℝ := z.im / τ.im
    let s : ℝ := z.re - t * τ.re
    let m : ℤ := ⌊s⌋
    let n : ℤ := ⌊t⌋
    let a : ℝ := s - m
    let b : ℝ := t - n
    have ha0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le s)
    have ha1 : a ≤ 1 := (Int.fract_lt_one s).le
    have hb0 : 0 ≤ b := sub_nonneg.mpr (Int.floor_le t)
    have hb1 : b ≤ 1 := (Int.fract_lt_one t).le
    have hz : z - (m : ℂ) * 1 - (n : ℂ) * τ = (a : ℂ) + (b : ℂ) * τ := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, mul_one]
        dsimp [a, b, s]
        ring
      · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im,
          Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im, zero_mul, add_zero,
          mul_zero, zero_add, sub_zero]
        dsimp [b, t]
        field_simp
    have hnorm : ‖(a : ℂ) + (b : ℂ) * τ‖ ≤ 1 + ‖τ‖ := by
      calc
        _ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * τ‖ := norm_add_le _ _
        _ = a + b * ‖τ‖ := by simp [Complex.norm_real, abs_of_nonneg ha0,
          abs_of_nonneg hb0]
        _ ≤ 1 + ‖τ‖ := by nlinarith [norm_nonneg τ]
    have he : f ((a : ℂ) + (b : ℂ) * τ) = f z := by
      rw [← hz, hτ.sub_int_mul_eq, h1.sub_int_mul_eq]
    rw [← he]
    exact hM _ (mem_closedBall_zero_iff.mpr hnorm)
  exact fun z => hf.apply_eq_apply_of_bounded
    ((isCompact_closedBall (0 : ℂ) M).isBounded.subset
      (by rintro _ ⟨z, rfl⟩; exact mem_closedBall_zero_iff.mpr (hb z))) z 0

/-- All periods of a nonconstant entire function lie on one real line. -/
theorem entire_periods_collinear {f : ℂ → ℂ} {α β : ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ f 0)
    (hα : Periodic f α) (hβ : Periodic f β) (hα0 : α ≠ 0) :
    (β / α).im = 0 := by
  by_contra hnot
  let g : ℂ → ℂ := fun w => f (α * w)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.const_mul α)
  have hg1 : Periodic g 1 := by
    intro w
    simpa only [g, mul_add, mul_one] using hα (α * w)
  have hgτ : Periodic g (β / α) := by
    intro w
    have he : α * (w + β / α) = α * w + β := by field_simp
    simpa only [g, he] using hβ (α * w)
  have hgc := entire_eq_const_of_period_one_of_nonreal_period hg hg1 hgτ hnot
  obtain ⟨z, hz⟩ := hne
  apply hz
  simpa [g, hα0, mul_div_cancel₀] using hgc (z / α)

/-- Additive periods of any function, as an additive subgroup. -/
def translationPeriods {Y : Type*} (f : ℂ → Y) : AddSubgroup ℂ where
  carrier := {α | Periodic f α}
  zero_mem' := periodic_with_period_zero f
  add_mem' := fun ha hb => ha.add_period hb
  neg_mem' := fun ha => ha.neg

@[simp] theorem mem_translationPeriods {Y : Type*} {f : ℂ → Y} {α : ℂ} :
    α ∈ translationPeriods f ↔ Periodic f α := Iff.rfl

/-- A discrete subgroup of periods of a nonconstant entire function is
cyclic. The only other discrete possibility in the plane would give two
real-linearly independent periods. -/
theorem discrete_period_subgroup_cyclic {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ f 0)
    (P : AddSubgroup ℂ) (hP : ∀ a ∈ P, Periodic f a)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ P, ‖z‖ < ε → z = 0) :
    ∃ τ : ℂ, P = AddSubgroup.zmultiples τ := by
  classical
  by_cases hnP : ∃ α ∈ P, α ≠ 0
  · obtain ⟨α, hαP, hα0⟩ := hnP
    let L : ℝ →+ ℂ :=
      { toFun := fun t => (t : ℂ) * α
        map_zero' := by simp
        map_add' := fun x y => by simp [add_mul] }
    let A : AddSubgroup ℝ := P.comap L
    have hmap : A.map L = P := by
      apply le_antisymm
      · rintro z ⟨t, ht, rfl⟩
        exact ht
      · intro z hz
        have him := entire_periods_collinear hf hne (hP α hαP) (hP z hz) hα0
        have he : ((z / α).re : ℂ) = z / α := by
          apply Complex.ext <;> simp [him]
        have heL : L ((z / α).re) = z := by
          change ((z / α).re : ℂ) * α = z
          rw [he, div_mul_cancel₀ _ hα0]
        exact ⟨(z / α).re, by change L _ ∈ P; rwa [heL], heL⟩
    have hnotdense : ¬ Dense (A : Set ℝ) := by
      intro hd
      obtain ⟨ε, hε, hisoε⟩ := hiso
      have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
      obtain ⟨t, htA, ht0, htε⟩ := hd.exists_between (div_pos hε hαpos)
      have hnorm : ‖L t‖ < ε := by
        simpa [L, norm_mul, Complex.norm_real, abs_of_pos ht0] using
          (lt_div_iff₀ hαpos).mp htε
      have he0 := hisoε (L t) htA hnorm
      have htne : L t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hα0
      exact htne he0
    obtain ⟨t, ht⟩ := A.isAddCyclic_iff_exists_zmultiples_eq.mp
      (A.dense_or_isCyclic.resolve_left hnotdense)
    refine ⟨L t, ?_⟩
    rw [← hmap, ← ht, AddMonoidHom.map_zmultiples]
  · push Not at hnP
    refine ⟨0, ?_⟩
    ext z
    simp only [AddSubgroup.mem_zmultiples_iff, smul_zero, exists_const]
    exact ⟨fun hz => (hnP z hz).symm, fun hz => hz ▸ P.zero_mem⟩

/-- A plane covering with a nonconstant entire coordinate has cyclic
translation periods. -/
theorem plane_cover_translationPeriods_cyclic
    {S : Type*} [TopologicalSpace S] {π : ℂ → S} (hcov : IsCoveringMap π)
    (p : S → ℂ) (hp : Differentiable ℂ (p ∘ π))
    (hne : ∃ z, p (π z) ≠ p (π 0)) :
    ∃ τ : ℂ, translationPeriods π = AddSubgroup.zmultiples τ := by
  apply discrete_period_subgroup_cyclic hp hne (translationPeriods π)
  · intro a ha
    exact ha.comp p
  · obtain ⟨U, hUo, hU0, hUinj⟩ := hcov.isLocalHomeomorph.isLocallyInjective 0
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo 0 hU0
    refine ⟨ε, hε, fun z hz hzε => ?_⟩
    exact hUinj (hεU (mem_ball_zero_iff.mpr hzε)) hU0 hz.eq

/-- The fibers of a plane cover with a nonconstant holomorphic coordinate
are exactly the translates of a cyclic additive subgroup. -/
theorem plane_cover_fibers_cyclic
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {π : ℂ → S} (hcov : IsCoveringMap π)
    (hπ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hπn : ∀ w : ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0)
    (p : S → ℂ) (hp : Differentiable ℂ (p ∘ π))
    (hne : ∃ z, p (π z) ≠ p (π 0)) :
    ∃ τ : ℂ, ∀ a b : ℂ, π a = π b ↔ ∃ n : ℤ, b = a + n * τ := by
  obtain ⟨τ, hτ⟩ := plane_cover_translationPeriods_cyclic hcov p hp hne
  refine ⟨τ, fun a b => ?_⟩
  rw [plane_cover_eq_iff_translation hcov hπ hπn]
  change b - a ∈ translationPeriods π ↔ _
  rw [hτ, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linear_combination hn.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linear_combination hn.symm⟩

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
