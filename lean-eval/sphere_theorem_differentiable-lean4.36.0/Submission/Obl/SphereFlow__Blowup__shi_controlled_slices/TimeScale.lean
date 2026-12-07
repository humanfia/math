import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Evolution
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Bernstein

open Set

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

/-- Scalar parabolic normalization of a squared curvature derivative norm. -/
noncomputable def scaledNorm {M : Type*} (u : ℕ → ℝ → M → ℝ) (a b : ℝ) (j : ℕ) (t : ℝ) (x : M) : ℝ :=
  u j (a + t / b) x / b ^ (j + 2)

/-- Normalizing time and the norm squares preserves the three Bernstein inequalities. -/
theorem parabolic_triple_of_short_interval {M : Type*} [TopologicalSpace M]
    (u : ℕ → ℝ → M → ℝ) (a b C K : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcont : ∀ j, ContinuousOn (fun p : ℝ × M => u j p.1 p.2) (Icc a (a + 1 / b) ×ˢ univ))
    (hn : ∀ j, ∀ t ∈ Icc a (a + 1 / b), ∀ x, 0 ≤ u j t x)
    (hbound : ∀ t ∈ Icc a (a + 1 / b), ∀ x, u 0 t x ≤ (K * b) ^ 2)
    (hevol : ∀ t ∈ Ioo a (a + 1 / b), ∀ x, NormEvolutionAt u C t x) :
    ParabolicTriple (fun j : Fin 3 => scaledNorm u a b j.val) C K := by
  have hmap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + t / b ∈ Icc a (a + 1 / b) := by
    constructor
    · exact le_add_of_nonneg_right (div_nonneg ht.1 hb.le)
    · gcongr
      exact ht.2
  have hmap' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : a + t / b ∈ Ioo a (a + 1 / b) := by
    constructor
    · exact lt_add_of_pos_right a (div_pos ht.1 hb)
    · have hh := (div_lt_div_iff_of_pos_right hb).mpr ht.2
      linarith
  refine
    { continuous := ?_
      nonneg := ?_
      bounded_zero := ?_
      evolution := ?_ }
  · intro j
    exact ((hcont j.val).comp (by fun_prop : ContinuousOn
        (fun p : ℝ × M => (a + p.1 / b, p.2)) (Icc (0 : ℝ) 1 ×ˢ univ))
      (fun p hp => ⟨hmap hp.1, hp.2⟩)).div_const _
  · intro j t ht x
    exact div_nonneg (hn j.val _ (hmap ht) x) (pow_nonneg hb.le _)
  · intro t ht x
    change u 0 (a + t / b) x / b ^ 2 ≤ K ^ 2
    apply (div_le_iff₀ (pow_pos hb 2)).mpr
    calc u 0 (a + t / b) x ≤ (K * b) ^ 2 := hbound _ (hmap ht) x
      _ = K ^ 2 * b ^ 2 := by ring
  · intro t ht x
    let r := a + t / b
    have hr : r ∈ Ioo a (a + 1 / b) := hmap' ht
    have hr' : r ∈ Icc a (a + 1 / b) := ⟨hr.1.le, hr.2.le⟩
    obtain ⟨d, l, hd, hl, he0, he1, he2⟩ := hevol r hr x
    have hu1 := hn 1 r hr' x
    have hu2 := hn 2 r hr' x
    have hroot : Real.sqrt (u 0 r x) ≤ K * b := by
      have hh := Real.sqrt_le_sqrt (hbound r hr' x)
      rwa [Real.sqrt_sq (mul_nonneg hK hb.le)] at hh
    have he0' : d 0 - l 0 ≤ -2 * u 1 r x + C * (K * b) ^ 3 :=
      he0.trans (by gcongr)
    have he1' : d 1 - l 1 ≤ -2 * u 2 r x + C * (K * b) * u 1 r x :=
      he1.trans (by gcongr)
    have he2' : d 2 - l 2 ≤ C * (K * b) * u 2 r x + C * u 1 r x * Real.sqrt (u 2 r x) :=
      he2.trans (by gcongr)
    refine ⟨fun j : Fin 3 => d j.val / b ^ (j.val + 3),
      fun j : Fin 3 => l j.val / b ^ (j.val + 3), ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      convert ((hd j.val).comp t (((hasDerivAt_id t).div_const b).const_add a)).div_const
        (b ^ (j.val + 2)) using 1
      · rfl
      · simp only [id_eq, pow_add]
        field_simp <;> ring
    · intro α β γ hmax
      have hL := hl (α / b ^ 2) (β / b ^ 3) (γ / b ^ 4) (fun y => by
        have hh := hmax y
        change α * (u 0 r y / b ^ 2) + β * (u 1 r y / b ^ 3) + γ * (u 2 r y / b ^ 4) ≤
          α * (u 0 r x / b ^ 2) + β * (u 1 r x / b ^ 3) + γ * (u 2 r x / b ^ 4) at hh
        convert hh using 1 <;> ring)
      have hh := div_nonpos_of_nonpos_of_nonneg hL hb.le
      change α * (l 0 / b ^ 3) + β * (l 1 / b ^ 4) + γ * (l 2 / b ^ 5) ≤ 0
      convert hh using 1 <;> field_simp [hb.ne'] <;> ring
    · have hh := div_le_div_of_nonneg_right he0' (pow_nonneg hb.le 3)
      change d 0 / b ^ 3 - l 0 / b ^ 3 ≤ -2 * (u 1 r x / b ^ 3) + C * K ^ 3
      convert hh using 1 <;> field_simp [hb.ne'] <;> ring
    · have hh := div_le_div_of_nonneg_right he1' (pow_nonneg hb.le 4)
      change d 1 / b ^ 4 - l 1 / b ^ 4 ≤ -2 * (u 2 r x / b ^ 4) + C * K * (u 1 r x / b ^ 3)
      convert hh using 1 <;> field_simp [hb.ne'] <;> ring
    · have hroot2 : Real.sqrt (u 2 r x / b ^ 4) = Real.sqrt (u 2 r x) / b ^ 2 := by
        rw [Real.sqrt_div hu2, show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg b)]
      have hh := div_le_div_of_nonneg_right he2' (pow_nonneg hb.le 5)
      change d 2 / b ^ 5 - l 2 / b ^ 5 ≤ C * K * (u 2 r x / b ^ 4) +
        C * (u 1 r x / b ^ 3) * Real.sqrt (u 2 r x / b ^ 4)
      rw [hroot2]
      convert hh using 1 <;> field_simp [hb.ne'] <;> ring

/-- A reciprocal-length interval with curvature scale `b` controls the second norm by `b⁴`. -/
theorem short_interval_second_bound (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {M : Type*} [TopologicalSpace M] [CompactSpace M]
      (u : ℕ → ℝ → M → ℝ) (a b : ℝ), 0 < b →
      (∀ j, ContinuousOn (fun p : ℝ × M => u j p.1 p.2) (Icc a (a + 1 / b) ×ˢ univ)) →
      (∀ j, ∀ t ∈ Icc a (a + 1 / b), ∀ x, 0 ≤ u j t x) →
      (∀ t ∈ Icc a (a + 1 / b), ∀ x, u 0 t x ≤ (K * b) ^ 2) →
      (∀ t ∈ Ioo a (a + 1 / b), ∀ x, NormEvolutionAt u C t x) →
      ∀ x, u 2 (a + 1 / b) x ≤ L * b ^ 4 := by
  obtain ⟨L, hL, hbern⟩ := bernstein_second C K hC hK
  refine ⟨L, hL, ?_⟩
  intro M _ _ u a b hb hcont hn hbound hevol x
  have htriple := parabolic_triple_of_short_interval u a b C K hb hC hK hcont hn hbound hevol
  have hh := hbern _ htriple x
  change u 2 (a + 1 / b) x / b ^ 4 ≤ L at hh
  exact (div_le_iff₀ (pow_pos hb 4)).mp hh

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
