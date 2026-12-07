import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.Packing

/-!
For frequency in a fixed compact interval, phase-space packing and the
absolute integral bound control the whole unit population. All constants
are chosen before the frequency, windows, coefficients, and finite sets.
-/

namespace Submission.Obl.br3_gevrey_unit_population_moment

open Finset MeasureTheory Metric
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Packing at an arbitrary scale, with a fixed finite set of colours. -/
theorem colored_population_count_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (J : ℕ) (col : ι → Fin J) (V X : ι → Plane)
    {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → col i = col j →
      q ≤ ‖V i - V j‖ ∨ q ≤ ‖X i - X j‖)
    (hbound : ∀ i ∈ s, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R) :
    (s.card : ℝ) ≤ (J : ℝ) * (8 * (R / q) + 2) ^ 4 := by
  classical
  have hnorm (v w : Plane) :
      ‖q⁻¹ • v - q⁻¹ • w‖ = ‖v - w‖ / q := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq]
    ring
  have hc (c : Fin J) :
      ((s.filter (fun i => col i = c)).card : ℝ) ≤ (8 * (R / q) + 2) ^ 4 := by
    have hp := Submission.Obl.br3_restricted_root_packet_bounds.phase_space_count_le
      (s.filter (fun i => col i = c)) (fun i => q⁻¹ • V i) (fun i => q⁻¹ • X i)
      (fun i hi j hj hij => by
        rcases mem_filter.mp hi with ⟨his, hic⟩
        rcases mem_filter.mp hj with ⟨hjs, hjc⟩
        rcases hsep i his j hjs hij (hic.trans hjc.symm) with h | h
        · exact Or.inl (by rw [hnorm]; exact (one_le_div hq).mpr h)
        · exact Or.inr (by rw [hnorm]; exact (one_le_div hq).mpr h))
      0 0 (div_nonneg hR hq.le) (div_nonneg hR hq.le)
      (fun i hi => by
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq]
        exact (by simpa [div_eq_mul_inv, mul_comm] using
          (div_le_div_of_nonneg_right (hbound i (mem_filter.mp hi).1).1 hq.le)))
      (fun i hi => by
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq]
        exact (by simpa [div_eq_mul_inv, mul_comm] using
          (div_le_div_of_nonneg_right (hbound i (mem_filter.mp hi).1).2 hq.le)))
    convert hp using 1; ring
  have hcard : s.card = ∑ c : Fin J, (s.filter (fun i => col i = c)).card :=
    card_eq_sum_card_fiberwise (fun i _ => mem_univ (col i))
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ _c : Fin J, (8 * (R / q) + 2) ^ 4 := sum_le_sum (fun c _ => hc c)
    _ = _ := by simp

/-- Embed the time coordinate into the plane used by the packing library. -/
noncomputable def timePoint (t : ℝ) : Plane := WithLp.toLp 2 ![t, 0]

@[simp] theorem norm_timePoint (t : ℝ) : ‖timePoint t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [timePoint, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

@[simp] theorem norm_timePoint_sub (t u : ℝ) :
    ‖timePoint t - timePoint u‖ = |t - u| := by
  have heq : timePoint t - timePoint u = timePoint (t - u) := by
    ext j
    fin_cases j <;> simp [timePoint]
  rw [heq, norm_timePoint]

/-- A redundant fourth coordinate gives an elementary endpoint count. -/
theorem endpoint_population_count_le {m : ℕ} (c : Fin m → ℝ) (Y : Fin m → Plane)
    {q R : ℝ} (hq : 0 < q) (hR : 1 ≤ R)
    (hsep : ∀ i j, i ≠ j → q ≤ |c i - c j| ∨ q ≤ ‖Y i - Y j‖)
    (hbound : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1 ∧ ‖Y i‖ ≤ R) :
    (m : ℝ) ≤ (8 * (R / q) + 2) ^ 4 := by
  have hc := colored_population_count_le univ 1 (fun _ => (0 : Fin 1))
    (fun i => timePoint (c i)) Y hq (by linarith : 0 ≤ R)
    (fun i _ j _ hij _ => by simpa using hsep i j hij)
    (fun i _ => by
      have hi := hbound i
      exact ⟨by simpa [abs_of_nonneg hi.1.1] using hi.1.2.trans hR, hi.2⟩)
  simpa using hc


/-- The natural root scale is bounded below by the inverse frequency. -/
theorem natural_scale_bounds {lam ρ : ℝ} (hlam : 2 ≤ lam)
    (hρ : ρ = lam ^ (-(1 : ℝ) / 2)) :
    0 < ρ ∧ ρ ≤ 1 ∧ lam⁻¹ ≤ ρ ∧ ρ⁻¹ ≤ lam := by
  have hl0 : 0 < lam := by linarith
  have hl1 : 1 ≤ lam := by linarith
  have hp : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hl0 _
  have hlower : lam⁻¹ ≤ ρ := by
    rw [hρ, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
  refine ⟨hp, ?_, hlower, ?_⟩
  · rw [hρ]
    simpa using Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num : -(1 : ℝ) / 2 ≤ 0)
  · simpa using (inv_le_inv₀ hp (inv_pos.mpr hl0)).mpr hlower

/-- A nonempty unit population forces its density parameter to dominate
frequency, by testing the finest singleton velocity cap. -/
theorem density_ge_frequency {n : ℕ} (V : Fin n → Plane) (F : Finset (Fin n))
    {lam K : ℝ} (hlam : 0 < lam) (hF : F.Nonempty)
    (hcap : ∀ cap : Finset (Fin n), cap ⊆ F → ∀ b a : ℝ,
      0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
      (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧
        |(U (V i - z)) 1| ≤ lam ^ (-a)) →
      (cap.card : ℝ) ≤ K * lam ^ (-(a + b))) : lam ≤ K := by
  obtain ⟨i, hi⟩ := hF
  have hc := hcap {i} (singleton_subset_iff.mpr hi) (1 / 2) (1 / 2)
    (by norm_num) le_rfl le_rfl (LinearIsometry.id : Plane →ₗᵢ[ℝ] Plane) (V i)
    (by intro j hj; have : j = i := mem_singleton.mp hj; subst j; simp [Real.rpow_nonneg hlam.le])
  norm_num [Real.rpow_neg_one] at hc
  have : 1 ≤ K / lam := by simpa [div_eq_mul_inv] using hc
  simpa using (le_div_iff₀ hlam).mp this

/-- A compactly supported test times a bounded synthesis admits an absolute
integral bound. No phase regularity is needed for this compact-frequency step. -/
theorem norm_unit_pairing_le {n : ℕ} (F : Finset (Fin n))
    (u : Fin n → ℂ) (V : Fin n → Plane) (η : Fin n → Plane → ℂ)
    (θ : Plane → ℝ) (ξ : Fin n → Plane → ℝ) (ψ : Plane → ℂ)
    {R B ρ Λ : ℝ} (_hR : 0 ≤ R) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hρΛ : ρ⁻¹ ≤ Λ)
    (hu : ∀ i ∈ F, ‖u i‖ ≤ 1) (hη : ∀ i ∈ F, ∀ v, ‖η i v‖ ≤ R)
    (hψ : ∀ v, ‖ψ v‖ ≤ B) (hsupp : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) :
    ‖∫ v, Complex.exp (Complex.I * (θ v : ℂ)) * ψ v *
      (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
        Complex.exp (-(Complex.I * (ξ i v : ℂ))))‖ ≤
      ((F.card : ℝ) * Λ * R * B) * volume.real (Metric.closedBall (0 : Plane) R) := by
  let g : Plane → ℂ := fun v => Complex.exp (Complex.I * (θ v : ℂ)) * ψ v *
    (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
      Complex.exp (-(Complex.I * (ξ i v : ℂ))))
  have hΛ : 0 ≤ Λ := (inv_pos.mpr hρ).le.trans hρΛ
  have hnorm (v : Plane) : ‖g v‖ ≤ (F.card : ℝ) * Λ * R * B := by
    have hsum : ‖∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
        Complex.exp (-(Complex.I * (ξ i v : ℂ)))‖ ≤ (F.card : ℝ) * Λ * R := by
      calc
        _ ≤ ∑ i ∈ F, ‖u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
          Complex.exp (-(Complex.I * (ξ i v : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ F, Λ * R := by
          apply sum_le_sum
          intro i hi
          have he : ‖Complex.exp (-(Complex.I * (ξ i v : ℂ)))‖ = 1 := by
            rw [show -(Complex.I * (ξ i v : ℂ)) = Complex.I * ((-ξ i v : ℝ) : ℂ) by push_cast; ring]
            exact Complex.norm_exp_I_mul_ofReal _
          rw [norm_mul, norm_mul, norm_mul, he, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
          calc
            _ ≤ 1 * Λ * R := mul_le_mul
              (mul_le_mul (hu i hi) hρΛ (inv_nonneg.mpr hρ.le) zero_le_one)
              (hη i hi _) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        _ = _ := by simp [mul_assoc]
    dsimp [g]
    rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    calc
      _ ≤ B * ((F.card : ℝ) * Λ * R) :=
        mul_le_mul (hψ v) hsum (norm_nonneg _) hB
      _ = _ := by ring
  have hg : Integrable ((Metric.closedBall (0 : Plane) R).indicator
      (fun _ : Plane => (F.card : ℝ) * Λ * R * B)) volume :=
    (integrableOn_const (isCompact_closedBall (0 : Plane) R).measure_lt_top.ne).integrable_indicator
      isClosed_closedBall.measurableSet
  have hb := norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall (fun v => by
    by_cases hv : v ∈ Metric.closedBall (0 : Plane) R
    · simpa [Set.indicator_of_mem hv] using hnorm v
    · have hz : ψ v = 0 := by
        by_contra hz
        exact hv (by simpa using hsupp v hz)
      simp [g, hz, Set.indicator_of_notMem hv]))
  simpa [g, integral_indicator isClosed_closedBall.measurableSet,
    setIntegral_const, smul_eq_mul, mul_comm] using hb


/-- The frozen cap-count estimate absorbs every fixed bounded frequency
interval. The constant is uniform over all the phases and finite populations. -/
theorem bounded_frequency_unit_population (R Λ B : ℝ) (J : ℕ)
    (hR : 1 ≤ R) (hΛ : 2 ≤ Λ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam δ : ℝ, 2 ≤ lam → lam ≤ Λ → 0 ≤ δ →
    ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) →
    ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ) (col : Fin n → Fin J),
    (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) →
    (∀ i, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R ∧ ∀ v, ‖η i v‖ ≤ R) →
    ∀ (F : Finset (Fin n)) (u : Fin n → ℂ), (∀ i ∈ F, ‖u i‖ ≤ 1) →
    ∀ K : ℝ, 0 < K →
    (∀ cap : Finset (Fin n), cap ⊆ F → ∀ b a : ℝ,
      0 ≤ b → b ≤ a → a ≤ 1 / 2 → ∀ (U : Plane →ₗᵢ[ℝ] Plane) (z : Plane),
      (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧
        |(U (V i - z)) 1| ≤ lam ^ (-a)) →
      (cap.card : ℝ) ≤ K * lam ^ (-(a + b))) →
    ∀ (m : ℕ) (c : Fin m → ℝ) (Y : Fin m → Plane) (ψ : Fin m → Plane → ℂ),
    (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖Y i - Y j‖) →
    (∀ i, c i ∈ Set.Icc (0 : ℝ) 1 ∧ ‖Y i‖ ≤ R ∧
      (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ v, ‖ψ i v‖ ≤ B) →
    ∀ (θ : Fin m → Plane → ℝ) (ξ : Fin n → Plane → ℝ),
    (∑ j, ‖∫ v, Complex.exp (Complex.I * (θ j v : ℂ)) * ψ j v *
      (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
        Complex.exp (-(Complex.I * (ξ i v : ℂ))))‖ ^ 3) ≤
      C * lam ^ δ * F.card * Real.sqrt K := by
  let Q : ℝ := (8 * (R * Λ) + 2) ^ 4
  let Nmax : ℝ := (J : ℝ) * Q
  let D : ℝ := Λ * R * B * volume.real (Metric.closedBall (0 : Plane) R)
  let C : ℝ := Q * D ^ 3 * Nmax ^ 2 + 1
  have hR0 : 0 ≤ R := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hQ : 0 ≤ Q := by positivity
  have hNmax : 0 ≤ Nmax := mul_nonneg (Nat.cast_nonneg _) hQ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro lam δ hlam hlamΛ hδ ρ hρ n V X η col hsep hbound F u hu K hK hcap
    m c Y ψ hsepY hboundY θ ξ
  have hl0 : 0 < lam := by linarith
  obtain ⟨hρ0, hρ1, hlamrho, hrholam⟩ := natural_scale_bounds hlam hρ
  have hRratio : R / lam⁻¹ ≤ R * Λ := by
    simpa [div_inv_eq_mul] using mul_le_mul_of_nonneg_left hlamΛ hR0
  have hFcard : (F.card : ℝ) ≤ Nmax := by
    have hc := colored_population_count_le F J col V X (inv_pos.mpr hl0) hR0
      (fun i _ j _ hij hcol => by
        rcases hsep i j hij hcol with h | h
        · exact Or.inl (hlamrho.trans h)
        · exact Or.inr (hlamrho.trans h))
      (fun i _ => ⟨(hbound i).1, (hbound i).2.1⟩)
    exact hc.trans (by dsimp [Nmax, Q]; gcongr)
  have hm : (m : ℝ) ≤ Q := by
    have hc := endpoint_population_count_le c Y (inv_pos.mpr hl0) hR hsepY
      (fun i => ⟨(hboundY i).1, (hboundY i).2.1⟩)
    exact hc.trans (by dsimp [Q]; gcongr)
  have hpair (j : Fin m) :
      ‖∫ v, Complex.exp (Complex.I * (θ j v : ℂ)) * ψ j v *
        (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
          Complex.exp (-(Complex.I * (ξ i v : ℂ))))‖ ≤ D * F.card := by
    have hh := norm_unit_pairing_le F u V η (θ j) ξ (ψ j) hR0 hB hρ0
      (hrholam.trans hlamΛ) hu (fun i _ => (hbound i).2.2)
      (hboundY j).2.2.2 (hboundY j).2.2.1
    convert hh using 1 <;> (dsimp [D]; ring)
  have hsum : (∑ j, ‖∫ v, Complex.exp (Complex.I * (θ j v : ℂ)) * ψ j v *
      (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
        Complex.exp (-(Complex.I * (ξ i v : ℂ))))‖ ^ 3) ≤ C * F.card := by
    calc
      _ ≤ ∑ _j : Fin m, (D * F.card) ^ 3 := by
        apply sum_le_sum
        intro j _
        gcongr
        exact hpair j
      _ = (m : ℝ) * (D * F.card) ^ 3 := by simp
      _ ≤ Q * (D * F.card) ^ 3 := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = Q * D ^ 3 * ((F.card : ℝ) ^ 2 * F.card) := by ring
      _ ≤ Q * D ^ 3 * (Nmax ^ 2 * F.card) := by gcongr
      _ ≤ C * F.card := by
        have hFc : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
        dsimp [C]
        nlinarith
  by_cases hF : F.Nonempty
  · have hK1 : 1 ≤ K := by linarith [density_ge_frequency V F hl0 hF hcap]
    have hsK : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hK1
    have hlamdelta : 1 ≤ lam ^ δ := Real.one_le_rpow (by linarith) hδ
    apply hsum.trans
    calc
      C * F.card ≤ C * F.card * (lam ^ δ * Real.sqrt K) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hlamdelta hsK)
      _ = _ := by ring
  · have hF0 : F = ∅ := not_nonempty_iff_eq_empty.mp hF
    simp [hF0]

end Submission.Obl.br3_gevrey_unit_population_moment
