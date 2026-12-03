import Submission.Obl.br3_asymmetric_energy_small_sum.Iteration
import Submission.Obl.br3_asymmetric_energy_small_sum.Threshold

namespace Submission.Obl.br3_asymmetric_energy_small_sum

/-- Absorb the finitely many growth and pullback losses after fixing the requested
ambient power. Only the first set's original integer bound is needed. -/
theorem ambient_extraction_of_lift (hLift : DyadicLift) (τ : ℝ) (hτ : 0 < τ) :
    ∃ e D : ℝ, 0 < e ∧ 2 ≤ D ∧ ∀ L : ℝ, D ≤ L →
      ∀ X B : Finset ℤ, X.Nonempty → B.Nonempty →
      (∀ x ∈ X, |(x : ℝ)| ≤ L) →
      L ^ (-e) * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) →
      ∃ A C : Finset ℤ, A ⊆ X ∧ C ⊆ B ∧ A.Nonempty ∧ C.Nonempty ∧
        L ^ (-τ) * X.card ≤ (A.card : ℝ) ∧
        L ^ (-τ) * B.card ≤ (C.card : ℝ) ∧
        (((A.product C).image (fun p => p.1+p.2)).card : ℝ) ≤ L ^ τ * A.card := by
  let δ := min (τ/20) (1/20 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδτ : δ ≤ τ/20 := min_le_left _ _
  have hδsmall : δ ≤ 1/20 := min_le_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (8/δ)
  let p : ℕ := 20 ^ n
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : 1 ≤ p := hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  let e := δ / (1024 * ((n : ℝ)+1) * p)
  have he : 0 < e := by dsimp [e]; positivity
  have heprod : e * ((n : ℝ)+1) * p = δ/1024 := by
    dsimp [e]
    field_simp
  have hep : e * p ≤ δ/1024 := by
    have hpos : 0 ≤ e*(p : ℝ)*(n : ℝ) := by positivity
    nlinarith
  have he3p : e * (3*p : ℕ) ≤ δ/2 := by push_cast; nlinarith
  have heRet : e * (16*p*(n+1) : ℕ) ≤ τ := by push_cast; nlinarith
  have heSum : e * (256*p : ℕ) + δ*9 ≤ τ := by push_cast; nlinarith
  have hnexp : (2 : ℝ) < δ/2*n := by
    have hh := (div_lt_iff₀ hδ).mp hn
    nlinarith
  obtain ⟨D, hD, hthreshold⟩ := dyadic_threshold e he
  refine ⟨e, D, he, hD, ?_⟩
  intro L hL X B hX hB hXL hE
  have hL2 : 2 ≤ L := hD.trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLgt : 1 < L := by linarith
  obtain ⟨hq4, l, hl0, hlbig, hlq⟩ := hthreshold L hL
  let q := L ^ e
  let G := L ^ δ
  let H := q ^ p
  have hq : 2 ≤ q := by dsimp [q]; linarith
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hG : 0 < G := by dsimp [G]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hnat (a : ℝ) (m : ℕ) : (L ^ a) ^ m = L ^ (a*(m : ℝ)) :=
    (Real.rpow_mul_natCast hL0.le a m).symm
  have h4H : 4*H ≤ L ^ (δ/2) := by
    calc
      _ ≤ q^2 * q^p := by
        dsimp [H]
        have hc : (4 : ℝ) ≤ q^2 := by nlinarith
        gcongr
      _ = q^(2+p) := (pow_add _ _ _).symm
      _ ≤ q^(3*p) := pow_le_pow_right₀ hq1 (by omega)
      _ = L ^ (e*(3*p : ℕ)) := hnat e (3*p)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 he3p
  have hXbound : H * X.card ≤ L ^ (2 : ℕ) := by
    calc
      _ ≤ H*(4*L) := mul_le_mul_of_nonneg_left (integer_card_bound X hL1 hXL) hH.le
      _ = (4*H)*L := by ring
      _ ≤ L^(δ/2)*L := by gcongr
      _ = L^(δ/2+1) := by rw [Real.rpow_add hL0, Real.rpow_one]
      _ ≤ L^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = _ := Real.rpow_natCast L 2
  have hdyad : q^(20^n)*(X.card : ℝ) < (2 : ℝ)^l := hXbound.trans_lt hlbig
  have hgg : L^(δ/2) ≤ G/(4*H) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*H)).mpr
    calc
      _ ≤ L^(δ/2)*L^(δ/2) := by gcongr
      _ = G := by dsimp [G]; rw [← Real.rpow_add hL0]; congr 1; ring
  have hlarge : L^(2 : ℕ) < (G/(4*H))^n := by
    calc
      _ < L^(δ/2*n) := by
        convert Real.rpow_lt_rpow_of_exponent_lt hLgt hnexp using 1 <;> norm_num
      _ = (L^(δ/2))^n := (hnat (δ/2) n).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hgg n
  have hgrowth : q^(20^n)*(X.card : ℝ) <
      (G/(4*q^(20^n)))^n := hXbound.trans_lt hlarge
  have hEin : (X.card : ℝ)*(B.card : ℝ)^2 ≤ q*(X.addEnergy B : ℝ) := by
    rw [Real.rpow_neg hL0.le] at hE
    change q⁻¹ * X.card * (B.card : ℝ)^2 ≤ (X.addEnergy B : ℝ) at hE
    have hh := mul_le_mul_of_nonneg_left hE hq0.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul] using hh
  obtain ⟨A, C, hAX, hCB, hA, hC, hXA, hBC, hsum⟩ :=
    finite_iteration hLift X B hX hB hq hG l hl0 hlq n hdyad hgrowth hEin
  have hretention : (q^(16*20^n))^(n+1) ≤ L^τ := by
    rw [← pow_mul]
    change (L^e)^(16*p*(n+1)) ≤ L^τ
    rw [hnat]
    exact Real.rpow_le_rpow_of_exponent_le hL1 heRet
  have hsumcost : q^(256*20^n)*G^9 ≤ L^τ := by
    change (L^e)^(256*p)*(L^δ)^9 ≤ L^τ
    rw [hnat, hnat, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 heSum
  have hcancel : L^(-τ)*L^τ = 1 := by
    rw [← Real.rpow_add hL0, neg_add_cancel, Real.rpow_zero]
  refine ⟨A, C, hAX, hCB, hA, hC, ?_, ?_, ?_⟩
  · calc
      _ ≤ L^(-τ)*((q^(16*20^n))^(n+1)*A.card) := by gcongr
      _ ≤ L^(-τ)*(L^τ*A.card) := by gcongr
      _ = _ := by rw [← mul_assoc, hcancel, one_mul]
  · calc
      _ ≤ L^(-τ)*((q^(16*20^n))^(n+1)*C.card) := by gcongr
      _ ≤ L^(-τ)*(L^τ*C.card) := by gcongr
      _ = _ := by rw [← mul_assoc, hcancel, one_mul]
  · exact hsum.trans (mul_le_mul_of_nonneg_right hsumcost (by positivity))

end Submission.Obl.br3_asymmetric_energy_small_sum
