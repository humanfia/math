import Submission.Obl.k4_finite_affine_candidate_return.StripGeometry
import Submission.Obl.k4_finite_affine_candidate_return.StripNumerics

namespace Submission.Obl.k4_finite_affine_candidate_return

open scoped RealInnerProductSpace

noncomputable section

/-- A bounded native strip returns to the actual original child frame. The
coefficient exponent is fixed by the stage and source guard before epsilon. -/
theorem native_strip_original_frame {Ω : Type*}
    (velocity : Ω → Plane) (sb : Ω → Fin 6 → ℝ) (S : Set Ω)
    {n M : ℕ} {N SN SK J ρ ε aU L R s v η ℓ q₀ q₁ : ℝ}
    (hn : 2 ≤ n) (hN : 2 ≤ N) (hSN : 2 ≤ SN)
    (hSNguard : SN ≤ N ^ M) (hSNsource : SN = N ^ (aU * L))
    (hSK : 1 ≤ SK) (hSKupper : SK ≤ SN ^ (ρ / (1000000 * ((n : ℝ) + 1))))
    (hJ : 1 ≤ J) (hJupper : J ≤ N ^ (ε / 1000000))
    (hρ : 0 < ρ) (hρupper : ρ ≤ 1 / 4) (hε : 0 < ε)
    (hlarge : 100 ≤ N ^ (ε / 1000000))
    (haU : 0 < aU) (hL : 0 < L)
    (hR : 1 < R) (hRn : R ≤ n) (hv : R⁻¹ ≤ v)
    (hη : η ≤ ρ / (4 * R))
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq₁upper : q₁ ≤ 1)
    (D Q : Frame) (hD : D.det ≠ 0) (hQ : Q.det ≠ 0)
    (u₀ u₁ : Plane)
    (hq₀guard : |q₀⁻¹| ≤ N ^ M)
    (hDguard : (∑ i : Fin 2, ∑ j : Fin 2, |D i j|) ≤ N ^ M)
    (hQguard : (∑ i : Fin 2, ∑ j : Fin 2, |Q⁻¹ i j|) ≤ N ^ M)
    (hu₀guard : ‖u₀‖ ≤ N ^ M) (hu₁guard : ‖u₁‖ ≤ N ^ M)
    (hdet : SN ^ (-ℓ * s) / SK ≤ |((q₀ / q₁) • (D⁻¹ * Q)).det|)
    (hsb₃ : ∀ p, sb p 3 = (q₀ • Matrix.toEuclideanLin D⁻¹ (velocity p - u₀)) 0)
    (hsb₄ : ∀ p, sb p 4 = (q₀ • Matrix.toEuclideanLin D⁻¹ (velocity p - u₀)) 1)
    (hmajor : ∀ p ∈ S, |sb p 3| ≤ J)
    (z : Fin 2 → ℝ) (hz : ∀ e, |z e| ≤ SN ^ R)
    (hstrip : ∀ p ∈ S, |sb p 4 - z 0 - z 1 * sb p 3| ≤
      SN ^ η * SN ^ (-ℓ * s - v)) :
    ∃ (a : Fin 2 → ℝ) (β : ℝ),
      (∑ e, (a e) ^ 2) = 1 ∧ |β| ≤ N ^ ((n + 3) * M + 2) ∧
      ∀ p ∈ S,
        |(∑ e, a e * q₁ * (Matrix.toEuclideanLin Q⁻¹ (velocity p - u₁)) e) - β| ≤
          N ^ (ρ * (aU * v / 4) * L + ε) * N ^ (-(aU * v / 4) * L) := by
  have hN₁ : 1 ≤ N := by linarith
  have hN₀ : 0 < N := by linarith
  have hSN₁ : 1 ≤ SN := by linarith
  have hSN₀ : 0 < SN := by linarith
  obtain ⟨hv₀, hηv, hsmall⟩ := native_strip_small_exponents hn hR hRn hρ hρupper hv hη
  have hK : SK ≤ SN ^ (v / 100) := hSKupper.trans
    (Real.rpow_le_rpow_of_exponent_le hSN₁ hsmall)
  have hJ' : J ≤ N ^ ε := hJupper.trans
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith))
  let a := N ^ (ε / 2) * SN ^ (-v / 3)
  have ha : 0 < a := by dsimp [a]; positivity
  have harea := native_strip_area_power hN₁ hSN₁ (show 0 < SK by linarith)
    hv₀.le hηv hJ' hK hdet
  obtain ⟨normal, β, hnormal, hβ, hfit⟩ := native_velocity_strip velocity S
    q₀ q₁ hq₀.ne' hq₁.ne' D Q hD hQ u₀ u₁
    (show 0 < J by linarith) (by positivity) ha (z 0) (z 1) harea
    (fun p hp => by rw [← hsb₃]; exact hmajor p hp)
    (fun p hp => by rw [← hsb₃, ← hsb₄]; exact hstrip p hp)
  refine ⟨normal.ofLp, β, ?_, ?_, ?_⟩
  · calc
      _ = ‖normal‖ ^ 2 := by
        simpa only [Fin.sum_univ_two] using
          (Submission.Lib.K4XInterface.norm_sq_fin2 normal).symm
      _ = 1 := by rw [hnormal]; norm_num
  · have hNM : 1 ≤ N ^ M := one_le_pow₀ hN₁
    have hZR : 1 ≤ SN ^ R := Real.one_le_rpow hSN₁ (by linarith)
    have hcenter := native_strip_center_bound q₀ q₁ D Q u₀ u₁ (z 0) (N ^ M) (SN ^ R)
      hNM hZR (by rwa [abs_of_pos hq₁]) hq₀guard hDguard hQguard
      hu₀guard hu₁guard (hz 0)
    have hZ : SN ^ R ≤ (N ^ M) ^ n := by
      calc
        _ ≤ SN ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hSN₁ hRn
        _ = SN ^ n := Real.rpow_natCast _ _
        _ ≤ (N ^ M) ^ n := pow_le_pow_left₀ hSN₀.le hSNguard n
    have hpow : (N ^ M) ^ 3 * (N ^ M) ^ n = N ^ ((n + 3) * M) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      ring
    have hthree : (3 : ℝ) ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 2)]
    calc
      |β| ≤ 3 * (N ^ M) ^ 3 * SN ^ R := hβ.trans hcenter
      _ ≤ 3 * (N ^ M) ^ 3 * (N ^ M) ^ n := by gcongr
      _ = 3 * N ^ ((n + 3) * M) := by rw [mul_assoc, hpow]
      _ ≤ N ^ 2 * N ^ ((n + 3) * M) :=
        mul_le_mul_of_nonneg_right hthree (by positivity)
      _ = _ := by rw [mul_comm, ← pow_add]
  · intro p hp
    have hlarge' : 2 ≤ N ^ (ε / 2) := by
      have hle : N ^ (ε / 1000000) ≤ N ^ (ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
      linarith
    have hwidth := native_strip_width_power hN₁ hSN₁ hv₀.le hlarge'
    have hscale : SN ^ (-v / 4) = N ^ (-(aU * v / 4) * L) := by
      rw [hSNsource, ← Real.rpow_mul hN₀.le]
      congr 1
      ring
    have hloss : N ^ ε ≤ N ^ (ρ * (aU * v / 4) * L + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (by
        have : 0 ≤ ρ * (aU * v / 4) * L := by positivity
        linarith)
    have hid : inner ℝ (q₁ • Matrix.toEuclideanLin Q⁻¹ (velocity p - u₁)) normal =
        ∑ e : Fin 2, normal e * q₁ * (Matrix.toEuclideanLin Q⁻¹ (velocity p - u₁)) e := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    change |(∑ e : Fin 2, normal e * q₁ *
      (Matrix.toEuclideanLin Q⁻¹ (velocity p - u₁)) e) - β| ≤ _
    rw [← hid]
    exact (hfit p hp).trans (hwidth.trans (by rw [hscale]; gcongr))

end

end Submission.Obl.k4_finite_affine_candidate_return
