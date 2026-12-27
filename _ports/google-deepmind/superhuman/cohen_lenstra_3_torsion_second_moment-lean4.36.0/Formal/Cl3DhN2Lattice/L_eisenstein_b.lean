/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_eisenstein_inv
import Formal.Cl3DhN2Lattice.L_euler_maclaurin
import Formal.Cl3DhN2Lattice.L_zeta_moebius
import Formal.Cl3DhN2Lattice.L_1d_ibp_fourier
import Formal.Cl3DhN2Lattice.L_eisenstein_a
import Formal.Cl3DhN2Lattice.L_eisenstein_phi_deriv
import Formal.Cl3DhN2Lattice.L_eisenstein_polar

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma psi_zero_eq_zero : psi 0 = 0 := by
  have htsupp := psi_integral_eq.2.1.1
  by_contra hne
  have hmem : (0 : ℝ) ∈ tsupport psi := subset_tsupport psi (Function.mem_support.mpr hne)
  have hIcc := htsupp hmem
  linarith [hIcc.1]

private lemma moebius_sum_divisors {g : ℕ} (hg : 1 ≤ g) :
    (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ)) = if g = 1 then 1 else 0 := by
  have hg0 : g ≠ 0 := by omega
  have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) g =
      (1 : ArithmeticFunction ℤ) g := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have h2 : (∑ x ∈ g.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
      ∑ d ∈ g.divisors, ArithmeticFunction.moebius d := by
    rw [← Nat.sum_divisorsAntidiagonal (f := fun d _ => ArithmeticFunction.moebius d)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := by
      intro h0
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [h0, mul_zero] at hmul
      exact hg0 hmul.symm
    simp [ArithmeticFunction.zeta_apply, hx2]
  rw [h2] at h1
  exact_mod_cast h1

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma coprime_indicator_eq_moebius_sum {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) (n : ℤ) :
    (if Nat.Coprime m n.natAbs then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 M,
        if d ∣ m ∧ (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg1 : 1 ≤ Nat.gcd m n.natAbs := Nat.gcd_pos_of_pos_left n.natAbs (by omega)
  have hg0 : Nat.gcd m n.natAbs ≠ 0 := by omega
  have hcop : (if Nat.Coprime m n.natAbs then (1 : ℝ) else 0) =
      if Nat.gcd m n.natAbs = 1 then 1 else 0 := rfl
  rw [hcop, ← moebius_sum_divisors hg1, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Int.ofNat_dvd_left,
    Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hdm, hdn⟩, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), le_trans (Nat.le_of_dvd (by omega) hdm) hmM⟩,
      hdm, hdn⟩
  · rintro ⟨_, hdm, hdn⟩
    exact ⟨⟨hdm, hdn⟩, hg0⟩

private lemma eisenstein_moebius_decomp {T : ℝ} (hT : 4 ≤ T) {z : UpperHalfPlane}
    (hz : z ∈ fundDom) :
    let M₀ := Real.sqrt (2 * T / z.im)
    eisenstein T z =
      ∑ d ∈ Finset.Icc 1 (Nat.floor M₀),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))),
            ∑' n' : ℤ,
              T⁻¹ * psi ((T * z.im) /
                ((d : ℝ) ^ 2 * (((m' : ℝ) * z.re + (n' : ℝ)) ^ 2 + (m' : ℝ) ^ 2 * z.im ^ 2))) := by
  intro M₀
  have hTpos : 0 < T := by linarith
  have hM₀_nonneg : 0 ≤ M₀ := Real.sqrt_nonneg _
  have heis_a := eisenstein_eq_zero_of_ge hT hz
  set F : ℕ → ℤ → ℝ := fun m n => psiT T (z.im / ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2)
  set N₀ : ℕ := Nat.floor M₀
  have hstep1 : eisenstein T z =
      ∑ m ∈ Finset.Icc 1 N₀, ∑' n : ℤ, if Nat.Coprime m n.natAbs then F m n else 0 := by
    unfold eisenstein
    rw [heis_a.2.1, zero_add]
    rw [tsum_eq_sum (s := Finset.Icc 1 N₀)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [if_pos (Finset.mem_Icc.mp hm).1]
    · intro m hm
      by_cases hm1 : 1 ≤ m
      · rw [if_pos hm1]
        have hmgt : N₀ < m := by
          by_contra hle
          exact hm (Finset.mem_Icc.mpr ⟨hm1, not_lt.mp hle⟩)
        have hm_lt : M₀ < (m : ℝ) := (Nat.floor_lt hM₀_nonneg).mp hmgt
        have hzero : (fun n : ℤ => if Nat.Coprime m n.natAbs then F m n else 0) = fun _ => 0 := by
          ext n
          by_cases hcop : Nat.Coprime m n.natAbs
          · rw [if_pos hcop]
            by_contra hne
            linarith [heis_a.2.2 m n hm1 hcop hne]
          · rw [if_neg hcop]
        rw [hzero, tsum_zero]
      · rw [if_neg hm1]
  have hfin_all := (eisenstein_sl2_invariant T hTpos z).1.1
  have hstep2 : ∀ m ∈ Finset.Icc 1 N₀,
      (∑' n : ℤ, if Nat.Coprime m n.natAbs then F m n else 0) =
        ∑ d ∈ Finset.Icc 1 N₀,
          (if d ∣ m then (ArithmeticFunction.moebius d : ℝ) *
            ∑' n : ℤ, (if (d : ℤ) ∣ n then F m n else 0) else 0) := by
    intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hinj : Function.Injective (fun n : ℤ => ((m : ℤ), n)) := fun _ _ h => (Prod.mk.inj h).2
    have hfin_m : Set.Finite {n : ℤ | F m n ≠ 0} := by
      refine (hfin_all.preimage hinj.injOn).subset ?_
      intro n hn
      simpa [F] using hn
    set B := hfin_m.toFinset
    have hB : ∀ n : ℤ, n ∉ B → F m n = 0 := by
      intro n hn
      by_contra hne
      exact hn (hfin_m.mem_toFinset.mpr hne)
    rw [tsum_eq_sum (s := B) (fun n hn => by simp [hB n hn])]
    have hrewrite : ∀ n ∈ B,
        (if Nat.Coprime m n.natAbs then F m n else 0) =
          ∑ d ∈ Finset.Icc 1 N₀,
            if d ∣ m ∧ (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℝ) * F m n else 0 := by
      intro n _
      have hcop := coprime_indicator_eq_moebius_sum hm1 hmN n
      have := congrArg (fun r : ℝ => r * F m n) hcop
      simpa [Finset.sum_mul] using this
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hdm : d ∣ m
    · rw [if_pos hdm]
      have hts : (∑' n : ℤ, if (d : ℤ) ∣ n then F m n else 0) =
          ∑ n ∈ B, if (d : ℤ) ∣ n then F m n else 0 :=
        tsum_eq_sum (s := B) (fun n hn => by simp [hB n hn])
      rw [hts, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hdn : (d : ℤ) ∣ n <;> simp [hdm, hdn]
    · rw [if_neg hdm]
      simp [hdm]
  rw [hstep1, Finset.sum_congr rfl hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
  have hd_pos : 0 < (d : ℝ) := by positivity
  rw [← Finset.sum_filter]
  have hbij : (∑ m ∈ (Finset.Icc 1 N₀).filter (fun m => d ∣ m),
        (ArithmeticFunction.moebius d : ℝ) * ∑' n : ℤ, (if (d : ℤ) ∣ n then F m n else 0)) =
      ∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑' n : ℤ, (if (d : ℤ) ∣ n then F (d * m') n else 0) := by
    symm
    refine Finset.sum_nbij (fun m' => d * m') ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m' hm'
      obtain ⟨hm'1, hm'u⟩ := Finset.mem_Icc.mp hm'
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hm'_le : (m' : ℝ) ≤ M₀ / (d : ℝ) :=
        (Nat.le_floor_iff (div_nonneg hM₀_nonneg hd_pos.le)).mp hm'u
      have hdm_le : ((d * m' : ℕ) : ℝ) ≤ M₀ := by
        push_cast
        exact (le_div_iff₀' hd_pos).mp hm'_le
      exact ⟨⟨Nat.mul_pos (by omega) (by omega), (Nat.le_floor_iff hM₀_nonneg).mpr hdm_le⟩,
        dvd_mul_right d m'⟩
    · intro m₁ _ m₂ _ hmul
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨⟨hm1, hmN⟩, ⟨m', rfl⟩⟩
      have hm'1 : 1 ≤ m' := by
        rcases eq_or_ne m' 0 with rfl | hne
        · simp at hm1
        · omega
      have hdm_le : (d : ℝ) * (m' : ℝ) ≤ M₀ := by
        have := (Nat.le_floor_iff hM₀_nonneg).mp hmN
        push_cast at this
        exact this
      have hm'_le : m' ≤ Nat.floor (M₀ / (d : ℝ)) :=
        (Nat.le_floor_iff (div_nonneg hM₀_nonneg hd_pos.le)).mpr ((le_div_iff₀' hd_pos).mpr hdm_le)
      exact ⟨m', Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm'1, hm'_le⟩), rfl⟩
  rw [hbij, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m' _ => ?_
  have hd_inj : Function.Injective (fun n' : ℤ => (d : ℤ) * n') :=
    mul_right_injective₀ (by omega)
  have htsum_n : (∑' n : ℤ, if (d : ℤ) ∣ n then F (d * m') n else 0) =
      ∑' n' : ℤ, F (d * m') ((d : ℤ) * n') := by
    rw [← hd_inj.tsum_eq]
    · refine tsum_congr fun n' => ?_
      rw [if_pos (dvd_mul_right (d : ℤ) n')]
    · intro n hn
      rw [Function.mem_support] at hn
      have hdvd : (d : ℤ) ∣ n := by
        by_contra hndvd
        exact hn (if_neg hndvd)
      rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
  rw [htsum_n]
  refine tsum_congr fun n' => ?_
  dsimp only [F, psiT]
  congr 2
  set w : ℂ := (m' : ℂ) * (z : ℂ) + (n' : ℂ)
  have hw_eq : ((d * m' : ℕ) : ℂ) * (z : ℂ) + (((d : ℤ) * n' : ℤ) : ℂ) = (d : ℂ) * w := by
    simp only [w]
    push_cast
    ring
  have hnorm : ‖(d : ℂ) * w‖ ^ 2 =
      (d : ℝ) ^ 2 * (((m' : ℝ) * z.re + (n' : ℝ)) ^ 2 + (m' : ℝ) ^ 2 * z.im ^ 2) := by
    rw [norm_mul, mul_pow, Complex.norm_natCast, Complex.sq_norm, Complex.normSq_apply]
    have hre : w.re = (m' : ℝ) * z.re + (n' : ℝ) := by simp [w]
    have him : w.im = (m' : ℝ) * z.im := by simp [w]
    rw [hre, him]
    ring
  rw [hw_eq, hnorm, mul_div_assoc']

private lemma fourier_zero_eq_integral (f : ℝ → ℂ) :
    FourierTransform.fourier f (0 : ℝ) = ∫ v : ℝ, f v := by
  change VectorFourier.fourierIntegral (_ : AddChar ℝ Circle) MeasureTheory.volume _ f (0 : ℝ) =
    ∫ v : ℝ, f v
  simp [VectorFourier.fourierIntegral]

private lemma iteratedDeriv_ofReal_comp {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (m : ℕ) (u : ℝ) :
    iteratedDeriv m (fun x : ℝ => ((g x : ℝ) : ℂ)) u = ((iteratedDeriv m g u : ℝ) : ℂ) := by
  have hfin : ∀ a k : ℕ, ContDiff ℝ ((a + k : ℕ) : WithTop ℕ∞) g →
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (iteratedDeriv a g) := by
    intro a
    induction a with
    | zero =>
      intro k hk
      simpa using hk
    | succ a iha =>
      intro k hk
      have heq : a + 1 + k = a + (k + 1) := by omega
      rw [heq] at hk
      have h1 := iha (k + 1) hk
      rw [Nat.cast_succ, ← WithTop.coe_natCast] at h1
      have h2 := (contDiff_succ_iff_deriv.mp h1).2.2
      rw [WithTop.coe_natCast] at h2
      rwa [← iteratedDeriv_succ] at h2
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun x : ℝ => ((g x : ℝ) : ℂ)) =
        fun x : ℝ => ((iteratedDeriv m g x : ℝ) : ℂ) :=
      funext ih
    rw [hfun]
    have hle : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      rw [← WithTop.coe_natCast]
      exact WithTop.coe_le_coe.mpr le_top
    have hc1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv m g) :=
      hfin m 1 (hg.of_le hle)
    have h1eq : ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 := by simp
    rw [h1eq] at hc1
    have hdiff : DifferentiableAt ℝ (iteratedDeriv m g) u :=
      (contDiff_succ_iff_deriv.mp hc1).1 u
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hdiff.hasDerivAt).deriv

private lemma integral_Ioi_comp_mul_pos (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ v in Set.Ioi (0 : ℝ), f (c * v)) = c⁻¹ * (∫ α in Set.Ioi (0 : ℝ), f α) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  set g : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) f
  have hcongr : (fun v : ℝ => Set.indicator (Set.Ioi (0 : ℝ)) (fun x => f (c * x)) v) =
      fun v : ℝ => g (v / c⁻¹) := by
    ext v
    have hdiv : v / c⁻¹ = c * v := by rw [div_inv_eq_mul, mul_comm]
    rw [hdiv]
    by_cases hv : v ∈ Set.Ioi (0 : ℝ)
    · have hcv : c * v ∈ Set.Ioi (0 : ℝ) := mul_pos hc hv
      simp only [g, Set.indicator, hv, hcv, ↓reduceIte]
    · have hcv : c * v ∉ Set.Ioi (0 : ℝ) := fun h => hv ((mul_pos_iff_of_pos_left hc).mp h)
      simp only [g, Set.indicator, hv, hcv, ↓reduceIte]
  rw [hcongr, MeasureTheory.Measure.integral_comp_div g c⁻¹, abs_of_pos (inv_pos.mpr hc),
    smul_eq_mul]

private lemma summable_inv_abs_int_cube :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ 3) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  constructor
  · refine hnat.congr fun n => ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rcases eq_or_ne n 0 with rfl | hne
    · simp
    · simp [hne, abs_of_nonneg hnn]
  · refine hnat.congr fun n => ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rcases eq_or_ne n 0 with rfl | hne
    · simp
    · simp [hne, abs_of_nonneg hnn]

set_option maxHeartbeats 400000 in
private lemma eisenstein_poisson_term_bound
    (Φ : ℝ × ℝ → ℝ)
    (hΦ_eq : ∀ w α : ℝ, Φ (w, α) = psi ((w ^ 2 + α ^ 2)⁻¹))
    (hΦ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ)
    (hΦ_supp : ∀ w α : ℝ, Real.sqrt 2 ≤ |w| ∨ Real.sqrt 2 ≤ |α| → Φ (w, α) = 0)
    {K₁ : ℝ} (hK₁_pos : 0 < K₁)
    (hK₁_bound : ∀ w α : ℝ, |iteratedDeriv 3 (fun w' : ℝ => Φ (w', α)) w| ≤ K₁)
    (H : ℝ → ℝ) (hH_def : ∀ α : ℝ, H α = ∫ w : ℝ, Φ (w, α))
    {T y₀ x : ℝ} (hT_pos : 0 < T) (hy₀_pos : 0 < y₀)
    {d m' : ℕ} (hd1 : 1 ≤ d) :
    |(∑' n' : ℤ,
        T⁻¹ * psi ((T * y₀) /
          ((d : ℝ) ^ 2 * (((m' : ℝ) * x + (n' : ℝ)) ^ 2 + (m' : ℝ) ^ 2 * y₀ ^ 2)))) -
      (Real.sqrt (y₀ / T) / (d : ℝ)) * H ((d : ℝ) * Real.sqrt (y₀ / T) * (m' : ℝ))| ≤
      ((2 * Real.sqrt 2 * K₁) / (2 * Real.pi) ^ 3) *
        (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ 3) *
        ((d : ℝ) ^ 2 / (T ^ 2 * y₀)) := by
  have hd_pos : 0 < (d : ℝ) := by positivity
  set C_F : ℝ := (2 * Real.sqrt 2 * K₁) / (2 * Real.pi) ^ 3
  set L_d : ℝ := Real.sqrt (T * y₀) / (d : ℝ)
  have hL_d_pos : 0 < L_d := by positivity
  have hL_d_sq : L_d ^ 2 = (T * y₀) / (d : ℝ) ^ 2 := by
    simp only [L_d, div_pow, Real.sq_sqrt (mul_nonneg hT_pos.le hy₀_pos.le)]
  have hL_d_div_T : L_d / T = Real.sqrt (y₀ / T) / (d : ℝ) := by
    have hsq : Real.sqrt (T * y₀) / T = Real.sqrt (y₀ / T) := by
      calc Real.sqrt (T * y₀) / T
          = Real.sqrt (T * y₀) / Real.sqrt (T ^ 2) := by rw [Real.sqrt_sq hT_pos.le]
        _ = Real.sqrt ((T * y₀) / T ^ 2) :=
            (Real.sqrt_div (mul_nonneg hT_pos.le hy₀_pos.le) _).symm
        _ = Real.sqrt (y₀ / T) := by congr 1; field_simp
    calc L_d / T = (Real.sqrt (T * y₀) / T) / (d : ℝ) := div_right_comm _ _ _
      _ = Real.sqrt (y₀ / T) / (d : ℝ) := by rw [hsq]
  set α : ℝ := (d : ℝ) * Real.sqrt (y₀ / T) * (m' : ℝ)
  let g_u : ℝ → ℝ := fun u =>
    T⁻¹ * psi ((T * y₀) / ((d : ℝ) ^ 2 * (u ^ 2 + (m' : ℝ) ^ 2 * y₀ ^ 2)))
  have hg_eq_Φ : ∀ u : ℝ, g_u u = T⁻¹ * Φ (u / L_d, α) := by
    intro u
    dsimp only [g_u]
    rw [hΦ_eq]
    congr 2
    have hsum : (u / L_d) ^ 2 + α ^ 2 =
        ((d : ℝ) ^ 2 * (u ^ 2 + (m' : ℝ) ^ 2 * y₀ ^ 2)) / (T * y₀) := by
      have h1 : (u / L_d) ^ 2 = ((d : ℝ) ^ 2 * u ^ 2) / (T * y₀) := by
        rw [div_pow, hL_d_sq]
        field_simp
      have h2 : α ^ 2 = ((d : ℝ) ^ 2 * ((m' : ℝ) ^ 2 * y₀ ^ 2)) / (T * y₀) := by
        simp only [α, mul_pow, Real.sq_sqrt (div_nonneg hy₀_pos.le hT_pos.le)]
        field_simp
      rw [h1, h2, ← add_div, mul_add]
    rw [hsum, inv_div]
  let φ_α : ℝ → ℝ := fun w => Φ (w, α)
  have hφ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ_α :=
    hΦ_smooth.comp (contDiff_id.prodMk contDiff_const)
  let f_α : ℝ → ℂ := fun w => ((φ_α w : ℝ) : ℂ)
  have hf_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f_α :=
    Complex.ofRealCLM.contDiff.comp hφ_smooth
  have hf_tsupp : tsupport f_α ⊆ Set.Icc (-Real.sqrt 2) (Real.sqrt 2) := by
    refine closure_minimal (fun w hw => ?_) isClosed_Icc
    rw [Function.mem_support] at hw
    rw [Set.mem_Icc, ← abs_le]
    by_contra hlt
    have hge : Real.sqrt 2 ≤ |w| := le_of_not_ge hlt
    have h0 : Φ (w, α) = 0 := hΦ_supp w α (Or.inl hge)
    exact hw (by simp [f_α, φ_α, h0])
  have hf_csupp : HasCompactSupport f_α :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f_α) hf_tsupp
  let F_sc : ℝ → ℂ := fun u => f_α (u / L_d)
  have hF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F_sc :=
    hf_smooth.comp (contDiff_id.div_const L_d)
  have hF_csupp : HasCompactSupport F_sc := by
    refine (isCompact_Icc (a := -(L_d * Real.sqrt 2)) (b := L_d * Real.sqrt 2)).of_isClosed_subset
      (isClosed_tsupport F_sc) (closure_minimal (fun u hu => ?_) isClosed_Icc)
    rw [Function.mem_support] at hu
    rw [Set.mem_Icc, ← abs_le]
    by_contra hlt
    have hge : Real.sqrt 2 ≤ |u / L_d| := by
      rw [abs_div, abs_of_pos hL_d_pos, le_div_iff₀' hL_d_pos]
      exact le_of_not_ge hlt
    have h0 : Φ (u / L_d, α) = 0 := hΦ_supp (u / L_d) α (Or.inl hge)
    exact hu (by simp [F_sc, f_α, φ_α, h0])
  have hdecay_f := fourierIntegral_1d_decay f_α hf_smooth hf_csupp
  have hdecay_F := fourierIntegral_1d_decay F_sc hF_smooth hF_csupp
  set x₀ : ℝ := (m' : ℝ) * x
  obtain ⟨_, hsum_k, hpoisson⟩ := hdecay_F.2.2 x₀
  let c : ℤ → ℂ := fun k =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x₀ : ℂ)) *
      FourierTransform.fourier F_sc (k : ℝ)
  have hc_scale : ∀ k : ℤ, FourierTransform.fourier F_sc (k : ℝ) =
      (L_d : ℂ) * FourierTransform.fourier f_α (L_d * (k : ℝ)) :=
    fun k => hdecay_f.1 L_d hL_d_pos (k : ℝ)
  set h_val : ℝ := (Real.sqrt (y₀ / T) / (d : ℝ)) * H α
  have hc0 : (T⁻¹ : ℂ) * c 0 = (h_val : ℂ) := by
    have hexp0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) * (x₀ : ℂ)) = 1 := by
      simp
    have hf0 : FourierTransform.fourier F_sc ((0 : ℤ) : ℝ) = (L_d : ℂ) * (H α : ℂ) := by
      rw [hc_scale 0]
      simp only [Int.cast_zero, mul_zero, fourier_zero_eq_integral]
      rw [integral_complex_ofReal, ← hH_def α]
    dsimp only [c, h_val]
    rw [hexp0, one_mul, hf0, ← hL_d_div_T]
    push_cast
    ring
  have hc_split : (∑' k : ℤ, c k) = c 0 + ∑' k : ℤ, (if k = 0 then 0 else c k) := by
    have hs1 : Summable (fun k : ℤ => if k = 0 then c 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun k hk => if_neg (Finset.mem_singleton.not.mp hk))
    have hs2_norm : Summable (fun k : ℤ => ‖if k = 0 then (0 : ℂ) else c k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_k
      by_cases hk : k = 0 <;> simp [c, hk]
    have hs2 : Summable (fun k : ℤ => if k = 0 then (0 : ℂ) else c k) :=
      Summable.of_norm hs2_norm
    have hcongr : (∑' k : ℤ, c k) =
        ∑' k : ℤ, ((if k = 0 then c 0 else 0) + (if k = 0 then 0 else c k)) := by
      refine tsum_congr fun k => ?_
      by_cases hk : k = 0 <;> simp [hk]
    rw [hcongr, hs1.tsum_add hs2, tsum_ite_eq]
  have hlhs_complex :
      ((((∑' n' : ℤ, g_u (x₀ + (n' : ℝ))) - h_val) : ℝ) : ℂ) =
        (T⁻¹ : ℂ) * ∑' k : ℤ, (if k = 0 then 0 else c k) := by
    have hg_tsum : (∑' n' : ℤ, g_u (x₀ + (n' : ℝ))) =
        T⁻¹ * ∑' n' : ℤ, φ_α ((x₀ + (n' : ℝ)) / L_d) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n' => hg_eq_Φ (x₀ + (n' : ℝ))
    rw [hg_tsum]
    push_cast
    have hF_eq : (∑' a : ℤ, (φ_α ((x₀ + (a : ℝ)) / L_d) : ℂ)) = ∑' k : ℤ, c k := hpoisson
    rw [hF_eq, hc_split, mul_add, hc0, add_sub_cancel_left]
  have hnorm_lhs :
      |(∑' n' : ℤ, g_u (x₀ + (n' : ℝ))) - h_val| ≤
        T⁻¹ * ∑' k : ℤ, (if k = 0 then (0 : ℝ) else ‖c k‖) := by
    have h1 := congrArg norm hlhs_complex
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT_pos] at h1
    rw [h1]
    have hs2_norm : Summable (fun k : ℤ => ‖if k = 0 then (0 : ℂ) else c k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_k
      by_cases hk : k = 0 <;> simp [c, hk]
    have hle := norm_tsum_le_tsum_norm hs2_norm
    have hnorm_ite : (fun k : ℤ => ‖if k = 0 then (0 : ℂ) else c k‖) =
        fun k : ℤ => if k = 0 then (0 : ℝ) else ‖c k‖ := by
      ext k
      by_cases hk : k = 0 <;> simp [hk]
    rw [hnorm_ite] at hle
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT_pos.le)
  have hterm_bound : ∀ k : ℤ,
      T⁻¹ * (if k = 0 then (0 : ℝ) else ‖c k‖) ≤
        (C_F * ((d : ℝ) ^ 2 / (T ^ 2 * y₀))) *
          (if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ 3) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [if_neg hk]
      have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hξ_ne : L_d * (k : ℝ) ≠ 0 := mul_ne_zero hL_d_pos.ne' hk_real
      have hexp_norm :
          ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x₀ : ℂ))‖ = 1 := by
        have hexp_eq : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x₀ : ℂ) =
            (((2 * Real.pi * (k : ℝ) * x₀) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hexp_eq, Complex.norm_exp_ofReal_mul_I]
      have hck_norm : ‖c k‖ = L_d * ‖FourierTransform.fourier f_α (L_d * (k : ℝ))‖ := by
        dsimp only [c]
        rw [norm_mul, hexp_norm, one_mul, hc_scale k, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hL_d_pos]
      have hab : (-Real.sqrt 2 : ℝ) ≤ Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
      have hibp := hdecay_f.2.1 3 (-Real.sqrt 2) (Real.sqrt 2) hab hf_tsupp (L_d * (k : ℝ)) hξ_ne
      have hsup_le :
          sSup ((fun u : ℝ => ‖iteratedDeriv 3 f_α u‖) '' Set.Icc (-Real.sqrt 2) (Real.sqrt 2)) ≤
            K₁ := by
        refine csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hab)) ?_
        rintro _ ⟨u, _, rfl⟩
        dsimp only [f_α]
        rw [iteratedDeriv_ofReal_comp hφ_smooth 3 u, Complex.norm_real, Real.norm_eq_abs]
        exact hK₁_bound u α
      have hba : (Real.sqrt 2 : ℝ) - (-Real.sqrt 2) = 2 * Real.sqrt 2 := by ring
      rw [hba] at hibp
      have hibp' : ‖FourierTransform.fourier f_α (L_d * (k : ℝ))‖ ≤
          ((2 * Real.sqrt 2) / (2 * Real.pi * |L_d * (k : ℝ)|) ^ 3) * K₁ :=
        le_trans hibp (mul_le_mul_of_nonneg_left hsup_le (by positivity))
      rw [hck_norm]
      calc T⁻¹ * (L_d * ‖FourierTransform.fourier f_α (L_d * (k : ℝ))‖)
          ≤ T⁻¹ * (L_d * (((2 * Real.sqrt 2) / (2 * Real.pi * |L_d * (k : ℝ)|) ^ 3) * K₁)) := by
            gcongr
        _ = (C_F * ((d : ℝ) ^ 2 / (T ^ 2 * y₀))) * (1 / |(k : ℝ)| ^ 3) := by
            dsimp only [C_F]
            rw [abs_mul, abs_of_pos hL_d_pos]
            have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr hk_real
            have hpi_pos : 0 < Real.pi := Real.pi_pos
            field_simp
            rw [hL_d_sq]
            field_simp
  have hs_lhs : Summable (fun k : ℤ => T⁻¹ * (if k = 0 then (0 : ℝ) else ‖c k‖)) := by
    refine Summable.mul_left T⁻¹ ?_
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_) hsum_k
    by_cases hk : k = 0 <;> simp [c, hk]
  have hs_rhs : Summable (fun k : ℤ =>
      (C_F * ((d : ℝ) ^ 2 / (T ^ 2 * y₀))) *
        (if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ 3)) :=
    summable_inv_abs_int_cube.mul_left _
  calc |(∑' n' : ℤ, g_u (x₀ + (n' : ℝ))) - h_val|
      ≤ T⁻¹ * ∑' k : ℤ, (if k = 0 then (0 : ℝ) else ‖c k‖) := hnorm_lhs
    _ = ∑' k : ℤ, T⁻¹ * (if k = 0 then (0 : ℝ) else ‖c k‖) := (tsum_mul_left).symm
    _ ≤ ∑' k : ℤ, (C_F * ((d : ℝ) ^ 2 / (T ^ 2 * y₀))) *
          (if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ 3) :=
        hs_lhs.tsum_le_tsum hterm_bound hs_rhs
    _ = C_F * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ 3) *
          ((d : ℝ) ^ 2 / (T ^ 2 * y₀)) := by
        rw [tsum_mul_left]
        ring

private lemma eisenstein_em_term_bound
    (H : ℝ → ℝ)
    (hH_eq : ∀ α : ℝ, H α = ∫ w : ℝ, psi (1 / (w ^ 2 + α ^ 2)))
    (hH_diff : ContDiff ℝ 1 H)
    (hH_nonneg : ∀ α : ℝ, 0 ≤ H α)
    (hH_supp : ∀ α : ℝ, Real.sqrt 2 ≤ |α| → H α = 0)
    {T y₀ : ℝ} (hT_pos : 0 < T) (hy₀_pos : 0 < y₀)
    {d : ℕ} (hd1 : 1 ≤ d) :
    let M₀ := Real.sqrt (2 * T / y₀)
    let h_fn : ℝ → ℝ := fun v =>
      (Real.sqrt (y₀ / T) / (d : ℝ)) * H ((d : ℝ) * Real.sqrt (y₀ / T) * v)
    |(∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))), h_fn (m' : ℝ)) -
      (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2)| ≤
      ((1 / 2 : ℝ) * (H 0 + ∫ α in Set.Ioi (0 : ℝ), |deriv H α|)) *
        Real.sqrt (y₀ / T) * (1 / (d : ℝ)) := by
  intro M₀ h_fn
  have hd_pos : 0 < (d : ℝ) := by positivity
  set N_d : ℕ := Nat.floor (M₀ / (d : ℝ))
  set M_d : ℕ := N_d + 1
  have hM_d_ge_one : 1 ≤ M_d := by omega
  set c_d : ℝ := (d : ℝ) * Real.sqrt (y₀ / T)
  have hc_d_pos : 0 < c_d := by positivity
  have hh_diff : ContDiff ℝ 1 h_fn :=
    contDiff_const.mul (hH_diff.comp (contDiff_const.mul contDiff_id))
  have hh_vanish_M₀ : ∀ v : ℝ, M₀ / (d : ℝ) ≤ v → h_fn v = 0 := by
    intro v hv
    dsimp only [h_fn]
    have hα_ge : Real.sqrt 2 ≤ (d : ℝ) * Real.sqrt (y₀ / T) * v := by
      have hprod : Real.sqrt (y₀ / T) * M₀ = Real.sqrt 2 := by
        dsimp only [M₀]
        rw [← Real.sqrt_mul (div_nonneg hy₀_pos.le hT_pos.le)]
        congr 1
        field_simp
      calc Real.sqrt 2 = Real.sqrt (y₀ / T) * M₀ := hprod.symm
        _ = (d : ℝ) * Real.sqrt (y₀ / T) * (M₀ / (d : ℝ)) := by field_simp
        _ ≤ (d : ℝ) * Real.sqrt (y₀ / T) * v := by gcongr
    have h0 : H ((d : ℝ) * Real.sqrt (y₀ / T) * v) = 0 :=
      hH_supp _ (le_trans hα_ge (le_abs_self _))
    rw [h0, mul_zero]
  have hh_vanish : ∀ v : ℝ, (M_d : ℝ) ≤ v → h_fn v = 0 := by
    intro v hv
    have hlt : M₀ / (d : ℝ) < (M_d : ℝ) := by
      dsimp only [M_d, N_d]
      push_cast
      exact Nat.lt_floor_add_one _
    exact hh_vanish_M₀ v (le_trans hlt.le hv)
  have htsum_eq_fin : (∑' m : ℕ, h_fn ((m + 1 : ℕ) : ℝ)) =
      ∑ m' ∈ Finset.Icc 1 N_d, h_fn (m' : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range N_d)]
    · refine Finset.sum_nbij (fun m => m + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        rw [Finset.mem_range] at hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m₁ _ m₂ _ h
        dsimp only at h
        omega
      · intro m' hm'
        rw [Finset.mem_coe, Finset.mem_Icc] at hm'
        refine ⟨m' - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        dsimp only
        omega
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      have hge : (M_d : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hm
      exact hh_vanish _ hge
  have hint_eq : (∫ v in Set.Ioi (0 : ℝ), h_fn v) = (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2) := by
    have h1 : (∫ v in Set.Ioi (0 : ℝ), h_fn v) =
        (Real.sqrt (y₀ / T) / (d : ℝ)) * (∫ v in Set.Ioi (0 : ℝ), H (c_d * v)) := by
      have hsmul := MeasureTheory.integral_smul
        (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
        (Real.sqrt (y₀ / T) / (d : ℝ)) (fun v : ℝ => H (c_d * v))
      simpa only [smul_eq_mul] using hsmul
    rw [h1, integral_Ioi_comp_mul_pos H hc_d_pos]
    have hH_polar : (∫ α in Set.Ioi (0 : ℝ), H α) = Real.pi ^ 2 / 6 := by
      rw [funext hH_eq]
      exact eisenstein_polar_integral
    rw [hH_polar]
    dsimp only [c_d]
    have hsq_pos : 0 < Real.sqrt (y₀ / T) := Real.sqrt_pos.mpr (div_pos hy₀_pos hT_pos)
    field_simp
  have hH_diff_all : Differentiable ℝ H := by
    have hc1 : ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) H := by simpa using hH_diff
    exact (contDiff_succ_iff_deriv.mp hc1).1
  have hderiv_eq : ∀ v : ℝ,
      |deriv h_fn v| = ((Real.sqrt (y₀ / T) / (d : ℝ)) * c_d) * |deriv H (c_d * v)| := by
    intro v
    have hH_d : DifferentiableAt ℝ H (c_d * v) := hH_diff_all (c_d * v)
    have hinner : HasDerivAt (fun u : ℝ => c_d * u) c_d v := by
      simpa using (hasDerivAt_id v).const_mul c_d
    have hcomp : HasDerivAt h_fn
        ((Real.sqrt (y₀ / T) / (d : ℝ)) * (deriv H (c_d * v) * c_d)) v :=
      (hH_d.hasDerivAt.comp v hinner).const_mul (Real.sqrt (y₀ / T) / (d : ℝ))
    rw [hcomp.deriv]
    have hpos1 : 0 ≤ Real.sqrt (y₀ / T) / (d : ℝ) := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hpos1, abs_of_pos hc_d_pos]
    ring
  set I_H : ℝ := ∫ α in Set.Ioi (0 : ℝ), |deriv H α|
  have hint_deriv : (∫ v in Set.Ioi (0 : ℝ), |deriv h_fn v|) =
      (Real.sqrt (y₀ / T) / (d : ℝ)) * I_H := by
    simp_rw [hderiv_eq]
    have hsmul := MeasureTheory.integral_smul
      (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      ((Real.sqrt (y₀ / T) / (d : ℝ)) * c_d) (fun v : ℝ => |deriv H (c_d * v)|)
    simp only [smul_eq_mul] at hsmul
    rw [hsmul, integral_Ioi_comp_mul_pos (fun α => |deriv H α|) hc_d_pos]
    dsimp only [I_H]
    have hc_ne : c_d ≠ 0 := hc_d_pos.ne'
    field_simp
  have hh0 : |h_fn 0| = (Real.sqrt (y₀ / T) / (d : ℝ)) * H 0 := by
    dsimp only [h_fn]
    rw [mul_zero, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hH_nonneg 0)]
  have hem := (euler_maclaurin_first_order h_fn M_d hM_d_ge_one hh_diff hh_vanish).2
  rw [htsum_eq_fin, hint_eq, hh0, hint_deriv] at hem
  calc |(∑ m' ∈ Finset.Icc 1 N_d, h_fn (m' : ℝ)) - (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2)|
      ≤ (1 / 2 : ℝ) * ((Real.sqrt (y₀ / T) / (d : ℝ)) * H 0) +
          (1 / 2 : ℝ) * ((Real.sqrt (y₀ / T) / (d : ℝ)) * I_H) := hem
    _ = ((1 / 2 : ℝ) * (H 0 + I_H)) * Real.sqrt (y₀ / T) * (1 / (d : ℝ)) := by ring

private lemma moebius_main_term_sub_one_bound {M₀ : ℝ} (hM₀ : 1 ≤ M₀) :
    |(Real.pi ^ 2 / 6) *
        (∑ d ∈ Finset.Icc 1 (Nat.floor M₀),
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) - 1| ≤
      (Real.pi ^ 2 / 6) * (2 / M₀) := by
  have hM₀_pos : 0 < M₀ := by linarith
  set N₀ : ℕ := Nat.floor M₀
  let a : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  obtain ⟨ha_hasSum, ha_abs_summable⟩ := hasSum_moebius_div_sq.1
  have ha_summable : Summable a := ha_hasSum.summable
  have ha_tsum : (∑' d : ℕ, a d) = 6 / Real.pi ^ 2 := ha_hasSum.tsum_eq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha0 : a 0 = 0 := by simp [a]
  let S : Finset ℕ := Finset.range (N₀ + 1)
  have hsum_S : (∑ d ∈ Finset.Icc 1 N₀, a d) = ∑ d ∈ S, a d := by
    have hsplit_S : S = insert 0 (Finset.Icc 1 N₀) := by
      ext d
      simp only [S, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit_S, Finset.sum_insert (by simp), ha0, zero_add]
  have htail_identity : (∑ d ∈ S, a d) + (∑' k : ℕ, a (k + (N₀ + 1))) = ∑' d : ℕ, a d :=
    ha_summable.sum_add_tsum_nat_add (N₀ + 1)
  have hmain_diff :
      (Real.pi ^ 2 / 6) * (∑ d ∈ Finset.Icc 1 N₀, a d) - 1 =
        -(Real.pi ^ 2 / 6) * (∑' k : ℕ, a (k + (N₀ + 1))) := by
    rw [hsum_S]
    have h1 : (Real.pi ^ 2 / 6) * (∑' d : ℕ, a d) = 1 := by
      rw [ha_tsum]
      field_simp
    calc (Real.pi ^ 2 / 6) * (∑ d ∈ S, a d) - 1
        = (Real.pi ^ 2 / 6) * ((∑ d ∈ S, a d) - (∑' d : ℕ, a d)) := by rw [mul_sub, h1]
      _ = -(Real.pi ^ 2 / 6) * (∑' k : ℕ, a (k + (N₀ + 1))) := by
            rw [← htail_identity]
            ring
  have hshift_abs_summable : Summable (fun k : ℕ => ‖a (k + (N₀ + 1))‖) := by
    have := (summable_nat_add_iff (N₀ + 1)).mpr ha_abs_summable
    exact this.congr fun k => (Real.norm_eq_abs _).symm
  have hnorm_le : |∑' k : ℕ, a (k + (N₀ + 1))| ≤ ∑' k : ℕ, |a (k + (N₀ + 1))| := by
    have h := norm_tsum_le_tsum_norm hshift_abs_summable
    simpa only [Real.norm_eq_abs] using h
  obtain ⟨htail_sq_summable, htail_sq_le⟩ := (hasSum_moebius_div_sq.2.2.2.1 M₀ hM₀).1
  let e : ℕ ≃ {d : ℕ // M₀ < (d : ℝ)} :=
    { toFun := fun k => ⟨k + (N₀ + 1), (Nat.floor_lt hM₀_pos.le).mp (by omega)⟩
      invFun := fun d => d.val - (N₀ + 1)
      left_inv := fun k => by dsimp only; omega
      right_inv := fun d => by
        apply Subtype.ext
        dsimp only
        have hgt : N₀ < d.val := (Nat.floor_lt hM₀_pos.le).mpr d.property
        omega }
  have hshift_eq_sub :
      (∑' k : ℕ, |a (k + (N₀ + 1))|) = ∑' d : {d : ℕ // M₀ < (d : ℝ)}, |a d.val| :=
    e.tsum_eq (fun d => |a d.val|)
  have hsub_abs_summable : Summable (fun d : {d : ℕ // M₀ < (d : ℝ)} => |a d.val|) :=
    ha_abs_summable.subtype _
  have hsub_le : (∑' d : {d : ℕ // M₀ < (d : ℝ)}, |a d.val|) ≤ 2 / M₀ := by
    refine le_trans (hsub_abs_summable.tsum_le_tsum (fun d => ?_) htail_sq_summable) htail_sq_le
    dsimp only [a]
    rw [abs_div, abs_of_nonneg (sq_nonneg (d.val : ℝ))]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one d.val) (sq_nonneg (d.val : ℝ))
  rw [hmain_diff, abs_mul, abs_neg, abs_of_pos (by positivity)]
  gcongr
  exact le_trans hnorm_le (hshift_eq_sub.le.trans hsub_le)

set_option maxHeartbeats 400000 in
theorem eisenstein_sub_one_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ T : ℝ, 4 ≤ T →
        ∀ z : UpperHalfPlane, z ∈ fundDom → z.im < 2 * T →
          |eisenstein T z - 1| ≤
            C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im) := by
  let Φ : ℝ × ℝ → ℝ := fun p => psi ((p.1 ^ 2 + p.2 ^ 2)⁻¹)
  let H : ℝ → ℝ := fun α => ∫ w : ℝ, Φ (w, α)
  have hΦ_eq : ∀ w α : ℝ, Φ (w, α) = psi ((w ^ 2 + α ^ 2)⁻¹) := fun _ _ => rfl
  have hΦ_def : ∀ w α : ℝ, Φ (w, α) = if w = 0 ∧ α = 0 then 0 else psi ((w ^ 2 + α ^ 2)⁻¹) := by
    intro w α
    by_cases h : w = 0 ∧ α = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [Φ, psi_zero_eq_zero]
    · simp [Φ, h]
  have hH_def : ∀ α : ℝ, H α = ∫ w : ℝ, Φ (w, α) := fun _ => rfl
  have hH_eq : ∀ α : ℝ, H α = ∫ w : ℝ, psi (1 / (w ^ 2 + α ^ 2)) := by
    intro α
    simp [H, Φ, one_div]
  have hbounds := eisenstein_phi_H_bounds Φ hΦ_def H hH_def
  have hΦ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := hbounds.1.1
  have hΦ_supp : ∀ w α : ℝ, Real.sqrt 2 ≤ |w| ∨ Real.sqrt 2 ≤ |α| → Φ (w, α) = 0 :=
    hbounds.1.2.2
  rcases hbounds.2.1 with ⟨K₁, hK₁_pos, hK₁_bound⟩
  have hH_diff : ContDiff ℝ 1 H := hbounds.2.2.1
  have hH_nonneg : ∀ α : ℝ, 0 ≤ H α := hbounds.2.2.2.1
  have hH_supp : ∀ α : ℝ, Real.sqrt 2 ≤ |α| → H α = 0 := hbounds.2.2.2.2.1
  let S₃ : ℝ := ∑' k : ℤ, (if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ 3)
  have hS₃_nonneg : 0 ≤ S₃ := tsum_nonneg fun k => by split_ifs <;> positivity
  let C_F : ℝ := (2 * Real.sqrt 2 * K₁) / (2 * Real.pi) ^ 3
  have hC_F_pos : 0 < C_F := by positivity
  let I_H : ℝ := ∫ α in Set.Ioi (0 : ℝ), |deriv H α|
  have hI_H_nonneg : 0 ≤ I_H := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
  let C_EM : ℝ := (1 / 2 : ℝ) * (H 0 + I_H)
  have hC_EM_nonneg : 0 ≤ C_EM := by
    have := hH_nonneg 0
    positivity
  let C₁ : ℝ := C_F * S₃ * (16 * Real.sqrt 2)
  let C₂ : ℝ := C_EM * (1 / Real.log 2 + 1)
  let C₃ : ℝ := (Real.pi ^ 2 / 6) * (2 / Real.sqrt 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₀ : ℝ := (C₁ + C₃) / Real.log 2 + C₂ + 1
  have hC₀_pos : 0 < C₀ := by
    have hC₁ : 0 ≤ C₁ := by positivity
    have hC₂ : 0 ≤ C₂ := by positivity
    have hC₃ : 0 ≤ C₃ := by positivity
    positivity
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro T hT z hz hy
  have hT_pos : 0 < T := by linarith
  set y₀ : ℝ := z.im
  set x : ℝ := z.re
  have hy₀_pos : 0 < y₀ := z.im_pos
  have hy₀_lb : Real.sqrt 3 / 2 ≤ y₀ := (eisenstein_sl2_invariant T hT_pos z).2.2.2.2 hz
  have hy₀_half : (1 / 2 : ℝ) ≤ y₀ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  set M₀ : ℝ := Real.sqrt (2 * T / y₀)
  have h2Ty_gt_one : 1 < 2 * T / y₀ := (one_lt_div hy₀_pos).mpr hy
  have hM₀_gt_one : 1 < M₀ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) h2Ty_gt_one
  have hM₀_ge_one : 1 ≤ M₀ := hM₀_gt_one.le
  have hM₀_pos : 0 < M₀ := by linarith
  have hM₀_sq : M₀ ^ 2 = 2 * T / y₀ := Real.sq_sqrt (by positivity)
  set N₀ : ℕ := Nat.floor M₀
  let g : ℕ → ℕ → ℝ → ℝ := fun d m' u =>
    T⁻¹ * psi ((T * y₀) / ((d : ℝ) ^ 2 * (u ^ 2 + (m' : ℝ) ^ 2 * y₀ ^ 2)))
  let h_fn : ℕ → ℝ → ℝ := fun d v =>
    (Real.sqrt (y₀ / T) / (d : ℝ)) * H ((d : ℝ) * Real.sqrt (y₀ / T) * v)
  have heis_eq : eisenstein T z =
      ∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))),
          ∑' n' : ℤ, g d m' ((m' : ℝ) * x + (n' : ℝ)) :=
    eisenstein_moebius_decomp hT hz
  have hpoisson_bound : ∀ d ∈ Finset.Icc 1 N₀, ∀ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))),
      |(∑' n' : ℤ, g d m' ((m' : ℝ) * x + (n' : ℝ))) - h_fn d (m' : ℝ)| ≤
        C_F * S₃ * ((d : ℝ) ^ 2 / (T ^ 2 * y₀)) := fun d hd m' _ =>
    eisenstein_poisson_term_bound Φ hΦ_eq hΦ_smooth hΦ_supp hK₁_pos hK₁_bound H hH_def
      hT_pos hy₀_pos (Finset.mem_Icc.mp hd).1
  have hem_bound : ∀ d ∈ Finset.Icc 1 N₀,
      |(∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))), h_fn d (m' : ℝ)) -
        (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2)| ≤
          C_EM * Real.sqrt (y₀ / T) * (1 / (d : ℝ)) := fun d hd =>
    eisenstein_em_term_bound H hH_eq hH_diff hH_nonneg hH_supp hT_pos hy₀_pos
      (Finset.mem_Icc.mp hd).1
  let S_d : ℕ → ℝ := fun d =>
    ∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))),
      ∑' n' : ℤ, g d m' ((m' : ℝ) * x + (n' : ℝ))
  let H_d : ℕ → ℝ := fun d =>
    ∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))), h_fn d (m' : ℝ)
  let Main_M₀ : ℝ :=
    (Real.pi ^ 2 / 6) * ∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  -- Piece A: nonzero Fourier modes sum
  have hpiece1 :
      |∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) * (S_d d - H_d d)| ≤
        C₁ * Real.sqrt (y₀ / T) := by
    have hstep :
        |∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) * (S_d d - H_d d)| ≤
          ∑ d ∈ Finset.Icc 1 N₀, C_F * S₃ * (M₀ * (d : ℝ) / (T ^ 2 * y₀)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hd_pos : 0 < (d : ℝ) := by positivity
      rw [abs_mul]
      have hmoeb := abs_moebius_le_one d
      have hdiff_le : |S_d d - H_d d| ≤ C_F * S₃ * (M₀ * (d : ℝ) / (T ^ 2 * y₀)) := by
        dsimp only [S_d, H_d]
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum fun m' hm' => hpoisson_bound d hd m' hm') ?_
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hfloor : ((Nat.floor (M₀ / (d : ℝ)) : ℕ) : ℝ) ≤ M₀ / (d : ℝ) :=
          Nat.floor_le (div_nonneg hM₀_pos.le hd_pos.le)
        calc ((Nat.floor (M₀ / (d : ℝ)) : ℕ) : ℝ) * (C_F * S₃ * ((d : ℝ) ^ 2 / (T ^ 2 * y₀)))
            ≤ (M₀ / (d : ℝ)) * (C_F * S₃ * ((d : ℝ) ^ 2 / (T ^ 2 * y₀))) := by gcongr
          _ = C_F * S₃ * (M₀ * (d : ℝ) / (T ^ 2 * y₀)) := by field_simp
      calc |(ArithmeticFunction.moebius d : ℝ)| * |S_d d - H_d d|
          ≤ 1 * (C_F * S₃ * (M₀ * (d : ℝ) / (T ^ 2 * y₀))) := by gcongr
        _ = C_F * S₃ * (M₀ * (d : ℝ) / (T ^ 2 * y₀)) := one_mul _
    have hsum_d :
        (∑ d ∈ Finset.Icc 1 N₀, C_F * S₃ * (M₀ * (d : ℝ) / (T ^ 2 * y₀))) ≤
          C_F * S₃ * (M₀ ^ 3 / (T ^ 2 * y₀)) := by
      have hd_bound : ∀ d ∈ Finset.Icc 1 N₀,
          C_F * S₃ * (M₀ * (d : ℝ) / (T ^ 2 * y₀)) ≤
            C_F * S₃ * (M₀ * M₀ / (T ^ 2 * y₀)) := by
        intro d hd
        have hd_le : (d : ℝ) ≤ M₀ :=
          le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2) (Nat.floor_le hM₀_pos.le)
        gcongr
      refine le_trans (Finset.sum_le_sum hd_bound) ?_
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hN₀_le : (N₀ : ℝ) ≤ M₀ := Nat.floor_le hM₀_pos.le
      calc (N₀ : ℝ) * (C_F * S₃ * (M₀ * M₀ / (T ^ 2 * y₀)))
          ≤ M₀ * (C_F * S₃ * (M₀ * M₀ / (T ^ 2 * y₀))) := by gcongr
        _ = C_F * S₃ * (M₀ ^ 3 / (T ^ 2 * y₀)) := by ring
    have hM₀_id : M₀ * Real.sqrt (y₀ / T) = Real.sqrt 2 := by
      dsimp only [M₀]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have hM₀_eq : M₀ = Real.sqrt 2 * (T / y₀) * Real.sqrt (y₀ / T) := by
      have hsq : (T / y₀) * (Real.sqrt (y₀ / T) * Real.sqrt (y₀ / T)) = 1 := by
        rw [Real.mul_self_sqrt (by positivity)]
        field_simp
      calc M₀ = M₀ * ((T / y₀) * (Real.sqrt (y₀ / T) * Real.sqrt (y₀ / T))) := by rw [hsq, mul_one]
        _ = (M₀ * Real.sqrt (y₀ / T)) * (T / y₀) * Real.sqrt (y₀ / T) := by ring
        _ = Real.sqrt 2 * (T / y₀) * Real.sqrt (y₀ / T) := by rw [hM₀_id]
    have hM₀_cube : M₀ ^ 3 / (T ^ 2 * y₀) ≤ (16 * Real.sqrt 2) * Real.sqrt (y₀ / T) := by
      have hid : M₀ ^ 3 / (T ^ 2 * y₀) = (2 * Real.sqrt 2 / y₀ ^ 3) * Real.sqrt (y₀ / T) := by
        calc M₀ ^ 3 / (T ^ 2 * y₀) = (M₀ ^ 2 * M₀) / (T ^ 2 * y₀) := by ring
          _ = ((2 * T / y₀) * (Real.sqrt 2 * (T / y₀) * Real.sqrt (y₀ / T))) / (T ^ 2 * y₀) := by
                rw [hM₀_sq, hM₀_eq]
          _ = (2 * Real.sqrt 2 / y₀ ^ 3) * Real.sqrt (y₀ / T) := by field_simp
      rw [hid]
      have hy3 : (1 / 8 : ℝ) ≤ y₀ ^ 3 := by
        have : (1 / 2 : ℝ) ^ 3 ≤ y₀ ^ 3 := pow_le_pow_left₀ (by norm_num) hy₀_half 3
        norm_num at this
        exact this
      have hdiv : 2 * Real.sqrt 2 / y₀ ^ 3 ≤ 16 * Real.sqrt 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg 2]
      exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
    calc |∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) * (S_d d - H_d d)|
        ≤ C_F * S₃ * (M₀ ^ 3 / (T ^ 2 * y₀)) := le_trans hstep hsum_d
      _ ≤ C_F * S₃ * ((16 * Real.sqrt 2) * Real.sqrt (y₀ / T)) := by gcongr
      _ = C₁ * Real.sqrt (y₀ / T) := by dsimp only [C₁]; ring
  -- Piece B: Euler-Maclaurin error sum
  have hlog_ge : Real.log 2 ≤ Real.log (2 + T / y₀) :=
    Real.log_le_log (by norm_num) (by linarith [div_pos hT_pos hy₀_pos])
  have hlog_pos : 0 < Real.log (2 + T / y₀) := lt_of_lt_of_le hlog2_pos hlog_ge
  have hpiece2 :
      |∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) *
        (H_d d - (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2))| ≤
          C₂ * Real.sqrt (y₀ / T) * Real.log (2 + T / y₀) := by
    have hstep :
        |∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) *
          (H_d d - (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2))| ≤
            C_EM * Real.sqrt (y₀ / T) * (∑ d ∈ Finset.Icc 1 N₀, 1 / (d : ℝ)) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
      rw [abs_mul]
      have hmoeb := abs_moebius_le_one d
      have hem := hem_bound d hd
      calc |(ArithmeticFunction.moebius d : ℝ)| * |H_d d - (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2)|
          ≤ 1 * (C_EM * Real.sqrt (y₀ / T) * (1 / (d : ℝ))) := by gcongr
        _ = C_EM * Real.sqrt (y₀ / T) * (1 / (d : ℝ)) := one_mul _
    have hharm := hasSum_moebius_div_sq.2.2.2.2 M₀ hM₀_ge_one
    have hM₀_le_arg : M₀ ≤ 2 + T / y₀ := by
      dsimp only [M₀]
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have ht : 0 < T / y₀ := div_pos hT_pos hy₀_pos
      have h2t : 2 * T / y₀ = 2 * (T / y₀) := by ring
      rw [h2t]
      nlinarith
    have hlog_M₀ : Real.log M₀ ≤ Real.log (2 + T / y₀) :=
      Real.log_le_log hM₀_pos hM₀_le_arg
    have h1_le_log : 1 ≤ (1 / Real.log 2) * Real.log (2 + T / y₀) := by
      rw [one_div_mul_eq_div, one_le_div hlog2_pos]
      exact hlog_ge
    have hharm_bound : (∑ d ∈ Finset.Icc 1 N₀, 1 / (d : ℝ)) ≤
        (1 / Real.log 2 + 1) * Real.log (2 + T / y₀) := by
      calc (∑ d ∈ Finset.Icc 1 N₀, 1 / (d : ℝ)) ≤ 1 + Real.log M₀ := hharm
        _ ≤ (1 / Real.log 2) * Real.log (2 + T / y₀) + Real.log (2 + T / y₀) :=
            add_le_add h1_le_log hlog_M₀
        _ = (1 / Real.log 2 + 1) * Real.log (2 + T / y₀) := by ring
    calc |∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) *
            (H_d d - (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2))|
        ≤ C_EM * Real.sqrt (y₀ / T) * (∑ d ∈ Finset.Icc 1 N₀, 1 / (d : ℝ)) := hstep
      _ ≤ C_EM * Real.sqrt (y₀ / T) * ((1 / Real.log 2 + 1) * Real.log (2 + T / y₀)) := by gcongr
      _ = C₂ * Real.sqrt (y₀ / T) * Real.log (2 + T / y₀) := by dsimp only [C₂]; ring
  -- Piece C: Mobius tail bound
  have hpiece3 : |Main_M₀ - 1| ≤ C₃ * Real.sqrt (y₀ / T) := by
    have htail := moebius_main_term_sub_one_bound hM₀_ge_one
    have h2_div_M₀ : 2 / M₀ = (2 / Real.sqrt 2) * Real.sqrt (y₀ / T) := by
      have hprod : M₀ * Real.sqrt (y₀ / T) = Real.sqrt 2 := by
        dsimp only [M₀]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
      rw [div_eq_iff hM₀_pos.ne']
      symm
      calc (2 / Real.sqrt 2) * Real.sqrt (y₀ / T) * M₀
          = (2 / Real.sqrt 2) * (M₀ * Real.sqrt (y₀ / T)) := by ring
        _ = (2 / Real.sqrt 2) * Real.sqrt 2 := by rw [hprod]
        _ = 2 := div_mul_cancel₀ 2 (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc |Main_M₀ - 1| ≤ (Real.pi ^ 2 / 6) * (2 / M₀) := htail
      _ = C₃ * Real.sqrt (y₀ / T) := by
          rw [h2_div_M₀]
          dsimp only [C₃]
          ring
  -- Final triangle inequality
  have hdecomp : eisenstein T z - 1 =
      (∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) * (S_d d - H_d d)) +
      (∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) *
        (H_d d - (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2))) +
      (Main_M₀ - 1) := by
    rw [heis_eq]
    dsimp only [S_d, H_d, Main_M₀]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum_eq :
        (∑ d ∈ Finset.Icc 1 N₀,
          ((ArithmeticFunction.moebius d : ℝ) *
            ((∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))),
                ∑' n' : ℤ, g d m' ((m' : ℝ) * x + (n' : ℝ))) -
              (∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))), h_fn d (m' : ℝ))) +
            (ArithmeticFunction.moebius d : ℝ) *
              ((∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))), h_fn d (m' : ℝ)) -
                (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2)))) +
        (∑ d ∈ Finset.Icc 1 N₀,
          (Real.pi ^ 2 / 6) * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)) =
        ∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) *
          (∑ m' ∈ Finset.Icc 1 (Nat.floor (M₀ / (d : ℝ))),
            ∑' n' : ℤ, g d m' ((m' : ℝ) * x + (n' : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    linarith
  have htri : |eisenstein T z - 1| ≤
      |∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) * (S_d d - H_d d)| +
      |∑ d ∈ Finset.Icc 1 N₀, (ArithmeticFunction.moebius d : ℝ) *
        (H_d d - (Real.pi ^ 2 / 6) * (1 / (d : ℝ) ^ 2))| +
      |Main_M₀ - 1| := by
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h1_le_log : 1 ≤ Real.log (2 + T / y₀) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr hlog_ge
  have hC13_nonneg : 0 ≤ (C₁ + C₃) * Real.sqrt (y₀ / T) := by
    have hC₁ : 0 ≤ C₁ := by positivity
    have hC₃ : 0 ≤ C₃ := by positivity
    positivity
  calc |eisenstein T z - 1|
      ≤ C₁ * Real.sqrt (y₀ / T) +
          C₂ * Real.sqrt (y₀ / T) * Real.log (2 + T / y₀) +
          C₃ * Real.sqrt (y₀ / T) := by linarith [htri, hpiece1, hpiece2, hpiece3]
    _ = ((C₁ + C₃) * Real.sqrt (y₀ / T)) * 1 +
          C₂ * Real.sqrt (y₀ / T) * Real.log (2 + T / y₀) := by ring
    _ ≤ ((C₁ + C₃) * Real.sqrt (y₀ / T)) * (Real.log (2 + T / y₀) / Real.log 2) +
          C₂ * Real.sqrt (y₀ / T) * Real.log (2 + T / y₀) := by gcongr
    _ = (((C₁ + C₃) / Real.log 2 + C₂) * Real.sqrt (y₀ / T)) * Real.log (2 + T / y₀) := by ring
    _ ≤ (C₀ * Real.sqrt (y₀ / T)) * Real.log (2 + T / y₀) := by
        dsimp only [C₀]
        have hsq_nonneg : 0 ≤ Real.sqrt (y₀ / T) := Real.sqrt_nonneg _
        have hlog_nonneg : 0 ≤ Real.log (2 + T / y₀) := hlog_pos.le
        nlinarith
    _ = C₀ * Real.sqrt (z.im / T) * Real.log (2 + T / z.im) := by rfl

end Cl3DhN2Lattice
end
