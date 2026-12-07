import Submission.P2M.Context_105154e3d9f5401eaf17d11ce663cc11
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_local_power_normal_form
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
                                                                           
                                              
                          

open Geometry.Equichordal
open Topology Filter Metric Set

private theorem pow_eq_pow_iff_exists_exp_mul
    (n : ℕ) (hn : 0 < n) (a b : ℂ) :
    a ^ n = b ^ n ↔
      ∃ i : Fin n,
        b = Complex.exp
          (2 * Real.pi * Complex.I * (i.1 : ℂ) / (n : ℂ)) * a := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hζpow (i : ℕ) : ζ ^ i = Complex.exp
      (2 * Real.pi * Complex.I * (i : ℂ) / (n : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  constructor
  · intro h
    by_cases ha : a = 0
    · have hbpow : b ^ n = 0 := by
        rw [← h, ha, zero_pow hn.ne']
      have hb : b = 0 := (pow_eq_zero_iff hn.ne').mp hbpow
      exact ⟨⟨0, hn⟩, by simp [ha, hb]⟩
    · have hu : (b / a) ^ n = 1 := by
        rw [div_pow, ← h, div_self (pow_ne_zero n ha)]
      obtain ⟨i, hi, hui⟩ := hζ.eq_pow_of_pow_eq_one hu
      refine ⟨⟨i, hi⟩, ?_⟩
      calc
        b = (b / a) * a := (div_mul_cancel₀ b ha).symm
        _ = ζ ^ i * a := by rw [hui]
        _ = Complex.exp
            (2 * Real.pi * Complex.I * (i : ℂ) / (n : ℂ)) * a := by rw [hζpow]
  · rintro ⟨i, rfl⟩
    rw [mul_pow, ← hζpow]
    have hz : (ζ ^ i.1) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm i.1 n, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hz, one_mul]

theorem _root_.P2M_Sol_853e938df2f242fc89694a032996c9f6.solution (f : ℂ → ℂ) (a : ℂ)
    (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ n : ℕ, 0 < n ∧
      analyticOrderAt (fun z => f z - f a) a = (n : ℕ∞) ∧
      ∃ r > 0, ∃ φ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (ball 0 r) ∧ InjOn φ (ball 0 r) ∧ φ 0 = a ∧
        Filter.map φ (𝓝 0) = 𝓝 a ∧ MapsTo φ (ball 0 r) V ∧
        (∀ z ∈ ball 0 r, f (φ z) = f a + z ^ n) ∧
        (∀ z ∈ ball 0 r, ∀ w ∈ ball 0 r,
          f (φ z) = f (φ w) ↔
            ∃ i : Fin n, w = Complex.exp
              (2 * Real.pi * Complex.I * (i.1 : ℂ) / (n : ℂ)) * z) := by
  obtain ⟨n, hn, horder, e, ha, hsource, he0, _, heinv, heq⟩ :=
    analyticAt_local_power_normal_form f a hf hnonconst V hV
  have h0target : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds h0target)
  have hφ0 : e.symm 0 = a := by
    rw [← he0]
    exact e.left_inv ha
  have hφeq (z : ℂ) (hz : z ∈ ball 0 r) : f (e.symm z) = f a + z ^ n := by
    have h := heq (e.symm z) (e.map_target (hball hz))
    rwa [e.right_inv (hball hz)] at h
  refine ⟨n, hn, horder, r, hr, e.symm, heinv.mono hball,
    e.symm.injOn.mono hball, hφ0, ?_, ?_, hφeq, ?_⟩
  · simpa only [he0] using e.symm_map_nhds_eq ha
  · intro z hz
    exact hsource (e.map_target (hball hz))
  · intro z hz w hw
    rw [hφeq z hz, hφeq w hw, add_left_cancel_iff]
    exact pow_eq_pow_iff_exists_exp_mul n hn z w

