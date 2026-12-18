-- Adapted from o046 x0120 d084a4a, WeightBound/Comparison.lean
import Submission.Obl.Clifford__trialWeight.WeightBound.Encoding

/-! ## Comparing the Bernstein surface with a small Laurent table -/
open Set
set_option autoImplicit false
set_option exponentiation.threshold 2048
namespace Submission.Obl.Clifford__trialWeight.Bezier
open Submission.Obl.Clifford__trialGrowth
open Series Tensor Pack

def large : Grid := ⟨55,55,760,90,80,0⟩

def compareTest (c : Controls) (l : Rows) :=
  let x : ℤ := bit large.radix
  let v := number x (x^large.width) 55 c - (bit 188:ℤ) * Series.number large 0 0 l
  magnitude large.b ((2*large.n+1)*large.width) v * 10^6 ≤ 2^268

noncomputable section

def diffPoly (c : Controls) (l : Rows) :=
  poly c 55 0 0 - (2^188 : ℤ) • entry large 0 0 l

variable {c : Controls} {l : Rows} {s t : ℝ}

theorem comparison_code (h : compareTest c l) :
    magnitude large.b ((2*large.n+1)*large.width)
      (enc large.radix large.width (diffPoly c l)) * 10^6 ≤ 2^268 := by
  unfold compareTest at h
  dsimp only at h
  rw [diffPoly,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,Series.number_eq,eval_poly]
  simpa only [bit_eq,Nat.cast_pow,Nat.cast_ofNat,number_eq] using h

theorem diff_eval (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hl : fits large (2^90) l) :
    eval (wave t) (wave s) (diffPoly c l) = wave t ^ 55 * wave s ^ 55 * 2^268 *
      (surface 55 (control c) (s,((s*(2*t-1):ℝ):ℂ)) - (Repair.table 80 l (t,s) : ℂ)) := by
  obtain ⟨h1,h2⟩ := fits_iff.mp hl
  rw [diffPoly,map_sub,map_zsmul,zsmul_eq_mul,polarized hs ht,
    eval_entry large 0 0 l h1 (fun a ha => (h2 a ha).1) ht hs]
  simp only [surface,Repair.table,large,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Int.cast_pow,Int.cast_ofNat,mul_pow]
  ring

theorem comparison (hc : Certified (control c)) (hl : fits large (2^90) l)
    (h : compareTest c l) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖surface 55 (control c) (s,((s*(2*t-1):ℝ):ℂ)) - (Repair.table 80 l (t,s) : ℂ)‖ ≤
      1/10^6 := by
  have he := (height (k := 0) (i := 0) (d := 55) hc (by decide) (by decide)).sub
    ((entry_data 0 0 hl).smul ((2:ℤ)^188))
  have hh := he.norm_mass (b := large.b) (w := large.width) (by decide)
    (by decide +kernel) (by decide +kernel) (norm_wave t) (norm_wave s)
  change ‖eval (wave t) (wave s) (diffPoly c l)‖ ≤
    (magnitude large.b ((2*large.n+1)*large.width)
      (enc large.radix large.width (diffPoly c l)) : ℝ) at hh
  rw [diff_eval hs ht hl,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,
    norm_wave,norm_wave,one_pow,one_mul,one_mul,Complex.norm_ofNat] at hh
  have hv : (magnitude large.b ((2*large.n+1)*large.width)
      (enc large.radix large.width (diffPoly c l)) : ℝ) * 10^6 ≤ 2^268 := by
    exact_mod_cast comparison_code h
  linarith only [hh,hv]

end
end Submission.Obl.Clifford__trialWeight.Bezier
