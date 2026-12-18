-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Enclosure.lean
import Submission.Obl.Clifford__trialRealBound.Load
import Submission.Obl.Clifford__trialRealBound.Checks
import Submission.Obl.Clifford__trialGrowth.Certificate

/-! # Uniform residual bound for the table with 248 fractional bits -/

open Set
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Packed
open Rounded Tensor Pack Compute Series

theorem basic_read (s x : ℝ) :
    Compute.read g o 0 0 s x = 1 ∧ Compute.read g c 0 0 s x = 5/32 ∧
    Compute.read g d 0 0 s x = 3/2 ∧ Compute.read g sRow 0 0 s x = s ∧
    Compute.read g xRow 0 0 s x = x := by
  delta Compute.read func scalar
  norm_num [repeatDiff,run,rest,o,c,d,sRow,xRow,g,Grid.unit,bit_eq]
  delta cheb
  norm_num
  constructor <;> ring

theorem load_eq {L : Rows} {i j : ℕ} {v : ℤ} (he : code g i j L = v) :
    load g L i j = Z v := by
  rw [load,he]
  rfl

open scoped Grid

set_option maxHeartbeats 1200000 in
theorem estimate {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |Submission.Lib.CliffordLaurent.Candidate.polynomial s x
       (jet (sectionAt g input 0 0) (s,x))| * ((6*10^45:ℕ):ℝ) ≤ 1 := by
  obtain ⟨⟨fo,ho,eo⟩,⟨fc,hc,ec⟩,⟨fd,hd,ed⟩,⟨fs,h₁,e₁⟩,⟨ft,h₂,e₂⟩⟩ := basics
  obtain ⟨h00,e00⟩ := loads rad_ready.1
  obtain ⟨h10,e10⟩ := loads rad_ready.2.1
  obtain ⟨h20,e20⟩ := loads rad_ready.2.2
  obtain ⟨h01,e01⟩ := loads ang_ready.1
  obtain ⟨h02,e02⟩ := loads ang_ready.2.1
  obtain ⟨h11,e11⟩ := loads ang_ready.2.2
  let a : Point g := ⟨s,x,hs,hx,by decide +kernel⟩
  have hz := pair_bound (m := 6*10^45) hint86 hint103 hint112 hint143 (give a fo 0 0 ho) (give a fc 0 0 hc)
    (give a fd 0 0 hd) (give a fs 0 0 h₁) (give a ft 0 0 h₂)
    (give a fits_input 0 0 h00) (give a fits_input 1 0 h10)
    (give a fits_input 0 1 h01) (give a fits_input 2 0 h20)
    (give a fits_input 0 2 h02) (give a fits_input 1 1 h11)
  simp only [Candidate.rep_code,Candidate.rep_real] at hz
  rw [load_eq eo,load_eq ec,load_eq ed,load_eq e₁,load_eq e₂,
    load_eq e00,load_eq e10,load_eq e01,load_eq e20,load_eq e02,load_eq e11] at hz
  specialize hz numerator_bound
  dsimp only [a] at hz
  obtain ⟨b₁,b₂,b₃,b₄,b₅⟩ := basic_read s x
  rw [b₁,b₂,b₃,b₄,b₅] at hz
  rw [jet_read]
  delta Submission.Lib.CliffordLaurent.Candidate.polynomial
  dsimp only
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hz

theorem uniform {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |Submission.Lib.CliffordLaurent.Candidate.polynomial s x
       (jet (sectionAt g input 0 0) (s,x))| ≤ 19/10^47 := by
  have he := estimate hs hx
  norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  linarith

end Submission.Obl.Clifford__trialRealBound.Packed
