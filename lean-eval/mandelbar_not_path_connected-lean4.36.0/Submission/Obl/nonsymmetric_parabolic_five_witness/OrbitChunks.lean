import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.JetCertificate

open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

theorem orbit_chunk_0 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-1177787361943953829856741 / 1000000000000000000000000), (447 / 2500)⟩ : ℂ)‖ ≤ (1 / 1000000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-58908437849 / 50000000000), (178707906733 / 1000000000000)⟩ : ℂ)‖ ≤ (13 / 1000000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(177426268011 / 1000000000000), (599976760631 / 1000000000000)⟩ : ℂ)‖ ≤ (1 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-1177787361943953829856741 / 1000000000000000000000000), (447 / 2500)⟩ : ℂ)) (a' := (⟨(177426268011 / 1000000000000), (599976760631 / 1000000000000)⟩ : ℂ))
      (B := (11913 / 10000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-1506279394661 / 1000000000000), (-4262909383 / 125000000000)⟩ : ℂ)‖ ≤ (9 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(177426268011 / 1000000000000), (599976760631 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1506279394661 / 1000000000000), (-4262909383 / 125000000000)⟩ : ℂ))
      (B := (6257 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(544963609733 / 500000000000), (76061878961 / 1000000000000)⟩ : ℂ)‖ ≤ (3 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-1506279394661 / 1000000000000), (-4262909383 / 125000000000)⟩ : ℂ)) (a' := (⟨(544963609733 / 500000000000), (76061878961 / 1000000000000)⟩ : ℂ))
      (B := (15067 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(2184286179 / 500000000000), (12996175513 / 1000000000000)⟩ : ℂ)‖ ≤ (17 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(544963609733 / 500000000000), (76061878961 / 1000000000000)⟩ : ℂ)) (a' := (⟨(2184286179 / 500000000000), (12996175513 / 1000000000000)⟩ : ℂ))
      (B := (5463 / 5000)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-1177937178097 / 1000000000000), (89343225267 / 500000000000)⟩ : ℂ)‖ ≤ (1 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(2184286179 / 500000000000), (12996175513 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1177937178097 / 1000000000000), (89343225267 / 500000000000)⟩ : ℂ))
      (B := (69 / 5000)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(35563957199 / 200000000000), (149940706653 / 250000000000)⟩ : ℂ)‖ ≤ (3 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-1177937178097 / 1000000000000), (89343225267 / 500000000000)⟩ : ℂ)) (a' := (⟨(35563957199 / 200000000000), (149940706653 / 250000000000)⟩ : ℂ))
      (B := (2383 / 2000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-752941466919 / 500000000000), (-4312424369 / 125000000000)⟩ : ℂ)‖ ≤ (9 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(35563957199 / 200000000000), (149940706653 / 250000000000)⟩ : ℂ)) (a' := (⟨(-752941466919 / 500000000000), (-4312424369 / 125000000000)⟩ : ℂ))
      (B := (391 / 625)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(1088705840229 / 1000000000000), (18723974957 / 250000000000)⟩ : ℂ)‖ ≤ (57 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-752941466919 / 500000000000), (-4312424369 / 125000000000)⟩ : ℂ)) (a' := (⟨(1088705840229 / 1000000000000), (18723974957 / 250000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(941824397 / 500000000000), (245637389 / 15625000000)⟩ : ℂ)‖ ≤ (127 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(1088705840229 / 1000000000000), (18723974957 / 250000000000)⟩ : ℂ)) (a' := (⟨(941824397 / 500000000000), (245637389 / 15625000000)⟩ : ℂ))
      (B := (10913 / 10000)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-58901547857 / 50000000000), (35748155019 / 200000000000)⟩ : ℂ)‖ ≤ (7 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(941824397 / 500000000000), (245637389 / 15625000000)⟩ : ℂ)) (a' := (⟨(-58901547857 / 50000000000), (35748155019 / 200000000000)⟩ : ℂ))
      (B := (159 / 10000)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(35604261871 / 200000000000), (59992433273 / 100000000000)⟩ : ℂ)‖ ≤ (19 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-58901547857 / 50000000000), (35748155019 / 200000000000)⟩ : ℂ)) (a' := (⟨(35604261871 / 200000000000), (59992433273 / 100000000000)⟩ : ℂ))
      (B := (2979 / 2500)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-1506004980361 / 1000000000000), (-34798630453 / 1000000000000)⟩ : ℂ)‖ ≤ (13 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(35604261871 / 200000000000), (59992433273 / 100000000000)⟩ : ℂ)) (a' := (⟨(-1506004980361 / 1000000000000), (-34798630453 / 1000000000000)⟩ : ℂ))
      (B := (3129 / 5000)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(1089052694247 / 1000000000000), (9248272307 / 125000000000)⟩ : ℂ)‖ ≤ (81 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-1506004980361 / 1000000000000), (-34798630453 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1089052694247 / 1000000000000), (9248272307 / 125000000000)⟩ : ℂ))
      (B := (3013 / 2000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(27744543 / 10000000000), (17650306031 / 1000000000000)⟩ : ℂ)‖ ≤ (179 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(1089052694247 / 1000000000000), (9248272307 / 125000000000)⟩ : ℂ)) (a' := (⟨(27744543 / 10000000000), (17650306031 / 1000000000000)⟩ : ℂ))
      (B := (2729 / 2500)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-23561823953 / 20000000000), (35740412013 / 200000000000)⟩ : ℂ)‖ ≤ (9 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(27744543 / 10000000000), (17650306031 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-23561823953 / 20000000000), (35740412013 / 200000000000)⟩ : ℂ))
      (B := (179 / 10000)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(35635416353 / 200000000000), (599854647929 / 1000000000000)⟩ : ℂ)‖ ≤ (3 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-23561823953 / 20000000000), (35740412013 / 200000000000)⟩ : ℂ)) (a' := (⟨(35635416353 / 200000000000), (599854647929 / 1000000000000)⟩ : ℂ))
      (B := (2979 / 2500)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-37646647203 / 25000000000), (-17480350651 / 500000000000)⟩ : ℂ)‖ ≤ (33 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(35635416353 / 200000000000), (599854647929 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-37646647203 / 25000000000), (-17480350651 / 500000000000)⟩ : ℂ))
      (B := (3129 / 5000)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(136077807553 / 125000000000), (73507744969 / 1000000000000)⟩ : ℂ)‖ ≤ (51 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-37646647203 / 25000000000), (-17480350651 / 500000000000)⟩ : ℂ)) (a' := (⟨(136077807553 / 125000000000), (73507744969 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(76324433 / 40000000000), (18755635623 / 1000000000000)⟩ : ℂ)‖ ≤ (9 / 40000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(136077807553 / 125000000000), (73507744969 / 1000000000000)⟩ : ℂ)) (a' := (⟨(76324433 / 40000000000), (18755635623 / 1000000000000)⟩ : ℂ))
      (B := (682 / 625)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-47125419797 / 40000000000), (178728424337 / 1000000000000)⟩ : ℂ)‖ ≤ (11 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(76324433 / 40000000000), (18755635623 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-47125419797 / 40000000000), (178728424337 / 1000000000000)⟩ : ℂ))
      (B := (189 / 10000)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(22284004099 / 125000000000), (599932601327 / 1000000000000)⟩ : ℂ)‖ ≤ (29 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-47125419797 / 40000000000), (178728424337 / 1000000000000)⟩ : ℂ)) (a' := (⟨(22284004099 / 125000000000), (599932601327 / 1000000000000)⟩ : ℂ))
      (B := (11917 / 10000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-1505925570403 / 1000000000000), (-17551204377 / 500000000000)⟩ : ℂ)‖ ≤ (39 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(22284004099 / 125000000000), (599932601327 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1505925570403 / 1000000000000), (-17551204377 / 500000000000)⟩ : ℂ))
      (B := (6259 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(1088792282549 / 1000000000000), (73076770149 / 1000000000000)⟩ : ℂ)‖ ≤ (3 / 25000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-1505925570403 / 1000000000000), (-17551204377 / 500000000000)⟩ : ℂ)) (a' := (⟨(1088792282549 / 1000000000000), (73076770149 / 1000000000000)⟩ : ℂ))
      (B := (1883 / 1250)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(2341058259 / 1000000000000), (2458644157 / 125000000000)⟩ : ℂ)‖ ≤ (33 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(1088792282549 / 1000000000000), (73076770149 / 1000000000000)⟩ : ℂ)) (a' := (⟨(2341058259 / 1000000000000), (2458644157 / 125000000000)⟩ : ℂ))
      (B := (10913 / 10000)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-58908437849 / 50000000000), (178707906733 / 1000000000000)⟩ : ℂ)‖ ≤ (13 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(2341058259 / 1000000000000), (2458644157 / 125000000000)⟩ : ℂ)) (a' := (⟨(-58908437849 / 50000000000), (178707906733 / 1000000000000)⟩ : ℂ))
      (B := (199 / 10000)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_1 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-58908437849 / 50000000000), (178707906733 / 1000000000000)⟩ : ℂ)‖ ≤ (13 / 1000000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-147282720291 / 125000000000), (178720398547 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 1000000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(178357742051 / 1000000000000), (149974036169 / 250000000000)⟩ : ℂ)‖ ≤ (33 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-58908437849 / 50000000000), (178707906733 / 1000000000000)⟩ : ℂ)) (a' := (⟨(178357742051 / 1000000000000), (149974036169 / 250000000000)⟩ : ℂ))
      (B := (11917 / 10000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-94115703887 / 62500000000), (-35192243659 / 1000000000000)⟩ : ℂ)‖ ≤ (11 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(178357742051 / 1000000000000), (149974036169 / 250000000000)⟩ : ℂ)) (a' := (⟨(-94115703887 / 62500000000), (-35192243659 / 1000000000000)⟩ : ℂ))
      (B := (6259 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(68035135493 / 62500000000), (72811430933 / 1000000000000)⟩ : ℂ)‖ ≤ (27 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-94115703887 / 62500000000), (-35192243659 / 1000000000000)⟩ : ℂ)) (a' := (⟨(68035135493 / 62500000000), (72811430933 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(1878726939 / 1000000000000), (20280461793 / 1000000000000)⟩ : ℂ)‖ ≤ (297 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(68035135493 / 62500000000), (72811430933 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1878726939 / 1000000000000), (20280461793 / 1000000000000)⟩ : ℂ))
      (B := (1091 / 1000)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-58909756473 / 50000000000), (1787237971 / 10000000000)⟩ : ℂ)‖ ≤ (3 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(1878726939 / 1000000000000), (20280461793 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-58909756473 / 50000000000), (1787237971 / 10000000000)⟩ : ℂ))
      (B := (51 / 2500)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(178414205489 / 1000000000000), (149985753631 / 250000000000)⟩ : ℂ)‖ ≤ (19 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-58909756473 / 50000000000), (1787237971 / 10000000000)⟩ : ℂ)) (a' := (⟨(178414205489 / 1000000000000), (149985753631 / 250000000000)⟩ : ℂ))
      (B := (11917 / 10000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-15058873539 / 10000000000), (-705534251 / 20000000000)⟩ : ℂ)‖ ≤ (1 / 20000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(178414205489 / 1000000000000), (149985753631 / 250000000000)⟩ : ℂ)) (a' := (⟨(-15058873539 / 10000000000), (-705534251 / 20000000000)⟩ : ℂ))
      (B := (313 / 500)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(272166228561 / 250000000000), (9069311171 / 125000000000)⟩ : ℂ)‖ ≤ (153 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-15058873539 / 10000000000), (-705534251 / 20000000000)⟩ : ℂ)) (a' := (⟨(272166228561 / 250000000000), (9069311171 / 125000000000)⟩ : ℂ))
      (B := (1883 / 1250)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(1069889817 / 500000000000), (5206236527 / 250000000000)⟩ : ℂ)‖ ≤ (21 / 62500000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(272166228561 / 250000000000), (9069311171 / 125000000000)⟩ : ℂ)) (a' := (⟨(1069889817 / 500000000000), (5206236527 / 250000000000)⟩ : ℂ))
      (B := (10911 / 10000)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-1178216461667 / 1000000000000), (178710878409 / 1000000000000)⟩ : ℂ)‖ ≤ (17 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(1069889817 / 500000000000), (5206236527 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1178216461667 / 1000000000000), (178710878409 / 1000000000000)⟩ : ℂ))
      (B := (21 / 1000)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(178469090537 / 1000000000000), (599920197641 / 1000000000000)⟩ : ℂ)‖ ≤ (43 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-1178216461667 / 1000000000000), (178710878409 / 1000000000000)⟩ : ℂ)) (a' := (⟨(178469090537 / 1000000000000), (599920197641 / 1000000000000)⟩ : ℂ))
      (B := (11917 / 10000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-376460097301 / 250000000000), (-4416803017 / 125000000000)⟩ : ℂ)‖ ≤ (7 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(178469090537 / 1000000000000), (599920197641 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-376460097301 / 250000000000), (-4416803017 / 125000000000)⟩ : ℂ))
      (B := (313 / 500)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(217703878857 / 200000000000), (72383994013 / 1000000000000)⟩ : ℂ)‖ ≤ (171 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-376460097301 / 250000000000), (-4416803017 / 125000000000)⟩ : ℂ)) (a' := (⟨(217703878857 / 200000000000), (72383994013 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(1847667201 / 1000000000000), (10608618681 / 500000000000)⟩ : ℂ)‖ ≤ (47 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(217703878857 / 200000000000), (72383994013 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1847667201 / 1000000000000), (10608618681 / 500000000000)⟩ : ℂ))
      (B := (1091 / 1000)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-1178234119231 / 1000000000000), (178721595213 / 1000000000000)⟩ : ℂ)‖ ≤ (19 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(1847667201 / 1000000000000), (10608618681 / 500000000000)⟩ : ℂ)) (a' := (⟨(-1178234119231 / 1000000000000), (178721595213 / 1000000000000)⟩ : ℂ))
      (B := (213 / 10000)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(178506869181 / 1000000000000), (599951762647 / 1000000000000)⟩ : ℂ)‖ ≤ (3 / 62500000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-1178234119231 / 1000000000000), (178721595213 / 1000000000000)⟩ : ℂ)) (a' := (⟨(178506869181 / 1000000000000), (599951762647 / 1000000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-752932388551 / 500000000000), (-35391021619 / 1000000000000)⟩ : ℂ)‖ ≤ (63 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(178506869181 / 1000000000000), (599951762647 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-752932388551 / 500000000000), (-35391021619 / 1000000000000)⟩ : ℂ))
      (B := (313 / 500)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(1088588840561 / 1000000000000), (72211814237 / 1000000000000)⟩ : ℂ)‖ ≤ (3 / 15625000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-752932388551 / 500000000000), (-35391021619 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088588840561 / 1000000000000), (72211814237 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(404751147 / 200000000000), (2158204973 / 100000000000)⟩ : ℂ)‖ ≤ (421 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(1088588840561 / 1000000000000), (72211814237 / 1000000000000)⟩ : ℂ)) (a' := (⟨(404751147 / 200000000000), (2158204973 / 100000000000)⟩ : ℂ))
      (B := (1091 / 1000)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-1178249051227 / 1000000000000), (89356323203 / 500000000000)⟩ : ℂ)‖ ≤ (21 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(404751147 / 200000000000), (2158204973 / 100000000000)⟩ : ℂ)) (a' := (⟨(-1178249051227 / 1000000000000), (89356323203 / 500000000000)⟩ : ℂ))
      (B := (217 / 10000)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(44636313697 / 250000000000), (29996800607 / 50000000000)⟩ : ℂ)‖ ≤ (53 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-1178249051227 / 1000000000000), (89356323203 / 500000000000)⟩ : ℂ)) (a' := (⟨(44636313697 / 250000000000), (29996800607 / 50000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-1505832172599 / 1000000000000), (-1107233009 / 31250000000)⟩ : ℂ)‖ ≤ (69 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(44636313697 / 250000000000), (29996800607 / 50000000000)⟩ : ℂ)) (a' := (⟨(-1505832172599 / 1000000000000), (-1107233009 / 31250000000)⟩ : ℂ))
      (B := (313 / 500)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(272121945499 / 250000000000), (72092346399 / 1000000000000)⟩ : ℂ)‖ ≤ (21 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-1505832172599 / 1000000000000), (-1107233009 / 31250000000)⟩ : ℂ)) (a' := (⟨(272121945499 / 250000000000), (72092346399 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(1820983201 / 1000000000000), (21856723539 / 1000000000000)⟩ : ℂ)‖ ≤ (461 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(272121945499 / 250000000000), (72092346399 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1820983201 / 1000000000000), (21856723539 / 1000000000000)⟩ : ℂ))
      (B := (10909 / 10000)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-147282720291 / 125000000000), (178720398547 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(1820983201 / 1000000000000), (21856723539 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-147282720291 / 125000000000), (178720398547 / 1000000000000)⟩ : ℂ))
      (B := (11 / 500)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_2 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-147282720291 / 125000000000), (178720398547 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 1000000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-294576344159 / 250000000000), (44678804683 / 250000000000)⟩ : ℂ)‖ ≤ (1 / 31250000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(44643109441 / 250000000000), (74994852939 / 125000000000)⟩ : ℂ)‖ ≤ (57 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-147282720291 / 125000000000), (178720398547 / 1000000000000)⟩ : ℂ)) (a' := (⟨(44643109441 / 250000000000), (74994852939 / 125000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-60233993453 / 40000000000), (-7094443869 / 200000000000)⟩ : ℂ)‖ ≤ (37 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(44643109441 / 250000000000), (74994852939 / 125000000000)⟩ : ℂ)) (a' := (⟨(-60233993453 / 40000000000), (-7094443869 / 200000000000)⟩ : ℂ))
      (B := (313 / 500)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(1088538089271 / 1000000000000), (7196832861 / 100000000000)⟩ : ℂ)‖ ≤ (9 / 40000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-60233993453 / 40000000000), (-7094443869 / 200000000000)⟩ : ℂ)) (a' := (⟨(1088538089271 / 1000000000000), (7196832861 / 100000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(1948369527 / 1000000000000), (11059733087 / 500000000000)⟩ : ℂ)‖ ≤ (493 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(1088538089271 / 1000000000000), (7196832861 / 100000000000)⟩ : ℂ)) (a' := (⟨(1948369527 / 1000000000000), (11059733087 / 500000000000)⟩ : ℂ))
      (B := (1091 / 1000)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-147284104573 / 125000000000), (44678451553 / 250000000000)⟩ : ℂ)‖ ≤ (3 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(1948369527 / 1000000000000), (11059733087 / 500000000000)⟩ : ℂ)) (a' := (⟨(-147284104573 / 125000000000), (44678451553 / 250000000000)⟩ : ℂ))
      (B := (223 / 10000)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(178600890957 / 1000000000000), (149986811691 / 250000000000)⟩ : ℂ)‖ ≤ (3 / 50000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-147284104573 / 125000000000), (44678451553 / 250000000000)⟩ : ℂ)) (a' := (⟨(178600890957 / 1000000000000), (149986811691 / 250000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-1505825782593 / 1000000000000), (-17751112799 / 500000000000)⟩ : ℂ)‖ ≤ (39 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(178600890957 / 1000000000000), (149986811691 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1505825782593 / 1000000000000), (-17751112799 / 500000000000)⟩ : ℂ))
      (B := (313 / 500)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(217692703511 / 200000000000), (7187966671 / 100000000000)⟩ : ℂ)‖ ≤ (237 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-1505825782593 / 1000000000000), (-17751112799 / 500000000000)⟩ : ℂ)) (a' := (⟨(217692703511 / 200000000000), (7187966671 / 100000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(899390309 / 500000000000), (2790401283 / 125000000000)⟩ : ℂ)‖ ≤ (13 / 25000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(217692703511 / 200000000000), (7187966671 / 100000000000)⟩ : ℂ)) (a' := (⟨(899390309 / 500000000000), (2790401283 / 125000000000)⟩ : ℂ))
      (B := (10909 / 10000)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-1178282452049 / 1000000000000), (44679922721 / 250000000000)⟩ : ℂ)‖ ≤ (13 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(899390309 / 500000000000), (2790401283 / 125000000000)⟩ : ℂ)) (a' := (⟨(-1178282452049 / 1000000000000), (44679922721 / 250000000000)⟩ : ℂ))
      (B := (14 / 625)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(178621446953 / 1000000000000), (74995568901 / 125000000000)⟩ : ℂ)‖ ≤ (1 / 15625000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-1178282452049 / 1000000000000), (44679922721 / 250000000000)⟩ : ℂ)) (a' := (⟨(178621446953 / 1000000000000), (74995568901 / 125000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-1505839203339 / 1000000000000), (-7106614503 / 200000000000)⟩ : ℂ)‖ ≤ (83 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(178621446953 / 1000000000000), (74995568901 / 125000000000)⟩ : ℂ)) (a' := (⟨(-1505839203339 / 1000000000000), (-7106614503 / 200000000000)⟩ : ℂ))
      (B := (313 / 500)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(544250872563 / 500000000000), (4486613299 / 62500000000)⟩ : ℂ)‖ ≤ (253 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-1505839203339 / 1000000000000), (-7106614503 / 200000000000)⟩ : ℂ)) (a' := (⟨(544250872563 / 500000000000), (4486613299 / 62500000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(1895484281 / 1000000000000), (22522035019 / 1000000000000)⟩ : ℂ)‖ ≤ (277 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(544250872563 / 500000000000), (4486613299 / 62500000000)⟩ : ℂ)) (a' := (⟨(1895484281 / 1000000000000), (22522035019 / 1000000000000)⟩ : ℂ))
      (B := (10909 / 10000)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-235658202229 / 200000000000), (178714619673 / 1000000000000)⟩ : ℂ)‖ ≤ (7 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(1895484281 / 1000000000000), (22522035019 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-235658202229 / 200000000000), (178714619673 / 1000000000000)⟩ : ℂ))
      (B := (227 / 10000)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(44660857429 / 250000000000), (299977829921 / 500000000000)⟩ : ℂ)‖ ≤ (69 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-235658202229 / 200000000000), (178714619673 / 1000000000000)⟩ : ℂ)) (a' := (⟨(44660857429 / 250000000000), (299977829921 / 500000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-75291034037 / 50000000000), (-35556273503 / 1000000000000)⟩ : ℂ)‖ ≤ (89 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(44660857429 / 250000000000), (299977829921 / 500000000000)⟩ : ℂ)) (a' := (⟨(-75291034037 / 50000000000), (-35556273503 / 1000000000000)⟩ : ℂ))
      (B := (313 / 500)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(217688862403 / 200000000000), (35858628029 / 500000000000)⟩ : ℂ)‖ ≤ (271 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-75291034037 / 50000000000), (-35556273503 / 1000000000000)⟩ : ℂ)) (a' := (⟨(217688862403 / 200000000000), (35858628029 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(1780293597 / 1000000000000), (22679521141 / 1000000000000)⟩ : ℂ)‖ ≤ (297 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(217688862403 / 200000000000), (35858628029 / 500000000000)⟩ : ℂ)) (a' := (⟨(1780293597 / 1000000000000), (22679521141 / 1000000000000)⟩ : ℂ))
      (B := (10909 / 10000)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-589149276589 / 500000000000), (178719247587 / 1000000000000)⟩ : ℂ)‖ ≤ (3 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(1780293597 / 1000000000000), (22679521141 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-589149276589 / 500000000000), (178719247587 / 1000000000000)⟩ : ℂ))
      (B := (57 / 2500)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(178659549019 / 1000000000000), (299984630857 / 500000000000)⟩ : ℂ)‖ ≤ (37 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-589149276589 / 500000000000), (178719247587 / 1000000000000)⟩ : ℂ)) (a' := (⟨(178659549019 / 1000000000000), (299984630857 / 500000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-150583124249 / 100000000000), (-17790237723 / 500000000000)⟩ : ℂ)‖ ≤ (19 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(178659549019 / 1000000000000), (299984630857 / 500000000000)⟩ : ℂ)) (a' := (⟨(-150583124249 / 100000000000), (-17790237723 / 500000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(544237199341 / 500000000000), (35821808451 / 500000000000)⟩ : ℂ)‖ ≤ (289 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-150583124249 / 100000000000), (-17790237723 / 500000000000)⟩ : ℂ)) (a' := (⟨(544237199341 / 500000000000), (35821808451 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(1856346799 / 1000000000000), (11417757173 / 500000000000)⟩ : ℂ)‖ ≤ (633 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(544237199341 / 500000000000), (35821808451 / 500000000000)⟩ : ℂ)) (a' := (⟨(1856346799 / 1000000000000), (11417757173 / 500000000000)⟩ : ℂ))
      (B := (10909 / 10000)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-294576344159 / 250000000000), (44678804683 / 250000000000)⟩ : ℂ)‖ ≤ (1 / 31250000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(1856346799 / 1000000000000), (11417757173 / 500000000000)⟩ : ℂ)) (a' := (⟨(-294576344159 / 250000000000), (44678804683 / 250000000000)⟩ : ℂ))
      (B := (23 / 1000)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_3 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-294576344159 / 250000000000), (44678804683 / 250000000000)⟩ : ℂ)‖ ≤ (1 / 31250000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-1178330891171 / 1000000000000), (178718630989 / 1000000000000)⟩ : ℂ)‖ ≤ (1 / 25000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(178677069259 / 1000000000000), (599962206237 / 1000000000000)⟩ : ℂ)‖ ≤ (79 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-294576344159 / 250000000000), (44678804683 / 250000000000)⟩ : ℂ)) (a' := (⟨(178677069259 / 1000000000000), (599962206237 / 1000000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-752908257889 / 500000000000), (-35598977353 / 1000000000000)⟩ : ℂ)‖ ≤ (101 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(178677069259 / 1000000000000), (599962206237 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-752908257889 / 500000000000), (-35598977353 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(1088428730057 / 1000000000000), (35794471957 / 500000000000)⟩ : ℂ)‖ ≤ (307 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-752908257889 / 500000000000), (-35598977353 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088428730057 / 1000000000000), (35794471957 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(1764761579 / 1000000000000), (22961073379 / 1000000000000)⟩ : ℂ)‖ ≤ (21 / 31250000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(1088428730057 / 1000000000000), (35794471957 / 500000000000)⟩ : ℂ)) (a' := (⟨(1764761579 / 1000000000000), (22961073379 / 1000000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-1178311458451 / 1000000000000), (4467973959 / 25000000000)⟩ : ℂ)‖ ≤ (17 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(1764761579 / 1000000000000), (22961073379 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1178311458451 / 1000000000000), (4467973959 / 25000000000)⟩ : ℂ))
      (B := (231 / 10000)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(22336258137 / 125000000000), (149993298239 / 250000000000)⟩ : ℂ)‖ ≤ (21 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-1178311458451 / 1000000000000), (4467973959 / 25000000000)⟩ : ℂ)) (a' := (⟨(22336258137 / 125000000000), (149993298239 / 250000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-752912527423 / 500000000000), (-3561849781 / 100000000000)⟩ : ℂ)‖ ≤ (27 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(22336258137 / 125000000000), (149993298239 / 250000000000)⟩ : ℂ)) (a' := (⟨(-752912527423 / 500000000000), (-3561849781 / 100000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(136056632059 / 125000000000), (71529547163 / 1000000000000)⟩ : ℂ)‖ ≤ (41 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-752912527423 / 500000000000), (-3561849781 / 100000000000)⟩ : ℂ)) (a' := (⟨(136056632059 / 125000000000), (71529547163 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(913109041 / 500000000000), (923475661 / 40000000000)⟩ : ℂ)‖ ≤ (359 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(136056632059 / 125000000000), (71529547163 / 1000000000000)⟩ : ℂ)) (a' := (⟨(913109041 / 500000000000), (923475661 / 40000000000)⟩ : ℂ))
      (B := (10909 / 10000)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-147289628929 / 125000000000), (89357838301 / 500000000000)⟩ : ℂ)‖ ≤ (9 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(913109041 / 500000000000), (923475661 / 40000000000)⟩ : ℂ)) (a' := (⟨(-147289628929 / 125000000000), (89357838301 / 500000000000)⟩ : ℂ))
      (B := (29 / 1250)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(35740874311 / 200000000000), (74995931381 / 125000000000)⟩ : ℂ)‖ ≤ (11 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-147289628929 / 125000000000), (89357838301 / 500000000000)⟩ : ℂ)) (a' := (⟨(35740874311 / 200000000000), (74995931381 / 125000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-188226631481 / 125000000000), (-17816806293 / 500000000000)⟩ : ℂ)‖ ≤ (113 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(35740874311 / 200000000000), (74995931381 / 125000000000)⟩ : ℂ)) (a' := (⟨(-188226631481 / 125000000000), (-17816806293 / 500000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(544207915413 / 500000000000), (71484882167 / 1000000000000)⟩ : ℂ)‖ ≤ (343 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-188226631481 / 125000000000), (-17816806293 / 500000000000)⟩ : ℂ)) (a' := (⟨(544207915413 / 500000000000), (71484882167 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(175157047 / 100000000000), (23189445169 / 1000000000000)⟩ : ℂ)‖ ≤ (751 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(544207915413 / 500000000000), (71484882167 / 1000000000000)⟩ : ℂ)) (a' := (⟨(175157047 / 100000000000), (23189445169 / 1000000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-147290255539 / 125000000000), (35743752821 / 200000000000)⟩ : ℂ)‖ ≤ (37 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(175157047 / 100000000000), (23189445169 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-147290255539 / 125000000000), (35743752821 / 200000000000)⟩ : ℂ))
      (B := (233 / 10000)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(44678770381 / 250000000000), (299988259477 / 500000000000)⟩ : ℂ)‖ ≤ (91 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-147290255539 / 125000000000), (35743752821 / 200000000000)⟩ : ℂ)) (a' := (⟨(44678770381 / 250000000000), (299988259477 / 500000000000)⟩ : ℂ))
      (B := (5959 / 5000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-376455026219 / 250000000000), (-7129940999 / 200000000000)⟩ : ℂ)‖ ≤ (29 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(44678770381 / 250000000000), (299988259477 / 500000000000)⟩ : ℂ)) (a' := (⟨(-376455026219 / 250000000000), (-7129940999 / 200000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(1088435924839 / 1000000000000), (71435914971 / 1000000000000)⟩ : ℂ)‖ ≤ (11 / 31250000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-376455026219 / 250000000000), (-7129940999 / 200000000000)⟩ : ℂ)) (a' := (⟨(1088435924839 / 1000000000000), (71435914971 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(450577647 / 250000000000), (5823291911 / 250000000000)⟩ : ℂ)‖ ≤ (77 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(1088435924839 / 1000000000000), (71435914971 / 1000000000000)⟩ : ℂ)) (a' := (⟨(450577647 / 250000000000), (5823291911 / 250000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-1178326685279 / 1000000000000), (35743207391 / 200000000000)⟩ : ℂ)‖ ≤ (39 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(450577647 / 250000000000), (5823291911 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1178326685279 / 1000000000000), (35743207391 / 200000000000)⟩ : ℂ))
      (B := (117 / 5000)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(22340874179 / 125000000000), (599971750863 / 1000000000000)⟩ : ℂ)‖ ≤ (19 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-1178326685279 / 1000000000000), (35743207391 / 200000000000)⟩ : ℂ)) (a' := (⟨(22340874179 / 125000000000), (599971750863 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-376452531399 / 250000000000), (-2228893397 / 62500000000)⟩ : ℂ)‖ ≤ (121 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(22340874179 / 125000000000), (599971750863 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-376452531399 / 250000000000), (-2228893397 / 62500000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(217680994633 / 200000000000), (35699356063 / 500000000000)⟩ : ℂ)‖ ≤ (367 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-376452531399 / 250000000000), (-2228893397 / 62500000000)⟩ : ℂ)) (a' := (⟨(217680994633 / 200000000000), (35699356063 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(1740247573 / 1000000000000), (23378573289 / 1000000000000)⟩ : ℂ)‖ ≤ (803 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(217680994633 / 200000000000), (35699356063 / 500000000000)⟩ : ℂ)) (a' := (⟨(1740247573 / 1000000000000), (23378573289 / 1000000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-1178330891171 / 1000000000000), (178718630989 / 1000000000000)⟩ : ℂ)‖ ≤ (1 / 25000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(1740247573 / 1000000000000), (23378573289 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1178330891171 / 1000000000000), (178718630989 / 1000000000000)⟩ : ℂ))
      (B := (47 / 2000)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_4 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-1178330891171 / 1000000000000), (178718630989 / 1000000000000)⟩ : ℂ)‖ ≤ (1 / 25000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-147293471861 / 125000000000), (89358382629 / 500000000000)⟩ : ℂ)‖ ≤ (49 / 1000000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(178735978081 / 1000000000000), (149994841861 / 250000000000)⟩ : ℂ)‖ ≤ (49 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-1178330891171 / 1000000000000), (178718630989 / 1000000000000)⟩ : ℂ)) (a' := (⟨(178735978081 / 1000000000000), (149994841861 / 250000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-752908026721 / 500000000000), (-35675798137 / 1000000000000)⟩ : ℂ)‖ ≤ (1 / 8000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(178735978081 / 1000000000000), (149994841861 / 250000000000)⟩ : ℂ)) (a' := (⟨(-752908026721 / 500000000000), (-35675798137 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(1088421862287 / 1000000000000), (17839405223 / 250000000000)⟩ : ℂ)‖ ≤ (379 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-752908026721 / 500000000000), (-35675798137 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088421862287 / 1000000000000), (17839405223 / 250000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(1782878301 / 1000000000000), (23465610761 / 1000000000000)⟩ : ℂ)‖ ≤ (829 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(1088421862287 / 1000000000000), (17839405223 / 250000000000)⟩ : ℂ)) (a' := (⟨(1782878301 / 1000000000000), (23465610761 / 1000000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-1178334818177 / 1000000000000), (11169770459 / 62500000000)⟩ : ℂ)‖ ≤ (21 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(1782878301 / 1000000000000), (23465610761 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1178334818177 / 1000000000000), (11169770459 / 62500000000)⟩ : ℂ))
      (B := (59 / 2500)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(1429968449 / 8000000000), (149993835543 / 250000000000)⟩ : ℂ)‖ ≤ (103 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-1178334818177 / 1000000000000), (11169770459 / 62500000000)⟩ : ℂ)) (a' := (⟨(1429968449 / 8000000000), (149993835543 / 250000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-752903810289 / 500000000000), (-35686452371 / 1000000000000)⟩ : ℂ)‖ ≤ (131 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(1429968449 / 8000000000), (149993835543 / 250000000000)⟩ : ℂ)) (a' := (⟨(-752903810289 / 500000000000), (-35686452371 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(272098926341 / 250000000000), (71326136137 / 1000000000000)⟩ : ℂ)‖ ≤ (397 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-752903810289 / 500000000000), (-35686452371 / 1000000000000)⟩ : ℂ)) (a' := (⟨(272098926341 / 250000000000), (71326136137 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(346086363 / 200000000000), (23537879497 / 1000000000000)⟩ : ℂ)‖ ≤ (869 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(272098926341 / 250000000000), (71326136137 / 1000000000000)⟩ : ℂ)) (a' := (⟨(346086363 / 200000000000), (23537879497 / 1000000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-1178338399321 / 1000000000000), (178718538609 / 1000000000000)⟩ : ℂ)‖ ≤ (11 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(346086363 / 200000000000), (23537879497 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1178338399321 / 1000000000000), (178718538609 / 1000000000000)⟩ : ℂ))
      (B := (237 / 10000)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(11172106583 / 62500000000), (599981833427 / 1000000000000)⟩ : ℂ)‖ ≤ (107 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-1178338399321 / 1000000000000), (178718538609 / 1000000000000)⟩ : ℂ)) (a' := (⟨(11172106583 / 62500000000), (599981833427 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-752906337609 / 500000000000), (-35697951709 / 1000000000000)⟩ : ℂ)‖ ≤ (17 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(11172106583 / 62500000000), (599981833427 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-752906337609 / 500000000000), (-35697951709 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(1088410107147 / 1000000000000), (2851645747 / 40000000000)⟩ : ℂ)‖ ≤ (103 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-752906337609 / 500000000000), (-35697951709 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088410107147 / 1000000000000), (2851645747 / 40000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(1766772229 / 1000000000000), (5902999337 / 250000000000)⟩ : ℂ)‖ ≤ (901 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(1088410107147 / 1000000000000), (2851645747 / 40000000000)⟩ : ℂ)) (a' := (⟨(1766772229 / 1000000000000), (5902999337 / 250000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-1178341766879 / 1000000000000), (89358282979 / 500000000000)⟩ : ℂ)‖ ≤ (9 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(1766772229 / 1000000000000), (5902999337 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1178341766879 / 1000000000000), (89358282979 / 500000000000)⟩ : ℂ))
      (B := (237 / 10000)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(4469058667 / 25000000000), (599978388203 / 1000000000000)⟩ : ℂ)‖ ≤ (11 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-1178341766879 / 1000000000000), (89358282979 / 500000000000)⟩ : ℂ)) (a' := (⟨(4469058667 / 25000000000), (599978388203 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-94112840729 / 62500000000), (-7141417853 / 200000000000)⟩ : ℂ)‖ ≤ (7 / 50000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(4469058667 / 25000000000), (599978388203 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-94112840729 / 62500000000), (-7141417853 / 200000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(1088387700093 / 1000000000000), (71264140643 / 1000000000000)⟩ : ℂ)‖ ≤ (53 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-94112840729 / 62500000000), (-7141417853 / 200000000000)⟩ : ℂ)) (a' := (⟨(1088387700093 / 1000000000000), (71264140643 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(430461507 / 250000000000), (23673971733 / 1000000000000)⟩ : ℂ)‖ ≤ (927 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(1088387700093 / 1000000000000), (71264140643 / 1000000000000)⟩ : ℂ)) (a' := (⟨(430461507 / 250000000000), (23673971733 / 1000000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-73646553383 / 62500000000), (44679618533 / 250000000000)⟩ : ℂ)‖ ≤ (47 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(430461507 / 250000000000), (23673971733 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-73646553383 / 62500000000), (44679618533 / 250000000000)⟩ : ℂ))
      (B := (119 / 5000)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(17876894031 / 100000000000), (299991994331 / 500000000000)⟩ : ℂ)‖ ≤ (23 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-73646553383 / 62500000000), (44679618533 / 250000000000)⟩ : ℂ)) (a' := (⟨(17876894031 / 100000000000), (299991994331 / 500000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-60232392583 / 40000000000), (-558078183 / 15625000000)⟩ : ℂ)‖ ≤ (147 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(17876894031 / 100000000000), (299991994331 / 500000000000)⟩ : ℂ)) (a' := (⟨(-60232392583 / 40000000000), (-558078183 / 15625000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(272100032843 / 250000000000), (71233970527 / 1000000000000)⟩ : ℂ)‖ ≤ (89 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-60232392583 / 40000000000), (-558078183 / 15625000000)⟩ : ℂ)) (a' := (⟨(272100032843 / 250000000000), (71233970527 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(175320547 / 100000000000), (23737874241 / 1000000000000)⟩ : ℂ)‖ ≤ (973 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(272100032843 / 250000000000), (71233970527 / 1000000000000)⟩ : ℂ)) (a' := (⟨(175320547 / 100000000000), (23737874241 / 1000000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-147293471861 / 125000000000), (89358382629 / 500000000000)⟩ : ℂ)‖ ≤ (49 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(175320547 / 100000000000), (23737874241 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-147293471861 / 125000000000), (89358382629 / 500000000000)⟩ : ℂ))
      (B := (239 / 10000)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_5 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-147293471861 / 125000000000), (89358382629 / 500000000000)⟩ : ℂ)‖ ≤ (49 / 1000000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-1178359743843 / 1000000000000), (89359188671 / 500000000000)⟩ : ℂ)‖ ≤ (29 / 500000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(35755286891 / 200000000000), (299990502677 / 500000000000)⟩ : ℂ)‖ ≤ (119 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-147293471861 / 125000000000), (89358382629 / 500000000000)⟩ : ℂ)) (a' := (⟨(35755286891 / 200000000000), (299990502677 / 500000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-1505803555213 / 1000000000000), (-8931232439 / 250000000000)⟩ : ℂ)‖ ≤ (19 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(35755286891 / 200000000000), (299990502677 / 500000000000)⟩ : ℂ)) (a' := (⟨(-1505803555213 / 1000000000000), (-8931232439 / 250000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(544190357171 / 500000000000), (71210547527 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 50000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-1505803555213 / 1000000000000), (-8931232439 / 250000000000)⟩ : ℂ)) (a' := (⟨(544190357171 / 500000000000), (71210547527 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(1714275329 / 1000000000000), (5947906707 / 250000000000)⟩ : ℂ)‖ ≤ (503 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(544190357171 / 500000000000), (71210547527 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1714275329 / 1000000000000), (5947906707 / 250000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-1178350464711 / 1000000000000), (89359214601 / 500000000000)⟩ : ℂ)‖ ≤ (51 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(1714275329 / 1000000000000), (5947906707 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1178350464711 / 1000000000000), (89359214601 / 500000000000)⟩ : ℂ))
      (B := (239 / 10000)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(44695544701 / 250000000000), (119997177641 / 200000000000)⟩ : ℂ)‖ ≤ (31 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-1178350464711 / 1000000000000), (89359214601 / 500000000000)⟩ : ℂ)) (a' := (⟨(44695544701 / 250000000000), (119997177641 / 200000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-1505807360531 / 1000000000000), (-3573356869 / 100000000000)⟩ : ℂ)‖ ≤ (79 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(44695544701 / 250000000000), (119997177641 / 200000000000)⟩ : ℂ)) (a' := (⟨(-1505807360531 / 1000000000000), (-3573356869 / 100000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(544195778577 / 500000000000), (71184258497 / 1000000000000)⟩ : ℂ)‖ ≤ (239 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-1505807360531 / 1000000000000), (-3573356869 / 100000000000)⟩ : ℂ)) (a' := (⟨(544195778577 / 500000000000), (71184258497 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(870810541 / 500000000000), (23847308099 / 1000000000000)⟩ : ℂ)‖ ≤ (209 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(544195778577 / 500000000000), (71184258497 / 1000000000000)⟩ : ℂ)) (a' := (⟨(870810541 / 500000000000), (23847308099 / 1000000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-294588255701 / 250000000000), (178716934051 / 1000000000000)⟩ : ℂ)‖ ≤ (53 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(870810541 / 500000000000), (23847308099 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-294588255701 / 250000000000), (178716934051 / 1000000000000)⟩ : ℂ))
      (B := (3 / 125)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(178788741891 / 1000000000000), (599983278931 / 1000000000000)⟩ : ℂ)‖ ≤ (129 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-294588255701 / 250000000000), (178716934051 / 1000000000000)⟩ : ℂ)) (a' := (⟨(178788741891 / 1000000000000), (599983278931 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-752900941357 / 500000000000), (-35740511191 / 1000000000000)⟩ : ℂ)‖ ≤ (41 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(178788741891 / 1000000000000), (599983278931 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-752900941357 / 500000000000), (-35740511191 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(1088374563901 / 1000000000000), (71163741919 / 1000000000000)⟩ : ℂ)‖ ≤ (497 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-752900941357 / 500000000000), (-35740511191 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088374563901 / 1000000000000), (71163741919 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(1707551239 / 1000000000000), (23894386847 / 1000000000000)⟩ : ℂ)‖ ≤ (1087 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(1088374563901 / 1000000000000), (71163741919 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1707551239 / 1000000000000), (23894386847 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-36823605873 / 31250000000), (8935919911 / 50000000000)⟩ : ℂ)‖ ≤ (11 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(1707551239 / 1000000000000), (23894386847 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-36823605873 / 31250000000), (8935919911 / 50000000000)⟩ : ℂ))
      (B := (3 / 125)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(22349224059 / 125000000000), (149996893733 / 250000000000)⟩ : ℂ)‖ ≤ (67 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-36823605873 / 31250000000), (8935919911 / 50000000000)⟩ : ℂ)) (a' := (⟨(22349224059 / 125000000000), (149996893733 / 250000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-150580523179 / 100000000000), (-8937026979 / 250000000000)⟩ : ℂ)‖ ≤ (17 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(22349224059 / 125000000000), (149996893733 / 250000000000)⟩ : ℂ)) (a' := (⟨(-150580523179 / 100000000000), (-8937026979 / 250000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(1088384106923 / 1000000000000), (71140624147 / 1000000000000)⟩ : ℂ)‖ ≤ (103 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-150580523179 / 100000000000), (-8937026979 / 250000000000)⟩ : ℂ)) (a' := (⟨(1088384106923 / 1000000000000), (71140624147 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(346322771 / 200000000000), (5985837661 / 250000000000)⟩ : ℂ)‖ ≤ (563 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(1088384106923 / 1000000000000), (71140624147 / 1000000000000)⟩ : ℂ)) (a' := (⟨(346322771 / 200000000000), (5985837661 / 250000000000)⟩ : ℂ))
      (B := (2727 / 2500)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-1178357647497 / 1000000000000), (7148683149 / 40000000000)⟩ : ℂ)‖ ≤ (57 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(346322771 / 200000000000), (5985837661 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1178357647497 / 1000000000000), (7148683149 / 40000000000)⟩ : ℂ))
      (B := (241 / 10000)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(178799589243 / 1000000000000), (149996318227 / 250000000000)⟩ : ℂ)‖ ≤ (69 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-1178357647497 / 1000000000000), (7148683149 / 40000000000)⟩ : ℂ)) (a' := (⟨(178799589243 / 1000000000000), (149996318227 / 250000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-1505800396537 / 1000000000000), (-4469280087 / 125000000000)⟩ : ℂ)‖ ≤ (7 / 40000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(178799589243 / 1000000000000), (149996318227 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1505800396537 / 1000000000000), (-4469280087 / 125000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(1088369106539 / 1000000000000), (17780625091 / 250000000000)⟩ : ℂ)‖ ≤ (53 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-1505800396537 / 1000000000000), (-4469280087 / 125000000000)⟩ : ℂ)) (a' := (⟨(1088369106539 / 1000000000000), (17780625091 / 250000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(1701540067 / 1000000000000), (749529239 / 31250000000)⟩ : ℂ)‖ ≤ (1159 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(1088369106539 / 1000000000000), (17780625091 / 250000000000)⟩ : ℂ)) (a' := (⟨(1701540067 / 1000000000000), (749529239 / 31250000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-1178359743843 / 1000000000000), (89359188671 / 500000000000)⟩ : ℂ)‖ ≤ (29 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(1701540067 / 1000000000000), (749529239 / 31250000000)⟩ : ℂ)) (a' := (⟨(-1178359743843 / 1000000000000), (89359188671 / 500000000000)⟩ : ℂ))
      (B := (241 / 10000)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_6 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-1178359743843 / 1000000000000), (89359188671 / 500000000000)⟩ : ℂ)‖ ≤ (29 / 500000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-1178368731131 / 1000000000000), (44679352501 / 250000000000)⟩ : ℂ)‖ ≤ (33 / 500000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(89402032783 / 500000000000), (59998908269 / 100000000000)⟩ : ℂ)‖ ≤ (141 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-1178359743843 / 1000000000000), (89359188671 / 500000000000)⟩ : ℂ)) (a' := (⟨(89402032783 / 500000000000), (59998908269 / 100000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-376450841857 / 250000000000), (-223506091 / 6250000000)⟩ : ℂ)‖ ≤ (179 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(89402032783 / 500000000000), (59998908269 / 100000000000)⟩ : ℂ)) (a' := (⟨(-376450841857 / 250000000000), (-223506091 / 6250000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(68023598257 / 62500000000), (7110200817 / 100000000000)⟩ : ℂ)‖ ≤ (271 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-376450841857 / 250000000000), (-223506091 / 6250000000)⟩ : ℂ)) (a' := (⟨(68023598257 / 62500000000), (7110200817 / 100000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(1722881967 / 1000000000000), (24028337951 / 1000000000000)⟩ : ℂ)‖ ≤ (237 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(68023598257 / 62500000000), (7110200817 / 100000000000)⟩ : ℂ)) (a' := (⟨(1722881967 / 1000000000000), (24028337951 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-589180877323 / 500000000000), (8935860201 / 50000000000)⟩ : ℂ)‖ ≤ (3 / 50000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(1722881967 / 1000000000000), (24028337951 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-589180877323 / 500000000000), (8935860201 / 50000000000)⟩ : ℂ))
      (B := (241 / 10000)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(11175576491 / 62500000000), (599987036229 / 1000000000000)⟩ : ℂ)‖ ≤ (73 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-589180877323 / 500000000000), (8935860201 / 50000000000)⟩ : ℂ)) (a' := (⟨(11175576491 / 62500000000), (599987036229 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-1505799067051 / 1000000000000), (-1117701017 / 31250000000)⟩ : ℂ)‖ ≤ (37 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(11175576491 / 62500000000), (599987036229 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1505799067051 / 1000000000000), (-1117701017 / 31250000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(1088364230691 / 1000000000000), (71085878487 / 1000000000000)⟩ : ℂ)‖ ≤ (7 / 12500000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-1505799067051 / 1000000000000), (-1117701017 / 31250000000)⟩ : ℂ)) (a' := (⟨(1088364230691 / 1000000000000), (71085878487 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(1696134583 / 1000000000000), (4813069019 / 200000000000)⟩ : ℂ)‖ ≤ (153 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(1088364230691 / 1000000000000), (71085878487 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1696134583 / 1000000000000), (4813069019 / 200000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-589181812953 / 500000000000), (5584948871 / 31250000000)⟩ : ℂ)‖ ≤ (31 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(1696134583 / 1000000000000), (4813069019 / 200000000000)⟩ : ℂ)) (a' := (⟨(-589181812953 / 500000000000), (5584948871 / 31250000000)⟩ : ℂ))
      (B := (121 / 5000)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(178813219329 / 1000000000000), (74998804817 / 125000000000)⟩ : ℂ)‖ ≤ (3 / 20000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-589181812953 / 500000000000), (5584948871 / 31250000000)⟩ : ℂ)) (a' := (⟨(178813219329 / 1000000000000), (74998804817 / 125000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-188225215109 / 125000000000), (-17886221881 / 500000000000)⟩ : ℂ)‖ ≤ (19 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(178813219329 / 1000000000000), (74998804817 / 125000000000)⟩ : ℂ)) (a' := (⟨(-188225215109 / 125000000000), (-17886221881 / 500000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(136046474113 / 125000000000), (71067585247 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 40000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-188225215109 / 125000000000), (-17886221881 / 500000000000)⟩ : ℂ)) (a' := (⟨(136046474113 / 125000000000), (71067585247 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(428798993 / 250000000000), (4820817931 / 200000000000)⟩ : ℂ)‖ ≤ (1257 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(136046474113 / 125000000000), (71067585247 / 1000000000000)⟩ : ℂ)) (a' := (⟨(428798993 / 250000000000), (4820817931 / 200000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-235673085437 / 200000000000), (7148692541 / 40000000000)⟩ : ℂ)‖ ≤ (63 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(428798993 / 250000000000), (4820817931 / 200000000000)⟩ : ℂ)) (a' := (⟨(-235673085437 / 200000000000), (7148692541 / 40000000000)⟩ : ℂ))
      (B := (121 / 5000)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(178817839887 / 1000000000000), (299994303497 / 500000000000)⟩ : ℂ)‖ ≤ (153 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-235673085437 / 200000000000), (7148692541 / 40000000000)⟩ : ℂ)) (a' := (⟨(178817839887 / 1000000000000), (299994303497 / 500000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-301159574121 / 200000000000), (-35777333319 / 1000000000000)⟩ : ℂ)‖ ≤ (97 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(178817839887 / 1000000000000), (299994303497 / 500000000000)⟩ : ℂ)) (a' := (⟨(-301159574121 / 200000000000), (-35777333319 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(217671969519 / 200000000000), (14210627069 / 200000000000)⟩ : ℂ)‖ ≤ (587 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-301159574121 / 200000000000), (-35777333319 / 1000000000000)⟩ : ℂ)) (a' := (⟨(217671969519 / 200000000000), (14210627069 / 200000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(1691247871 / 1000000000000), (2413724089 / 100000000000)⟩ : ℂ)‖ ≤ (1283 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(217671969519 / 200000000000), (14210627069 / 200000000000)⟩ : ℂ)) (a' := (⟨(1691247871 / 1000000000000), (2413724089 / 100000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-589183554011 / 500000000000), (35743671177 / 200000000000)⟩ : ℂ)‖ ≤ (13 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(1691247871 / 1000000000000), (2413724089 / 100000000000)⟩ : ℂ)) (a' := (⟨(-589183554011 / 500000000000), (35743671177 / 200000000000)⟩ : ℂ))
      (B := (121 / 5000)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(89410714297 / 500000000000), (599991664349 / 1000000000000)⟩ : ℂ)‖ ≤ (157 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-589183554011 / 500000000000), (35743671177 / 200000000000)⟩ : ℂ)) (a' := (⟨(89410714297 / 500000000000), (599991664349 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-376450063977 / 250000000000), (-35782733127 / 1000000000000)⟩ : ℂ)‖ ≤ (199 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(89410714297 / 500000000000), (599991664349 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-376450063977 / 250000000000), (-35782733127 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(1088366644759 / 1000000000000), (71036702601 / 1000000000000)⟩ : ℂ)‖ ≤ (301 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-376450063977 / 250000000000), (-35782733127 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088366644759 / 1000000000000), (71036702601 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(427094591 / 250000000000), (24172044671 / 1000000000000)⟩ : ℂ)‖ ≤ (329 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(1088366644759 / 1000000000000), (71036702601 / 1000000000000)⟩ : ℂ)) (a' := (⟨(427094591 / 250000000000), (24172044671 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-1178368731131 / 1000000000000), (44679352501 / 250000000000)⟩ : ℂ)‖ ≤ (33 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(427094591 / 250000000000), (24172044671 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1178368731131 / 1000000000000), (44679352501 / 250000000000)⟩ : ℂ))
      (B := (243 / 10000)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_7 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-1178368731131 / 1000000000000), (44679352501 / 250000000000)⟩ : ℂ)‖ ≤ (33 / 500000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-9427005547 / 8000000000), (35743670523 / 200000000000)⟩ : ℂ)‖ ≤ (3 / 40000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(7153023677 / 40000000000), (119998003063 / 200000000000)⟩ : ℂ)‖ ≤ (1 / 6250000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-1178368731131 / 1000000000000), (44679352501 / 250000000000)⟩ : ℂ)) (a' := (⟨(7153023677 / 40000000000), (119998003063 / 200000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-752898394047 / 500000000000), (-8946784819 / 250000000000)⟩ : ℂ)‖ ≤ (203 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(7153023677 / 40000000000), (119998003063 / 200000000000)⟩ : ℂ)) (a' := (⟨(-752898394047 / 500000000000), (-8946784819 / 250000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(1088355885753 / 1000000000000), (35511840623 / 500000000000)⟩ : ℂ)‖ ≤ (307 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-752898394047 / 500000000000), (-8946784819 / 250000000000)⟩ : ℂ)) (a' := (⟨(1088355885753 / 1000000000000), (35511840623 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(421702203 / 250000000000), (1512619811 / 62500000000)⟩ : ℂ)‖ ≤ (671 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(1088355885753 / 1000000000000), (35511840623 / 500000000000)⟩ : ℂ)) (a' := (⟨(421702203 / 250000000000), (1512619811 / 62500000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-235674049881 / 200000000000), (89359175993 / 500000000000)⟩ : ℂ)‖ ≤ (17 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(421702203 / 250000000000), (1512619811 / 62500000000)⟩ : ℂ)) (a' := (⟨(-235674049881 / 200000000000), (89359175993 / 500000000000)⟩ : ℂ))
      (B := (243 / 10000)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(89414416701 / 500000000000), (299996389003 / 500000000000)⟩ : ℂ)‖ ≤ (33 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-235674049881 / 200000000000), (89359175993 / 500000000000)⟩ : ℂ)) (a' := (⟨(89414416701 / 500000000000), (299996389003 / 500000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-1505798943947 / 1000000000000), (-35792017081 / 1000000000000)⟩ : ℂ)‖ ≤ (209 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(89414416701 / 500000000000), (299996389003 / 500000000000)⟩ : ℂ)) (a' := (⟨(-1505798943947 / 1000000000000), (-35792017081 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(1088362029161 / 1000000000000), (14201767391 / 200000000000)⟩ : ℂ)‖ ≤ (79 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-1505798943947 / 1000000000000), (-35792017081 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088362029161 / 1000000000000), (14201767391 / 200000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(34045793 / 20000000000), (24233356247 / 1000000000000)⟩ : ℂ)‖ ≤ (1381 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(1088362029161 / 1000000000000), (14201767391 / 200000000000)⟩ : ℂ)) (a' := (⟨(34045793 / 20000000000), (24233356247 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-1178371719709 / 1000000000000), (178717495617 / 1000000000000)⟩ : ℂ)‖ ≤ (7 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(34045793 / 20000000000), (24233356247 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1178371719709 / 1000000000000), (178717495617 / 1000000000000)⟩ : ℂ))
      (B := (243 / 10000)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(89416302313 / 500000000000), (119998257061 / 200000000000)⟩ : ℂ)‖ ≤ (169 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-1178371719709 / 1000000000000), (178717495617 / 1000000000000)⟩ : ℂ)) (a' := (⟨(89416302313 / 500000000000), (119998257061 / 200000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-1505795803909 / 1000000000000), (-1118625269 / 31250000000)⟩ : ℂ)‖ ≤ (107 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(89416302313 / 500000000000), (119998257061 / 200000000000)⟩ : ℂ)) (a' := (⟨(-1505795803909 / 1000000000000), (-1118625269 / 31250000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(544176143447 / 500000000000), (70997040883 / 1000000000000)⟩ : ℂ)‖ ≤ (647 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-1505795803909 / 1000000000000), (-1118625269 / 31250000000)⟩ : ℂ)) (a' := (⟨(544176143447 / 500000000000), (70997040883 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(1682758629 / 1000000000000), (4852083277 / 200000000000)⟩ : ℂ)‖ ≤ (707 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(544176143447 / 500000000000), (70997040883 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1682758629 / 1000000000000), (4852083277 / 200000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-1178373098071 / 1000000000000), (3574367023 / 20000000000)⟩ : ℂ)‖ ≤ (9 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(1682758629 / 1000000000000), (4852083277 / 200000000000)⟩ : ℂ)) (a' := (⟨(-1178373098071 / 1000000000000), (3574367023 / 20000000000)⟩ : ℂ))
      (B := (61 / 2500)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(44708886819 / 250000000000), (299996897127 / 500000000000)⟩ : ℂ)‖ ≤ (87 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-1178373098071 / 1000000000000), (3574367023 / 20000000000)⟩ : ℂ)) (a' := (⟨(44708886819 / 250000000000), (299996897127 / 500000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-752898881059 / 500000000000), (-7160087423 / 200000000000)⟩ : ℂ)‖ ≤ (11 / 50000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(44708886819 / 250000000000), (299996897127 / 500000000000)⟩ : ℂ)) (a' := (⟨(-752898881059 / 500000000000), (-7160087423 / 200000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(544178933579 / 500000000000), (70983563819 / 1000000000000)⟩ : ℂ)‖ ≤ (133 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-752898881059 / 500000000000), (-7160087423 / 200000000000)⟩ : ℂ)) (a' := (⟨(544178933579 / 500000000000), (70983563819 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(212102341 / 125000000000), (24288959757 / 1000000000000)⟩ : ℂ)‖ ≤ (1453 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(544178933579 / 500000000000), (70983563819 / 1000000000000)⟩ : ℂ)) (a' := (⟨(212102341 / 125000000000), (24288959757 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-294593609079 / 250000000000), (44679393019 / 250000000000)⟩ : ℂ)‖ ≤ (73 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(212102341 / 125000000000), (24288959757 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-294593609079 / 250000000000), (44679393019 / 250000000000)⟩ : ℂ))
      (B := (61 / 2500)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(3576779593 / 20000000000), (59999243651 / 100000000000)⟩ : ℂ)‖ ≤ (177 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-294593609079 / 250000000000), (44679393019 / 250000000000)⟩ : ℂ)) (a' := (⟨(3576779593 / 20000000000), (59999243651 / 100000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-1505794905171 / 1000000000000), (-17902035143 / 500000000000)⟩ : ℂ)‖ ≤ (7 / 31250000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(3576779593 / 20000000000), (59999243651 / 100000000000)⟩ : ℂ)) (a' := (⟨(-1505794905171 / 1000000000000), (-17902035143 / 500000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(544174501523 / 500000000000), (35486413379 / 500000000000)⟩ : ℂ)‖ ≤ (677 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-1505794905171 / 1000000000000), (-17902035143 / 500000000000)⟩ : ℂ)) (a' := (⟨(544174501523 / 500000000000), (35486413379 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(1679048349 / 1000000000000), (24313589509 / 1000000000000)⟩ : ℂ)‖ ≤ (1479 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(544174501523 / 500000000000), (35486413379 / 500000000000)⟩ : ℂ)) (a' := (⟨(1679048349 / 1000000000000), (24313589509 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-9427005547 / 8000000000), (35743670523 / 200000000000)⟩ : ℂ)‖ ≤ (3 / 40000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(1679048349 / 1000000000000), (24313589509 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-9427005547 / 8000000000), (35743670523 / 200000000000)⟩ : ℂ))
      (B := (61 / 2500)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_8 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-9427005547 / 8000000000), (35743670523 / 200000000000)⟩ : ℂ)‖ ≤ (3 / 40000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-589190641427 / 500000000000), (89358879519 / 500000000000)⟩ : ℂ)‖ ≤ (83 / 1000000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(698600247 / 3906250000), (599994725363 / 1000000000000)⟩ : ℂ)‖ ≤ (181 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-9427005547 / 8000000000), (35743670523 / 200000000000)⟩ : ℂ)) (a' := (⟨(698600247 / 3906250000), (599994725363 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-15057966919 / 10000000000), (-35808109229 / 1000000000000)⟩ : ℂ)‖ ≤ (229 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(698600247 / 3906250000), (599994725363 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-15057966919 / 10000000000), (-35808109229 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(544177047353 / 500000000000), (1774013379 / 25000000000)⟩ : ℂ)‖ ≤ (173 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-15057966919 / 10000000000), (-35808109229 / 1000000000000)⟩ : ℂ)) (a' := (⟨(544177047353 / 500000000000), (1774013379 / 25000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(1691875969 / 1000000000000), (3042452749 / 125000000000)⟩ : ℂ)‖ ≤ (189 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(544177047353 / 500000000000), (1774013379 / 25000000000)⟩ : ℂ)) (a' := (⟨(1691875969 / 1000000000000), (3042452749 / 125000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-589188458349 / 500000000000), (178717640757 / 1000000000000)⟩ : ℂ)‖ ≤ (19 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(1691875969 / 1000000000000), (3042452749 / 125000000000)⟩ : ℂ)) (a' := (⟨(-589188458349 / 500000000000), (178717640757 / 1000000000000)⟩ : ℂ))
      (B := (61 / 2500)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(35768960149 / 200000000000), (11999869699 / 20000000000)⟩ : ℂ)‖ ≤ (23 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-589188458349 / 500000000000), (178717640757 / 1000000000000)⟩ : ℂ)) (a' := (⟨(35768960149 / 200000000000), (11999869699 / 20000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-1505794081173 / 1000000000000), (-279776801 / 7812500000)⟩ : ℂ)‖ ≤ (233 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(35768960149 / 200000000000), (11999869699 / 20000000000)⟩ : ℂ)) (a' := (⟨(-1505794081173 / 1000000000000), (-279776801 / 7812500000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(217669198879 / 200000000000), (14190143949 / 200000000000)⟩ : ℂ)‖ ≤ (11 / 15625000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-1505794081173 / 1000000000000), (-279776801 / 7812500000)⟩ : ℂ)) (a' := (⟨(217669198879 / 200000000000), (14190143949 / 200000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(1675636939 / 1000000000000), (6090534183 / 250000000000)⟩ : ℂ)‖ ≤ (769 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(217669198879 / 200000000000), (14190143949 / 200000000000)⟩ : ℂ)) (a' := (⟨(1675636939 / 1000000000000), (6090534183 / 250000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-1178378067891 / 1000000000000), (5584948619 / 31250000000)⟩ : ℂ)‖ ≤ (39 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(1675636939 / 1000000000000), (6090534183 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1178378067891 / 1000000000000), (5584948619 / 31250000000)⟩ : ℂ))
      (B := (49 / 2000)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(279448841 / 1562500000), (599995581627 / 1000000000000)⟩ : ℂ)‖ ≤ (47 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-1178378067891 / 1000000000000), (5584948619 / 31250000000)⟩ : ℂ)) (a' := (⟨(279448841 / 1562500000), (599995581627 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-188224464767 / 125000000000), (-1790756473 / 50000000000)⟩ : ℂ)‖ ≤ (119 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(279448841 / 1562500000), (599995581627 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-188224464767 / 125000000000), (-1790756473 / 50000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(217670131863 / 200000000000), (70939462829 / 1000000000000)⟩ : ℂ)‖ ≤ (719 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-188224464767 / 125000000000), (-1790756473 / 50000000000)⟩ : ℂ)) (a' := (⟨(217670131863 / 200000000000), (70939462829 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(1687388301 / 1000000000000), (24385977717 / 1000000000000)⟩ : ℂ)‖ ≤ (1571 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(217670131863 / 200000000000), (70939462829 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1687388301 / 1000000000000), (24385977717 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-589189595287 / 500000000000), (178717702773 / 1000000000000)⟩ : ℂ)‖ ≤ (79 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(1687388301 / 1000000000000), (24385977717 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-589189595287 / 500000000000), (178717702773 / 1000000000000)⟩ : ℂ))
      (B := (49 / 2000)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(178850137549 / 1000000000000), (59999444387 / 100000000000)⟩ : ℂ)‖ ≤ (191 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-589189595287 / 500000000000), (178717702773 / 1000000000000)⟩ : ℂ)) (a' := (⟨(178850137549 / 1000000000000), (59999444387 / 100000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-752896661459 / 500000000000), (-3581817763 / 100000000000)⟩ : ℂ)‖ ≤ (121 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(178850137549 / 1000000000000), (59999444387 / 100000000000)⟩ : ℂ)) (a' := (⟨(-752896661459 / 500000000000), (-3581817763 / 100000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(34010725861 / 31250000000), (70930454571 / 1000000000000)⟩ : ℂ)‖ ≤ (183 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-752896661459 / 500000000000), (-3581817763 / 100000000000)⟩ : ℂ)) (a' := (⟨(34010725861 / 31250000000), (70930454571 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(1672489629 / 1000000000000), (24406640281 / 1000000000000)⟩ : ℂ)‖ ≤ (1599 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(34010725861 / 31250000000), (70930454571 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1672489629 / 1000000000000), (24406640281 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-294595062203 / 250000000000), (35743672059 / 200000000000)⟩ : ℂ)‖ ≤ (81 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(1672489629 / 1000000000000), (24406640281 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-294595062203 / 250000000000), (35743672059 / 200000000000)⟩ : ℂ))
      (B := (49 / 2000)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(8942619827 / 50000000000), (599996371743 / 1000000000000)⟩ : ℂ)‖ ≤ (49 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-294595062203 / 250000000000), (35743672059 / 200000000000)⟩ : ℂ)) (a' := (⟨(8942619827 / 50000000000), (599996371743 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-1505794828301 / 1000000000000), (-35821578003 / 1000000000000)⟩ : ℂ)‖ ≤ (31 / 125000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(8942619827 / 50000000000), (599996371743 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1505794828301 / 1000000000000), (-35821578003 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(1088347517543 / 1000000000000), (70920106203 / 1000000000000)⟩ : ℂ)‖ ≤ (3 / 4000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-1505794828301 / 1000000000000), (-35821578003 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088347517543 / 1000000000000), (70920106203 / 1000000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(841647767 / 500000000000), (1221427847 / 50000000000)⟩ : ℂ)‖ ≤ (1639 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(1088347517543 / 1000000000000), (70920106203 / 1000000000000)⟩ : ℂ)) (a' := (⟨(841647767 / 500000000000), (1221427847 / 50000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-589190641427 / 500000000000), (89358879519 / 500000000000)⟩ : ℂ)‖ ≤ (83 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(841647767 / 500000000000), (1221427847 / 50000000000)⟩ : ℂ)) (a' := (⟨(-589190641427 / 500000000000), (89358879519 / 500000000000)⟩ : ℂ))
      (B := (49 / 2000)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

theorem orbit_chunk_9 {c w : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (h0 : ‖w - (⟨(-589190641427 / 500000000000), (89358879519 / 500000000000)⟩ : ℂ)‖ ≤ (83 / 1000000000000)) :
    ‖(Tantibar c)^[25] w - (⟨(-1178385842073 / 1000000000000), (178718378573 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 250000000000) := by
  have h1 : ‖(Tantibar c)^[1] w - (⟨(178855048441 / 1000000000000), (74999415541 / 125000000000)⟩ : ℂ)‖ ≤ (1 / 5000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 0 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[0] w)
      (a := (⟨(-589190641427 / 500000000000), (89358879519 / 500000000000)⟩ : ℂ)) (a' := (⟨(178855048441 / 1000000000000), (74999415541 / 125000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h0
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h2 : ‖(Tantibar c)^[2] w - (⟨(-1505792622807 / 1000000000000), (-17912192797 / 500000000000)⟩ : ℂ)‖ ≤ (253 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 1 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[1] w)
      (a := (⟨(178855048441 / 1000000000000), (74999415541 / 125000000000)⟩ : ℂ)) (a' := (⟨(-1505792622807 / 1000000000000), (-17912192797 / 500000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h1
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h3 : ‖(Tantibar c)^[3] w - (⟨(1088340674353 / 1000000000000), (4431988057 / 62500000000)⟩ : ℂ)‖ ≤ (153 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 2 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[2] w)
      (a := (⟨(-1505792622807 / 1000000000000), (-17912192797 / 500000000000)⟩ : ℂ)) (a' := (⟨(1088340674353 / 1000000000000), (4431988057 / 62500000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h2
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h4 : ‖(Tantibar c)^[4] w - (⟨(52174277 / 31250000000), (12223794069 / 500000000000)⟩ : ℂ)‖ ≤ (1671 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 3 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[3] w)
      (a := (⟨(1088340674353 / 1000000000000), (4431988057 / 62500000000)⟩ : ℂ)) (a' := (⟨(52174277 / 31250000000), (12223794069 / 500000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h3
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h5 : ‖(Tantibar c)^[5] w - (⟨(-1178382259023 / 1000000000000), (35743673149 / 200000000000)⟩ : ℂ)‖ ≤ (17 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 4 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[4] w)
      (a := (⟨(52174277 / 31250000000), (12223794069 / 500000000000)⟩ : ℂ)) (a' := (⟨(-1178382259023 / 1000000000000), (35743673149 / 200000000000)⟩ : ℂ))
      (B := (123 / 5000)) (e := 1 / 1000000000000) hc h4
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h6 : ‖(Tantibar c)^[6] w - (⟨(89428566091 / 500000000000), (599997103111 / 1000000000000)⟩ : ℂ)‖ ≤ (41 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 5 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[5] w)
      (a := (⟨(-1178382259023 / 1000000000000), (35743673149 / 200000000000)⟩ : ℂ)) (a' := (⟨(89428566091 / 500000000000), (599997103111 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h5
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h7 : ‖(Tantibar c)^[7] w - (⟨(-1505794011953 / 1000000000000), (-895688059 / 25000000000)⟩ : ℂ)‖ ≤ (259 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 6 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[6] w)
      (a := (⟨(89428566091 / 500000000000), (599997103111 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1505794011953 / 1000000000000), (-895688059 / 25000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h6
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h8 : ‖(Tantibar c)^[8] w - (⟨(1088344633131 / 1000000000000), (35451131367 / 500000000000)⟩ : ℂ)‖ ≤ (783 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 7 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[7] w)
      (a := (⟨(-1505794011953 / 1000000000000), (-895688059 / 25000000000)⟩ : ℂ)) (a' := (⟨(1088344633131 / 1000000000000), (35451131367 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h7
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h9 : ‖(Tantibar c)^[9] w - (⟨(83977383 / 50000000000), (24467805753 / 1000000000000)⟩ : ℂ)‖ ≤ (1711 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 8 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[8] w)
      (a := (⟨(1088344633131 / 1000000000000), (35451131367 / 500000000000)⟩ : ℂ)) (a' := (⟨(83977383 / 50000000000), (24467805753 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h8
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h10 : ‖(Tantibar c)^[10] w - (⟨(-589191607291 / 500000000000), (44679452577 / 250000000000)⟩ : ℂ)‖ ≤ (87 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 9 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[9] w)
      (a := (⟨(83977383 / 50000000000), (24467805753 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-589191607291 / 500000000000), (44679452577 / 250000000000)⟩ : ℂ))
      (B := (123 / 5000)) (e := 1 / 1000000000000) hc h9
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h11 : ‖(Tantibar c)^[11] w - (⟨(178859582743 / 1000000000000), (149999033907 / 250000000000)⟩ : ℂ)‖ ≤ (21 / 100000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 10 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[10] w)
      (a := (⟨(-589191607291 / 500000000000), (44679452577 / 250000000000)⟩ : ℂ)) (a' := (⟨(178859582743 / 1000000000000), (149999033907 / 250000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h10
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h12 : ‖(Tantibar c)^[12] w - (⟨(-1505791974373 / 1000000000000), (-8957529233 / 250000000000)⟩ : ℂ)‖ ≤ (53 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 11 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[11] w)
      (a := (⟨(178859582743 / 1000000000000), (149999033907 / 250000000000)⟩ : ℂ)) (a' := (⟨(-1505791974373 / 1000000000000), (-8957529233 / 250000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h11
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h13 : ‖(Tantibar c)^[13] w - (⟨(1088338310863 / 1000000000000), (35447297483 / 500000000000)⟩ : ℂ)‖ ≤ (801 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 12 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[12] w)
      (a := (⟨(-1505791974373 / 1000000000000), (-8957529233 / 250000000000)⟩ : ℂ)) (a' := (⟨(1088338310863 / 1000000000000), (35447297483 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h12
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h14 : ‖(Tantibar c)^[14] w - (⟨(1666873353 / 1000000000000), (24485392531 / 1000000000000)⟩ : ℂ)‖ ≤ (7 / 4000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 13 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[13] w)
      (a := (⟨(1088338310863 / 1000000000000), (35447297483 / 500000000000)⟩ : ℂ)) (a' := (⟨(1666873353 / 1000000000000), (24485392531 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h13
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h15 : ‖(Tantibar c)^[15] w - (⟨(-47135364717 / 40000000000), (178718371903 / 1000000000000)⟩ : ℂ)‖ ≤ (89 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 14 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[14] w)
      (a := (⟨(1666873353 / 1000000000000), (24485392531 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-47135364717 / 40000000000), (178718371903 / 1000000000000)⟩ : ℂ))
      (B := (123 / 5000)) (e := 1 / 1000000000000) hc h14
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h16 : ‖(Tantibar c)^[16] w - (⟨(89430755489 / 500000000000), (37499861379 / 62500000000)⟩ : ℂ)‖ ≤ (43 / 200000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 15 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[15] w)
      (a := (⟨(-47135364717 / 40000000000), (178718371903 / 1000000000000)⟩ : ℂ)) (a' := (⟨(89430755489 / 500000000000), (37499861379 / 62500000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h15
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h17 : ‖(Tantibar c)^[17] w - (⟨(-376448315079 / 250000000000), (-35833019767 / 1000000000000)⟩ : ℂ)‖ ≤ (17 / 62500000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 16 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[16] w)
      (a := (⟨(89430755489 / 500000000000), (37499861379 / 62500000000)⟩ : ℂ)) (a' := (⟨(-376448315079 / 250000000000), (-35833019767 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h16
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h18 : ‖(Tantibar c)^[18] w - (⟨(272085493891 / 250000000000), (17721440169 / 250000000000)⟩ : ℂ)‖ ≤ (411 / 500000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 17 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[17] w)
      (a := (⟨(-376448315079 / 250000000000), (-35833019767 / 1000000000000)⟩ : ℂ)) (a' := (⟨(272085493891 / 250000000000), (17721440169 / 250000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h17
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h19 : ‖(Tantibar c)^[19] w - (⟨(419025691 / 250000000000), (24504102373 / 1000000000000)⟩ : ℂ)‖ ≤ (449 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 18 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[18] w)
      (a := (⟨(272085493891 / 250000000000), (17721440169 / 250000000000)⟩ : ℂ)) (a' := (⟨(419025691 / 250000000000), (24504102373 / 1000000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h18
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h20 : ‖(Tantibar c)^[20] w - (⟨(-1178385003657 / 1000000000000), (178717857213 / 1000000000000)⟩ : ℂ)‖ ≤ (91 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 19 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[19] w)
      (a := (⟨(419025691 / 250000000000), (24504102373 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-1178385003657 / 1000000000000), (178717857213 / 1000000000000)⟩ : ℂ))
      (B := (123 / 5000)) (e := 1 / 1000000000000) hc h19
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h21 : ‖(Tantibar c)^[21] w - (⟨(178863782413 / 1000000000000), (599996885651 / 1000000000000)⟩ : ℂ)‖ ≤ (219 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 20 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[20] w)
      (a := (⟨(-1178385003657 / 1000000000000), (178717857213 / 1000000000000)⟩ : ℂ)) (a' := (⟨(178863782413 / 1000000000000), (599996885651 / 1000000000000)⟩ : ℂ))
      (B := (11919 / 10000)) (e := 1 / 1000000000000) hc h20
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h22 : ‖(Tantibar c)^[22] w - (⟨(-376447843019 / 250000000000), (-35835424807 / 1000000000000)⟩ : ℂ)‖ ≤ (277 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 21 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[21] w)
      (a := (⟨(178863782413 / 1000000000000), (599996885651 / 1000000000000)⟩ : ℂ)) (a' := (⟨(-376447843019 / 250000000000), (-35835424807 / 1000000000000)⟩ : ℂ))
      (B := (6261 / 10000)) (e := 1 / 1000000000000) hc h21
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h23 : ‖(Tantibar c)^[23] w - (⟨(1088336116603 / 1000000000000), (35439326511 / 500000000000)⟩ : ℂ)‖ ≤ (837 / 1000000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 22 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[22] w)
      (a := (⟨(-376447843019 / 250000000000), (-35835424807 / 1000000000000)⟩ : ℂ)) (a' := (⟨(1088336116603 / 1000000000000), (35439326511 / 500000000000)⟩ : ℂ))
      (B := (15063 / 10000)) (e := 1 / 1000000000000) hc h22
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h24 : ‖(Tantibar c)^[24] w - (⟨(208044663 / 125000000000), (613010101 / 25000000000)⟩ : ℂ)‖ ≤ (457 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 23 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[23] w)
      (a := (⟨(1088336116603 / 1000000000000), (35439326511 / 500000000000)⟩ : ℂ)) (a' := (⟨(208044663 / 125000000000), (613010101 / 25000000000)⟩ : ℂ))
      (B := (10907 / 10000)) (e := 1 / 1000000000000) hc h23
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  have h25 : ‖(Tantibar c)^[25] w - (⟨(-1178385842073 / 1000000000000), (178718378573 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 250000000000) := by
    rw [Function.iterate_succ_apply' (Tantibar c) 24 w]
    exact Submission.Seed.Mandelbar.disk_step (z := (Tantibar c)^[24] w)
      (a := (⟨(208044663 / 125000000000), (613010101 / 25000000000)⟩ : ℂ)) (a' := (⟨(-1178385842073 / 1000000000000), (178718378573 / 1000000000000)⟩ : ℂ))
      (B := (123 / 5000)) (e := 1 / 1000000000000) hc h24
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar]))
      (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, Tantibar])) (by norm_num [radius])
  exact h25

end Submission.Obl.nonsymmetric_parabolic_five_witness
