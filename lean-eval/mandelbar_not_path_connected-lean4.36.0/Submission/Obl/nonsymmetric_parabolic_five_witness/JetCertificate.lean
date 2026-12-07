import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.Parameter
import Submission.Obl.nonsymmetric_parabolic_five_witness.Bounds

-- v4.36 port: noncomputable section
noncomputable section


open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

noncomputable section

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

def cCenter : ℂ := ⟨(-1177787361943953829856741 / 1000000000000000000000000), (447 / 2500)⟩
def zCenter : ℂ := ⟨(-589216062478221371509539 / 500000000000000000000000), (178718894611333749829647 / 1000000000000000000000000)⟩

theorem jet_certificate {c z : ℂ}
    (hc : ‖c - cCenter‖ ≤ radius) (hz : ‖z - zCenter‖ ≤ 2 * radius) :
    ‖(jet c z 10).b - (⟨-762, -14⟩ : ℂ)‖ ≤ 1 ∧
      TaylorBound c z 10 (1 / 10000) 500000 := by
  have hv0 : ‖(jet c z 0).v - zCenter‖ ≤ (1 / 500000000000) := by convert hz using 1 <;> norm_num [jet, radius]
  have ha0 : ‖(jet c z 0).a - 1‖ ≤ 0 := by simp [jet]
  have hb0 : ‖(jet c z 0).b - 0‖ ≤ 0 := by simp [jet]
  have hj1 : ‖(jet c z 1).v - (⟨(44743617 / 250000000), (600016173 / 1000000000)⟩ : ℂ)‖ ≤ (11 / 10000000000) ∧
      ‖(jet c z 1).a - (⟨(-9427457 / 4000000), (-357437789 / 1000000000)⟩ : ℂ)‖ ≤ (11 / 10000000000) ∧
      ‖(jet c z 1).b - (⟨1, 0⟩ : ℂ)‖ ≤ (1 / 1000000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 0) (V := (149 / 125)) (A := 1) (B := 0)
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hv0 ha0 hb0
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj2 : ‖(jet c z 2).v - (⟨(-150577491 / 100000000), (-35975151 / 1000000000)⟩ : ℂ)‖ ≤ (3 / 1250000000) ∧
      ‖(jet c z 2).a - (⟨(-207350071 / 500000000), (2956257811 / 1000000000)⟩ : ℂ)‖ ≤ (77 / 10000000000) ∧
      ‖(jet c z 2).b - (⟨(180781133 / 31250000), (-2884897039 / 1000000000)⟩ : ℂ)‖ ≤ (97 / 10000000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 1) (V := (3131 / 5000)) (A := (23839 / 10000)) (B := 1)
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj1.1 hj1.2.1 hj1.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj3 : ‖(jet c z 3).v - (⟨(544138253 / 500000000), (440369 / 6250000)⟩ : ℂ)‖ ≤ (83 / 10000000000) ∧
      ‖(jet c z 3).a - (⟨(73079689 / 50000000), (4436539939 / 500000000)⟩ : ℂ)‖ ≤ (193 / 5000000000) ∧
      ‖(jet c z 3).b - (⟨(-6549214421 / 250000000), (-5819857863 / 1000000000)⟩ : ℂ)‖ ≤ (1073 / 10000000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 2) (V := (15063 / 10000)) (A := (29853 / 10000)) (B := (12929 / 2000))
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj2.1 hj2.2.1 hj2.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj4 : ‖(jet c z 4).v - (⟨(318783 / 200000000), (6360541 / 250000000)⟩ : ℂ)‖ ≤ (3 / 156250000) ∧
      ‖(jet c z 4).a - (⟨(482714741 / 250000000), (-19518693723 / 1000000000)⟩ : ℂ)‖ ≤ (469 / 2000000000) ∧
      ‖(jet c z 4).b - (⟨(-26558803289 / 200000000), (-957883667 / 100000000)⟩ : ℂ)‖ ≤ (3437 / 2500000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 3) (V := (5453 / 5000)) (A := (89927 / 10000)) (B := (67089 / 2500))
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj3.1 hj3.2.1 hj3.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj5 : ‖(jet c z 5).v - (⟨(-9427457 / 8000000), (35743779 / 200000000)⟩ : ℂ)‖ ≤ (1 / 500000000) ∧
      ‖(jet c z 5).a - (⟨(62459429 / 62500000), (-36028183 / 1000000000)⟩ : ℂ)‖ ≤ (3831 / 5000000000) ∧
      ‖(jet c z 5).b - (⟨(-94296775099 / 250000000), (82163359473 / 1000000000)⟩ : ℂ)‖ ≤ (143827 / 10000000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 4) (V := (51 / 2000)) (A := (9807 / 500)) (B := (1331391 / 10000))
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj4.1 hj4.2.1 hj4.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj6 : ‖(jet c z 6).v - (⟨(44743617 / 250000000), (300008087 / 500000000)⟩ : ℂ)‖ ≤ (29 / 5000000000) ∧
      ‖(jet c z 6).a - (⟨(-234245649 / 100000000), (-442119301 / 1000000000)⟩ : ℂ)‖ ≤ (18317 / 10000000000) ∧
      ‖(jet c z 6).b - (⟨(34424316279 / 40000000), (13141632711 / 40000000)⟩ : ℂ)‖ ≤ (373661 / 10000000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 5) (V := (149 / 125)) (A := (10001 / 10000)) (B := (3860323 / 10000))
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj5.1 hj5.2.1 hj5.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj7 : ‖(jet c z 7).v - (⟨(-1505774911 / 1000000000), (-35975151 / 1000000000)⟩ : ℂ)‖ ≤ (83 / 10000000000) ∧
      ‖(jet c z 7).a - (⟨(-61584469 / 200000000), (593855939 / 200000000)⟩ : ℂ)‖ ≤ (23227 / 10000000000) ∧
      ‖(jet c z 7).b - (⟨(-40457145711 / 500000000), (-576214726961 / 500000000)⟩ : ℂ)‖ ≤ (662173 / 10000000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 6) (V := (3131 / 5000)) (A := (23839 / 10000)) (B := (2302967 / 2500))
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj6.1 hj6.2.1 hj6.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj8 : ‖(jet c z 8).v - (⟨(1088276509 / 1000000000), (440369 / 6250000)⟩ : ℂ)‖ ≤ (261 / 10000000000) ∧
      ‖(jet c z 8).a - (⟨(570482027 / 500000000), (8919978631 / 1000000000)⟩ : ℂ)‖ ≤ (881 / 125000000) ∧
      ‖(jet c z 8).b - (⟨(152037966949 / 1000000000), (-3474591909397 / 1000000000)⟩ : ℂ)‖ ≤ (1162663 / 5000000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 7) (V := (15063 / 10000)) (A := (29853 / 10000)) (B := (5776333 / 5000))
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj7.1 hj7.2.1 hj7.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj9 : ‖(jet c z 9).v - (⟨(796961 / 500000000), (6360541 / 250000000)⟩ : ℂ)‖ ≤ (29 / 500000000) ∧
      ‖(jet c z 9).a - (⟨(1226382493 / 1000000000), (-9787794437 / 500000000)⟩ : ℂ)‖ ≤ (39609 / 2500000000) ∧
      ‖(jet c z 9).b - (⟨(92785912083 / 125000000), (3760426929183 / 500000000)⟩ : ℂ)‖ ≤ (1019387 / 1250000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 8) (V := (5453 / 5000)) (A := (89927 / 10000)) (B := (34779167 / 10000))
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj8.1 hj8.2.1 hj8.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  have hj10 : ‖(jet c z 10).v - (⟨(-9427457 / 8000000), (89359447 / 500000000)⟩ : ℂ)‖ ≤ (1 / 250000000) ∧
      ‖(jet c z 10).a - (⟨(1000000201 / 1000000000), (11 / 40000000)⟩ : ℂ)‖ ≤ (30843 / 10000000000) ∧
      ‖(jet c z 10).b - (⟨(-762026964209 / 1000000000), (-274635603 / 20000000)⟩ : ℂ)‖ ≤ (15397631 / 10000000000) := by
    apply jet_disk_step (c₀ := cCenter) (n := 9) (V := (51 / 2000)) (A := (9807 / 500)) (B := (1889349 / 250))
      (rv := 1 / 1000000000) (ra := 1 / 1000000000) (rb := 1 / 1000000000) hc hj9.1 hj9.2.1 hj9.2.2
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · exact (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
    · norm_num [radius]
    · norm_num [radius]
    · norm_num [radius]
  constructor
  · calc
      _ ≤ ‖(jet c z 10).b - (⟨(-762026964209 / 1000000000), (-274635603 / 20000000)⟩ : ℂ)‖ + ‖(⟨(-762026964209 / 1000000000), (-274635603 / 20000000)⟩ : ℂ) - ⟨-762, -14⟩‖ := by simpa only [dist_eq_norm] using dist_triangle (jet c z 10).b (⟨-762026964209 / 1000000000, -274635603 / 20000000⟩ : ℂ) (⟨-762, -14⟩ : ℂ)
      _ ≤ (15397631 / 10000000000) + 1 / 2 := add_le_add hj10.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
      _ ≤ 1 := by norm_num
  · have ht0 := taylorBound_zero c z (1 / 10000)
    have hV0 : ‖(jet c z 0).v‖ ≤ (11921 / 10000) := by
      calc
        _ ≤ ‖(jet c z 0).v - (⟨(-589216062478221371509539 / 500000000000000000000000), (178718894611333749829647 / 1000000000000000000000000)⟩ : ℂ)‖ + ‖(⟨(-589216062478221371509539 / 500000000000000000000000), (178718894611333749829647 / 1000000000000000000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (1 / 500000000000) + (149 / 125) := add_le_add hv0 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (11921 / 10000) := by norm_num
    have hA0 : ‖(jet c z 0).a‖ ≤ 1 := by
      calc
        _ ≤ ‖(jet c z 0).a - (⟨1, 0⟩ : ℂ)‖ + ‖(⟨1, 0⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ 0 + 1 := add_le_add ha0 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ 1 := by norm_num
    have hB0 : ‖(jet c z 0).b‖ ≤ 0 := by
      calc
        _ ≤ ‖(jet c z 0).b - (⟨0, 0⟩ : ℂ)‖ + ‖(⟨0, 0⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ 0 + 0 := add_le_add hb0 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ 0 := by norm_num
    have ht1 : TaylorBound c z 1 (1 / 10000) 0 :=
      taylorBound_step hV0 hA0 hB0 (by norm_num) ht0 (by norm_num)
    have hV1 : ‖(jet c z 1).v‖ ≤ (6263 / 10000) := by
      calc
        _ ≤ ‖(jet c z 1).v - (⟨(44743617 / 250000000), (600016173 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(44743617 / 250000000), (600016173 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (11 / 10000000000) + (3131 / 5000) := add_le_add hj1.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (6263 / 10000) := by norm_num
    have hA1 : ‖(jet c z 1).a‖ ≤ (298 / 125) := by
      calc
        _ ≤ ‖(jet c z 1).a - (⟨(-9427457 / 4000000), (-357437789 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(-9427457 / 4000000), (-357437789 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (11 / 10000000000) + (23839 / 10000) := add_le_add hj1.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (298 / 125) := by norm_num
    have hB1 : ‖(jet c z 1).b‖ ≤ (10001 / 10000) := by
      calc
        _ ≤ ‖(jet c z 1).b - (⟨1, 0⟩ : ℂ)‖ + ‖(⟨1, 0⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (1 / 1000000000) + 1 := add_le_add hj1.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (10001 / 10000) := by norm_num
    have ht2 : TaylorBound c z 2 (1 / 10000) 5 :=
      taylorBound_step hV1 hA1 hB1 (by norm_num) ht1 (by norm_num)
    have hV2 : ‖(jet c z 2).v‖ ≤ (1883 / 1250) := by
      calc
        _ ≤ ‖(jet c z 2).v - (⟨(-150577491 / 100000000), (-35975151 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(-150577491 / 100000000), (-35975151 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (3 / 1250000000) + (15063 / 10000) := add_le_add hj2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (1883 / 1250) := by norm_num
    have hA2 : ‖(jet c z 2).a‖ ≤ (14927 / 5000) := by
      calc
        _ ≤ ‖(jet c z 2).a - (⟨(-207350071 / 500000000), (2956257811 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(-207350071 / 500000000), (2956257811 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (77 / 10000000000) + (29853 / 10000) := add_le_add hj2.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (14927 / 5000) := by norm_num
    have hB2 : ‖(jet c z 2).b‖ ≤ (32323 / 5000) := by
      calc
        _ ≤ ‖(jet c z 2).b - (⟨(180781133 / 31250000), (-2884897039 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(180781133 / 31250000), (-2884897039 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (97 / 10000000000) + (12929 / 2000) := add_le_add hj2.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (32323 / 5000) := by norm_num
    have ht3 : TaylorBound c z 3 (1 / 10000) 54 :=
      taylorBound_step hV2 hA2 hB2 (by norm_num) ht2 (by norm_num)
    have hV3 : ‖(jet c z 3).v‖ ≤ (10907 / 10000) := by
      calc
        _ ≤ ‖(jet c z 3).v - (⟨(544138253 / 500000000), (440369 / 6250000)⟩ : ℂ)‖ + ‖(⟨(544138253 / 500000000), (440369 / 6250000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (83 / 10000000000) + (5453 / 5000) := add_le_add hj3.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (10907 / 10000) := by norm_num
    have hA3 : ‖(jet c z 3).a‖ ≤ (11241 / 1250) := by
      calc
        _ ≤ ‖(jet c z 3).a - (⟨(73079689 / 50000000), (4436539939 / 500000000)⟩ : ℂ)‖ + ‖(⟨(73079689 / 50000000), (4436539939 / 500000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (193 / 5000000000) + (89927 / 10000) := add_le_add hj3.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (11241 / 1250) := by norm_num
    have hB3 : ‖(jet c z 3).b‖ ≤ (268357 / 10000) := by
      calc
        _ ≤ ‖(jet c z 3).b - (⟨(-6549214421 / 250000000), (-5819857863 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(-6549214421 / 250000000), (-5819857863 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (1073 / 10000000000) + (67089 / 2500) := add_le_add hj3.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (268357 / 10000) := by norm_num
    have ht4 : TaylorBound c z 4 (1 / 10000) 601 :=
      taylorBound_step hV3 hA3 hB3 (by norm_num) ht3 (by norm_num)
    have hV4 : ‖(jet c z 4).v‖ ≤ (16 / 625) := by
      calc
        _ ≤ ‖(jet c z 4).v - (⟨(318783 / 200000000), (6360541 / 250000000)⟩ : ℂ)‖ + ‖(⟨(318783 / 200000000), (6360541 / 250000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (3 / 156250000) + (51 / 2000) := add_le_add hj4.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (16 / 625) := by norm_num
    have hA4 : ‖(jet c z 4).a‖ ≤ (196141 / 10000) := by
      calc
        _ ≤ ‖(jet c z 4).a - (⟨(482714741 / 250000000), (-19518693723 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(482714741 / 250000000), (-19518693723 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (469 / 2000000000) + (9807 / 500) := add_le_add hj4.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (196141 / 10000) := by norm_num
    have hB4 : ‖(jet c z 4).b‖ ≤ (83212 / 625) := by
      calc
        _ ≤ ‖(jet c z 4).b - (⟨(-26558803289 / 200000000), (-957883667 / 100000000)⟩ : ℂ)‖ + ‖(⟨(-26558803289 / 200000000), (-957883667 / 100000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (3437 / 2500000000) + (1331391 / 10000) := add_le_add hj4.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (83212 / 625) := by norm_num
    have ht5 : TaylorBound c z 5 (1 / 10000) 5258 :=
      taylorBound_step hV4 hA4 hB4 (by norm_num) ht4 (by norm_num)
    have hV5 : ‖(jet c z 5).v‖ ≤ (11921 / 10000) := by
      calc
        _ ≤ ‖(jet c z 5).v - (⟨(-9427457 / 8000000), (35743779 / 200000000)⟩ : ℂ)‖ + ‖(⟨(-9427457 / 8000000), (35743779 / 200000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (1 / 500000000) + (149 / 125) := add_le_add hj5.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (11921 / 10000) := by norm_num
    have hA5 : ‖(jet c z 5).a‖ ≤ (5001 / 5000) := by
      calc
        _ ≤ ‖(jet c z 5).a - (⟨(62459429 / 62500000), (-36028183 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(62459429 / 62500000), (-36028183 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (3831 / 5000000000) + (10001 / 10000) := add_le_add hj5.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (5001 / 5000) := by norm_num
    have hB5 : ‖(jet c z 5).b‖ ≤ (965081 / 2500) := by
      calc
        _ ≤ ‖(jet c z 5).b - (⟨(-94296775099 / 250000000), (82163359473 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(-94296775099 / 250000000), (82163359473 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (143827 / 10000000000) + (3860323 / 10000) := add_le_add hj5.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (965081 / 2500) := by norm_num
    have ht6 : TaylorBound c z 6 (1 / 10000) 13325 :=
      taylorBound_step hV5 hA5 hB5 (by norm_num) ht5 (by norm_num)
    have hV6 : ‖(jet c z 6).v‖ ≤ (6263 / 10000) := by
      calc
        _ ≤ ‖(jet c z 6).v - (⟨(44743617 / 250000000), (300008087 / 500000000)⟩ : ℂ)‖ + ‖(⟨(44743617 / 250000000), (300008087 / 500000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (29 / 5000000000) + (3131 / 5000) := add_le_add hj6.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (6263 / 10000) := by norm_num
    have hA6 : ‖(jet c z 6).a‖ ≤ (298 / 125) := by
      calc
        _ ≤ ‖(jet c z 6).a - (⟨(-234245649 / 100000000), (-442119301 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(-234245649 / 100000000), (-442119301 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (18317 / 10000000000) + (23839 / 10000) := add_le_add hj6.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (298 / 125) := by norm_num
    have hB6 : ‖(jet c z 6).b‖ ≤ (9211869 / 10000) := by
      calc
        _ ≤ ‖(jet c z 6).b - (⟨(34424316279 / 40000000), (13141632711 / 40000000)⟩ : ℂ)‖ + ‖(⟨(34424316279 / 40000000), (13141632711 / 40000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (373661 / 10000000000) + (2302967 / 2500) := add_le_add hj6.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (9211869 / 10000) := by norm_num
    have ht7 : TaylorBound c z 7 (1 / 10000) 21175 :=
      taylorBound_step hV6 hA6 hB6 (by norm_num) ht6 (by norm_num)
    have hV7 : ‖(jet c z 7).v‖ ≤ (1883 / 1250) := by
      calc
        _ ≤ ‖(jet c z 7).v - (⟨(-1505774911 / 1000000000), (-35975151 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(-1505774911 / 1000000000), (-35975151 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (83 / 10000000000) + (15063 / 10000) := add_le_add hj7.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (1883 / 1250) := by norm_num
    have hA7 : ‖(jet c z 7).a‖ ≤ (14927 / 5000) := by
      calc
        _ ≤ ‖(jet c z 7).a - (⟨(-61584469 / 200000000), (593855939 / 200000000)⟩ : ℂ)‖ + ‖(⟨(-61584469 / 200000000), (593855939 / 200000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (23227 / 10000000000) + (29853 / 10000) := add_le_add hj7.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (14927 / 5000) := by norm_num
    have hB7 : ‖(jet c z 7).b‖ ≤ (11552667 / 10000) := by
      calc
        _ ≤ ‖(jet c z 7).b - (⟨(-40457145711 / 500000000), (-576214726961 / 500000000)⟩ : ℂ)‖ + ‖(⟨(-40457145711 / 500000000), (-576214726961 / 500000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (662173 / 10000000000) + (5776333 / 5000) := add_le_add hj7.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (11552667 / 10000) := by norm_num
    have ht8 : TaylorBound c z 8 (1 / 10000) 70841 :=
      taylorBound_step hV7 hA7 hB7 (by norm_num) ht7 (by norm_num)
    have hV8 : ‖(jet c z 8).v‖ ≤ (10907 / 10000) := by
      calc
        _ ≤ ‖(jet c z 8).v - (⟨(1088276509 / 1000000000), (440369 / 6250000)⟩ : ℂ)‖ + ‖(⟨(1088276509 / 1000000000), (440369 / 6250000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (261 / 10000000000) + (5453 / 5000) := add_le_add hj8.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (10907 / 10000) := by norm_num
    have hA8 : ‖(jet c z 8).a‖ ≤ (11241 / 1250) := by
      calc
        _ ≤ ‖(jet c z 8).a - (⟨(570482027 / 500000000), (8919978631 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(570482027 / 500000000), (8919978631 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (881 / 125000000) + (89927 / 10000) := add_le_add hj8.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (11241 / 1250) := by norm_num
    have hB8 : ‖(jet c z 8).b‖ ≤ (3477917 / 1000) := by
      calc
        _ ≤ ‖(jet c z 8).b - (⟨(152037966949 / 1000000000), (-3474591909397 / 1000000000)⟩ : ℂ)‖ + ‖(⟨(152037966949 / 1000000000), (-3474591909397 / 1000000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (1162663 / 5000000000) + (34779167 / 10000) := add_le_add hj8.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (3477917 / 1000) := by norm_num
    have ht9 : TaylorBound c z 9 (1 / 10000) 218427 :=
      taylorBound_step hV8 hA8 hB8 (by norm_num) ht8 (by norm_num)
    have hV9 : ‖(jet c z 9).v‖ ≤ (16 / 625) := by
      calc
        _ ≤ ‖(jet c z 9).v - (⟨(796961 / 500000000), (6360541 / 250000000)⟩ : ℂ)‖ + ‖(⟨(796961 / 500000000), (6360541 / 250000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (29 / 500000000) + (51 / 2000) := add_le_add hj9.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (16 / 625) := by norm_num
    have hA9 : ‖(jet c z 9).a‖ ≤ (196141 / 10000) := by
      calc
        _ ≤ ‖(jet c z 9).a - (⟨(1226382493 / 1000000000), (-9787794437 / 500000000)⟩ : ℂ)‖ + ‖(⟨(1226382493 / 1000000000), (-9787794437 / 500000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (39609 / 2500000000) + (9807 / 500) := add_le_add hj9.2.1 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (196141 / 10000) := by norm_num
    have hB9 : ‖(jet c z 9).b‖ ≤ (75573969 / 10000) := by
      calc
        _ ≤ ‖(jet c z 9).b - (⟨(92785912083 / 125000000), (3760426929183 / 500000000)⟩ : ℂ)‖ + ‖(⟨(92785912083 / 125000000), (3760426929183 / 500000000)⟩ : ℂ)‖ := norm_le_norm_sub_add _ _
        _ ≤ (1019387 / 1250000000) + (1889349 / 250) := add_le_add hj9.2.2 (Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, cCenter, zCenter]))
        _ ≤ (75573969 / 10000) := by norm_num
    have ht10 : TaylorBound c z 10 (1 / 10000) 314248 :=
      taylorBound_step hV9 hA9 hB9 (by norm_num) ht9 (by norm_num)
    intro w hw
    exact (ht10 w hw).trans (by gcongr; norm_num)

end Submission.Obl.nonsymmetric_parabolic_five_witness
