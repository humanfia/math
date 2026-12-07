import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.OrbitChunks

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

def entryCenter : ℂ := ⟨(-1178385842073 / 1000000000000), (178718378573 / 1000000000000)⟩

theorem critical_entry_disk {c : ℂ} (hc : ‖c - cCenter‖ ≤ radius) :
    ‖(Tantibar c)^[250] c - entryCenter‖ ≤ 1 / 100000000 := by
  have h0 : ‖c - cCenter‖ ≤ radius := hc
  have h25 : ‖(Tantibar c)^[25] c - (⟨(-58908437849 / 50000000000), (178707906733 / 1000000000000)⟩ : ℂ)‖ ≤ (13 / 1000000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 0 c]
    exact orbit_chunk_0 (c := c) (w := (Tantibar c)^[0] c) hc h0
  have h50 : ‖(Tantibar c)^[50] c - (⟨(-147282720291 / 125000000000), (178720398547 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 1000000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 25 c]
    exact orbit_chunk_1 (c := c) (w := (Tantibar c)^[25] c) hc h25
  have h75 : ‖(Tantibar c)^[75] c - (⟨(-294576344159 / 250000000000), (44678804683 / 250000000000)⟩ : ℂ)‖ ≤ (1 / 31250000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 50 c]
    exact orbit_chunk_2 (c := c) (w := (Tantibar c)^[50] c) hc h50
  have h100 : ‖(Tantibar c)^[100] c - (⟨(-1178330891171 / 1000000000000), (178718630989 / 1000000000000)⟩ : ℂ)‖ ≤ (1 / 25000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 75 c]
    exact orbit_chunk_3 (c := c) (w := (Tantibar c)^[75] c) hc h75
  have h125 : ‖(Tantibar c)^[125] c - (⟨(-147293471861 / 125000000000), (89358382629 / 500000000000)⟩ : ℂ)‖ ≤ (49 / 1000000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 100 c]
    exact orbit_chunk_4 (c := c) (w := (Tantibar c)^[100] c) hc h100
  have h150 : ‖(Tantibar c)^[150] c - (⟨(-1178359743843 / 1000000000000), (89359188671 / 500000000000)⟩ : ℂ)‖ ≤ (29 / 500000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 125 c]
    exact orbit_chunk_5 (c := c) (w := (Tantibar c)^[125] c) hc h125
  have h175 : ‖(Tantibar c)^[175] c - (⟨(-1178368731131 / 1000000000000), (44679352501 / 250000000000)⟩ : ℂ)‖ ≤ (33 / 500000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 150 c]
    exact orbit_chunk_6 (c := c) (w := (Tantibar c)^[150] c) hc h150
  have h200 : ‖(Tantibar c)^[200] c - (⟨(-9427005547 / 8000000000), (35743670523 / 200000000000)⟩ : ℂ)‖ ≤ (3 / 40000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 175 c]
    exact orbit_chunk_7 (c := c) (w := (Tantibar c)^[175] c) hc h175
  have h225 : ‖(Tantibar c)^[225] c - (⟨(-589190641427 / 500000000000), (89358879519 / 500000000000)⟩ : ℂ)‖ ≤ (83 / 1000000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 200 c]
    exact orbit_chunk_8 (c := c) (w := (Tantibar c)^[200] c) hc h200
  have h250 : ‖(Tantibar c)^[250] c - (⟨(-1178385842073 / 1000000000000), (178718378573 / 1000000000000)⟩ : ℂ)‖ ≤ (23 / 250000000000) := by
    rw [Function.iterate_add_apply (Tantibar c) 25 225 c]
    exact orbit_chunk_9 (c := c) (w := (Tantibar c)^[225] c) hc h225
  exact h250.trans (by norm_num)

theorem critical_entry {c z b : ℂ} (hc : ‖c - cCenter‖ ≤ radius)
    (hz : ‖z - zCenter‖ ≤ 2 * radius)
    (hb : ‖b - (⟨-762, -14⟩ : ℂ)‖ ≤ 1) :
    ‖b * ((Tantibar c)^[250] c - z) + 1 / 28‖ ≤ 1 / 1000 := by
  have hw := critical_entry_disk hc
  have hd : ‖((Tantibar c)^[250] c - z) - (entryCenter - zCenter)‖ ≤
      1 / 100000000 + 2 * radius := by
    calc
      _ = ‖((Tantibar c)^[250] c - entryCenter) - (z - zCenter)‖ := by congr 1; ring
      _ ≤ ‖(Tantibar c)^[250] c - entryCenter‖ + ‖z - zCenter‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hw hz
  have hB : ‖(⟨-762, -14⟩ : ℂ)‖ ≤ 763 :=
    Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num) (by norm_num)
  have hD : ‖entryCenter - zCenter‖ ≤ 1 / 20000 :=
    Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num)
      (by norm_num [entryCenter, zCenter, Complex.sub_re, Complex.sub_im])
  have hp := mul_disk hb hd hB hD
  have he : ‖(⟨-762, -14⟩ : ℂ) * (entryCenter - zCenter) + 1 / 28‖ ≤ 3 / 5000 :=
    Submission.Seed.Mandelbar.norm_le_of_sq_le (by norm_num)
      (by norm_num [entryCenter, zCenter, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im, Complex.normSq_apply])
  calc
    _ = ‖(b * ((Tantibar c)^[250] c - z) - (⟨-762, -14⟩ : ℂ) * (entryCenter - zCenter)) +
        ((⟨-762, -14⟩ : ℂ) * (entryCenter - zCenter) + 1 / 28)‖ := by congr 1; ring
    _ ≤ ‖b * ((Tantibar c)^[250] c - z) - (⟨-762, -14⟩ : ℂ) * (entryCenter - zCenter)‖ +
        ‖(⟨-762, -14⟩ : ℂ) * (entryCenter - zCenter) + 1 / 28‖ := norm_add_le _ _
    _ ≤ (763 * (1 / 100000000 + 2 * radius) + (1 / 20000) * 1 +
        1 * (1 / 100000000 + 2 * radius)) + 3 / 5000 := add_le_add hp he
    _ ≤ 1 / 1000 := by norm_num [radius]

end Submission.Obl.nonsymmetric_parabolic_five_witness
