import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RationalExpansion

-- v4.36 port: noncomputable section
noncomputable section


/-! A rational expansion certificate near the marked repelling cycle. -/

open Complex Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

def markedExpansionFrames : Fin 11 → RationalExpansionFrame := ![
  ⟨⟨(-1175384782619 / 1000000000000), (11025464413 / 62500000000), (1 / 5000)⟩, 0, 1⟩,
  ⟨⟨(173809805639 / 1000000000000), (118698643791 / 200000000000), (118864911 / 250000000000)⟩, (3 / 1000000000000), (2376698204773 / 1000000000000)⟩,
  ⟨⟨(-1498624352409 / 1000000000000), (-27509882069 / 1000000000000), (11765883 / 20000000000)⟩, (7 / 1000000000000), (58746765073 / 20000000000)⟩,
  ⟨⟨(534259078011 / 500000000000), (96346041599 / 1000000000000), (220488379 / 125000000000)⟩, (3 / 125000000000), (8801960446511 / 1000000000000)⟩,
  ⟨⟨(-44151509983 / 1000000000000), (-27094989419 / 1000000000000), (946984339 / 250000000000)⟩, (11 / 200000000000), (589230252223 / 31250000000)⟩,
  ⟨⟨(-587692391309 / 500000000000), (11025464413 / 62500000000), (406797377 / 1000000000000)⟩, (9 / 1000000000000), (905331392263 / 500000000000)⟩,
  ⟨⟨(43452451409 / 250000000000), (118698643791 / 200000000000), (483581401 / 500000000000)⟩, (1 / 40000000000), (1344578159 / 312500000)⟩,
  ⟨⟨(-149862435241 / 100000000000), (-13754941033 / 500000000000), (47886489 / 40000000000)⟩, (17 / 500000000000), (66417153423 / 12500000000)⟩,
  ⟨⟨(42740726241 / 40000000000), (12043255201 / 125000000000), (897557659 / 250000000000)⟩, (21 / 200000000000), (9947162009 / 625000000)⟩,
  ⟨⟨(-22075754989 / 500000000000), (-27094989439 / 1000000000000), (7716469343 / 1000000000000)⟩, (229 / 1000000000000), (17017808365259 / 500000000000)⟩,
  ⟨⟨(-1175384782619 / 1000000000000), (176407430607 / 1000000000000), (429504003 / 500000000000)⟩, (27 / 1000000000000), (375123422987 / 125000000000)⟩]

def markedExpansionChecks : Fin 10 → RationalExpansionCheck := ![
  ⟨(1188549102387 / 1000000000000), (297137275597 / 250000000000), (1 / 500000000000)⟩,
  ⟨(4947364871 / 8000000000), (154605152219 / 250000000000), (1 / 500000000000)⟩,
  ⟨(749438413621 / 500000000000), (1498876827243 / 1000000000000), (1 / 500000000000)⟩,
  ⟨(536426511621 / 500000000000), (1072853023243 / 1000000000000), (1 / 500000000000)⟩,
  ⟨(25901227217 / 500000000000), (10360490887 / 200000000000), (1 / 500000000000)⟩,
  ⟨(594274551193 / 500000000000), (1188549102387 / 1000000000000), (1 / 500000000000)⟩,
  ⟨(309210304437 / 500000000000), (4947364871 / 8000000000), (1 / 500000000000)⟩,
  ⟨(1498876827243 / 1000000000000), (374719206811 / 250000000000), (1 / 500000000000)⟩,
  ⟨(536426511623 / 500000000000), (1072853023247 / 1000000000000), (1 / 500000000000)⟩,
  ⟨(1295061361 / 25000000000), (51802454441 / 1000000000000), (1 / 500000000000)⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma markedExpansionChecks_valid : ∀ i : Fin 10,
    (markedExpansionChecks i).Valid (markedExpansionFrames i.castSucc) (markedExpansionFrames i.succ) := by
  decide +kernel

noncomputable def markedRayCenter : ℂ := (markedExpansionFrames 0).disk.center

lemma marked_ray_center_expansion {x y : ℂ}
    (hx : ‖x - markedRayCenter‖ ≤ 1 / 5000)
    (hy : ‖y - markedRayCenter‖ ≤ 1 / 5000) :
    (5 / 2 : ℝ) * ‖x - y‖ ≤ ‖(Tantibar cW)^[10] x - (Tantibar cW)^[10] y‖ ∧
    ‖(Tantibar cW)^[10] markedRayCenter - markedRayCenter‖ ≤ 1 / 100000000 := by
  have h0x : ‖x - (markedExpansionFrames 0).disk.center‖ ≤
      ((markedExpansionFrames 0).disk.radius : ℝ) := by
    simpa [markedRayCenter, markedExpansionFrames] using hx
  have h0y : ‖y - (markedExpansionFrames 0).disk.center‖ ≤
      ((markedExpansionFrames 0).disk.radius : ℝ) := by
    simpa [markedRayCenter, markedExpansionFrames] using hy
  have h0p : ‖markedRayCenter - (markedExpansionFrames 0).disk.center‖ ≤
      ((markedExpansionFrames 0).centerRadius : ℝ) := by simp [markedRayCenter, markedExpansionFrames]
  have h0d : ((markedExpansionFrames 0).factor : ℝ) * ‖x - y‖ ≤ ‖x - y‖ := by
    norm_num [markedExpansionFrames]
  have h1 := RationalExpansionCheck.sound (markedExpansionChecks_valid 0) h0x h0y h0p (norm_nonneg _) h0d
  have h2 := RationalExpansionCheck.sound (markedExpansionChecks_valid 1) h1.1 h1.2.1 h1.2.2.1 (norm_nonneg _) h1.2.2.2
  have h3 := RationalExpansionCheck.sound (markedExpansionChecks_valid 2) h2.1 h2.2.1 h2.2.2.1 (norm_nonneg _) h2.2.2.2
  have h4 := RationalExpansionCheck.sound (markedExpansionChecks_valid 3) h3.1 h3.2.1 h3.2.2.1 (norm_nonneg _) h3.2.2.2
  have h5 := RationalExpansionCheck.sound (markedExpansionChecks_valid 4) h4.1 h4.2.1 h4.2.2.1 (norm_nonneg _) h4.2.2.2
  have h6 := RationalExpansionCheck.sound (markedExpansionChecks_valid 5) h5.1 h5.2.1 h5.2.2.1 (norm_nonneg _) h5.2.2.2
  have h7 := RationalExpansionCheck.sound (markedExpansionChecks_valid 6) h6.1 h6.2.1 h6.2.2.1 (norm_nonneg _) h6.2.2.2
  have h8 := RationalExpansionCheck.sound (markedExpansionChecks_valid 7) h7.1 h7.2.1 h7.2.2.1 (norm_nonneg _) h7.2.2.2
  have h9 := RationalExpansionCheck.sound (markedExpansionChecks_valid 8) h8.1 h8.2.1 h8.2.2.1 (norm_nonneg _) h8.2.2.2
  have h10 := RationalExpansionCheck.sound (markedExpansionChecks_valid 9) h9.1 h9.2.1 h9.2.2.1 (norm_nonneg _) h9.2.2.2
  constructor
  · have hd := h10.2.2.2
    change ((markedExpansionFrames 10).factor : ℝ) * ‖x - y‖ ≤
      ‖(Tantibar cW)^[10] x - (Tantibar cW)^[10] y‖ at hd
    refine le_trans ?_ hd
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    norm_num [markedExpansionFrames]
  · have hp := h10.2.2.1
    change ‖(Tantibar cW)^[10] markedRayCenter - (markedExpansionFrames 10).disk.center‖ ≤
      ((markedExpansionFrames 10).centerRadius : ℝ) at hp
    have hdist : ‖(markedExpansionFrames 10).disk.center - markedRayCenter‖ ≤ ((1 / 500000000000) : ℝ) := by
      have hdistq : (markedExpansionFrames 10).disk.distSq (markedExpansionFrames 0).disk ≤
          (1 / 500000000000 : ℚ) ^ 2 := by decide +kernel
      have he := RationalRayDisk.dist_le (r := 1 / 500000000000) (by norm_num) hdistq
      simpa only [markedRayCenter, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using he
    have hh := norm_sub_le_norm_sub_add_norm_sub ((Tantibar cW)^[10] markedRayCenter)
      (markedExpansionFrames 10).disk.center markedRayCenter
    have hr : ((markedExpansionFrames 10).centerRadius : ℝ) + 1 / 500000000000 ≤
        1 / 100000000 := by norm_num [markedExpansionFrames]
    linarith only [hp, hdist, hh, hr]

end Submission.Obl.attachment_periodic_access_height
