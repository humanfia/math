/-
Adapted from: here:o062
Original proof: o062/x0511, 7460d8c9,
Submission/Obl/k4_scalar_mesh_projection/CellJitterField.lean.
The original incidence mass and original control palette remain unchanged.
-/

import Submission.Lib.K4ScalarCoreAssembly.CellJitter

namespace Submission.Lib.K4ScalarCoreAssembly

open Set MeasureTheory
open scoped ENNReal

/-- The literal packet mass floor converts its discrete base ceiling to a
ceiling relative to the unchanged original incidence mass. -/
theorem original_incidence_relative_cell_ceiling {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (x : Ω → Fin 2 → ℝ)
    (H h ξ : ℝ) (hH : 0 < H) (_hh : 0 < h) (_hξ : 0 < ξ) (prior : ℝ≥0∞)
    (hmass : ENNReal.ofReal (h/H) * prior ≤ ν univ)
    (hcap : ∀ q : Fin 2 → ℤ, ν {ω | jitterCellCode ξ (x ω) = q} ≤
      ENNReal.ofReal (H*h*ξ^2) * prior) :
    ∀ q : Fin 2 → ℤ, ν {ω | jitterCellCode ξ (x ω) = q} ≤
      ENNReal.ofReal (H^2 * (ν univ).toReal) * ENNReal.ofReal (ξ^2) := by
  intro q
  have hcoef : ENNReal.ofReal (H*h*ξ^2) =
      ENNReal.ofReal (H^2*ξ^2) * ENNReal.ofReal (h/H) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hH.ne']
  calc
    _ ≤ ENNReal.ofReal (H*h*ξ^2) * prior := hcap q
    _ = ENNReal.ofReal (H^2*ξ^2) * (ENNReal.ofReal (h/H)*prior) := by rw [hcoef,mul_assoc]
    _ ≤ ENNReal.ofReal (H^2*ξ^2) * ν univ := mul_le_mul' le_rfl hmass
    _ = ENNReal.ofReal (H^2*ξ^2) * ENNReal.ofReal (ν univ).toReal :=
      congrArg (fun t => ENNReal.ofReal (H^2*ξ^2)*t)
        (ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Rescaling a base and its mesh width by the SAME factor preserves every
original integer label; no floor-coarsening identity is assumed. -/
lemma jitterCellCode_rescale {d : ℕ} {ξ R : ℝ} (hξ : ξ ≠ 0) (hR : R ≠ 0)
    (x : Fin d → ℝ) :
    jitterCellCode (ξ/R) (fun i => x i/R) = jitterCellCode ξ x := by
  funext i
  unfold jitterCellCode
  congr 1
  field_simp

/-- A uniform change of base scale costs exactly its dimensional Jacobian
in the continuous ceiling obtained from the original discrete caps. -/
theorem jitterReference_scaled_base_domination {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ν : Measure Ω) (x : Ω → Fin d → ℝ) (hx : Measurable x)
    {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 < R) (C : ℝ≥0∞)
    (hcap : ∀ q : Fin d → ℤ, ν {ω | jitterCellCode ξ (x ω) = q} ≤
      C * ENNReal.ofReal (ξ^d)) :
    (jitterReference ν (fun ω i => x ω i/R) (ξ/R)).map Prod.snd ≤
      (C * ENNReal.ofReal (R^d)) • volume := by
  apply jitterReference_base_domination ν (fun ω i => x ω i/R) (by fun_prop)
    (div_pos hξ hR) (C * ENNReal.ofReal (R^d))
  intro q
  have hcode : {ω | jitterCellCode (ξ/R) (fun i => x ω i/R) = q} =
      {ω | jitterCellCode ξ (x ω) = q} := by
    ext ω
    change jitterCellCode (ξ/R) (fun i => x ω i/R) = q ↔ jitterCellCode ξ (x ω) = q
    rw [jitterCellCode_rescale hξ.ne' hR.ne' (x ω)]
  rw [hcode]
  convert hcap q using 1
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← mul_pow, mul_div_cancel₀ _ hR.ne']

/-- Scaling a packet box of radius H by 2H places its original bases in the
half-unit square used by the uniform endpoint-jitter certificate. -/
lemma scaled_original_base_mem_half_box {d : ℕ} {H : ℝ} (hH : 0 < H)
    (x : Fin d → ℝ) (hbox : ∀ i, |x i| ≤ H) :
    (fun i => x i/(2*H)) ∈ Icc (fun _ => -(1/2) : Fin d → ℝ) (fun _ => 1/2) := by
  have hd : 0 < 2*H := by positivity
  constructor <;> intro i
  · apply (le_div_iff₀ hd).mpr
    have h := (abs_le.mp (hbox i)).1
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    have h := (abs_le.mp (hbox i)).2
    nlinarith

/-- The literal field certificate gives a continuous base ceiling 4H^4 times
the SAME original incidence mass after placing its base box in the half square. -/
theorem jitterReference_field_base_domination {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (x : Ω → Fin 2 → ℝ) (hx : Measurable x)
    (H h ξ : ℝ) (hH : 0 < H) (hh : 0 < h) (hξ : 0 < ξ) (prior : ℝ≥0∞)
    (hmass : ENNReal.ofReal (h/H)*prior ≤ ν univ)
    (hcap : ∀ q : Fin 2 → ℤ, ν {ω | jitterCellCode ξ (x ω) = q} ≤
      ENNReal.ofReal (H*h*ξ^2)*prior) :
    (jitterReference ν (fun ω i => x ω i/(2*H)) (ξ/(2*H))).map Prod.snd ≤
      ENNReal.ofReal ((4*H^4)*(ν univ).toReal) • volume := by
  have hrel := original_incidence_relative_cell_ceiling ν x H h ξ hH hh hξ prior hmass hcap
  have hscaled := jitterReference_scaled_base_domination ν x hx hξ
    (by positivity : 0 < 2*H) _ hrel
  convert hscaled using 1
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The original control palette can remain part of the finite reference. Its
probability product adds no mass factor and changes no original base-cell cap. -/
theorem jitterReference_field_palette_base_domination {Ω V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V]
    (ν : Measure Ω) [IsFiniteMeasure ν] (π : Measure V) [IsProbabilityMeasure π]
    (x : Ω → Fin 2 → ℝ) (hx : Measurable x)
    (H h ξ : ℝ) (hH : 0 < H) (hh : 0 < h) (hξ : 0 < ξ) (prior : ℝ≥0∞)
    (hmass : ENNReal.ofReal (h/H)*prior ≤ ν univ)
    (hcap : ∀ q : Fin 2 → ℤ, ν {ω | jitterCellCode ξ (x ω) = q} ≤
      ENNReal.ofReal (H*h*ξ^2)*prior) :
    (jitterReference (ν.prod π) (fun z i => x z.1 i/(2*H)) (ξ/(2*H))).map Prod.snd ≤
      ENNReal.ofReal ((4*H^4)*(ν univ).toReal) • volume := by
  have htotal : (ν.prod π) univ = ν univ := by
    rw [← Set.univ_prod_univ,Measure.prod_prod,(measure_univ : π univ = 1),mul_one]
  have hcap' (q : Fin 2 → ℤ) :
      (ν.prod π) {z | jitterCellCode ξ (x z.1) = q} ≤ ENNReal.ofReal (H*h*ξ^2)*prior := by
    have hset : {z : Ω × V | jitterCellCode ξ (x z.1) = q} =
        {ω | jitterCellCode ξ (x ω) = q} ×ˢ univ := by ext z; simp
    rw [hset,Measure.prod_prod,(measure_univ : π univ = 1),mul_one]
    exact hcap q
  have hfloor : ENNReal.ofReal (h/H)*prior ≤ (ν.prod π) univ := by rwa [htotal]
  have h := jitterReference_field_base_domination (ν.prod π) (fun z => x z.1)
    (hx.comp measurable_fst) H h ξ hH hh hξ prior hfloor hcap'
  simpa only [htotal] using h

end Submission.Lib.K4ScalarCoreAssembly
