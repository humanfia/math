import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicCycleAccess

/-! Reflection symmetries of the normalized dynamical rays. -/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

noncomputable def dynamicalReflection (ω w : ℂ) : ℂ := ω * conj w

lemma cube_one_ne_zero {ω : ℂ} (hω : ω ^ 3 = 1) : ω ≠ 0 := by
  intro h
  simp [h] at hω

lemma cube_one_norm {ω : ℂ} (hω : ω ^ 3 = 1) : ‖ω‖ = 1 := by
  have h := congrArg norm hω
  rw [norm_pow, norm_one] at h
  have he : (1 : ℝ) ^ 3 = 1 := by norm_num
  exact (pow_left_inj₀ (norm_nonneg ω) zero_le_one (by norm_num : (3 : ℕ) ≠ 0)).mp
    (h.trans he.symm)

lemma cube_one_conj {ω : ℂ} (hω : ω ^ 3 = 1) : conj ω = ω ^ 2 := by
  apply mul_left_cancel₀ (cube_one_ne_zero hω)
  rw [mul_conj, Complex.normSq_eq_norm_sq, cube_one_norm hω]
  norm_num
  exact (by rw [← pow_succ', hω])

lemma dynamicalReflection_involutive {ω : ℂ} (hω : ω ^ 3 = 1) :
    Involutive (dynamicalReflection ω) := by
  intro w
  simp only [dynamicalReflection, map_mul, conj_conj, cube_one_conj hω]
  rw [← mul_assoc, ← pow_succ', hω, one_mul]

lemma norm_dynamicalReflection {ω : ℂ} (hω : ω ^ 3 = 1) (w : ℂ) :
    ‖dynamicalReflection ω w‖ = ‖w‖ := by
  simp [dynamicalReflection, norm_mul, cube_one_norm hω]

lemma continuous_dynamicalReflection (ω : ℂ) : Continuous (dynamicalReflection ω) :=
  continuous_const.mul Complex.continuous_conj

lemma dynamicalReflection_tantibar {ω c : ℂ} (hω : ω ^ 3 = 1)
    (hc : dynamicalReflection ω c = c) (w : ℂ) :
    dynamicalReflection ω (Tantibar c w) = Tantibar c (dynamicalReflection ω w) := by
  have hconj2 : (conj ω) ^ 2 = ω := by
    rw [cube_one_conj hω]
    calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω, one_mul]
  simp only [dynamicalReflection, Tantibar, map_add, map_pow, map_mul, conj_conj,
    mul_pow, hconj2]
  change ω * (w ^ 2 + conj c) = ω * w ^ 2 + c
  rw [mul_add]
  exact congrArg (ω * w ^ 2 + ·) hc

lemma dynamicalReflection_iterate {ω c : ℂ} (hω : ω ^ 3 = 1)
    (hc : dynamicalReflection ω c = c) (n : ℕ) (w : ℂ) :
    dynamicalReflection ω ((Tantibar c)^[n] w) =
      (Tantibar c)^[n] (dynamicalReflection ω w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', dynamicalReflection_tantibar hω hc,
      ih, Function.iterate_succ_apply']

lemma green_dynamicalReflection {ω c : ℂ} (hω : ω ^ 3 = 1)
    (hc : dynamicalReflection ω c = c) (w : ℂ) :
    green c (dynamicalReflection ω w) = green c w := by
  unfold green
  congr 1
  funext n
  simp only [greenApprox, ← dynamicalReflection_iterate hω hc, norm_dynamicalReflection hω]

lemma dynamicalReflection_mem_bdom {ω c w : ℂ} (hω : ω ^ 3 = 1)
    (hc : dynamicalReflection ω c = c) (hw : w ∈ bdom c) :
    dynamicalReflection ω w ∈ bdom c := by
  change green c 0 < green c (dynamicalReflection ω w)
  rwa [green_dynamicalReflection hω hc]

lemma dynamicalReflection_tendsto_cocompact {ω : ℂ} (hω : ω ^ 3 = 1) :
    Tendsto (dynamicalReflection ω) (cocompact ℂ) (cocompact ℂ) := by
  let e : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans
    (Homeomorph.mulLeft₀ ω (cube_one_ne_zero hω))
  exact (e.map_cocompact).le

theorem bott_dynamicalReflection {ω c w : ℂ} (hω : ω ^ 3 = 1)
    (hc : dynamicalReflection ω c = c) (hw : w ∈ bdom c) :
    bott c (dynamicalReflection ω w) = dynamicalReflection ω (bott c w) := by
  let B : ℂ → ℂ := fun z => dynamicalReflection ω (bott c (dynamicalReflection ω z))
  have hB : DifferentiableOn ℂ B (bdom c) := by
    intro z hz
    have hd : DifferentiableAt ℂ (bott c) (dynamicalReflection ω z) :=
      (differentiableOn_bott c).differentiableAt
        ((isOpen_bdom c).mem_nhds (dynamicalReflection_mem_bdom hω hc hz))
    have hcomp : DifferentiableAt ℂ (fun v => bott c (ω * v)) (conj z) :=
      hd.comp (conj z) (differentiableAt_id.const_mul ω)
    have hconj : DifferentiableAt ℂ (fun v => conj (bott c (ω * conj v))) z := by
      simpa only [Function.comp_def, conj_conj] using hcomp.conj_conj
    exact (hconj.const_mul ω).differentiableWithinAt
  have hfe : ∀ z ∈ bdom c, B (Tantibar c z) = conj (B z) ^ 2 := by
    intro z hz
    have hω4 : (ω ^ 2) ^ 2 = ω := by
      calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
        _ = ω := by rw [hω, one_mul]
    change dynamicalReflection ω (bott c (dynamicalReflection ω (Tantibar c z))) =
      conj (dynamicalReflection ω (bott c (dynamicalReflection ω z))) ^ 2
    rw [dynamicalReflection_tantibar hω hc,
      bott_tantibar (dynamicalReflection_mem_bdom hω hc hz)]
    simp only [dynamicalReflection, map_pow, map_mul, conj_conj, mul_pow, cube_one_conj hω, hω4]
  have hn : Tendsto (fun z => B z / z) (cocompact ℂ) (𝓝 1) := by
    have hh := Complex.continuous_conj.continuousAt.tendsto.comp
      ((tendsto_bott_div c).comp (dynamicalReflection_tendsto_cocompact hω))
    simp only [map_one] at hh
    refine hh.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    have hz0 : z ≠ 0 := hz
    have hω0 := cube_one_ne_zero hω
    change conj (bott c (ω * conj z) / (ω * conj z)) =
      (ω * conj (bott c (ω * conj z))) / z
    rw [map_div₀, map_mul, conj_conj]
    have hcj : ω * conj ω = 1 := by
      rw [mul_conj, Complex.normSq_eq_norm_sq, cube_one_norm hω]
      norm_num
    have hconj0 : conj ω ≠ 0 := by simpa using hω0
    field_simp [hconj0, hz0]
    linear_combination -conj (bott c (ω * conj z)) * hcj
  have he := eqOn_bott_of_boettcher hB hfe hn hw
  have hh := congrArg (dynamicalReflection ω) he
  change dynamicalReflection ω (dynamicalReflection ω (bott c (dynamicalReflection ω w))) =
    dynamicalReflection ω (bott c w) at hh
  rwa [dynamicalReflection_involutive hω] at hh

end Submission.Obl.attachment_periodic_access_height
