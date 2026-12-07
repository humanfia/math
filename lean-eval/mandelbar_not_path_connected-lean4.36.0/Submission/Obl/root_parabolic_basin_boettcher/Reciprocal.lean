import Submission.Port.RealIrreducible
import Submission.Obl.root_parabolic_basin_boettcher.Dynamics
import Submission.Obl.characteristic_basin_antiquadratic_cover.Exhaustion

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_parabolic_basin_boettcher

open characteristic_basin_antiquadratic_cover

/-- Change between the two reciprocal coordinates at a quadratic step. -/
noncomputable def mobius (c u : ℂ) : ℂ := u / (1 - c * u)

noncomputable def reciprocalMap (c u : ℂ) : ℂ := (conj u) ^ 2 / (1 + c * (conj u) ^ 2)

def reciprocalPullback (c : ℂ) (U : Set ℂ) : Set ℂ :=
  (Tantibar 0) ⁻¹' (mobius c '' U)

@[simp] lemma mobius_zero (c : ℂ) : mobius c 0 = 0 := by simp [mobius]
@[simp] lemma reciprocalMap_zero (c : ℂ) : reciprocalMap c 0 = 0 := by
  simp [reciprocalMap]

lemma mobius_denominator {c u : ℂ} (hu : 1 - c * u ≠ 0) :
    1 + c * mobius c u = (1 - c * u)⁻¹ := by
  unfold mobius
  field_simp
  ring

lemma mobius_inverse {c u : ℂ} (hu : 1 - c * u ≠ 0) :
    mobius (-c) (mobius c u) = u := by
  unfold mobius at *
  have hd : 1 - -c * (u / (1 - c * u)) = (1 - c * u)⁻¹ := by
    convert mobius_denominator hu using 1
    simp [mobius]
  rw [hd, div_inv_eq_mul, div_mul_cancel₀ _ hu]

lemma mobius_injOn {c : ℂ} {U : Set ℂ} (hu : ∀ u ∈ U, 1 - c * u ≠ 0) :
    InjOn (mobius c) U := by
  intro u huU v hvU he
  have := congrArg (mobius (-c)) he
  simpa only [mobius_inverse (hu u huU), mobius_inverse (hu v hvU)] using this

lemma mobius_differentiableOn {c : ℂ} {U : Set ℂ}
    (hu : ∀ u ∈ U, 1 - c * u ≠ 0) : DifferentiableOn ℂ (mobius c) U := by
  exact differentiableOn_id.div
    (differentiableOn_const _ |>.sub (differentiableOn_const _ |>.mul differentiableOn_id)) hu

lemma mobius_image_ne_univ {c : ℂ} {U : Set ℂ} (hU : U ≠ univ)
    (hu : ∀ u ∈ U, 1 - c * u ≠ 0) : mobius c '' U ≠ univ := by
  by_cases hc : c = 0
  · have he : mobius (0 : ℂ) = id := by funext u; simp [mobius]
    simpa only [hc, he, image_id] using hU
  intro he
  obtain ⟨u, huU, hue⟩ := (show -c⁻¹ ∈ mobius c '' U by rw [he]; trivial)
  have hd := mobius_denominator (hu u huU)
  rw [hue] at hd
  have hzero : 1 + c * -c⁻¹ = 0 := by rw [mul_neg, mul_inv_cancel₀ hc]; ring
  rw [hzero] at hd
  exact inv_ne_zero (hu u huU) hd.symm

lemma mobius_image_open_simplyConnected {c : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hu : ∀ u ∈ U, 1 - c * u ≠ 0) :
    IsOpen (mobius c '' U) ∧ IsSimplyConnected (mobius c '' U) := by
  obtain ⟨e, hes, het, _, _, _⟩ := analytic_chart_of_injOn hU
    (mobius_differentiableOn hu) (mobius_injOn hu)
  exact ⟨het ▸ e.open_target,
    het ▸ simplyConnected_target_of_chart e (hes.symm ▸ hsc)⟩

lemma reciprocalPullback_open_simplyConnected {c : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsc : IsSimplyConnected U) (hne : U ≠ univ) (h0 : 0 ∈ U)
    (hu : ∀ u ∈ U, 1 - c * u ≠ 0) :
    IsOpen (reciprocalPullback c U) ∧ IsSimplyConnected (reciprocalPullback c U) := by
  obtain ⟨ho, hs⟩ := mobius_image_open_simplyConnected hU hsc hu
  have hn := mobius_image_ne_univ hne hu
  have hz : 0 ∈ mobius c '' U := ⟨0, h0, mobius_zero c⟩
  obtain ⟨a, b, has, hat, _⟩ := quadratic_preimage_chart ho hs hn hz
  change IsOpen ((Tantibar 0) ⁻¹' (mobius c '' U)) ∧
    IsSimplyConnected ((Tantibar 0) ⁻¹' (mobius c '' U))
  exact ⟨has ▸ a.open_source, has ▸ simplyConnected_of_disc_chart a hat⟩

lemma reciprocalPullback_zero {c : ℂ} {U : Set ℂ} (h0 : 0 ∈ U) :
    0 ∈ reciprocalPullback c U := by
  exact ⟨0, h0, by simp [Tantibar]⟩

lemma reciprocalPullback_mono (c : ℂ) {U V : Set ℂ} (hUV : U ⊆ V) :
    reciprocalPullback c U ⊆ reciprocalPullback c V := preimage_mono (image_mono hUV)

lemma reciprocalMap_eq_mobius (c u : ℂ) :
    reciprocalMap c u = mobius (-c) ((conj u) ^ 2) := by simp [reciprocalMap, mobius]

lemma mem_reciprocalPullback {c u : ℂ} {U : Set ℂ}
    (hu : ∀ v ∈ U, 1 - c * v ≠ 0) :
    u ∈ reciprocalPullback c U ↔
      1 + c * (conj u) ^ 2 ≠ 0 ∧ reciprocalMap c u ∈ U := by
  change (∃ v ∈ U, mobius c v = Tantibar 0 u) ↔ _
  simp only [Tantibar, add_zero]
  constructor
  · rintro ⟨v, hv, he⟩
    have hd : 1 + c * (conj u) ^ 2 ≠ 0 := by
      rw [← he, mobius_denominator (hu v hv)]
      exact inv_ne_zero (hu v hv)
    refine ⟨hd, ?_⟩
    rw [reciprocalMap_eq_mobius, ← he, mobius_inverse (hu v hv)]
    exact hv
  · rintro ⟨hd, hv⟩
    refine ⟨reciprocalMap c u, hv, ?_⟩
    rw [reciprocalMap_eq_mobius]
    simpa only [neg_neg] using
      (mobius_inverse (c := -c) (u := (conj u) ^ 2) (by simpa using hd))

lemma reciprocalMap_eq_inv {c u : ℂ} (hu : u ≠ 0) :
    reciprocalMap c u = (Tantibar c u⁻¹)⁻¹ := by
  have hq : (conj u) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hu)
  have he : Tantibar c u⁻¹ = (1 + c * (conj u) ^ 2) / (conj u) ^ 2 := by
    simp only [Tantibar, map_inv₀, inv_pow]
    field_simp [show conj u ≠ 0 by simpa using hu]
  rw [he, inv_div]
  rfl

lemma reciprocalMap_ne_zero {c u : ℂ} (hu : u ≠ 0)
    (hd : 1 + c * (conj u) ^ 2 ≠ 0) : reciprocalMap c u ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (by simpa using hu)) hd

lemma reciprocalPullback_basin {c : ℂ} (hc : c ∈ Mandelbar) :
    reciprocalPullback c (reciprocalBasin c) = reciprocalBasin c := by
  ext u
  rw [mem_reciprocalPullback (reciprocalBasin_omits_pole hc)]
  by_cases hu : u = 0
  · subst u
    simp [reciprocalBasin, reciprocalMap]
  have hqi : (conj u) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hu)
  constructor
  · rintro ⟨hd, hm⟩
    have hmne := reciprocalMap_ne_zero hu hd
    have he : Escapes c (Tantibar c u⁻¹) := by
      rw [reciprocalMap_eq_inv hu] at hm
      exact (inv_mem_reciprocalBasin_iff
        (by simpa only [reciprocalMap_eq_inv hu, ne_eq, inv_eq_zero] using hmne)).mp hm
    exact Or.inr ⟨hu, (escapes_apply_iff c u⁻¹).mp he⟩
  · rintro (h0 | ⟨_, he⟩)
    · exact (hu h0).elim
    have hf := (escapes_apply_iff c u⁻¹).mpr he
    have hfn := escapes_ne_zero hc hf
    have hd : 1 + c * (conj u) ^ 2 ≠ 0 := by
      intro heq
      have hm0 : reciprocalMap c u = 0 := by simp [reciprocalMap, heq]
      rw [reciprocalMap_eq_inv hu, inv_eq_zero] at hm0
      exact hfn hm0
    refine ⟨hd, ?_⟩
    rw [reciprocalMap_eq_inv hu]
    exact (inv_mem_reciprocalBasin_iff hfn).mpr hf

end Submission.Obl.root_parabolic_basin_boettcher
