import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_petal_reflection_extension.Pullback

open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.antiquadratic_petal_reflection_extension

namespace Bihol

variable {P : Set ℂ}

noncomputable def reflection (r : Bihol P D) (z : ℂ) : ℂ := r.g (conj (r.f z))

lemma reflection_maps (r : Bihol P D) : MapsTo r.reflection P P :=
  fun _ hz => r.inv_maps (conj_mem_D (r.maps hz))

lemma f_reflection (r : Bihol P D) {z : ℂ} (hz : z ∈ P) :
    r.f (r.reflection z) = conj (r.f z) := r.right _ (conj_mem_D (r.maps hz))

lemma reflection_involution (r : Bihol P D) {z : ℂ} (hz : z ∈ P) :
    r.reflection (r.reflection z) = z := by
  change r.g (conj (r.f (r.reflection z))) = z
  rw [r.f_reflection hz, conj_conj, r.left _ hz]

lemma reflection_center (r : Bihol P D) {v : ℂ} (hv : v ∈ P) (h0 : r.f v = 0) :
    r.reflection v = v := by
  change r.g (conj (r.f v)) = v
  rw [h0, map_zero, ← h0, r.left _ hv]

lemma reflection_analytic (r : Bihol P D) :
    AnalyticOnNhd ℂ (fun z => conj (r.reflection z)) P := by
  intro z hz
  exact (analyticAt_reflected (r.inv_analytic _ (conj_mem_D (r.maps hz)))).comp (r.analytic z hz)

lemma reflection_comp_analytic (r : Bihol P D) {Q : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Q) (hm : MapsTo r.reflection P Q) :
    AnalyticOnNhd ℂ (fun z => conj (f (r.reflection z))) P := by
  intro z hz
  have ha : AnalyticAt ℂ (fun w => conj (f (conj w))) (conj (r.reflection z)) :=
    analyticAt_reflected (by simpa using hf _ (hm hz))
  simpa only [Function.comp_def, conj_conj] using ha.comp (f := fun w => conj (r.reflection w)) (r.reflection_analytic z hz)

end Bihol

lemma preΦ_conj {u : ℂ} (hu : conj u = u) (z : ℂ) :
    preΦ u (conj z) = conj (preΦ u z) := by
  simp only [preΦ, map_div₀, map_sub, map_one, map_mul, hu]

/-- Recenter a chart so its reflection fixes a specified point, while keeping the
reflection in the original coordinate a rotation followed by conjugation. -/
lemma normalize_reflection {P : Set ℂ} (s : Bihol P D) {v : ℂ} (hv : v ∈ P) :
    ∃ (r : Bihol P D) (ε : ℂ), r.f v = 0 ∧ ‖ε‖ = 1 ∧
      ε * conj (s.f v) = s.f v ∧
      ∀ w ∈ P, r.reflection w = s.g (ε * conj (s.f w)) := by
  obtain ⟨c, hc, hcu⟩ := Complex.exists_norm_eq_mul_self (s.f v)
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  let u := c * s.f v
  have hu : u ∈ D := (Bihol.rotate c hc).maps (s.maps hv)
  have hur : conj u = u := by rw [show u = (‖s.f v‖ : ℂ) from hcu.symm]; simp
  let r := (s.trans (Bihol.rotate c hc)).trans (Bihol.discAut u hu)
  let ε := c⁻¹ * conj c
  have hεc : c * ε = conj c := by simp [ε, hc0]
  have hεu : ε * conj (s.f v) = s.f v := by
    apply mul_left_cancel₀ hc0
    calc c * (ε * conj (s.f v)) = conj u := by rw [← mul_assoc, hεc]; simp [u]
      _ = c * s.f v := hur
  have hε : ‖ε‖ = 1 := by simp [ε, norm_inv, hc]
  refine ⟨r, ε, ?_, hε, hεu, ?_⟩
  · change preΦ u u = 0
    simp [preΦ]
  · intro w hw
    have hεw : ε * conj (s.f w) ∈ D := by
      simpa [mem_ball_zero_iff, norm_mul, hε] using s.maps hw
    have hsw : s.g (ε * conj (s.f w)) ∈ P := s.inv_maps hεw
    apply r.inj (r.reflection_maps hw) hsw
    rw [r.f_reflection hw]
    change conj (preΦ u (c * s.f w)) = preΦ u (c * s.f (s.g (ε * conj (s.f w))))
    rw [s.right _ hεw, ← mul_assoc, hεc, ← map_mul, preΦ_conj hur]

end Submission.Obl.antiquadratic_petal_reflection_extension
