import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_petal_reflection_extension.Reflection

open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.antiquadratic_petal_reflection_extension

/-- A reflection-invariant disc in the basin, centered at the critical value. -/
structure Petal {U : Set ℂ} (T : ℂ → ℂ) (v : ℂ) (P : Set ℂ) where
  chart : Bihol P D
  subset : P ⊆ U
  mem : v ∈ P
  center : chart.f v = 0
  maps : MapsTo T P P
  commutes : ∀ w ∈ P, T (chart.reflection w) = chart.reflection (T w)

lemma lift_petal {U P : Set ℂ} {T : ℂ → ℂ} {v : ℂ}
    (C : Cover U T v) (hTv : T v ≠ v) (p : Petal (U := U) T v P) :
    ∃ p' : Petal (U := U) T v (U ∩ T ⁻¹' P),
      EqOn p'.chart.reflection p.chart.reflection P := by
  let r := p.chart
  let Q := U ∩ T ⁻¹' P
  have hPQ : P ⊆ Q := fun z hz => ⟨p.subset hz, p.maps hz⟩
  have hvQ : v ∈ Q := hPQ p.mem
  obtain ⟨s, hs⟩ := pullback_chart C r p.subset p.mem p.center
  have hs0 : s.f v ≠ 0 := by
    intro hh
    have hr0 : r.f (T v) = 0 := by
      have := hs v hvQ
      simpa [hh] using congrArg conj this.symm
    exact hTv (r.inj (p.maps p.mem) p.mem (hr0.trans p.center.symm))
  have hrv : r.reflection v = v := r.reflection_center p.mem p.center
  have hfix : r.reflection (T v) = T v := by rw [← p.commutes v p.mem, hrv]
  have hreal : conj (s.f v ^ 2) = s.f v ^ 2 := by
    rw [hs v hvQ, conj_conj]
    have he := r.f_reflection (p.maps p.mem)
    rwa [hfix] at he
  obtain ⟨k, ε, hk0, hε, hεv, hk⟩ := normalize_reflection s hvQ
  have hεsq : ε ^ 2 = 1 := by
    have he := congrArg (fun z : ℂ => z ^ 2) hεv
    rw [mul_pow, ← map_pow, hreal] at he
    exact mul_right_cancel₀ (pow_ne_zero 2 hs0) (by simpa using he)
  have hks : ∀ w ∈ Q, s.f (k.reflection w) = ε * conj (s.f w) := by
    intro w hw
    rw [hk w hw, s.right]
    simpa [mem_ball_zero_iff, norm_mul, hε] using s.maps hw
  have hlift : ∀ w ∈ Q, T (k.reflection w) = r.reflection (T w) := by
    intro w hw
    have hkr : k.reflection w ∈ Q := k.reflection_maps hw
    apply r.inj hkr.2 (r.reflection_maps hw.2)
    rw [r.f_reflection hw.2]
    apply (starRingEnd ℂ).injective
    rw [conj_conj, ← hs _ hkr, hks w hw, mul_pow, hεsq, one_mul, ← map_pow,
      hs w hw, conj_conj]
  have hagree : EqOn k.reflection r.reflection P := by
    have hfa : AnalyticOnNhd ℂ (fun w => conj (s.f (k.reflection w))) P :=
      (k.reflection_comp_analytic s.analytic k.reflection_maps).mono hPQ
    have hga : AnalyticOnNhd ℂ (fun w => conj (s.f (r.reflection w))) P :=
      r.reflection_comp_analytic s.analytic (fun _ hw => hPQ (r.reflection_maps hw))
    have he : EqOn (fun w => conj (s.f (k.reflection w)))
        (fun w => conj (s.f (r.reflection w))) P := by
      apply eqOn_of_sq_eq r.open_source r.preconnected hfa hga
      · intro w hw
        rw [← map_pow, ← map_pow, hs _ (k.reflection_maps (hPQ hw)),
          hs _ (hPQ (r.reflection_maps hw)), hlift w (hPQ hw), p.commutes w hw]
      · exact p.mem
      · rw [k.reflection_center hvQ hk0]
        simpa using hs0
      · rw [k.reflection_center hvQ hk0, hrv]
    intro w hw
    exact s.inj (k.reflection_maps (hPQ hw)) (hPQ (r.reflection_maps hw))
      ((starRingEnd ℂ).injective (he hw))
  refine ⟨⟨k, inter_subset_left, hvQ, hk0, ?_, ?_⟩, hagree⟩
  · intro w hw
    exact hPQ hw.2
  · intro w hw
    exact (hlift w hw).trans (hagree hw.2).symm

end Submission.Obl.antiquadratic_petal_reflection_extension
