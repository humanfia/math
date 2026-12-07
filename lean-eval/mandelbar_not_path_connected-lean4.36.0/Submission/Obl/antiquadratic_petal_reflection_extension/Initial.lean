import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_petal_reflection_extension.HalfPlane

open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.antiquadratic_petal_reflection_extension

lemma initial_petal {U : Set ℂ} {T : ℂ → ℂ} {v : ℂ}
    (q : OpenPartialHomeomorph ℂ ℂ) (S : ℝ)
    (hU : q.source ⊆ U) (hv : v ∈ q.source) (htarget : q.target = HP S)
    (ha : AnalyticOnNhd ℂ (fun w => q w) q.source)
    (hia : AnalyticOnNhd ℂ (fun w => q.symm w) q.target)
    (hmap : MapsTo T q.source q.source)
    (htrans : ∀ w ∈ q.source, q (T w) = conj (q w) + (1 / 2 : ℂ))
    (hvreal : (q v).im = 0) :
    T v ≠ v ∧ ∃ p : Petal (U := U) T v q.source,
      ∀ w ∈ q.source, p.chart.reflection w = q.symm (conj (q w)) := by
  let e : Bihol q.source (HP S) := (Bihol.ofOPH q ha hia).cast rfl htarget
  have hqv : q v = ((q v).re : ℂ) := by
    apply Complex.ext <;> simp [hvreal]
  have hqvr : conj (q v) = q v := by rw [hqv]; simp
  have hTne : T v ≠ v := by
    intro hh
    have he := htrans v hv
    rw [hh, hqvr] at he
    have := add_left_cancel (show q v + (0 : ℂ) = q v + 1 / 2 by simpa only [add_zero] using he)
    norm_num at this
  refine ⟨hTne, ?_⟩
  have ht : S < (q v).re := e.maps hv
  obtain ⟨r, hr0, hrc⟩ := halfPlane_chart S (q v).re ht
  let k := e.trans r
  have hk0 : k.f v = 0 := by
    change r.f (q v) = 0
    rw [hqv, hr0]
  have hc : ∀ w ∈ q.source, conj (q w) ∈ q.target := by
    intro w hw
    rw [htarget]
    have hm : S < (q w).re := e.maps hw
    change S < (conj (q w)).re
    simpa only [Complex.conj_re] using hm
  have hkr : ∀ w ∈ q.source, k.reflection w = q.symm (conj (q w)) := by
    intro w hw
    have hw' : q.symm (conj (q w)) ∈ q.source := q.symm.mapsTo (hc w hw)
    apply k.inj (k.reflection_maps hw) hw'
    rw [k.f_reflection hw]
    change conj (r.f (q w)) = r.f (q (q.symm (conj (q w))))
    rw [q.right_inv (hc w hw), hrc]
  refine ⟨⟨k, hU, hv, hk0, hmap, ?_⟩, hkr⟩
  intro w hw
  apply q.injOn (hmap (k.reflection_maps hw)) (k.reflection_maps (hmap hw))
  rw [htrans _ (k.reflection_maps hw), hkr w hw, q.right_inv (hc w hw), conj_conj,
    hkr (T w) (hmap hw), q.right_inv (hc _ (hmap hw)), htrans w hw]
  simp only [map_add, conj_conj, map_div₀, map_one, map_ofNat]

end Submission.Obl.antiquadratic_petal_reflection_extension
