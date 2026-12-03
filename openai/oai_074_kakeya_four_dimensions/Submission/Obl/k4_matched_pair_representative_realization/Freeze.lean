import Submission.Obl.k4_matched_pair_representative_realization.Averaging
import Submission.Obl.k4_matched_pair_representative_realization.Instance

namespace Submission.Obl.k4_matched_pair_representative_realization

open Set MeasureTheory

/-- Choose one common source time for every original world and coarse block,
preserving the sum of retained pair masses in that packet. -/
theorem exists_packet_times {X : Type*} [MeasurableSpace X] {W m T : ℕ}
    (ν : Fin W → Measure X) (hν : ∀ w, IsProbabilityMeasure (ν w))
    (packet : Fin m → Fin W × Fin (2 ^ T))
    (G : Fin m → Set (X × (ℝ × ℝ))) (hG : ∀ s, MeasurableSet (G s))
    (hsub : ∀ s p, p ∈ G s → p.2.1 ∈ block T (packet s).2.val ∧
      p.2.2 ∈ block T (packet s).2.val) :
    ∃ time : (Fin W × Fin (2 ^ T)) → ℝ, ∀ p,
      time p ∈ block T p.2.val ∧
      ENNReal.ofReal ((2 : ℝ) ^ T) *
        (∑ s ∈ Finset.univ.filter (fun s => packet s = p),
          ((ν p.1).prod (volume.prod volume)) (G s)) ≤
        ∑ s ∈ Finset.univ.filter (fun s => packet s = p),
          ((ν p.1).prod volume) {q : X × ℝ | (q.1, (time p, q.2)) ∈ G s} := by
  classical
  haveI (w : Fin W) : IsProbabilityMeasure (ν w) := hν w
  have hfinite (w : Fin W) (s : Fin m) :
      ((ν w).prod (volume.prod volume)) (G s) < ⊤ := by
    calc
      _ ≤ ((ν w).prod (volume.prod volume))
          (univ ×ˢ (block T (packet s).2.val ×ˢ block T (packet s).2.val)) :=
        measure_mono fun p hp => ⟨mem_univ _, hsub s p hp⟩
      _ < ⊤ := by
        simp only [Measure.prod_prod, measure_univ, one_mul, block, Real.volume_Icc,
          ENNReal.mul_lt_top, ENNReal.ofReal_lt_top, and_self]
  have hex (p : Fin W × Fin (2 ^ T)) : ∃ t ∈ block T p.2.val,
      ENNReal.ofReal ((2 : ℝ) ^ T) *
        (∑ s ∈ Finset.univ.filter (fun s => packet s = p),
          ((ν p.1).prod (volume.prod volume)) (G s)) ≤
        ∑ s ∈ Finset.univ.filter (fun s => packet s = p),
          ((ν p.1).prod volume) {q : X × ℝ | (q.1, (t, q.2)) ∈ G s} := by
    let lo : ℝ := (p.2.val : ℝ) / (2 : ℝ) ^ T
    let hi : ℝ := ((p.2.val : ℝ) + 1) / (2 : ℝ) ^ T
    have hlo : lo < hi := by
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
    have hfin : (∑ s ∈ Finset.univ.filter (fun s => packet s = p),
        (1 : ENNReal) * ((ν p.1).prod (volume.prod volume)) (G s)) ≠ ⊤ := by
      apply ENNReal.sum_ne_top.mpr
      intro s _
      simpa only [one_mul] using (hfinite p.1 s).ne
    obtain ⟨t, ht, hm⟩ := exists_time_section (ν p.1)
      (Finset.univ.filter (fun s => packet s = p)) (fun _ => 1) G hG hlo
      (fun s hs q hq => by
        have hsp := (Finset.mem_filter.mp hs).2
        simpa only [hsp, block] using (hsub s q hq).1) hfin
    have hw : (hi - lo)⁻¹ = (2 : ℝ) ^ T := by
      have hq : (2 : ℝ) ^ T ≠ 0 := by positivity
      have hh : hi - lo = ((2 : ℝ) ^ T)⁻¹ := by
        dsimp [lo, hi]
        field_simp
        ring
      rw [hh, inv_inv]
    exact ⟨t, ht, by simpa only [hw, one_mul] using hm⟩
  choose time ht hm using hex
  exact ⟨time, fun p => ⟨ht p, hm p⟩⟩

end Submission.Obl.k4_matched_pair_representative_realization
