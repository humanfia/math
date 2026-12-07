import Submission.Port.RealIrreducible
import Submission.Obl.equator_julia_point_separates_forward_image.Chart
import Submission.Obl.equator_julia_point_separates_forward_image.Exterior

namespace Submission.Obl.equator_julia_point_separates_forward_image

open Set Function Filter Topology Metric

/-- A compact connected bypass of a finite real segment in a univalent chart
forces every intermediate point into the closure of an interior component. -/
lemma local_equator_separation {c : ℂ} {Ψ : ℂ → ℂ} {R a x b : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hax : a < x) (hxb : x < b) (hbR : b < -R)
    (hreal : ∀ t ∈ Icc a b, Ψ (t : ℂ) ∈ filled c)
    (hw : ∀ v ∈ interior (filled c),
      Ψ (x : ℂ) ∉ closure (connectedComponentIn (interior (filled c)) v))
    {C : Set ℂ} (hCc : IsCompact C) (hCconn : IsPreconnected C) (hCK : C ⊆ filled c)
    (haC : Ψ (a : ℂ) ∈ C) (hbC : Ψ (b : ℂ) ∈ C) : Ψ (x : ℂ) ∈ C := by
  by_contra hxC
  let H : Set ℂ := {ξ : ℂ | ξ.re < -R}
  have hHo : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have hxH : (x : ℂ) ∈ H := hxb.trans hbR
  have hab : a < b := hax.trans hxb
  have hclH (u v : ℝ) : closedRectangle a b u v ⊆ H :=
    fun ξ hξ => hξ.1.2.trans_lt hbR
  have hrectH (u v : ℝ) : rectangle a b u v ⊆ H :=
    fun ξ hξ => hξ.1.2.trans hbR
  let A₀ := Complex.reProdIm (Icc a b) ({0} : Set ℝ)
  let B₀ := upperSides a b 1
  let D₀ := rectangle a b 0 1
  let L₀ := rectangle a b (-1) 0
  have hA₀H : A₀ ⊆ H := fun ξ hξ => hξ.1.2.trans_lt hbR
  have hB₀H : B₀ ⊆ H := by
    intro ξ hξ
    rcases hξ with ⟨hξa | hξb, _⟩ | ⟨hξr, _⟩
    · change ξ.re < -R
      rw [hξa]
      exact hab.trans hbR
    · change ξ.re < -R
      rw [hξb]
      exact hbR
    · exact hξr.2.trans_lt hbR
  let A := Ψ '' A₀
  let B := Ψ '' B₀
  let D := Ψ '' D₀
  have hAc : IsCompact A := (isCompact_Icc.reProdIm isCompact_singleton).image_of_continuousOn
    (hd.continuousOn.mono hA₀H)
  have hBc : IsCompact B := (upperSides_compact a b 1).image_of_continuousOn
    (hd.continuousOn.mono hB₀H)
  have hAK : A ⊆ filled c := by
    rintro v ⟨ξ, hξ, rfl⟩
    have hξeq : ξ = (ξ.re : ℂ) := by
      apply Complex.ext
      · rfl
      · exact hξ.2
    rw [hξeq]
    exact hreal ξ.re hξ.1
  have hAB : A ∩ B ⊆ C := by
    rintro v ⟨⟨ξ, hξ, rfl⟩, ⟨η, hη, he⟩⟩
    have heq : η = ξ := hi (hB₀H hη) (hA₀H hξ) he
    rw [heq] at hη
    rcases upperSides_inter_real zero_lt_one hξ hη with h | h
    · simpa only [h] using haC
    · simpa only [h] using hbC
  have hxB : Ψ (x : ℂ) ∉ B := by
    rintro ⟨ξ, hξ, heq⟩
    have hξeq := hi (hB₀H hξ) hxH heq
    rw [hξeq] at hξ
    rcases upperSides_inter_real zero_lt_one
      (show (x : ℂ) ∈ A₀ from ⟨⟨hax.le, hxb.le⟩, rfl⟩) hξ with he | he
    · exact hax.ne (Complex.ofReal_injective he).symm
    · exact hxb.ne (Complex.ofReal_injective he)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hBc.isClosed.union hCc.isClosed).isOpen_compl
    (Ψ (x : ℂ)) (show Ψ (x : ℂ) ∉ B ∪ C from fun h => h.elim hxB hxC)
  have hball : Disjoint (ball (Ψ (x : ℂ)) r) (B ∪ C) :=
    disjoint_left.mpr fun v hv => hrsub hv
  have hΨx : ContinuousAt Ψ (x : ℂ) := hd.continuousOn.continuousAt (hHo.mem_nhds hxH)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (hΨx.preimage_mem_nhds (ball_mem_nhds (Ψ (x : ℂ)) hr))
  let P₀ := D₀ ∩ ball (x : ℂ) δ
  let Q₀ := L₀ ∩ ball (x : ℂ) δ
  let P := Ψ '' P₀
  let Q := Ψ '' Q₀
  have hP₀H : P₀ ⊆ H := fun ξ hξ => hrectH 0 1 hξ.1
  have hQ₀H : Q₀ ⊆ H := fun ξ hξ => hrectH (-1) 0 hξ.1
  have hPo : IsOpen P := univalent_isOpen_image hHo hd hi
    ((rectangle_open a b 0 1).inter isOpen_ball) hP₀H
  have hQo : IsOpen Q := univalent_isOpen_image hHo hd hi
    ((rectangle_open a b (-1) 0).inter isOpen_ball) hQ₀H
  have hPc : IsPreconnected P := ((rectangle_convex a b 0 1).inter (convex_ball _ _)).isPreconnected.image
    Ψ (hd.continuousOn.mono hP₀H)
  have hQc : IsPreconnected Q := ((rectangle_convex a b (-1) 0).inter (convex_ball _ _)).isPreconnected.image
    Ψ (hd.continuousOn.mono hQ₀H)
  have hxD₀ : (x : ℂ) ∈ closure D₀ := by
    rw [rectangle_closure hab zero_lt_one]
    exact ⟨⟨hax.le, hxb.le⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hxL₀ : (x : ℂ) ∈ closure L₀ := by
    rw [rectangle_closure hab (show (-1 : ℝ) < 0 by norm_num)]
    exact ⟨⟨hax.le, hxb.le⟩, ⟨by norm_num, le_rfl⟩⟩
  have hwP : Ψ (x : ℂ) ∈ closure P :=
    hΨx.continuousWithinAt.mem_closure_image
      (isOpen_ball.closure_inter ⟨hxD₀, mem_ball_self hδ⟩)
  have hwQ : Ψ (x : ℂ) ∈ closure Q :=
    hΨx.continuousWithinAt.mem_closure_image
      (isOpen_ball.closure_inter ⟨hxL₀, mem_ball_self hδ⟩)
  have hDclc : IsCompact (closure D₀) := by
    rw [rectangle_closure hab zero_lt_one]
    exact closedRectangle_compact _ _ _ _
  have hDclH : closure D₀ ⊆ H := by
    rw [rectangle_closure hab zero_lt_one]
    exact hclH 0 1
  have hDo : IsOpen D := univalent_isOpen_image hHo hd hi (rectangle_open _ _ _ _) (hrectH 0 1)
  have hDcl : closure D = Ψ '' closure D₀ :=
    closure_image_of_compact_closure hDclc (hd.continuousOn.mono hDclH)
  have hDb : Bornology.IsBounded D :=
    (hDclc.image_of_continuousOn (hd.continuousOn.mono hDclH)).isBounded.subset
      (image_mono subset_closure)
  have hfr : frontier D ⊆ A ∪ B := by
    intro v hv
    obtain ⟨ξ, hξ, rfl⟩ := frontier_image_subset (rectangle_open _ _ _ _) hDclc
      (hd.continuousOn.mono hDclH) hDo hv
    rcases upper_frontier_subset hab zero_lt_one hξ with hξ | hξ
    · exact Or.inl ⟨ξ, hξ, rfl⟩
    · exact Or.inr ⟨ξ, hξ, rfl⟩
  have hPD : P ⊆ D := image_mono inter_subset_left
  have hQD : Q ⊆ (closure D)ᶜ := by
    rintro v ⟨ξ, hξ, rfl⟩ hv
    rw [hDcl] at hv
    obtain ⟨η, hη, heq⟩ := hv
    have he : η = ξ := hi (hDclH hη) (hQ₀H hξ) heq
    rw [he, rectangle_closure hab zero_lt_one] at hη
    exact (not_lt_of_ge hη.2.1) hξ.1.2.2
  exact no_bypass_from_rectangle hAc.isClosed hBc.isClosed hCc.isClosed hCconn hAK hCK hAB
    hDo hDb hfr hPo hPc hwP hQo hQc hwQ hPD hQD
    (by rintro v ⟨ξ, hξ, rfl⟩; exact hδsub hξ.2)
    (by rintro v ⟨ξ, hξ, rfl⟩; exact hδsub hξ.2) hball hw

end Submission.Obl.equator_julia_point_separates_forward_image
