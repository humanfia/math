import Submission.Obl.Weinstein__invariantConcentrationSet.FlowBox

/-! # Isolation on a transverse disk -/

namespace Submission.Obl.Weinstein__invariantConcentrationSet

open Filter Set Submission.Lib.MonopoleVortices
open scoped Topology

/-- A common radius such that moving each of the finitely many points by less
than that radius still leaves distinct points separated by at least the radius. -/
private lemma exists_separation (S : Finset ℂ) :
    ∃ ε > (0 : ℝ), ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 3 * ε ≤ dist z w := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 3 * r ≤ dist z w := by
    simp only [eventually_all_finset S]
    intro z _ w _
    by_cases hzw : z = w
    · simp [hzw]
    · have hpos : 0 < dist z w / 3 := div_pos (dist_pos.mpr hzw) (by norm_num)
      filter_upwards [gt_mem_nhds hpos] with r hr _
      change r < dist z w / 3 at hr
      linarith
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (hpos.and (h.filter_mono nhdsWithin_le_nhds)).exists

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {m : ℕ → M → ℝ} {x : M}
variable {l : Filter ℕ} [l.NeBot]

namespace FlowBox

variable (B : FlowBox φ m x)

/-- The transverse disk meets the limiting zero set in finitely many points.
Approximate a whole finite test set at one index before applying the packing bound. -/
lemma finite_transversal (hl : l ≤ atTop) :
    {z ∈ innerDisk | B.e (0, z) ∈ concentrationSet l m 0}.Finite := by
  classical
  obtain ⟨N, hpack⟩ := B.diskControl.1
  by_contra hInf
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hInf (N + 1)
  obtain ⟨ε, hε, hsep⟩ := exists_separation S
  have hlow : ∀ᶠ n in l, ∀ z ∈ S, ∃ w ∈ innerDisk,
      dist w z < ε ∧ ‖B.f n (0,w)‖ ≤ 1 / 2 := by
    apply S.eventually_all.mpr
    intro z hz
    exact B.project_sublevel (hS hz).1 (by norm_num) (hS hz).2 hε
  obtain ⟨n, hn, hbound⟩ := (hlow.and ((hpack ε hε).filter_mono hl)).exists
  choose! v hvDisk hvNear hvLow using hn
  have hvSep (z : ℂ) (hz : z ∈ S) (w : ℂ) (hw : w ∈ S) (hzw : z ≠ w) :
      ε ≤ dist (v z) (v w) := by
    have htri := dist_triangle4 z (v z) (v w) w
    rw [dist_comm z (v z)] at htri
    linarith [hvNear z hz, hvNear w hw, hsep z hz w hw hzw]
  have hinj : Set.InjOn v S := by
    intro z hz w hw heq
    by_contra hzw
    have := hvSep z hz w hw hzw
    simp [heq, hε.not_ge] at this
  have himage : (S.image v).card ≤ N := by
    apply hbound
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨hvDisk w hw, hvLow w hw⟩
    · intro z hz w hw hzw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      exact hvSep a ha b hb (fun heq => hzw (congrArg v heq))
  rw [Finset.card_image_of_injOn hinj, hcard] at himage
  omega

include B in
/-- Flowing a point of the limiting set back to the central slice puts it at
the origin of that slice once the neighborhood is small enough. -/
lemma bounded_segment (hl : l ≤ atTop)
    (hinv : ∀ t y, y ∈ concentrationSet l m 0 → φ t y ∈ concentrationSet l m 0) :
    ∃ U ∈ 𝓝 x, ∃ L : ℝ, ∀ p ∈ U, p ∈ concentrationSet l m 0 →
      ∃ s ∈ Icc (-L) L, φ s x = p := by
  let S := {z ∈ innerDisk | B.e (0, z) ∈ concentrationSet l m 0}
  let V := innerDisk ∩ (S \ {0})ᶜ
  have hV : V ∈ 𝓝 (0 : ℂ) :=
    inter_mem (Metric.isOpen_ball.mem_nhds zero_mem_innerDisk)
      ((B.finite_transversal hl).sdiff.isClosed.isOpen_compl.mem_nhds (by simp))
  let T := Ioo (-(1/2 : ℝ)) (1/2)
  have hT : T ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hsrc := B.source (mem_box_of_mem_disk (s := 0) (by norm_num)
    (innerDisk_subset_disk zero_mem_innerDisk))
  refine ⟨B.e '' (T ×ˢ V), ?_, B.τ, ?_⟩
  · simpa only [B.center] using B.e.image_mem_nhds hsrc (prod_mem_nhds hT hV)
  rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩ hp
  have hsabs : |s| < 1 / 2 := abs_lt.mpr hs
  have hbox := mem_box_of_mem_disk hsabs (innerDisk_subset_disk hz.1)
  have hflow := B.flow_eq (s,z) hbox
  have hback := hinv (-(B.τ * s)) _ hp
  rw [hflow, ← φ.map_add] at hback
  simp only [neg_add_cancel, Flow.map_zero_apply] at hback
  have hz₀ : z = 0 := by
    by_contra hne
    exact hz.2 ⟨⟨hz.1, hback⟩, hne⟩
  subst z
  have htime : |B.τ * s| ≤ B.τ := by
    rw [abs_mul, abs_of_pos B.pos]
    exact (mul_le_mul_of_nonneg_left (by linarith : |s| ≤ 1) B.pos.le).trans_eq (mul_one _)
  exact ⟨B.τ * s, abs_le.mp htime, by simpa only [B.center] using hflow.symm⟩

end FlowBox

end Submission.Obl.Weinstein__invariantConcentrationSet
