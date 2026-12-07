-- Adapted from: here:o014
import Submission.Lib.PolygonMotion

open LeanEval.KnotTheory Set Function Filter Module Submodule
open Submission.Lib.PolygonMotion
open scoped Topology

namespace Submission.Lib.PolygonRibbon

private theorem exists_direction {ι : Type*} [Finite ι] (v : ι → R3) :
    ∃ d : R3, ∀ i j, d ∉ span ℝ ({v i, v j} : Set R3) := by
  classical
  let S (p : ι × ι) := span ℝ ({v p.1, v p.2} : Set R3)
  have hproper (p : ι × ι) : S p ≠ ⊤ := by
    have h : finrank ℝ (S p) ≤ 2 := by
      let t : Finset R3 := {v p.1, v p.2}
      have ht : t.card ≤ 2 := by
        simpa [t] using Finset.card_insert_le (v p.1) ({v p.2} : Finset R3)
      have he : (t : Set R3) = {v p.1, v p.2} := by ext z; simp [t]
      change finrank ℝ (span ℝ ({v p.1,v p.2} : Set R3)) ≤ 2
      rw [← he]
      exact (finrank_span_finset_le_card (R := ℝ) t).trans ht
    intro he
    rw [he, finrank_top, finrank_euclideanSpace_fin] at h
    omega
  have hdense (p : ι × ι) : Dense (S p : Set R3)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl,
      not_nonempty_iff_eq_empty.mp (fun h => hproper p ((S p).eq_top_of_nonempty_interior' h)),
      compl_empty]
  obtain ⟨d,hd⟩ := (dense_iInter_of_isOpen
    (fun p => (S p).isClosed_of_finiteDimensional.isOpen_compl) hdense).nonempty
  exact ⟨d,fun i j => mem_iInter.mp hd (i,j)⟩

private theorem small_secants_of_edges (a b v w d : R3)
    (hd : d ∉ span ℝ ({v,w} : Set R3)) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ u t : unitInterval,
      (a + (u:ℝ) • v) - (b + (t:ℝ) • w) = r • d → r = 0 := by
  let F (p : unitInterval × unitInterval) :=
    (a + (p.1:ℝ) • v) - (b + (p.2:ℝ) • w)
  have hc : IsClosed (range F) := (isCompact_range (f := F) (by dsimp [F]; fun_prop)).isClosed
  by_cases h : 0 ∈ range F
  · obtain ⟨⟨u₀,t₀⟩,h₀⟩ := h
    let V := span ℝ ({v,w} : Set R3)
    have hv : v ∈ V := subset_span (by simp)
    have hw : w ∈ V := subset_span (by simp)
    exact Eventually.of_forall fun r u t he => by
      by_contra hr
      apply hd ((V.smul_mem_iff hr).1 ?_)
      rw [← he]
      have hs := V.sub_mem (V.smul_mem ((u:ℝ)-u₀) hv) (V.smul_mem ((t:ℝ)-t₀) hw)
      convert hs using 1
      change a + (u₀:ℝ) • v - (b + (t₀:ℝ) • w) = 0 at h₀
      linear_combination (norm := module) h₀
  · have hnear : ∀ᶠ r : ℝ in 𝓝 0, r • d ∉ range F :=
      (continuous_id.smul continuous_const).continuousAt
        (hc.isOpen_compl.mem_nhds (by simpa using h))
    filter_upwards [hnear] with r hr u t he
    exact (hr ⟨(u,t),he⟩).elim

/-- There is a translation direction for which sufficiently short parallel copies of the
polygon image are pairwise disjoint. No genericity of the vertex list is required. -/
theorem exists_translation_ribbon (P : PLKnot) :
    ∃ (d : R3) (ε : ℝ), d ≠ 0 ∧ 0 < ε ∧
      ∀ x ∈ P.image, ∀ y ∈ P.image, ∀ r : ℝ, |r| < ε → x-y = r • d → r = 0 := by
  let n := P.vertices.length
  let a (i : Fin n) := vertex P i.val
  let v (i : Fin n) := edgeVelocity P i.val
  have covers {x : R3} (hx : x ∈ P.image) :
      ∃ (i : Fin n) (u : unitInterval), x = a i + (u:ℝ) • v i := by
    obtain ⟨s,hs,rfl⟩ := hx
    let i : Fin n := ⟨⌊s⌋₊, (Nat.floor_lt hs.1).mpr hs.2⟩
    have h1 : (i:ℝ) ≤ s := Nat.floor_le hs.1
    have h2 : s < (i:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨i,⟨s-i,by constructor <;> linarith⟩,?_⟩
    simpa [a,v] using pl_edge P (i.val:ℤ) s (by push_cast; exact ⟨h1,h2.le⟩)
  obtain ⟨d,hd⟩ := exists_direction v
  have hdir : d ≠ 0 := by
    let i : Fin n := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) P.three_le⟩
    rintro rfl
    exact hd i i (zero_mem _)
  have hfin := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    small_secants_of_edges (a i) (a j) (v i) (v j) d (hd i j)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hfin
  refine ⟨d,ε,hdir,hε,?_⟩
  intro x hx y hy r hr he
  obtain ⟨i,u,rfl⟩ := covers hx
  obtain ⟨j,t,rfl⟩ := covers hy
  exact hball (by simpa [Real.dist_eq] using hr : r ∈ Metric.ball (0:ℝ) ε) i j u t he

/-- Extrusion in a sufficiently short direction embeds an entire closed strip on the
polygon image, including both horizontal boundary curves. -/
theorem exists_injective_translation_strip (P : PLKnot) :
    ∃ v : R3, v ≠ 0 ∧ Injective (fun p : P.image × unitInterval => p.1.val + p.2.val • v) := by
  obtain ⟨d,ε,hd,hε,h⟩ := exists_translation_ribbon P
  have hhalf : 0 < ε/2 := by positivity
  refine ⟨(ε/2) • d, smul_ne_zero hhalf.ne' hd, ?_⟩
  rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,t⟩ he
  change x + (u:ℝ) • ((ε/2) • d) = y + (t:ℝ) • ((ε/2) • d) at he
  have hr : |((t:ℝ)-u) * (ε/2)| < ε := by
    rw [abs_mul,abs_of_pos hhalf]
    have ht : |(t:ℝ)-u| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1, u.2.2], by linarith [t.2.2, u.2.1]⟩
    nlinarith only [mul_le_mul_of_nonneg_right ht hhalf.le, hε]
  have he' : x - y = (((t:ℝ)-u) * (ε/2)) • d := by
    linear_combination (norm := module) he
  have htu := (mul_eq_zero.mp (h x hx y hy _ hr he')).resolve_right hhalf.ne'
  have ht : t = u := Subtype.ext (sub_eq_zero.mp htu)
  subst t
  exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl

end Submission.Lib.PolygonRibbon
