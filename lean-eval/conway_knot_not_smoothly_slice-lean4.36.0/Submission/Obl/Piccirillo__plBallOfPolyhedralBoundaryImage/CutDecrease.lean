-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CutDecrease.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SectionFamilies

/-! Counts in a regular band decrease after either side of an innermost cut is capped. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- The complete section admits exactly this many disjoint polygonal circles. -/
def HasSectionCount (q : Frame) (t : ℝ) (S : Set R3) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → PolygonalCircle),
    PolygonSection ((level q t) ⁻¹' S) C ∧ Nat.card ι = n

theorem HasSectionCount.unique {q : Frame} {t : ℝ} {S : Set R3} {m n : ℕ}
    (hm : HasSectionCount q t S m) (hn : HasSectionCount q t S n) : m = n := by
  obtain ⟨ι,hι,_,hi,rfl⟩ := hm
  obtain ⟨κ,hκ,_,hk,rfl⟩ := hn
  exact hi.card_eq hk

theorem count_neighborhood (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    [ChartedSpace SlicePlane B.space] (q : Frame) (c : ℝ) (hr : Regular B (height q) c) :
    ∃ n, ∀ᶠ t in 𝓝 c, HasSectionCount q t B.space n := by
  obtain ⟨ι,hι,h⟩ := section_count_near B hb hT q c hr
  refine ⟨Nat.card ι,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨C,hC⟩ := ht
  exact ⟨ι,hι,C,hC,rfl⟩

/-- A connected side containing the rim and at least one point off it must leave the
cutting plane, since its whole planar section is a disjoint union of circles. -/
theorem side_leaves_plane {q : Frame} {c : ℝ} {P S : Set R3} {ι : Type*}
    [Finite ι] {C : ι → PolygonalCircle} (h : PolygonSection ((level q c) ⁻¹' S) C)
    (i : ι) (hc : IsConnected P) (hs : P ⊆ S)
    (hr : level q c '' (C i).carrier ⊆ P) (hp : ¬ P ⊆ level q c '' (C i).carrier) :
    ∃ x ∈ P, height q x ≠ c := by
  by_contra! hall
  let Z := flatten q '' P
  have hz : IsConnected Z := hc.image _ (flatten q).continuous_of_finiteDimensional.continuousOn
  have hzS : Z ⊆ (level q c) ⁻¹' S := by
    rintro _ ⟨x,hx,rfl⟩
    change level q c (flatten q x) ∈ S
    rw [level_flatten q (hall x hx)]
    exact hs hx
  obtain ⟨j,hj⟩ := h.component_of_connected hz hzS
  obtain ⟨z,hzi⟩ := (C i).carrier_nonempty
  have hZj : z ∈ (C j).carrier := hj ⟨_,hr (mem_image_of_mem _ hzi),flatten_level q c z⟩
  have hji : i = j := by_contra fun hn => disjoint_left.mp (h.disjoint hn) hzi hZj
  subst j
  apply hp
  intro x hx
  exact ⟨_,hj (mem_image_of_mem _ hx),level_flatten q (hall x hx)⟩

/-- An open interval of probe heights between two different heights, separated from
the first by a positive clearance and still inside its prescribed neighborhood. -/
private theorem probe_interval {c d : ℝ} (hd : d ≠ c) {N : Set ℝ} (hN : N ∈ 𝓝 c) :
    ∃ (V : Set ℝ) (δ : ℝ), IsOpen V ∧ V.Nonempty ∧ 0 < δ ∧ V ⊆ N ∧
      V ⊆ uIcc c d ∧ ∀ t ∈ V, δ < |t - c| := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hN
  rcases lt_or_gt_of_ne hd with hd | hd
  · let s := min r (c-d)
    have hs : 0 < s := lt_min hr (sub_pos.mpr hd)
    have h₁ : s ≤ r := min_le_left ..
    have h₂ : s ≤ c-d := min_le_right ..
    let V := Ioo (c-2*s/3) (c-s/3)
    refine ⟨V,s/3,isOpen_Ioo,nonempty_Ioo.mpr (by linarith),by linarith,?_,?_,?_⟩
    · intro t ht
      have ⟨ha,hb⟩ := ht
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    · intro t ht
      have ⟨ha,hb⟩ := ht
      rw [uIcc_of_ge hd.le]
      constructor <;> linarith
    · intro t ht
      have ⟨ha,hb⟩ := ht
      rw [abs_of_neg (by linarith : t-c < 0)]
      linarith
  · let s := min r (d-c)
    have hs : 0 < s := lt_min hr (sub_pos.mpr hd)
    have h₁ : s ≤ r := min_le_left ..
    have h₂ : s ≤ d-c := min_le_right ..
    let V := Ioo (c+s/3) (c+2*s/3)
    refine ⟨V,s/3,isOpen_Ioo,nonempty_Ioo.mpr (by linarith),by linarith,?_,?_,?_⟩
    · intro t ht
      have ⟨ha,hb⟩ := ht
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    · intro t ht
      have ⟨ha,hb⟩ := ht
      rw [uIcc_of_le hd.le]
      constructor <;> linarith
    · intro t ht
      have ⟨ha,hb⟩ := ht
      rw [abs_of_pos (by linarith : 0 < t-c)]
      linarith

/-- After retaining P and capping it in a sufficiently short slab, all probes in
a nonempty open part of the original regular band see strictly fewer polygons. -/
theorem fewer_after_cut {q : Frame} {c : ℝ} {n : ℕ} {P Q : Set R3}
    (pc : IsClosed P) (qc : IsClosed Q) (hcon : IsPreconnected Q)
    (hcom : ∀ x ∈ P ∩ Q, height q x = c) (hc : c ∈ height q '' Q)
    (hd : ∃ x ∈ Q, height q x ≠ c) {N : Set ℝ} (hN : N ∈ 𝓝 c)
    (hband : ∀ᶠ t in 𝓝 c, HasSectionCount q t (P ∪ Q) n) :
    ∃ (V : Set ℝ) (δ : ℝ), IsOpen V ∧ V.Nonempty ∧ 0 < δ ∧ V ⊆ N ∧
      ∀ H : Set R3, (∀ x ∈ H, |height q x-c| ≤ δ) →
        ∀ t ∈ V, ∃ m < n, HasSectionCount q t (P ∪ H) m := by
  obtain ⟨x,hx,hxc⟩ := hd
  obtain ⟨V,δ,hopen,hne,hδ,hV,hI,hfar⟩ := probe_interval hxc (inter_mem hN hband)
  refine ⟨V,δ,hopen,hne,hδ,fun t ht => (hV ht).1,?_⟩
  intro H hH t ht
  obtain ⟨ι,hι,C,hC,rfl⟩ := (hV ht).2
  have hsep := hfar t ht
  have hMiss : t ≠ c := by rintro rfl; simp at hsep; linarith
  have hv : Disjoint ((level q t) ⁻¹' P) ((level q t) ⁻¹' Q) :=
    disjoint_left.mpr fun z hp hq => hMiss ((height_level q t z).symm.trans (hcom _ ⟨hp,hq⟩))
  have hconn := (hcon.image _ (height q).continuous_of_finiteDimensional.continuousOn).ordConnected
  obtain ⟨y,hy,he⟩ := hconn.uIcc_subset hc (mem_image_of_mem _ hx) (hI ht)
  have hy' : ((level q t) ⁻¹' Q).Nonempty := ⟨flatten q y,by
    change level q t (flatten q y) ∈ Q
    rwa [level_flatten q he]⟩
  obtain ⟨κ,hκ,F,hlt,hF⟩ := hC.fewer_on_side pc qc q t hv hy'
  have hEq : ((level q t) ⁻¹' (P ∪ H)) = (level q t) ⁻¹' P :=
    Subset.antisymm (fun z hz => hz.elim id (fun hh => False.elim <|
      hsep.not_ge (height_level q t z ▸ hH _ hh))) (fun _ hz => Or.inl hz)
  exact ⟨Nat.card κ,hlt,κ,hκ,F,hEq.symm ▸ hF,rfl⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
