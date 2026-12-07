import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Neighborhood
import Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set Function Filter AffineMap LeanEval.KnotTheory Metric
open scoped Topology Fin.CommRing
open Submission.Lib.PolygonMotion

noncomputable section

def coord {n : ℕ} (P : PLKnot) (j : Fin n) := P.vertices.getD j.val 0

def realSeg {n : ℕ} [NeZero n] (x : Fin n → R3) (j : Fin n) :=
  segment ℝ (x j) (x (j+1))

def realLocus {n : ℕ} [NeZero n] (x : Fin n → R3) := ⋃ j, realSeg x j

section
variable {n : ℕ} [NeZero n] {P : PLKnot}

private theorem vertex_castFin (h : P.vertices.length = n) (r : ℤ) :
    vertex P r = coord P (r : Fin n) := by
  simp only [vertex,coord,h,Fin.val_intCast]

theorem clock_edge (h : P.vertices.length = n) (j : Fin n) {u : ℝ} (hu : u ∈ Icc 0 1) :
    plCurve P.vertices (j.val + u) = lineMap (coord P j) (coord P (j+1)) u := by
  have h0 : (((j.val : ℕ) : ℤ) : Fin n) = j := by simp
  have h1 : ((j.val + 1 : ℤ) : Fin n) = j+1 := by simp
  rw [pl_edge P (j.val:ℤ) _ (by push_cast; exact ⟨le_add_of_nonneg_right hu.1,add_le_add_right hu.2 _⟩)]
  simp only [edgeVelocity, vertex_castFin h, h0, h1, Int.cast_natCast, add_sub_cancel_right,
    lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

omit [NeZero n] in
private theorem time_mem (h : P.vertices.length = n) (j : Fin n) {u : ℝ} (hu : u ∈ Ico 0 1) :
    (j.val:ℝ) + u ∈ Ico 0 (P.vertices.length:ℝ) := by
  rw [h]
  have hn : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  exact ⟨add_nonneg (Nat.cast_nonneg _) hu.1, by linarith [hu.2]⟩

theorem seg_parameter (h : P.vertices.length = n) {j : Fin n} {z : R3}
    (hz : z ∈ realSeg (coord P) j) :
    ∃ k : Fin n, (k=j ∨ k=j+1) ∧ ∃ u ∈ Ico (0:ℝ) 1, plCurve P.vertices (k.val+u) = z := by
  rw [realSeg,segment_eq_image_lineMap] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  rcases hu.2.lt_or_eq with hu' | rfl
  · exact ⟨j,Or.inl rfl,u,⟨hu.1,hu'⟩,clock_edge h j hu⟩
  · exact ⟨j+1,Or.inr rfl,0,⟨le_rfl,zero_lt_one⟩, by rw [clock_edge h _ (by simp)]; simp⟩

theorem image_eq_realLocus (h : P.vertices.length = n) : P.image = realLocus (coord P (n := n)) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hj : ⌊t⌋₊ < n := h ▸ (Nat.floor_lt ht.1).2 ht.2
    let j : Fin n := ⟨⌊t⌋₊,hj⟩
    have hu : t-j.val ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le ht.1),by dsimp [j]; linarith [Nat.lt_floor_add_one t]⟩
    refine mem_iUnion.mpr ⟨j,?_⟩
    rw [realSeg,segment_eq_image_lineMap]
    exact ⟨_,hu,by rw [←clock_edge h j hu,add_sub_cancel]⟩
  · intro hz
    obtain ⟨j,hz⟩ := mem_iUnion.mp hz
    obtain ⟨k,_,u,hu,he⟩ := seg_parameter h hz
    exact ⟨k.val+u,time_mem h k hu,he⟩

omit [NeZero n] in
theorem same_half_edge (h : P.vertices.length = n) (hs : P.IsSimple) {j k : Fin n}
    {u v : ℝ} (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1)
    (he : plCurve P.vertices (j.val+u) = plCurve P.vertices (k.val+v)) : j = k := by
  have eq := hs _ _ (time_mem h j hu) (time_mem h k hv) he
  have hh := congrArg Int.floor eq
  simp only [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr hu,
    Int.floor_eq_zero_iff.mpr hv, add_zero, Int.natCast_inj] at hh
  exact Fin.ext hh

theorem corner_heights (h : P.vertices.length = n) (hs : P.IsSimple) (j : Fin n) :
    ∃ L : R3 →L[ℝ] ℝ, L (coord P (j-1)) < L (coord P j) ∧ L (coord P j) < L (coord P (j+1)) := by
  obtain ⟨L,s,hs₀,h₁,h₂⟩ := positive_corner P hs j.val
  simp only [edgeVelocity, sub_add_cancel,vertex_castFin h, Int.cast_natCast, Fin.cast_val_eq_self,
    Int.cast_add, Int.cast_sub, Int.cast_one, map_sub] at h₁ h₂
  refine ⟨L,?_,?_⟩ <;> linarith

end

variable {ι : Type} {m : ι → ℕ} [∀ i, NeZero (m i)]

def locations (P : ι → PLKnot) (k : Vtx m) : R3 := coord (P k.1) k.2

private theorem disjoint_segments (P : ι → PLKnot) (hlen : ∀ i, (P i).vertices.length = m i)
    (hs : ∀ i, (P i).IsSimple) (hd : ∀ i j, i ≠ j → Disjoint (P i).image (P j).image)
    {e f : Vtx m} (h : Disjoint (ends e) (ends f)) :
    Disjoint (segment ℝ (locations P e) (locations P (cycleNext e)))
      (segment ℝ (locations P f) (locations P (cycleNext f))) := by
  rcases e with ⟨i,j⟩
  rcases f with ⟨i',j'⟩
  apply Set.disjoint_left.mpr
  change ∀ ⦃z⦄, z ∈ realSeg (coord (P i)) j → z ∉ realSeg (coord (P i')) j'
  intro z h₁ h₂
  by_cases H : i = i'
  · subst i'
    obtain ⟨k,hk,u,hu,he⟩ := seg_parameter (hlen i) h₁
    obtain ⟨l,hl,v,hv,he'⟩ := seg_parameter (hlen i) h₂
    obtain rfl := same_half_edge (hlen i) (hs i) hu hv (he.trans he'.symm)
    have hA : (⟨i,k⟩ : Vtx m) ∈ ends ⟨i,j⟩ := by simpa [ends,cycleNext] using hk
    have hB : (⟨i,k⟩ : Vtx m) ∈ ends ⟨i,j'⟩ := by simpa [ends,cycleNext] using hl
    exact Set.disjoint_left.mp h hA hB
  · have Hd := hd i i' H
    rw [image_eq_realLocus (hlen i),image_eq_realLocus (hlen i')] at Hd
    exact Set.disjoint_left.mp Hd (mem_iUnion.mpr ⟨j,h₁⟩) (mem_iUnion.mpr ⟨j',h₂⟩)

private theorem nearby_lt (L : R3 →L[ℝ] ℝ) {a b : R3} (hab : L a < L b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ ball a r, ∀ y ∈ ball b r, L x < L y := by
  obtain ⟨s,h₁,h₂⟩ := exists_between hab
  obtain ⟨r₁,hr₁,hs₁⟩ := Metric.mem_nhds_iff.mp (L.continuous.continuousAt.eventually_lt_const h₁)
  obtain ⟨r₂,hr₂,hs₂⟩ := Metric.mem_nhds_iff.mp (L.continuous.continuousAt.eventually_const_lt h₂)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₁),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₂)] with r h₃ h₄ x hx y hy
  exact (show L x < s from hs₁ ((ball_subset_ball (le_of_lt h₃)) hx)).trans
    (hs₂ ((ball_subset_ball (le_of_lt h₄)) hy))

/-- Stable neighborhoods come from positive corner heights and strict separation of
the disjoint compact segments at a single real frame. -/
theorem box_at [Fintype ι] (P : ι → PLKnot) (hlen : ∀ i, (P i).vertices.length = m i)
    (hs : ∀ i, (P i).IsSimple) (hd : ∀ i j, i ≠ j → Disjoint (P i).image (P j).image) :
    ∃ B : FrameBox m, ∀ k, locations P k ∈ B.U k := by
  classical
  let X := locations (m := m) P
  have corner (k : Vtx m) : ∃ L : R3 →L[ℝ] ℝ,
      L (X (cyclePrev k)) < L (X k) ∧ L (X k) < L (X (cycleNext k)) :=
    corner_heights (hlen _) (hs _) k.2
  choose H hH using corner
  let seg (e : Vtx m) := segment ℝ (X e) (X (cycleNext e))
  have hmem (e j : Vtx m) (hj : j ∈ ends e) : X j ∈ seg e := by
    rcases hj with rfl|rfl
    · exact left_mem_segment ..
    · exact right_mem_segment ..
  have sep (e f : Vtx m) (hef : Disjoint (ends e) (ends f)) :
      ∃ L : R3 →L[ℝ] ℝ, ∀ j ∈ ends e, ∀ k ∈ ends f, L (X j) < L (X k) := by
    have compact (i : Vtx m) : IsCompact (seg i) := by
      change IsCompact (segment ℝ _ _)
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image (lineMap (k := ℝ) _ _).continuous_of_finiteDimensional
    obtain ⟨L,u,v,h₁,h₂,h₃⟩ := geometric_hahn_banach_compact_closed
      (convex_segment ..) (compact e) (convex_segment ..) (compact f).isClosed
      (disjoint_segments P hlen hs hd hef)
    exact ⟨L,fun j hj k hk => (h₁ _ (hmem e j hj)).trans (h₂.trans (h₃ _ (hmem f k hk)))⟩
  choose! T hT using sep
  have ev₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ e, ∀ a ∈ ball (X e) r, ∀ b ∈ ball (X (cycleNext e)) r,
      H e a < H e b ∧ H (cycleNext e) a < H (cycleNext e) b := by
    apply eventually_all.mpr
    intro e
    have hl : H (cycleNext e) (X e) < H (cycleNext e) (X (cycleNext e)) := by
      simpa only [prev_next] using (hH (cycleNext e)).1
    filter_upwards [nearby_lt _ (hH e).2,nearby_lt _ hl] with r hr hr' a ha b hb
    exact ⟨hr a ha b hb,hr' a ha b hb⟩
  have ev₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ e f j k, Disjoint (ends e) (ends f) →
      j ∈ ends e → k ∈ ends f → ∀ a ∈ ball (X j) r, ∀ b ∈ ball (X k) r, T e f a < T e f b := by
    iterate 4 apply eventually_all.mpr; intro
    rename_i e f j k
    by_cases h : Disjoint (ends e) (ends f) ∧ j ∈ ends e ∧ k ∈ ends f
    · filter_upwards [nearby_lt _ (hT e f h.1 j h.2.1 k h.2.2)] with r hr _ _ _
      exact hr
    · exact .of_forall (fun _ he hj hk => (h ⟨he,hj,hk⟩).elim)
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h₁,h₂⟩ := (pos.and (ev₁.and ev₂)).exists
  exact ⟨⟨fun k => ball (X k) r, fun _ => isOpen_ball, H,h₁,
    fun e f hf => ⟨T e f,fun j hj k hk => h₂ e f j k hf hj hk⟩⟩,fun _ => mem_ball_self hr⟩

end
end Submission.Obl.Piccirillo__reducesOfPolygonalPictures
