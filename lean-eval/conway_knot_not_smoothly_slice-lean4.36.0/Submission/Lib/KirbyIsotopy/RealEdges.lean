import Submission.Lib.MarkedHandles

namespace Submission.Lib.KirbyIsotopy

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open scoped Topology

noncomputable section

def realCarrier (es : List Edge) : Set R3 :=
  {x | ∃ e ∈ es, x ∈ segment ℝ (realPoint e.1) (realPoint e.2)}

private theorem cast_mix (a b : Point) (s : ℚ) :
    realPoint ((1-s) • a + s • b) = (1-(s:ℝ)) • realPoint a + (s:ℝ) • realPoint b := by
  ext i
  change (((1-s)*a i+s*b i : ℚ) : ℝ) = (1-(s:ℝ)) * (a i : ℝ) + s * b i
  push_cast
  rfl

theorem closure_cast_segment (a b : Point) :
    closure (realPoint '' segment ℚ a b) = segment ℝ (realPoint a) (realPoint b) := by
  rw [segment_eq_image ℚ, segment_eq_image ℝ, image_image]
  let F (t : ℝ) := (1-t) • realPoint a + t • realPoint b
  have hF : Continuous F := by dsimp [F]; fun_prop
  change closure ((fun s : ℚ => realPoint ((1-s) • a + s • b)) '' _) = F '' Icc 0 1
  apply Subset.antisymm
  · apply closure_minimal _ (isCompact_Icc.image hF).isClosed
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩, (cast_mix a b s).symm⟩
  · let k (s : ℝ) := max 0 (min s 1)
    have hk : Continuous k := continuous_const.max (continuous_id.min continuous_const)
    rintro _ ⟨t,ht,rfl⟩
    have ht' : F t ∈ closure ((F ∘ k) '' range ((↑) : ℚ → ℝ)) := by
      apply image_closure_subset_closure_image (hF.comp hk)
      exact ⟨t, Rat.denseRange_cast t, by simp [k, min_eq_left ht.2, max_eq_right ht.1]⟩
    refine closure_mono ?_ ht'
    rintro _ ⟨_, ⟨q,rfl⟩, rfl⟩
    let r := max 0 (min q 1)
    refine ⟨r, ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩, ?_⟩
    dsimp only
    rw [cast_mix]
    have he : (r : ℝ) = k q := by simp [r,k]
    rw [he]
    rfl

theorem closure_cast_carrier (es : List Edge) :
    closure (realPoint '' carrier es) = realCarrier es := by
  induction es with
  | nil => delta carrier; simp [realCarrier]
  | cons e es ih =>
    have hq : carrier (e :: es) = segment ℚ e.1 e.2 ∪ carrier es := by
      ext x
      delta carrier
      simp [or_and_right, exists_or]
    have hr : realCarrier (e :: es) = segment ℝ (realPoint e.1) (realPoint e.2) ∪ realCarrier es := by
      ext x
      simp [realCarrier, or_and_right, exists_or]
    rw [hq, hr, image_union, closure_union, ih, closure_cast_segment]

private def vtx (p : Loop) (i : ℕ) : Point := p.getD (i % p.length) 0

private theorem edge_length (p : Loop) : (edges p).length = p.length := by
  delta edges
  simp

private theorem edges_def (p : Loop) : edges p = p.zip (p.rotate 1) := rfl

private theorem edges_get (p : Loop) (i : ℕ) (hi : i < (edges p).length) :
    (edges p)[i] = (vtx p i, vtx p (i+1)) := by
  have h := edge_length p ▸ hi
  have hn : 0 < p.length := by omega
  simp [edges_def, vtx, List.getElem_zip, List.getElem_rotate,
    List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt h, h, Nat.mod_lt _ hn]

private theorem mem_realCarrier_loop {x : R3} (p : Loop) :
    x ∈ realCarrier (edges p) ↔
      ∃ i < p.length, x ∈ segment ℝ (realPoint (vtx p i)) (realPoint (vtx p (i+1))) := by
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨i, edge_length p ▸ hi, by simpa only [edges_get] using hx⟩
  · rintro ⟨i,hi,hx⟩
    have hie : i < (edges p).length := edge_length p ▸ hi
    exact ⟨_, List.getElem_mem hie, by simpa only [edges_get] using hx⟩

private theorem edge_time (p : Loop) {i : ℕ} (hi : i < p.length) {s : ℝ} (hs : s ∈ Ico 0 1) :
    (i : ℝ) + s ∈ Ico 0 (p.length : ℝ) := by
  have h1 : (i : ℝ) + 1 ≤ p.length := by exact_mod_cast Nat.succ_le_of_lt hi
  exact ⟨add_nonneg (Nat.cast_nonneg _) hs.1, by linarith [hs.2]⟩

private theorem pl_on_edge (p : Loop) {i : ℕ} (hi : i < p.length) {s : ℝ} (hs : s ∈ Ico 0 1) :
    plCurve (p.map realPoint) (i+s) =
      (1-s) • realPoint (vtx p i) + s • realPoint (vtx p (i+1)) := by
  have ht := edge_time p hi hs
  have hn : 0 < p.length := by omega
  have hn' : (0 : ℝ) < p.length := by exact_mod_cast hn
  have hd : ⌊((i:ℝ) + s) / p.length⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hn'.le, (div_lt_one hn').mpr ht.2⟩
  have hf : ⌊(i:ℝ) + s⌋ = (i : ℤ) := by
    rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr hs]; simp
  delta plCurve
  simp [List.length_map, hd, hf, hn.ne', vtx, Nat.mod_eq_of_lt hi,
    List.getD_eq_getElem?_getD, hi, Nat.mod_lt _ hn]

theorem loopImage_carrier (p : Loop) : loopImage p = realCarrier (edges p) := by
  ext x
  rw [mem_realCarrier_loop]
  constructor
  · rintro ⟨t,ht,rfl⟩
    let i := ⌊t⌋₊
    let s := t-i
    have hi : i < p.length := (Nat.floor_lt ht.1).mpr ht.2
    have hs : s ∈ Ico 0 1 := ⟨sub_nonneg.mpr (Nat.floor_le ht.1), by
      dsimp [s,i]; linarith [Nat.lt_floor_add_one t]⟩
    refine ⟨i,hi,?_⟩
    rw [show t = (i : ℝ)+s by dsimp [s]; ring, pl_on_edge p hi hs, segment_eq_image]
    exact mem_image_of_mem _ ⟨hs.1, hs.2.le⟩
  · rintro ⟨i,hi,hx⟩
    rw [segment_eq_image] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    rcases hs.2.lt_or_eq with h | rfl
    · exact ⟨(i:ℝ)+s, edge_time p hi ⟨hs.1,h⟩, pl_on_edge p hi ⟨hs.1,h⟩⟩
    · let j := (i+1) % p.length
      have hj : j < p.length := Nat.mod_lt _ (by omega)
      have h0 : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
      refine ⟨(j:ℝ) + 0, edge_time p hj h0, ?_⟩
      rw [pl_on_edge p hj h0]
      simp [vtx, j]

theorem loopImage_closure (p : Loop) : loopImage p = closure (realPoint '' locus p) :=
  (loopImage_carrier p).trans (closure_cast_carrier (edges p)).symm

end
end Submission.Lib.KirbyIsotopy
