import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.SpreadBlock

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spreading

open Set LeanEval.KnotTheory Submission.Lib.RectangularDiagrams

noncomputable section

/-- Depths occupied at ground height by the directed row from a to b. -/
def window (N a b : ℕ) (s : ℝ) : Prop :=
  if b < a then s ∈ Icc ((5:ℝ)*a+4) ((5:ℝ)*N) ∨ s ∈ Icc 0 ((5:ℝ)*b+1)
  else s ∈ Icc ((5:ℝ)*a+4) ((5:ℝ)*b+1)

theorem cover_columns {N : ℕ} (hn : 0 < N) {s : ℝ} (hs : s ∈ Icc 0 ((5:ℝ)*N)) :
    ∃ q : Fin N, s ∈ Icc ((5:ℝ)*q.val) ((5:ℝ)*q.val+5) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : (5:ℝ)*(n:ℝ) ≤ s
    · refine ⟨Fin.last n, h, ?_⟩
      simpa [Nat.cast_add, mul_add] using hs.2
    · have hn' : 0 < n := by
        by_contra! hn'
        obtain rfl := Nat.eq_zero_of_le_zero hn'
        norm_num at h
        linarith [hs.1]
      obtain ⟨q,hq⟩ := ih hn' ⟨hs.1,le_of_not_ge h⟩
      exact ⟨q.castSucc,hq⟩

private theorem gap {a b : ℕ} (h : a < b) : (a:ℝ)+1 ≤ b := by exact_mod_cast h

theorem window_bounded {N a b : ℕ} (ha : a < N) (hb : b < N) {s : ℝ}
    (h : window N a b s) : s ∈ Icc 0 ((5:ℝ)*N) := by
  have ba := gap ha
  have bb := gap hb
  have a0 : (0:ℝ) ≤ a := by positivity
  unfold window at h
  split at h
  · rcases h with h|h
    · exact ⟨by linarith [h.1],h.2⟩
    · exact ⟨h.1,by linarith [h.2]⟩
  · exact ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem start_on_page {a q : ℕ} {s : ℝ} (hs : s ∈ Icc ((5:ℝ)*q) ((5:ℝ)*q+5)) :
    (5:ℝ)*(a:ℝ)+4 ≤ s ↔ a < q ∨ a = q ∧ (5:ℝ)*(q:ℝ)+4 ≤ s := by
  rcases lt_trichotomy a q with h|rfl|h
  · simp only [h,true_or,iff_true]; linarith [gap h, hs.1]
  · simp
  · have := gap h
    simp only [h.not_gt,h.ne',false_and,or_self,iff_false]
    linarith [hs.2]

private theorem end_on_page {b q : ℕ} {s : ℝ} (hs : s ∈ Icc ((5:ℝ)*q) ((5:ℝ)*q+5)) :
    s ≤ (5:ℝ)*(b:ℝ)+1 ↔ q < b ∨ q = b ∧ s ≤ (5:ℝ)*(q:ℝ)+1 := by
  rcases lt_trichotomy q b with h|rfl|h
  · simp only [h,true_or,iff_true]; linarith [gap h, hs.2]
  · simp
  · have := gap h
    simp only [h.not_gt,h.ne',false_and,or_self,iff_false]
    linarith [hs.1]

private theorem continuing (G : Grid) (c q : G.Slot) :
    G.xRow c ∈ (G.active q.val).erase (G.oRow q) ↔
      if c.val < (G.next c).val then c.val < q.val ∧ q.val < (G.next c).val
      else c.val < q.val ∨ q.val < (G.next c).val := by
  have ho : G.xRow c = G.oRow q ↔ (G.next c).val = q.val :=
    G.oRow.symm_apply_eq.symm.trans Fin.ext_iff
  simp only [Finset.mem_erase,Grid.active,Finset.mem_filter,Finset.mem_univ,true_and,
    Equiv.symm_apply_apply, ne_eq, ho]
  change (¬ (G.next c).val = q.val) ∧
    (if c.val < (G.next c).val then _ else _) ↔ _
  change (¬ (G.next c).val = q.val) ∧
    (if c.val < (G.next c).val then c.val < q.val ∧ q.val ≤ (G.next c).val
     else c.val < q.val ∨ q.val ≤ (G.next c).val) ↔ _
  split <;> omega

def pageWindow (G : Grid) (c q : G.Slot) (s : ℝ) : Prop :=
  (G.xRow c ∈ (G.active q.val).erase (G.oRow q) ∧ s ∈ Icc ((5:ℝ)*q.val) ((5:ℝ)*q.val+5)) ∨
  (G.next c = q ∧ s ∈ Icc ((5:ℝ)*q.val) ((5:ℝ)*q.val+1)) ∨
  (c = q ∧ s ∈ Icc ((5:ℝ)*q.val+4) ((5:ℝ)*q.val+5))

theorem pageWindow_bounds {G : Grid} {c q : G.Slot} {s : ℝ} (h : pageWindow G c q s) :
    s ∈ Icc ((5:ℝ)*q.val) ((5:ℝ)*q.val+5) := by
  rcases h with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
  · exact h
  · exact ⟨h.1, by linarith [h.2]⟩
  · exact ⟨by linarith [h.1],h.2⟩

theorem window_on_page (G : Grid) (c q : G.Slot) {s : ℝ}
    (hs : s ∈ Icc ((5:ℝ)*q.val) ((5:ℝ)*q.val+5)) :
    window G.size.val c.val (G.next c).val s ↔ pageWindow G c q s := by
  have s0 : 0 ≤ s := (by positivity : (0:ℝ) ≤ (5:ℝ)*q.val).trans hs.1
  have sn : s ≤ (5:ℝ)*G.size.val := by linarith [gap q.isLt, hs.2]
  have ne : c.val ≠ (G.next c).val := fun h =>
    Piccirillo__openBackwardGridRows.next_ne G c (Fin.ext h.symm)
  unfold window pageWindow
  rw [continuing]
  simp only [mem_Icc,s0,sn,hs.1,hs.2,true_and,and_true,Fin.ext_iff]
  have ha := start_on_page (a := c.val) hs
  have hb := end_on_page (b := (G.next c).val) hs
  by_cases h : c.val < (G.next c).val
  · simp only [h,h.not_gt,ite_true,ite_false,ha,hb]
    grind
  · have hh : (G.next c).val < c.val := by omega
    simp only [h,hh,ite_false,ite_true,ha,hb]
    grind

theorem window_iff_pages (G : Grid) (c : G.Slot) (s : ℝ) :
    window G.size.val c.val (G.next c).val s ↔ ∃ q, pageWindow G c q s := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := cover_columns G.size.property (window_bounded c.isLt (G.next c).isLt h)
    exact ⟨q,(window_on_page G c q hq).mp h⟩
  · rintro ⟨q,hq⟩
    exact (window_on_page G c q (pageWindow_bounds hq)).mpr hq

/-- A straight ground segment has precisely the depths of its closed interval. -/
theorem mem_ground {r a b : ℝ} (h : a ≤ b) {p : R3} :
    p ∈ segment ℝ (xyz r 0 a) (xyz r 0 b) ↔
      ∃ s ∈ Icc a b, xyz r 0 s = p := by
  rw [← segment_eq_Icc h,segment_eq_image_lineMap,segment_eq_image_lineMap]
  simp only [mem_image,AffineMap.lineMap_apply_module,smul_eq_mul]
  change (∃ u ∈ Icc (0:ℝ) 1, mix (xyz r 0 a) (xyz r 0 b) u = p) ↔ _
  simp only [mix_xyz,blend_self]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,rfl⟩

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spreading
