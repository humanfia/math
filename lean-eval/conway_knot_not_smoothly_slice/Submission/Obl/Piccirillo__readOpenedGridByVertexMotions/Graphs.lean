import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Piecewise

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open LeanEval.KnotTheory Set Function Submission.Lib.GridReturnMarks
open scoped unitInterval

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Plot (α : Type) := α → ℝ → Plane

def atPage (p : Plane) (d : ℝ) := xyz p.1 p.2 d

def graph {α : Type} (f : Plot α) (d : ℝ → ℝ) (l r : ℝ) : Set R3 :=
  {v | ∃ i s, s ∈ Icc l r ∧ atPage (f i s) (d s) = v}

def page {α : Type} [Fintype α] (f : α → I → Plane) (d : Clock) : Multiset Track :=
  sheets fun i t => atPage (f i t) (d t)

def planeBlend (p q : Plane) (u : ℝ) : Plane := (blend p.1 q.1 u, blend p.2 q.2 u)

@[simp] theorem planeBlend_zero (p q : Plane) : planeBlend p q 0 = p := by simp [planeBlend]
@[simp] theorem planeBlend_one (p q : Plane) : planeBlend p q 1 = q := by simp [planeBlend]
@[simp] theorem planeBlend_self (p : Plane) (t : ℝ) : planeBlend p p t = p := by simp [planeBlend]

@[simp] theorem mix_atPage (p q : Plane) (d d' u : ℝ) :
    mix (atPage p d) (atPage q d') u = atPage (planeBlend p q u) (blend d d' u) := mix_xyz ..

theorem exists_blend {a b s : ℝ} (h : a < b) (hs : s ∈ Icc a b) : ∃ u : I, blend a b u = s := by
  let u := (s-a)/(b-a)
  have hp := sub_pos.mpr h
  refine ⟨⟨u,div_nonneg (sub_nonneg.mpr hs.1) hp.le,(div_le_one hp).mpr (by linarith [hs.2])⟩,?_⟩
  change (1-(s-a)/(b-a))*a + (s-a)/(b-a)*b = s
  field_simp
  ring

theorem blend_mem_closed {a b : ℝ} (le : a ≤ b) (u : I) : blend a b u ∈ Icc a b :=
  ⟨by simpa using blend_mono (le_refl a) le u.2, by simpa using blend_mono le (le_refl b) u.2⟩

theorem graph_join {α} (f : Plot α) (d : ℝ → ℝ) {a b c} (ab : a ≤ b) (bc : b ≤ c) :
    graph f d a b ∪ graph f d b c = graph f d a c := by
  ext p
  change (_ ∨ _) ↔ ∃ i s, _ ∧ _ = p
  constructor
  · rintro (⟨i,s,⟨h,k⟩,rfl⟩|⟨i,s,⟨h,k⟩,rfl⟩)
    exacts [⟨i,s,⟨h,k.trans bc⟩,rfl⟩,⟨i,s,⟨ab.trans h,k⟩,rfl⟩]
  · rintro ⟨i,s,hs,rfl⟩
    rcases le_total s b with h|h
    exacts [.inl ⟨i,s,⟨hs.1,h⟩,rfl⟩,.inr ⟨i,s,⟨h,hs.2⟩,rfl⟩]

theorem graph_single {α} (f : Plot α) (d : ℝ → ℝ) {a b} (ab : a < b)
    (af : ∀ i (u : I), f i (blend a b u) = planeBlend (f i a) (f i b) u)
    (ad : ∀ u : I, d (blend a b u) = blend (d a) (d b) u) :
    graph f d a b = ⋃ i, segment ℝ (atPage (f i a) (d a)) (atPage (f i b) (d b)) := by
  ext p
  simp only [mem_iUnion,segment_eq_image_lineMap,mem_image,AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨i,s,hs,rfl⟩
    obtain ⟨u,rfl⟩ := exists_blend ab hs
    exact ⟨i,u,u.2,by rw [af i u,ad u]; exact mix_atPage ..⟩
  · rintro ⟨i,u,hu,rfl⟩
    let v : I := ⟨u,hu⟩
    refine ⟨i,blend a b v,blend_mem_closed ab.le v,?_⟩
    rw [af,ad]
    exact (mix_atPage ..).symm

def PlotPL {α} (f : Plot α) := ∀ i, PL (fun s => (f i s).1) ∧ PL (fun s => (f i s).2)

theorem interpolate_linear {f g : ℝ → ℝ} {l r : ℝ}
    (hf : LinearOn f l r) (hg : LinearOn g l r) (t : ℝ) :
    LinearOn (fun s => blend (f s) (g s) t) l r := by
  obtain ⟨m,q,hm⟩ := hf
  obtain ⟨n,p,hn⟩ := hg
  exact ⟨blend m n t,blend q p t,fun s hs => by dsimp [blend]; rw [hm _ hs,hn _ hs]; ring⟩

/-- Draw the graphs of two polygonal configurations on a common subdivision.
The strands may have different slots at the two ends of the interval. -/
theorem interpolate_graphs {α : Type} [Fintype α] (f g : Plot α) (d d' : ℝ → ℝ) (l r : ℝ)
    (lr : l < r) (pf : PlotPL f) (pg : PlotPL g) (pd : PL d) (pd' : PL d')
    (md : StrictMonoOn d (Icc l r)) (md' : StrictMonoOn d' (Icc l r))
    (yf : ∀ i s, s ∈ Icc l r → (f i s).2 < 100) (yg : ∀ i s, s ∈ Icc l r → (g i s).2 < 100)
    (safe : ∀ s ∈ Icc l r, ∀ t : I, Injective fun i => planeBlend (f i s) (g i s) t) :
    let xy := fun s i (t : I) => planeBlend (f i s) (g i s) t
    let depth := fun s (t : I) => blend (d s) (d' s) t
    ∃ P : Strip (depth l) (depth r) (page (xy l) (depth l)) (page (xy r) (depth r)),
      edgeUnion P.edges 0 = graph f d l r ∧ edgeUnion P.edges 1 = graph g d' l r := by
  intro xy depth
  let both (h : Plot α) (i : α) (a b : ℝ) :=
    LinearOn (fun s => (h i s).1) a b ∧ LinearOn (fun s => (h i s).2) a b
  have loc (h : Plot α) (i) : IntervalLocal (both h i) :=
    fun H lo hi => ⟨LinearOn.localize _ H.1 lo hi,LinearOn.localize _ H.2 lo hi⟩
  have one (h : Plot α) (ph : PlotPL h) (i) : Splittable (both h i) :=
    (ph i).1.and (ph i).2 (LinearOn.localize _)
  have all := Splittable.all (fun i => (one f pf i).and (one g pg i) (loc f i))
    (fun i {_ _ _ _} H lo hi => And.intro (loc f i H.1 lo hi) (loc g i H.2 lo hi))
  have partition := (pd.and (pd'.and all (LinearOn.localize _)) (LinearOn.localize _)) l r lr
  have go {a b : ℝ} (p : Partition (fun a b => LinearOn d a b ∧ LinearOn d' a b ∧
      ∀ i, both f i a b ∧ both g i a b) a b) (la : l ≤ a) (br : b ≤ r) :
      ∃ P : Strip (depth a) (depth b) (page (xy a) (depth a)) (page (xy b) (depth b)),
        ∀ t, edgeUnion P.edges t = graph (fun i s => xy s i t) (fun s => depth s t) a b := by
    induction p with
    | @join a c b u v ih jh =>
      obtain ⟨U,hU⟩ := ih la (v.lt.le.trans br)
      obtain ⟨V,hV⟩ := jh (la.trans u.lt.le) br
      refine ⟨U.append V,fun t => ?_⟩
      rw [Strip.append,edgeUnion_add,hU,hV,graph_join _ _ u.lt.le v.lt.le]
    | @single a b ab h =>
      obtain ⟨hd,hz,hs⟩ := h
      have sub : Icc a b ⊆ Icc l r := Icc_subset_Icc la br
      have ma := sub (left_mem_Icc.mpr ab.le)
      have mb := sub (right_mem_Icc.mpr ab.le)
      have strict (t : I) : depth a t < depth b t := by
        by_cases he : (t:ℝ) = 1
        · simpa [depth,he] using md' ma mb ab
        exact blend_lt (md ma mb ab) (md' ma mb ab).le ⟨t.2.1,lt_of_le_of_ne t.2.2 he⟩
      have af t i (u : I) : xy (blend a b u) i t = planeBlend (xy a i t) (xy b i t) u := by
        apply Prod.ext
        exacts [(interpolate_linear (hs i).1.1 (hs i).2.1 t).at_blend ab.le u,
          (interpolate_linear (hs i).1.2 (hs i).2.2 t).at_blend ab.le u]
      have ad (t u : I) : depth (blend a b u) t = blend (depth a t) (depth b t) u :=
        (interpolate_linear hd hz t).at_blend ab.le u
      have ylt i s (hm : s ∈ Icc l r) (t : I) : (xy s i t).2 < 100 := by
        by_cases he : (t:ℝ) = 1
        · simpa [xy,he,planeBlend] using yg i s hm
        exact blend_self 100 t ▸ blend_lt (yf i s hm) (yg i s hm).le
          ⟨t.2.1,lt_of_le_of_ne t.2.2 he⟩
      let S := Strip.layer (depth a) (depth b) (fun i t => (xy a i t).1) (fun i t => (xy a i t).2)
        (fun i t => (xy b i t).1) (fun i t => (xy b i t).2) strict
        (fun i => by apply xyz_cont <;> dsimp only [xy,depth,planeBlend,blend] <;> fun_prop)
        (fun i => ylt i a ma) (fun i t => (ylt i b mb t).le)
        (fun t u hu => by
          let v : I := ⟨u,hu.1,hu.2.le⟩
          exact fun i j hxy => safe _ (sub (blend_mem_closed ab.le v)) t
            ((af t i v).trans (hxy.trans (af t j v).symm)))
      refine ⟨S,fun t => ?_⟩
      rw [graph_single _ _ ab (af t) (ad t)]
      ext z
      simp [S, Strip.layer, edgeUnion, atPage]
  obtain ⟨P,h⟩ := go partition le_rfl le_rfl
  exact ⟨P,by simpa [xy,depth] using h 0,by simpa [xy,depth] using h 1⟩

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
