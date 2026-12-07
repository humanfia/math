import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Neighborhood

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set Function Filter AffineMap LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.KirbyBands

noncomputable section

variable {ι : Type} {m : ι → ℕ} [∀ i, NeZero (m i)]

theorem cast_lineMap (a b : Point) (t : ℚ) :
    realPoint (lineMap a b t) = lineMap (realPoint a) (realPoint b) (t:ℝ) := by
  ext k
  simp only [lineMap_apply_module]
  change (((1-t)*a k + t*b k : ℚ) : ℝ) = (1-(t:ℝ))*(a k:ℝ) + t*(b k:ℝ)
  push_cast; rfl

private theorem perm_edges_rotate (p : Loop) (k : ℕ) :
    (edges p).Perm (edges (p.rotate k)) := by
  have h := List.zipWith_rotate_distrib Prod.mk p (p.rotate 1) k (by simp)
  simp only [List.rotate_rotate, Nat.add_comm 1 k] at h
  simpa [edges, List.zip_eq_zipWith, List.rotate_rotate, ←h] using ((edges p).rotate_perm k).symm

private theorem labels_at_corner (hm : ∀ i, 3 ≤ m i) (i : ι) (j : Fin (m i)) :
    ∃ tail : List (Fin (m i)), j ∉ tail ∧ ∀ x : Vtx m → Point,
      (edges (linkLoops x i)).Perm (edges (x (cyclePrev ⟨i,j⟩)::x ⟨i,j⟩::x (cycleNext ⟨i,j⟩)::
        tail.map (fun t => x ⟨i,t⟩))) := by
  let k := j-1
  let l := (List.finRange (m i)).rotate k.val
  have hlen : 3 ≤ l.length := by simpa [l] using hm i
  obtain ⟨a,b,c,tail,hl⟩ : ∃ a b c tail, l = a :: b :: c :: tail := by
    revert hlen
    generalize l = u
    intro hlen
    cases u with
    | nil => simp at hlen
    | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons b l =>
        cases l with
        | nil => simp at hlen
        | cons c l => exact ⟨a,b,c,l,rfl⟩
  have get (t : ℕ) (ht : t < m i) : l[t]'(by simpa [l] using ht) = k + (⟨t,ht⟩ : Fin (m i)) := by
    apply Fin.ext
    simp [l,List.getElem_rotate,Fin.val_add, Nat.add_comm]
  have ha : a = k := by simpa [hl] using get 0 (by have := hm i; omega)
  have hb : b = j := by
    have h := get 1 (by have := hm i; omega)
    simp only [hl, List.getElem_cons_succ,List.getElem_cons_zero] at h
    change b = k + ⟨1,_⟩ at h
    have eq : (⟨1,by have := hm i; omega⟩ : Fin (m i)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by have := hm i; omega : 1 < m i)])
    simpa [eq,k] using h
  have hc : c = j+1 := by
    have h := get 2 (by have := hm i; omega)
    simp only [hl, List.getElem_cons_succ,List.getElem_cons_zero] at h
    change c = k + ⟨2,_⟩ at h
    have eq : (⟨2,by have := hm i; omega⟩ : Fin (m i)) = 1+1 := Fin.ext (by
      simp [Fin.val_add,Nat.mod_eq_of_lt (by have := hm i; omega : 1 < m i),
        Nat.mod_eq_of_lt (by have := hm i; omega : 2 < m i)])
    rw [h, eq, ← add_assoc, sub_add_cancel]
  subst a b c
  have hn : l.Nodup := ((List.finRange _).rotate_perm _).symm.nodup (List.nodup_finRange _)
  rw [hl] at hn
  refine ⟨tail,fun h => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (List.mem_cons_of_mem _ h),?_⟩
  intro x
  have hr := congrArg (List.map (fun t => x ⟨i,t⟩)) hl
  simp only [l,List.map_rotate,← List.ofFn_eq_map,List.map_cons] at hr
  exact (perm_edges_rotate (linkLoops x i) k.val).trans (by rw [show (linkLoops x i).rotate k.val = _ from hr]; rfl)

private theorem edges_three (a b c : Point) (l : Loop) :
    edges (a::b::c::l) = (a,b)::(b,c)::(c::l).zip (l++[a]) := by
  simp [edges, List.rotate_cons_succ]

namespace FrameBox

variable (B : FrameBox m)

private theorem insertStep (hm : ∀ i, 3 ≤ m i) {x : Vtx m → Point} (hx : B.Fits x)
    (e : Vtx m) (w : Point) {q : ι → Loop}
    (hw : ∃ j ∈ ends e, realPoint w ∈ B.U j)
    (hs : ratHeight (B.H e) (x e) ≤ ratHeight (B.H e) w)
    (ht : ratHeight (B.H (cycleNext e)) w ≤ ratHeight (B.H (cycleNext e)) (x (cycleNext e)))
    (L : Height) (h₁ : L (x e) < L w) (h₂ : L w < L (x (cycleNext e)))
    (fixed : ∀ j, j ≠ e.1 → linkLoops x j = q j) (hlen : 3 ≤ (q e.1).length)
    (rest : List Edge)
    (ep : (edges (linkLoops x e.1)).Perm (linkEdge x e :: rest))
    (eq : (edges (q e.1)).Perm ((x e,w)::(w,x (cycleNext e))::rest)) :
    LinkStep (linkLoops x) q := by
  have hv := B.simple_valid hx hm
  let disk := convexHull ℚ ({x e, x (cycleNext e),w}:Set Point)
  have havoid : Disjoint disk (obstacle (linkLoops x) e.1) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨j,hj,b,hb,hbz⟩
    obtain ⟨k,rfl⟩ := mem_edges_ofFn.mp hb
    rw [segment_eq_image_lineMap] at hbz
    obtain ⟨u,hu,rfl⟩ := hbz
    have hne : (⟨j,k⟩ : Vtx m) ≠ e := fun h => hj (congrArg Sigma.fst h)
    rcases B.clear hx e w hw hs ht hne hu hz with ⟨_,h⟩ | ⟨_,h⟩ <;> exact hj (congrArg Sigma.fst h)
  have hnot : linkEdge x e ∉ rest := by
    intro h
    have hn := (List.pairwise_cons.mp (ep.pairwise (simple_edges.mp (hv.1 e.1)).2.2 (fun h => h.symm))).1 _ h
    exact Set.disjoint_left.mp hn ⟨0,⟨le_rfl,zero_lt_one⟩,rfl⟩ ⟨0,⟨le_rfl,zero_lt_one⟩,rfl⟩
  obtain ⟨step, simple, sub⟩ := insert_triangle (hv.1 e.1) hlen ep eq L h₁ h₂ (by
    intro b hb u hu hit
    obtain ⟨k,hk⟩ := mem_edges_ofFn.mp (ep.mem_iff.mpr (List.mem_cons_of_mem _ hb))
    let f : Vtx m := ⟨e.1,k⟩
    have hf : f ≠ e := fun h => hnot (by rw [← h, show linkEdge x f = b from hk]; exact hb)
    subst b
    rcases B.clear hx e w hw hs ht hf hu hit with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact Or.inl ⟨rfl,congrArg x h⟩
    · exact Or.inr ⟨rfl,congrArg x h⟩) havoid
  have hsub : carrier rest ⊆ locus (linkLoops x e.1) :=
    fun _ ⟨b,hb,hz⟩ => ⟨b,ep.mem_iff.mpr (List.mem_cons_of_mem _ hb),hz⟩
  have hd := disjoint_obstacle hv e.1
  exact ⟨hv,valid_change hv fixed simple ((disjoint_union_left.mpr ⟨hd.mono_left hsub,havoid⟩).mono_left sub),
    e.1,fixed,step⟩

private theorem sorted_change (hm : ∀ i, 3 ≤ m i) {x y : Vtx m → Point}
    (hx : B.Fits x) (hy : B.Fits y) (k : Vtx m) (hxy : ∀ t, t ≠ k → x t = y t)
    (hlt : ratHeight (B.H k) (x k) < ratHeight (B.H k) (y k)) :
    Movie (linkLoops x) (linkLoops y) := by
  classical
  obtain ⟨i,j⟩ := k
  let k : Vtx m := ⟨i,j⟩
  let a := x (cyclePrev k)
  let b := x k
  let w := y k
  let c := x (cycleNext k)
  have ha : a = y (cyclePrev k) := hxy _ (fun h => next_ne hm k ((congrArg cycleNext h).symm.trans (next_prev k)))
  have hc : c = y (cycleNext k) := hxy _ (next_ne hm _)
  obtain ⟨l,hn,hperm⟩ := labels_at_corner hm i j
  let t := l.map (fun z => x ⟨i,z⟩)
  have heq : t = l.map (fun z => y ⟨i,z⟩) := List.map_congr_left (by
    intro z hz
    apply hxy
    intro h
    have hzj : z = j := by simpa using h
    exact hn (hzj ▸ hz))
  let r := (c::t).zip (t++[a])
  let mid : ι → Loop := update (linkLoops x) i (a :: b :: w :: c :: t)
  have em : edges (mid i) = (a,b)::(b,w)::(w,c)::r := by simp [mid,r,edges_three]
  have length_mid : 3 ≤ (mid i).length := by simp [mid]
  have xy (j' : ι) (h : j' ≠ i) : linkLoops x j' = linkLoops y j' := by
    apply congrArg List.ofFn
    funext v
    exact hxy _ (fun he => h (congrArg Sigma.fst he))
  have fixX (j' : ι) (h : j' ≠ i) : linkLoops x j' = mid j' := by simp [mid,h]
  have fixY (j' : ι) (h : j' ≠ i) : linkLoops y j' = mid j' := (xy j' h).symm.trans (fixX j' h)
  have ea : (edges (linkLoops x i)).Perm ((a,b)::(b,c)::r) := by
    simpa only [edges_three] using hperm x
  have ey : (edges (linkLoops y i)).Perm ((a,w)::(w,c)::r) := by
    have H := hperm y
    change (edges (linkLoops y i)).Perm (edges (y (cyclePrev k)::w::y (cycleNext k)::_)) at H
    simpa only [←ha,←hc,←heq,edges_three] using H
  let L := ratHeight (B.H k)
  have law : L a < L b := by simpa only [L,next_prev] using (B.rises hx (cyclePrev k)).2
  have lwc : L w < L c := hc ▸ (B.rises hy k).1
  have S₁ : LinkStep (linkLoops x) mid := by
    refine B.insertStep hm hx k w ⟨k,by simp [ends],hy _⟩ hlt.le ?_ L hlt lwc fixX length_mid ((a,b)::r) ?_ ?_
    · change _ ≤ ratHeight _ c
      rw [hc]; exact (B.rises hy k).2.le
    · exact ea.trans (.swap ..)
    · rw [show k.1 = i from rfl, em]
      exact (List.perm_middle (l₁ := [(b,w),(w,c)])).symm
  have S₂ : LinkStep (linkLoops y) mid := by
    refine B.insertStep hm hy (cyclePrev k) b ?_ ?_ ?_ L ?_ ?_ fixY length_mid ((w,c)::r) ?_ ?_
    · exact ⟨k,by simp [ends,next_prev],hx _⟩
    · rw [←ha]; exact (B.rises hx (cyclePrev k)).1.le.trans_eq (by rw [next_prev])
    · simpa only [next_prev] using hlt.le
    · rw [←ha]; exact law
    · simpa only [next_prev] using hlt
    · change (edges (linkLoops y i)).Perm ((y (cyclePrev k),y (cycleNext (cyclePrev k)))::_)
      rw [←ha,next_prev]
      exact ey
    · rw [show (cyclePrev k).1 = i from rfl,em,←ha,next_prev]
  exact (.single S₁ : Movie _ _).tail S₂.reverse

theorem movie (hm : ∀ i, 3 ≤ m i) [Fintype ι] {x y : Vtx m → Point}
    (hx : B.Fits x) (hy : B.Fits y) : Movie (linkLoops x) (linkLoops y) := by
  classical
  apply change_coordinates (P := B.Fits)
  · intro v hv i
    exact (hv i).elim (fun h => h ▸ hx _) (fun h => h ▸ hy _)
  intro v z hv hz k fixed
  let L := ratHeight (B.H k)
  rcases lt_trichotomy (L (v k)) (L (z k)) with h | tie | h
  · exact B.sorted_change hm hv hz k fixed h
  · let line (t : ℚ) := lineMap (v k) (v (cycleNext k)) t
    have cont : Continuous (fun t : ℚ => realPoint (line t)) := by
      simp only [line,cast_lineMap]
      exact (lineMap (k := ℝ) _ _).continuous_of_finiteDimensional.comp (by fun_prop)
    have near : ∀ᶠ t in 𝓝[>] (0:ℚ), realPoint (line t) ∈ B.U k :=
      (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_mem
        ((B.isOpen_U k).mem_nhds (by simpa [line] using hv k))
    have pos : ∀ᶠ t in 𝓝[>] (0:ℚ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,hgood⟩ := (pos.and near).exists
    let v' := update v k (line t)
    have agree {j} (h : j ≠ k) : v' j = v j := update_of_ne h ..
    have hv' : B.Fits v' := by
      intro j; by_cases h : j=k
      · simpa [v',h] using hgood
      · rw [agree h]; exact hv j
    have hlt : L (v k) < L (v' k) := by
      rw [show v' k = line t from update_self ..]
      change L (v k) < L (lineMap _ _ t)
      rw [height_lineMap]
      have hpos : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
      nlinarith only [mul_pos hpos (sub_pos.mpr (show L (v k) < L (v (cycleNext k)) from (B.rises hv k).1))]
    exact (B.sorted_change hm hv hv' k (fun j h => (agree h).symm) hlt).trans
      (B.sorted_change hm hz hv' k (fun j h => (fixed j h).symm.trans (agree h).symm)
        (tie ▸ hlt)).reverse
  · exact (B.sorted_change hm hz hv k (fun j hj => (fixed j hj).symm) h).reverse

end FrameBox
end
end Submission.Obl.Piccirillo__reducesOfPolygonalPictures
