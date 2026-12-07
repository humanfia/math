import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Walk
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.PolygonSubdivision

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.OrientedPolygonMoves Submission.Lib.OrientedBraidClosure
open Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves Submission.Lib.PolygonSubdivision

noncomputable section

/-- A based, increasing change of clock between two polygonal arcs. The last
endpoint is separate, so that lists of starting vertices compose by append. -/
def WalkMap (f : R3 → R3) (v : List R3) (b : R3) (w : List R3) : Prop :=
  ∃ s : ℝ ≃o ℝ, s 0 = 0 ∧ s v.length = w.length ∧
    ∀ t ∈ Icc 0 (v.length : ℝ), f (walk v b t) = walk w (f b) (s t)

theorem WalkMap.head {f v b w} (h : WalkMap f v b w) : f (v.headD b) = w.headD (f b) := by
  obtain ⟨s,h0,_,he⟩ := h
  simpa only [h0, walk_zero] using he 0 ⟨le_rfl, Nat.cast_nonneg _⟩

theorem WalkMap.comp {f g v b w z} (h : WalkMap f v b w) (k : WalkMap g w (f b) z) :
    WalkMap (g ∘ f) v b z := by
  obtain ⟨s,s0,sn,hs⟩ := h
  obtain ⟨r,r0,rn,hr⟩ := k
  refine ⟨s.trans r, by simpa [s0], by simpa [sn], fun t ht => ?_⟩
  exact (congrArg g (hs t ht)).trans (hr _ ⟨s0 ▸ s.monotone ht.1,sn ▸ s.monotone ht.2⟩)

private theorem pasteClock (s r : ℝ ≃o ℝ) (a : ℝ) (r0 : r 0 = 0) :
    ∃ e : ℝ ≃o ℝ, (∀ x ≤ a, e x = s x) ∧ (∀ x ≥ 0, e (a+x) = s a + r x) := by
  let F (x : ℝ) := if x ≤ a then s x else s a + r (x-a)
  have left {x : ℝ} (hx : x ≤ a) : F x = s x := ite_eq_left hx
  have right {x : ℝ} (hx : a ≤ x) : F x = s a + r (x-a) := by
    rcases hx.eq_or_lt with rfl | h
    · simp [F,r0]
    · exact ite_eq_right h.not_ge
  have hmono : StrictMono F := by
    intro x y hxy
    by_cases hy : y ≤ a
    · rw [left (hxy.le.trans hy),left hy]
      exact s.strictMono hxy
    by_cases hx : x ≤ a
    · rw [left hx,right (le_of_not_ge hy)]
      have hr := r.strictMono (sub_pos.mpr (lt_of_not_ge hy))
      linarith [s.monotone hx,r0]
    · rw [right (le_of_not_ge hx),right (le_of_not_ge hy)]
      linarith [r.strictMono (sub_lt_sub_right hxy a)]
  have hsurj : Surjective F := by
    intro y
    by_cases hy : y ≤ s a
    · exact ⟨s.symm y,(left (s.symm_apply_le.mpr hy)).trans (s.apply_symm_apply y)⟩
    · have hr : 0 ≤ r.symm (y-s a) := by
        apply r.le_iff_le.mp
        rw [r0,r.apply_symm_apply]
        linarith
      refine ⟨a+r.symm (y-s a),?_⟩
      rw [right (le_add_of_nonneg_right hr),add_sub_cancel_left,r.apply_symm_apply]
      ring
  exact ⟨hmono.orderIsoOfSurjective F hsurj,fun _ => left,
    fun x hx => by change F (a+x) = _; rw [right (le_add_of_nonneg_right hx),add_sub_cancel_left]⟩

theorem WalkMap.append {f v b w v' w'} (h : WalkMap f v (v'.headD b) w)
    (k : WalkMap f v' b w') : WalkMap f (v++v') b (w++w') := by
  have hh := k.head
  obtain ⟨s,s0,sn,hs⟩ := h
  obtain ⟨r,r0,rn,hr⟩ := k
  obtain ⟨e,el,er⟩ := pasteClock s r v.length r0
  refine ⟨e,(el 0 (Nat.cast_nonneg _)).trans s0,?_,?_⟩
  · simp only [List.length_append,Nat.cast_add,er _ (Nat.cast_nonneg _),sn,rn]
  · intro t ht
    by_cases ht' : t ≤ v.length
    · have htl : t ∈ Icc 0 (v.length:ℝ) := ⟨ht.1,ht'⟩
      rw [walk_append_left _ _ _ htl,el _ ht',walk_append_left,← hh]
      · exact hs _ htl
      · exact ⟨s0 ▸ s.monotone ht.1,sn ▸ s.monotone ht'⟩
    · let u := t - v.length
      have hu : u ∈ Icc 0 (v'.length:ℝ) := by
        have := ht.2
        simp only [List.length_append,Nat.cast_add] at this
        dsimp [u]
        exact ⟨by linarith,by linarith⟩
      have et : t = v.length + u := by dsimp [u]; ring
      rw [et,walk_append_right _ _ _ hu.1,er _ hu.1,sn,
        walk_append_right _ _ _ (r0 ▸ r.monotone hu.1)]
      exact hr _ hu

theorem WalkMap.ident (v : List R3) (b : R3) : WalkMap id v b v :=
  ⟨OrderIso.refl _,rfl,rfl,fun _ _ => rfl⟩

theorem WalkMap.affineEdge {a b : R3} {f : R3 → R3} {A : R3 →ᵃ[ℝ] R3}
    (h : EqOn f A (segment ℝ a b)) : WalkMap f [a] b [f a] := by
  refine ⟨OrderIso.refl _,rfl,rfl,fun t ht => ?_⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
  change f (walk [a] b t) = walk [f a] (f b) t
  rw [walk_single ht'.2,walk_single ht'.2,h (lineMap_mem_segment ℝ _ _ ht'),
    A.apply_lineMap,h (left_mem_segment ..),h (right_mem_segment ..)]

theorem subdivideEdge {a b p : R3} (hp : p ∈ openSegment ℝ a b) :
    WalkMap id [a] b [a,p] := by
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨u,hu,rfl⟩ := hp
  let s := (OrderIso.mulRight₀ u hu.1).symm
  let r := (OrderIso.mulRight₀ (1-u) (sub_pos.mpr hu.2)).symm
  have es (t : ℝ) : s t = t/u := by rfl
  have er (t : ℝ) : r t = t/(1-u) := by rfl
  have hs : s u = 1 := by rw [es, div_self hu.1.ne']
  have hr : r (1-u) = 1 := by rw [er, div_self (sub_pos.mpr hu.2).ne']
  obtain ⟨e,e₁,e₂⟩ := pasteClock s r u (by simp [er])
  refine ⟨e,by rw [e₁ 0 hu.1.le,es,zero_div],?_,?_⟩
  · norm_num only [List.length_cons,List.length_nil,Nat.cast_ofNat,Nat.cast_one]
    convert e₂ (1-u) (sub_nonneg.mpr hu.2.le) using 1 <;> simp [hs,hr]
    ring
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    change walk [a] b t = walk ([a]++[lineMap a b u]) b (e t)
    rw [walk_single ht'.2]
    by_cases htu : t ≤ u
    · have ht₁ : s t ∈ Icc 0 ([a].length:ℝ) := ⟨by rw [es]; exact div_nonneg ht'.1 hu.1.le,
        by simpa [hs] using s.monotone htu⟩
      rw [e₁ _ htu,walk_append_left _ _ _ ht₁,walk_single (by simpa using ht₁.2),
        List.headD_cons,es]
      conv_rhs => enter [1, 1]; rw [← lineMap_apply_zero (k := ℝ) a b]
      rw [← apply_lineMap]
      congr 1
      rw [lineMap_apply_ring]
      field_simp [hu.1.ne']
      ring
    · have hnon : 0 ≤ t-u := by linarith
      have ht₂ : r (t-u) ≤ 1 := hr ▸ r.monotone (sub_le_sub_right ht'.2 u)
      rw [show e t = 1 + r (t-u) by simpa [hs] using e₂ (t-u) hnon]
      rw [show (1:ℝ) = ([a].length:ℝ) by simp,walk_append_right _ _ _ (by rw [er]; exact div_nonneg hnon (sub_nonneg.mpr hu.2.le)),
        walk_single ht₂,er]
      conv_rhs => enter [1, 2]; rw [← lineMap_apply_one (k := ℝ) a b]
      rw [← apply_lineMap]
      congr 1
      rw [lineMap_apply_ring]
      field_simp [(sub_pos.mpr hu.2).ne']
      ring

theorem mapWalk_exists (f : R3 ≃ₜ R3) (hf : FinitePL f) (v : List R3) (b : R3) :
    ∃ w, v.length ≤ w.length ∧ WalkMap f v b w := by
  have edge : ∀ a b : R3, ∃ w : List R3, 1 ≤ w.length ∧ WalkMap f [a] b w := by
    apply finitePL_segment_induction f hf
    · intro a b A hA
      exact ⟨[f a],by simp,.affineEdge hA⟩
    · intro a b p hp hl hr
      obtain ⟨l,hl,kl⟩ := hl
      obtain ⟨r,hr,kr⟩ := hr
      exact ⟨l++r,by simp only [List.length_append]; omega,
        (subdivideEdge hp).comp (kl.append (v' := [p]) kr)⟩
  induction v with
  | nil => exact ⟨[],le_rfl,OrderIso.refl _,rfl,rfl,fun _ _ => rfl⟩
  | cons a v ih =>
    obtain ⟨w,hw,kw⟩ := ih
    obtain ⟨l,hl,kl⟩ := edge a (v.headD b)
    exact ⟨l++w,by simp only [List.length_append,List.length_cons]; omega, kl.append (v' := v) kw⟩

end
end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
