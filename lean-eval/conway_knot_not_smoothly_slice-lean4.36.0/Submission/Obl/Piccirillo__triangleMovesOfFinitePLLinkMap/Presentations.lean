import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.WalkMaps
import Submission.Lib.PolygonPresentations
import Submission.Lib.RibbonBoundary
import Submission.Lib.ArtinMarkov.Components

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.OrientedPolygonMoves Submission.Lib.OrientedBraidClosure
open Submission.Lib.PolygonMotion Submission.Lib.PolygonPresentations Submission.Lib.PolygonalMoves
open Submission.Lib.RibbonBoundary

noncomputable section

theorem length_pos (P : PLKnot) : (0 : ℝ) < P.vertices.length := by
  exact_mod_cast (show 0 < P.vertices.length by have := P.three_le; omega)

theorem loop_periodic (P : PLKnot) : Periodic (loop P) 1 := by
  intro x
  simpa only [loop,add_mul,one_mul] using (pl_periodic P (x * P.vertices.length))

theorem loop_range (P : PLKnot) : range (loop P) = P.image := by
  rw [image_eq_range_curve]
  exact (OrderIso.mulRight₀ _ (length_pos P)).surjective.range_comp _

theorem image_carries {f : R3 → R3} {P Q : PLKnot} (h : Carries f (loop P) (loop Q)) :
    f '' P.image = Q.image := by
  simpa only [loop_range] using Submission.Lib.ArtinMarkov.image_range_of_carries h

theorem simple_loop (P : PLKnot) : P.IsSimple ↔ InjOn (loop P) (Ico 0 1) := by
  let n := (P.vertices.length:ℝ)
  have hn : 0 < n := length_pos P
  constructor
  · intro h s hs t ht he
    have hmem {u : ℝ} (hu : u ∈ Ico 0 1) : u*n ∈ Ico 0 n :=
      ⟨mul_nonneg hu.1 hn.le,by simpa using mul_lt_mul_of_pos_right hu.2 hn⟩
    exact mul_right_cancel₀ hn.ne' (h _ _ (hmem hs) (hmem ht) he)
  · intro h s t hs ht he
    have hmem {u : ℝ} (hu : u ∈ Ico 0 n) : u/n ∈ Ico 0 1 :=
      ⟨div_nonneg hu.1 hn.le,(div_lt_one hn).2 hu.2⟩
    have he' : loop P (s/n) = loop P (t/n) := by
      change plCurve P.vertices (s/n*n) = plCurve P.vertices (t/n*n)
      simpa [hn.ne'] using he
    exact (div_left_inj₀ hn.ne').mp (h (hmem hs) (hmem ht) he')

theorem carries_cancel {f : R3 → R3} {u v w : ℝ → R3} (h : Carries f u v)
    (k : Carries f u w) : Carries id v w := by
  obtain ⟨s,sp,hs⟩ := h
  obtain ⟨r,rp,hr⟩ := k
  have inv (t : ℝ) : s.symm (t+1) = s.symm t+1 := s.injective (by simp [sp])
  refine ⟨s.symm.trans r,fun t => ?_,fun t => ?_⟩
  · change r (s.symm (t+1)) = _
    rw [inv,rp]
    rfl
  · simpa using (hs (s.symm t)).symm.trans (hr (s.symm t))

theorem carries_simple {P Q : PLKnot} {f : R3 → R3} (hf : Injective f)
    (h : Carries f (loop P) (loop Q)) (hs : P.IsSimple) : Q.IsSimple := by
  obtain ⟨s,sp,he⟩ := h
  have shift := injOn_shift zero_lt_one (loop_periodic P) ((simple_loop P).1 hs) (s.symm 0)
  have mem {u : ℝ} (hu : u ∈ Ico 0 1) : s.symm u ∈ Ico (s.symm 0) (s.symm 0+1) := by
    refine ⟨s.symm.monotone hu.1,s.lt_iff_lt.mp ?_⟩
    simpa [sp] using hu.2
  apply (simple_loop Q).2
  intro u hu v hv huv
  apply s.symm.injective (shift (mem hu) (mem hv) (hf ?_))
  simpa only [he,s.apply_symm_apply] using huv

private theorem periodicClock (s : ℝ ≃o ℝ) (s0 : s 0 = 0) (s1 : s 1 = 1) :
    ∃ r : ℝ ≃o ℝ, (∀ x, r (x+1) = r x+1) ∧ ∀ x, r x = s (Int.fract x)+⌊x⌋ := by
  let F (x : ℝ) := s (Int.fract x) + ⌊x⌋
  have bounds (x : ℝ) := And.intro (s.monotone (Int.fract_nonneg x)) (s.strictMono (Int.fract_lt_one x))
  have sm : StrictMono F := by
    intro x y h
    have hl := Int.floor_mono h.le
    rcases hl.lt_or_eq with hl | hl
    · have hcast : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hl
      dsimp [F]
      linarith [(bounds x).2,(bounds y).1]
    · have hfract : Int.fract x < Int.fract y := by simp only [Int.fract,hl,sub_lt_sub_iff_right,h]
      simpa [F,hl] using add_lt_add_right (s.strictMono hfract) (⌊y⌋ : ℝ)
  have sur : Surjective F := by
    intro y
    let v := s.symm (Int.fract y)
    have hv : 0 ≤ v ∧ v < 1 := ⟨s.le_iff_le.mp (by simp [v,s0]),
      s.lt_iff_lt.mp (by simpa [v,s1] using Int.fract_lt_one y)⟩
    refine ⟨v+⌊y⌋,?_⟩
    simp [F,Int.fract_add_intCast,Int.fract_eq_self.mpr hv,Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr hv,v]
  refine ⟨sm.orderIsoOfSurjective F sur,fun x => ?_,fun _ => rfl⟩
  change F (x+1) = F x+1
  simp [F,Int.fract_add_one,Int.floor_add_one,add_assoc]

theorem WalkMap.closed {f : R3 → R3} {P Q : PLKnot}
    (h : WalkMap f P.vertices (P.vertices.headD 0) Q.vertices) : Carries f (loop P) (loop Q) := by
  have hhead (P : PLKnot) (b : R3) : P.vertices.headD b = P.vertices.headD 0 := by
    cases e : P.vertices with
    | nil => have := P.three_le; simp [e] at this
    | cons _ _ => rfl
  have hh := h.head
  rw [hhead P,hhead Q] at hh
  obtain ⟨s,s0,sn,hs⟩ := h
  let n := (P.vertices.length:ℝ)
  let m := (Q.vertices.length:ℝ)
  have hn : 0 < n := length_pos P
  have hm : 0 < m := length_pos Q
  let e := ((OrderIso.mulRight₀ n hn).trans s).trans (OrderIso.mulRight₀ m hm).symm
  have ec (t : ℝ) : e t = s (t*n)/m := rfl
  have e0 : e 0 = 0 := by simp [ec,s0]
  have e1 : e 1 = 1 := by simp [ec,show s n = m from sn,hm.ne']
  obtain ⟨r,rp,hr⟩ := periodicClock e e0 e1
  refine ⟨r,rp,fun t => ?_⟩
  let u := Int.fract t
  have hu : u ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have ht : u*n ∈ Ico 0 n := ⟨mul_nonneg hu.1 hn.le,by simpa using mul_lt_mul_of_pos_right hu.2 hn⟩
  have ht' : s (u*n) ∈ Ico 0 m := ⟨s0 ▸ s.monotone ht.1,(s.strictMono ht.2).trans_eq sn⟩
  have hw := hs (u*n) (Ico_subset_Icc_self ht)
  rw [hh,walk_eq_plCurve P ht,walk_eq_plCurve Q ht'] at hw
  have addperiod (Q : PLKnot) (x : ℝ) (k : ℤ) : loop Q (x + k) = loop Q x := by
    simpa using (loop_periodic Q).int_mul k x
  have htloop : loop P t = loop P u := by
    simpa only [u,Int.fract_add_floor] using addperiod P u ⌊t⌋
  rw [hr,addperiod,htloop]
  change f (plCurve P.vertices (u*n)) = plCurve Q.vertices (e u*m)
  rwa [ec,div_mul_cancel₀ _ hm.ne']

/-- One presentation of the directed polygon obtained by subdividing all edges
until their images under the given map are affine. -/
theorem mapped_exists (f : R3 ≃ₜ R3) (hf : FinitePL f) (P : PLKnot) :
    ∃ Q : PLKnot, Carries f (loop P) (loop Q) := by
  obtain ⟨v,hv,h⟩ := mapWalk_exists f hf P.vertices (P.vertices.headD 0)
  exact ⟨⟨v,P.three_le.trans hv⟩,h.closed⟩

def mapped (f : R3 ≃ₜ R3) (hf : FinitePL f) (P : PLKnot) := (mapped_exists f hf P).choose

theorem mapped_carries (f : R3 ≃ₜ R3) (hf : FinitePL f) (P : PLKnot) :
    Carries f (loop P) (loop (mapped f hf P)) := (mapped_exists f hf P).choose_spec

theorem carries_cyclic (P : PLKnot) (k : ℕ) : Carries id (loop (cyclic P k)) (loop P) := by
  apply carries_translate (k / (P.vertices.length:ℝ))
  intro t
  simp only [loop,show (cyclic P k).vertices.length = P.vertices.length from List.length_rotate ..,
    curve_cyclic,add_mul,div_mul_cancel₀ _ (length_pos P).ne']

end
end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
