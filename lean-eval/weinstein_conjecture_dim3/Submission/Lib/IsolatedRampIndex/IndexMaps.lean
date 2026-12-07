-- Adapted from: here:o060
import Submission.Lib.IsolatedRampIndex.CappedContinuation

/-! # Identity, gluing, and homotopy of pointed flow maps -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation

open Set Topology ExitQuotient

variable {X P Q A : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace A] [LocallyCompactSpace P] [LocallyCompactSpace Q] [LocallyCompactSpace A]
  {φ ψ χ : Flow ℝ X} {N : Set X} {T : ℝ}

namespace Segment

def mapAt (S : Segment P φ ψ N T) (hT : 0 ≤ T) (hN : IsClosed N) (p : P) :
    C(PointedIndex φ N T, PointedIndex ψ N T) :=
  (S.timeMap hT hN).comp ((ContinuousMap.const _ p).prodMk (.id _))

theorem mapAt_point (S : Segment P φ ψ N T) (hT : 0 ≤ T) (hN : IsClosed N) (p : P) :
    S.mapAt hT hN p (point _) = point _ := rfl

/-- The quotient map depends only on the trajectory throughout the segment. -/
theorem mapAt_congr (S : Segment P φ ψ N T) (U : Segment Q φ ψ N T) (hT : 0 ≤ T)
    (hN : IsClosed N) (p : P) (q : Q) (hL : S.length p = U.length q)
    (he : ∀ x t, t ∈ Icc 0 (S.length p) → S.path p t x = U.path q t x) :
    S.mapAt hT hN p = U.mapAt hT hN q := by
  ext v
  by_cases h : v = point _
  · rw [h]; rfl
  obtain ⟨x,_,rfl⟩ := exists_representative h
  change S.timeMap hT hN (p,includePoint _ x) = U.timeMap hT hN (q,includePoint _ x)
  have eqn : (p,x) ∈ S.survives N ↔ (q,x) ∈ U.survives N := by
    constructor
    · intro hs t ht
      rw [← hL] at ht
      rw [← he x t ht]
      exact hs t ht
    · intro hs t ht
      rw [he x t ht]
      exact hs t (hL ▸ ht)
  by_cases hs : (p,x) ∈ S.survives N
  · rw [S.timeMap_mem _ _ hs, U.timeMap_mem _ _ (eqn.mp hs)]
    apply congrArg (includePoint _)
    apply Subtype.ext
    exact (he x (S.length p) ⟨S.nonneg p,le_rfl⟩).trans (congrArg (fun t => U.path q t x) hL)
  · rw [S.timeMap_out _ _ hs, U.timeMap_out _ _ (fun h => hs (eqn.mpr h))]

/-- Splitting an orbit segment at an autonomous join composes its pointed
time maps. A first leg which exits cannot later re-enter as a live output. -/
theorem mapAt_glue (S : Segment P φ ψ N T) (U : Segment Q ψ χ N T) (V : Segment A φ χ N T)
    (hT : 0 ≤ T) (hN : IsClosed N) (p : P) (q : Q) (a : A)
    (hL : V.length a = S.length p + U.length q)
    (hleft : ∀ x t, t ∈ Icc 0 (S.length p) → V.path a t x = S.path p t x)
    (hright : ∀ x t, t ∈ Icc 0 (U.length q) →
      V.path a (S.length p+t) x = U.path q t (S.path p (S.length p) x)) :
    V.mapAt hT hN a = (U.mapAt hT hN q).comp (S.mapAt hT hN p) := by
  ext v
  by_cases he : v = point _
  · rw [he]; rfl
  obtain ⟨x,_,rfl⟩ := exists_representative he
  change V.timeMap hT hN (a,includePoint _ x) = U.timeMap hT hN (q, S.timeMap hT hN (p,includePoint _ x))
  have first (hv : (a,x) ∈ V.survives N) : (p,x) ∈ S.survives N := by
    intro t ht
    rw [← hleft x t ht]
    exact hv t ⟨ht.1,by linarith [ht.2,U.nonneg q]⟩
  by_cases hs : (p,x) ∈ S.survives N
  · let y := S.endpoint hT ⟨(p,x),hs⟩
    rw [S.timeMap_mem _ _ hs]
    have both : (a,x) ∈ V.survives N ↔ (q,y) ∈ U.survives N := by
      constructor
      · intro hv t ht
        change U.path q t (S.path p (S.length p) x) ∈ N
        rw [← hright x t ht]
        exact hv _ ⟨add_nonneg (S.nonneg p) ht.1, by linarith [ht.2]⟩
      · intro hu t ht
        by_cases ht' : t ≤ S.length p
        · rw [hleft x t ⟨ht.1,ht'⟩]
          exact hs t ⟨ht.1,ht'⟩
        · have htq : t - S.length p ∈ Icc 0 (U.length q) := ⟨by linarith,by linarith [ht.2]⟩
          have eqn := hright x (t-S.length p) htq
          rw [add_sub_cancel] at eqn
          rw [eqn]
          exact hu _ htq
    by_cases hv : (a,x) ∈ V.survives N
    · rw [V.timeMap_mem _ _ hv, U.timeMap_mem _ _ (both.mp hv)]
      apply congrArg (includePoint _)
      apply Subtype.ext
      change V.path a (V.length a) x = U.path q (U.length q) (S.path p (S.length p) x)
      rw [hL,hright x _ ⟨U.nonneg q,le_rfl⟩]
    · rw [V.timeMap_out _ _ hv,U.timeMap_out _ _ (fun h => hv (both.mpr h))]
  · rw [S.timeMap_out _ _ hs, U.timeMap_point, V.timeMap_out _ _ (fun h => hs (first h))]

/-- The restriction of a continuous family of stopped maps to the two ends
of an interval supplies a homotopy fixing the exit point. -/
def homotopy (S : Segment unitInterval φ ψ N T) (hT : 0 ≤ T) (hN : IsClosed N) :
    (S.mapAt hT hN 0).Homotopy (S.mapAt hT hN 1) where
  toContinuousMap := S.timeMap hT hN
  map_zero_left := fun _ => rfl
  map_one_left := fun _ => rfl

theorem homotopy_point (S : Segment unitInterval φ ψ N T) (hT : 0 ≤ T) (hN : IsClosed N)
    (t : unitInterval) : S.homotopy hT hN (t,point _) = point _ := rfl

/-- For an autonomous flow every nonnegative duration defines a capped segment. -/
def autonomous (φ : Flow ℝ X) (L : C(P,ℝ)) (hL : ∀ p, 0 ≤ L p)
    (iso : ∀ x, x ∈ staying φ N (Icc (-T) T) → x ∈ interior N) : Segment P φ φ N T where
  length := L
  nonneg := hL
  path := fun _ => φ.toFun
  continuous := φ.continuous continuous_fst continuous_snd.snd
  start := by intros; rfl
  finish := by intro p t x _; rw [add_comm,φ.map_add]
  interior_of_window := by
    intro p t x _ h
    apply iso
    intro s hs
    rw [← φ.map_add]
    exact h _ ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem mapAt_zero_length (S : Segment P φ φ N T) (hT : 0 ≤ T) (hN : IsClosed N)
    (p : P) (hL : S.length p = 0) : S.mapAt hT hN p = ContinuousMap.id _ := by
  ext v
  by_cases he : v = point _
  · rw [he]; rfl
  obtain ⟨x,_,rfl⟩ := exists_representative he
  have hx0 : x.val ∈ N := by simpa using x.property 0 ⟨by linarith,le_rfl⟩
  have hzero : S.path p 0 x.val = x.val := by rw [S.start _ _ _ ⟨by linarith,hT⟩,φ.map_zero_apply]
  have hstay : (p,x) ∈ S.survives N := by
    intro t ht
    obtain rfl : t = 0 := le_antisymm (ht.2.trans hL.le) ht.1
    rwa [hzero]
  refine (S.timeMap_mem hT hN hstay).trans (congrArg (includePoint _) (Subtype.ext ?_))
  exact (congrArg (fun t => S.path p t x.val) hL).trans hzero

end Segment

end Submission.Lib.IsolatedRampIndex.FiniteIsolation
