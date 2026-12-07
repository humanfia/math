-- Adapted from: here:o060
import Submission.Lib.IsolatedRampIndex.IndexMaps

/-! # Capped segments with a varying intermediate parameter -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation

open Set Topology ExitQuotient

variable {X A P : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace P]
  {φ : A → Flow ℝ X} {N : Set X} {T L : ℝ}

/-- A continuous choice of capped continuation between every pair of parameters.
Only the physical trajectories must depend continuously on both parameters.
The exit quotient for the intermediate flow is allowed to change. -/
structure Segments (φ : A → Flow ℝ X) (N : Set X) (T L : ℝ) where
  leg : ∀ p q, Segment Unit (φ p) (φ q) N T
  length_eq : ∀ p q, (leg p q).length () = L
  continuous : Continuous (fun z : (A × A) × (ℝ × X) => (leg z.1.1 z.1.2).path () z.2.1 z.2.2)
  diagonal : ∀ p t x, (leg p p).path () t x = φ p t x

namespace Segments

variable (C : Segments φ N T L) (hT : 0 ≤ T) (hL : T ≤ L)
variable (p r : A) (m : C(P,A))

private def joinedPath (k : P) (t : ℝ) (x : X) : X :=
  if t ≤ L then (C.leg p (m k)).path () t x
  else (C.leg (m k) r).path () (t-L) ((C.leg p (m k)).path () L x)

private theorem first_path (k : P) (t : ℝ) (x : X) (ht : t ≤ L+T) :
    C.joinedPath p r m k t x = (C.leg p (m k)).path () t x := by
  by_cases h : t ≤ L
  · simp [joinedPath,h]
  · simp only [joinedPath, h, ↓reduceIte]
    have hs : t-L ∈ Icc (-T) T := ⟨by linarith,by linarith⟩
    rw [(C.leg (m k) r).start _ _ _ hs]
    have he := (C.leg p (m k)).finish () _ x hs
    rwa [C.length_eq,add_sub_cancel,eq_comm] at he

private theorem last_path (k : P) (t : ℝ) (x : X) (ht : L-T ≤ t) :
    C.joinedPath p r m k t x =
      (C.leg (m k) r).path () (t-L) ((C.leg p (m k)).path () L x) := by
  by_cases h : t ≤ L
  · simp only [joinedPath, h, ↓reduceIte]
    have hs : t-L ∈ Icc (-T) T := ⟨by linarith,by linarith⟩
    rw [(C.leg (m k) r).start _ _ _ hs]
    have he := (C.leg p (m k)).finish () _ x hs
    rwa [C.length_eq,add_sub_cancel] at he
  · simp [joinedPath,h]

include hT in
private theorem joined_continuous :
    Continuous (fun z : ℝ × (P × X) => C.joinedPath p r m z.2.1 z.1 z.2.2) := by
  apply Continuous.if_le (f := fun z : ℝ × (P × X) => z.1) (g := fun _ => L)
  · exact C.continuous.comp (f := fun z : ℝ × (P × X) => ((p,m z.2.1),z.1,z.2.2)) (by fun_prop)
  · have hfirst := C.continuous.comp (f := fun z : ℝ × (P × X) => ((p,m z.2.1),L,z.2.2)) (by fun_prop)
    exact C.continuous.comp (((m.continuous.comp continuous_snd.fst).prodMk continuous_const).prodMk
      ((continuous_fst.sub continuous_const).prodMk hfirst))
  · exact continuous_fst
  · exact continuous_const
  · intro z he
    change z.1 = L at he
    have hzero := (C.leg (m z.2.1) r).start () 0 ((C.leg p (m z.2.1)).path () L z.2.2)
      (show (0:ℝ) ∈ Icc (-T) T from ⟨by linarith,hT⟩)
    simp [he,hzero]

/-- Join two capped legs while sliding their middle parameter. Long autonomous
collars identify the two flows on an overlap of length 2T at the join.
Any isolation window crossing this join is a window of one of the two legs. -/
def join : Segment P (φ p) (φ r) N T where
  length := ContinuousMap.const _ (L+L)
  nonneg _ := by change 0 ≤ L+L; linarith
  path := C.joinedPath p r m
  continuous := C.joined_continuous hT p r m
  start k t x ht := by
    rw [C.first_path p r m k t x (by linarith [ht.2])]
    exact (C.leg p (m k)).start () t x ht
  finish k t x ht := by
    change C.joinedPath p r m k (L+L+t) x = φ r t (C.joinedPath p r m k (L+L) x)
    rw [C.last_path p r m k (L+L+t) x (by linarith [ht.1]),
      C.last_path p r m k (L+L) x (by linarith)]
    rw [show L+L+t-L = L+t by ring,add_sub_cancel_left]
    have he := (C.leg (m k) r).finish () t ((C.leg p (m k)).path () L x) ht
    simpa [C.length_eq] using he
  interior_of_window k t x ht hseg := by
    change t ∈ Icc 0 (L+L) at ht
    by_cases h : t ≤ L
    · rw [C.first_path p r m k t x (by linarith)]
      apply (C.leg p (m k)).interior_of_window () t x ⟨ht.1, by rwa [C.length_eq]⟩
      intro s hs
      exact (C.first_path p r m k s x (by linarith [hs.2])) ▸ hseg s hs
    · rw [C.last_path p r m k t x (by linarith)]
      apply (C.leg (m k) r).interior_of_window () (t-L) _ ⟨by linarith, by rw [C.length_eq]; linarith [ht.2]⟩
      intro s hs
      have hstay := hseg (L+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
      rw [C.last_path p r m k (L+s) x (by linarith [hs.1]),add_sub_cancel_left] at hstay
      exact hstay

variable (hN : IsClosed N)

def map (p q : A) := (C.leg p q).mapAt hT hN ()

theorem join_map [LocallyCompactSpace P] (k : P) :
    (C.join hT hL p r m).mapAt hT hN k = (C.map hT hN (m k) r).comp (C.map hT hN p (m k)) := by
  apply Segment.mapAt_glue
  · simp [join,C.length_eq]
  · intro x t ht
    exact C.first_path p r m k t x (by rw [C.length_eq] at ht; linarith [ht.2])
  · intro x t ht
    rw [C.length_eq]
    change C.joinedPath p r m k (L+t) x = _
    simpa only [add_sub_cancel_left] using C.last_path p r m k (L+t) x (by linarith [ht.1])

include C in
theorem isolates_midpoint (p : A) (x : X) (hx : x ∈ staying (φ p) N (Icc (-T) T)) :
    x ∈ interior N := by
  have h := (C.leg p p).interior_of_window () 0 x ⟨le_rfl,(C.leg p p).nonneg ()⟩ (by
    intro s hs
    rw [C.diagonal]
    exact hx s (by simpa using hs))
  simpa [C.diagonal] using h

end Segments
end Submission.Lib.IsolatedRampIndex.FiniteIsolation
