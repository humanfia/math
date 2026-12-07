-- Adapted from: here:o060
import Submission.Lib.IsolatedRampIndex.ExitQuotient
import Submission.Lib.IsolatedRampIndex.FiniteIsolation

/-! # Continuation maps from capped flow segments

A capped segment follows its source flow on the initial time window and its
target flow on the terminal window. A state surviving the segment with a live
target has a full past and future window everywhere in between. Isolation
therefore puts the segment in the interior. This gives continuity at the
exit for entire families, including a homotopy of profiles.
-/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation

open Set Topology ExitQuotient

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
variable {φ ψ : Flow ℝ X} {N : Set X} {T : ℝ}

/-- Time is measured from the start of the capped segment. The symmetric
window at either end may extend past the segment. -/
structure Segment (P : Type*) [TopologicalSpace P] (φ ψ : Flow ℝ X) (N : Set X) (T : ℝ) where
  length : C(P,ℝ)
  nonneg : ∀ p, 0 ≤ length p
  path : P → ℝ → X → X
  continuous : Continuous (fun z : ℝ × (P × X) => path z.2.1 z.1 z.2.2)
  start : ∀ p t x, t ∈ Icc (-T) T → path p t x = φ t x
  finish : ∀ p t x, t ∈ Icc (-T) T → path p (length p+t) x = ψ t (path p (length p) x)
  interior_of_window : ∀ p t x, t ∈ Icc 0 (length p) →
    (∀ s ∈ Icc (t-T) (t+T), path p s x ∈ N) → path p t x ∈ interior N

abbrev PointedIndex (φ : Flow ℝ X) (N : Set X) (T : ℝ) := Space (exit φ N T)

namespace Segment

variable (S : Segment P φ ψ N T)

def survives (W : Set X) : Set (P × carrier φ N T) :=
  {z | ∀ t ∈ Icc 0 (S.length z.1), S.path z.1 t z.2.val ∈ W}

private theorem unit_times {L : ℝ} (hL : 0 ≤ L) (c : ℝ → Prop) :
    (∀ t ∈ Icc 0 L, c t) ↔ ∀ s ∈ Icc (0:ℝ) 1, c (s * L) := by
  constructor
  · intro h s hs
    exact h _ ⟨mul_nonneg hs.1 hL, by simpa using mul_le_mul_of_nonneg_right hs.2 hL⟩
  · intro h t ht
    rcases eq_or_lt_of_le hL with he | hp
    · have ht' := le_antisymm ht.2 (he ▸ ht.1)
      simpa [← he,ht'] using h 0 (by norm_num)
    · have hh := h (t/L) ⟨div_nonneg ht.1 hL,(div_le_one hp).mpr ht.2⟩
      simpa [hp.ne'] using hh

private def rescaled (s : ℝ) (z : P × carrier φ N T) : X :=
  S.path z.1 (s * S.length z.1) z.2.val

private theorem rescaled_continuous : Continuous (Function.uncurry S.rescaled) := by
  apply S.continuous.comp
    (f := fun z : ℝ × (P × carrier φ N T) => (z.1*S.length z.2.1,z.2.1,z.2.2.val))
  fun_prop

private theorem survives_eq (W : Set X) :
    S.survives W = staying S.rescaled W (Icc 0 1) :=
  Set.ext fun z => unit_times (S.nonneg z.1) _

theorem survives_closed {W : Set X} (h : IsClosed W) : IsClosed (S.survives W) := by
  rw [survives_eq]
  exact staying_closed h _ fun t _ => S.rescaled_continuous.comp (continuous_const.prodMk continuous_id)

theorem survives_open {W : Set X} (h : IsOpen W) : IsOpen (S.survives W) := by
  rw [survives_eq]
  exact staying_open h isCompact_Icc S.rescaled_continuous

variable (hT : 0 ≤ T)
include hT

private theorem past_segment {p : P} {x : carrier φ N T} (hz : (p,x) ∈ S.survives N)
    (s : ℝ) (hs : s ∈ Icc (-T) (S.length p)) : S.path p s x.val ∈ N := by
  by_cases h : s ≤ 0
  · rw [S.start _ _ _ ⟨hs.1, h.trans hT⟩]
    exact x.property s ⟨hs.1,h⟩
  · exact hz s ⟨le_of_not_ge h,hs.2⟩

def endpoint (z : S.survives N) : carrier ψ N T := by
  rcases z with ⟨⟨p,x⟩,hz⟩
  refine ⟨S.path p (S.length p) x.val, ?_⟩
  intro t ht
  rw [← S.finish p t x.val ⟨ht.1,ht.2.trans hT⟩]
  apply S.past_segment hT hz
  constructor <;> linarith [ht.1,ht.2,S.nonneg p]

def endpointMap : C(S.survives N, carrier ψ N T) := by
  refine ⟨S.endpoint hT, Continuous.subtype_mk ?_ _⟩
  have H := S.continuous.comp
    (f := fun z : S.survives N => (S.length z.val.1,z.val.1,z.val.2.val)) (by fun_prop)
  exact H

/-- With a live target the initial past and the terminal future concatenate
with the segment, providing the isolation window at every intermediate time. -/
theorem interior_segment {z : S.survives N} (hend : S.endpoint hT z ∉ exit ψ N T) :
    z.val ∈ S.survives (interior N) := by
  rcases z with ⟨⟨p,x⟩,hz⟩
  have future : ∀ s ∈ Icc 0 T, ψ s (S.path p (S.length p) x.val) ∈ interior N :=
    Classical.not_not.mp hend
  intro t ht
  apply S.interior_of_window p t x.val ht
  intro s hs
  by_cases h : s ≤ S.length p
  · exact S.past_segment hT hz s ⟨by linarith [ht.1,hs.1],h⟩
  · have hst : s-S.length p ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2,hs.2]⟩
    have hh := S.finish p (s-S.length p) x.val ⟨by linarith [hst.1],hst.2⟩
    rw [show S.length p + (s-S.length p) = s by ring] at hh
    exact hh ▸ interior_subset (future _ hst)

theorem source_live {z : S.survives N} (hend : S.endpoint hT z ∉ exit ψ N T) :
    z.val.2 ∉ exit φ N T := by
  rcases z with ⟨⟨p,x⟩,hz⟩
  apply not_not.mpr
  intro t ht
  rw [← S.start p t x.val ⟨by linarith [ht.1],ht.2⟩]
  by_cases h : t ≤ S.length p
  · exact S.interior_segment hT (z := ⟨(p,x),hz⟩) hend t ⟨ht.1,h⟩
  · have hst : t-S.length p ∈ Icc 0 T := ⟨by linarith, by linarith [S.nonneg p,ht.2]⟩
    have hh := S.finish p (t-S.length p) x.val ⟨by linarith [hst.1],hst.2⟩
    rw [show S.length p + (t-S.length p) = t by ring] at hh
    rw [hh]
    exact (Classical.not_not.mp hend : ∀ s ∈ Icc 0 T,
      ψ s (S.path p (S.length p) x.val) ∈ interior N) _ hst

theorem frontier_exit (z : S.survives N) (hz : z.val ∉ interior (S.survives N)) :
    S.endpoint hT z ∈ exit ψ N T := by
  by_contra h
  have incl : S.survives (interior N) ⊆ S.survives N := fun _ hu t ht => interior_subset (hu t ht)
  exact hz (interior_maximal incl (S.survives_open isOpen_interior) (S.interior_segment hT h))

variable (hN : IsClosed N)

private def raw : C(P × carrier φ N T, PointedIndex ψ N T) :=
  stopped (S.survives_closed hN) (exit ψ N T) (S.endpointMap hT) (S.frontier_exit hT)

private theorem raw_exit (p : P) (x : carrier φ N T) (hx : x ∈ exit φ N T) :
    S.raw hT hN (p,x) = point _ := by
  by_cases h : (p,x) ∈ S.survives N
  · refine (stopped_mem (S.survives_closed hN) _ (S.endpointMap hT) (S.frontier_exit hT) h).trans ?_
    apply include_of_exit
    exact Classical.byContradiction fun hl => S.source_live hT (z := ⟨(p,x),h⟩) hl hx
  · exact stopped_out (S.survives_closed hN) _ (S.endpointMap hT) (S.frontier_exit hT) h

/-- A family of capped continuations as a single continuous map. -/
def timeMap [LocallyCompactSpace P] : C(P × PointedIndex φ N T, PointedIndex ψ N T) :=
  family _ (point _) (S.raw hT hN) (S.raw_exit hT hN)

theorem timeMap_point [LocallyCompactSpace P] (p : P) :
    S.timeMap hT hN (p,point _) = point _ := rfl

theorem timeMap_mem [LocallyCompactSpace P] {p : P} {x : carrier φ N T}
    (h : (p,x) ∈ S.survives N) :
    S.timeMap hT hN (p,includePoint _ x) = includePoint _ (S.endpoint hT ⟨(p,x),h⟩) :=
  stopped_mem (S.survives_closed hN) _ (S.endpointMap hT) (S.frontier_exit hT) h

theorem timeMap_out [LocallyCompactSpace P] {p : P} {x : carrier φ N T}
    (h : (p,x) ∉ S.survives N) : S.timeMap hT hN (p,includePoint _ x) = point _ :=
  stopped_out (S.survives_closed hN) _ (S.endpointMap hT) (S.frontier_exit hT) h

/-- Every noncollapsed continuation is represented by an actual trajectory
entirely inside the block, with its given physical endpoints. -/
theorem track [LocallyCompactSpace P] {p : P} {v : PointedIndex φ N T}
    (h : S.timeMap hT hN (p,v) ≠ point _) :
    ∃ (x : carrier φ N T) (hstay : (p,x) ∈ S.survives N), v = includePoint _ x ∧
      S.timeMap hT hN (p,v) = includePoint _ (S.endpoint hT ⟨(p,x),hstay⟩) ∧
      (p,x) ∈ S.survives (interior N) := by
  have hlive : v ≠ point _ := fun hv => h (hv ▸ S.timeMap_point hT hN p)
  obtain ⟨x,_,rfl⟩ := exists_representative hlive
  have hs : (p,x) ∈ S.survives N := Classical.byContradiction fun hn => h (S.timeMap_out hT hN hn)
  have he := S.timeMap_mem hT hN hs
  exact ⟨x,hs,rfl,he,S.interior_segment hT (fun h' => h (he.trans (include_of_exit h')))⟩

end Segment
end Submission.Lib.IsolatedRampIndex.FiniteIsolation
