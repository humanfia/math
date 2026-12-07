-- Adapted from: here:o060
import Mathlib

/-! # Finite escape times in a common isolating neighborhood -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation

open Set Topology

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- The states whose trajectories stay in N throughout the test set of times. -/
def staying (u : ℝ → X → Y) (N : Set Y) (s : Set ℝ) : Set X :=
  {x | ∀ t ∈ s, u t x ∈ N}

theorem staying_closed {u : ℝ → X → Y} {N : Set Y} (hN : IsClosed N)
    (s : Set ℝ) (hu : ∀ t ∈ s, Continuous (u t)) : IsClosed (staying u N s) := by
  have eqn : staying u N s = ⋂ t ∈ s, u t ⁻¹' N := by ext; simp [staying]
  rw [eqn]
  exact isClosed_biInter fun t ht => hN.preimage (hu t ht)

theorem staying_open {u : ℝ → X → Y} {N : Set Y} (hN : IsOpen N)
    {s : Set ℝ} (hs : IsCompact s) (hu : Continuous (Function.uncurry u)) :
    IsOpen (staying u N s) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨_,V,_,hV,hU,hxV,hp⟩ := generalized_tube_lemma hs (isCompact_singleton (x := x))
    (hN.preimage hu) (fun ⟨t,y⟩ ⟨ht,hy⟩ => by
      obtain rfl : y = x := hy
      exact hx t ht)
  exact ⟨V, fun y hy t ht => @hp (t,y) ⟨hU ht,hy⟩, hV, hxV rfl⟩

/-- A compact family of centered trajectories admits a common finite isolation
time whenever each entire trajectory in the closed block has interior center.
Parameters can include the translate of a continuation profile. -/
theorem uniform_time [CompactSpace P] {N : Set X} (compact : IsCompact N) (closed : IsClosed N)
    (u : P → ℝ → X → X) (hu : ∀ t, Continuous (fun z : P × X => u z.1 t z.2))
    (zero : ∀ p x, u p 0 x = x)
    (isolated : ∀ p x, (∀ t, u p t x ∈ N) → x ∈ interior N) :
    ∃ n : ℕ, ∀ p x, x ∈ staying (u p) N (Icc (-(n:ℝ)) n) → x ∈ interior N := by
  classical
  let B (n : ℕ) : Set (P × X) :=
    staying (fun t z => u z.1 t z.2) N (Icc (-(n:ℝ)) n) ∩ Prod.snd ⁻¹' (interior N)ᶜ
  have hb n : IsClosed (B n) :=
    (staying_closed closed _ fun t _ => hu t).inter (isOpen_interior.isClosed_compl.preimage continuous_snd)
  have hc : IsCompact (B 0) := by
    refine (isCompact_univ.prod compact).of_isClosed_subset (hb 0) (fun z hz => ⟨trivial, ?_⟩)
    simpa [zero] using hz.1 0 (by constructor <;> norm_num)
  have decrease n : B (n+1) ⊆ B n := by
    intro z hz
    refine ⟨fun t ht => hz.1 t (Icc_subset_Icc ?_ ?_ ht), hz.2⟩ <;> push_cast <;> linarith
  by_contra! h
  have nonempty (n : ℕ) : (B n).Nonempty := by
    obtain ⟨p,x,hx,hout⟩ := h n
    exact ⟨(p,x),hx,hout⟩
  obtain ⟨⟨p,x⟩,hall⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B decrease nonempty hc hb
  have hB := mem_iInter.mp hall
  apply (hB 0).2
  apply isolated p x
  intro t
  obtain ⟨n,hn⟩ := exists_nat_ge |t|
  exact (hB n).1 t ⟨by linarith [neg_abs_le t], (le_abs_self t).trans hn⟩

variable (φ : Flow ℝ X) (N : Set X) (T : ℝ)

/-- Past survivors form the carrier. Moving forward inside the block preserves
the past condition. -/
def carrier : Set X := staying φ N (Icc (-T) 0)

/-- The exit includes points touching the boundary of the block during the
next T time units. It is closed in the carrier. -/
def exit : Set (carrier φ N T) :=
  Subtype.val ⁻¹' (staying φ (interior N) (Icc 0 T))ᶜ

theorem carrier_closed (hN : IsClosed N) : IsClosed (carrier φ N T) :=
  staying_closed hN _ fun _ _ => φ.continuous continuous_const continuous_id

theorem carrier_compact (hN : IsClosed N) (hc : IsCompact N) (hT : 0 ≤ T) :
    IsCompact (carrier φ N T) := by
  apply hc.of_isClosed_subset (carrier_closed φ N T hN)
  intro x hx
  simpa using hx 0 ⟨by linarith, le_rfl⟩

theorem exit_closed : IsClosed (exit φ N T) :=
  (staying_open isOpen_interior isCompact_Icc φ.cont').isClosed_compl.preimage continuous_subtype_val

end Submission.Lib.IsolatedRampIndex.FiniteIsolation
