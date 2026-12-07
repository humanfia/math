-- Adapted from this LOT tree, o074/x0186 at 7b8c284, RampCoreBounds.lean.
-- Adapted from this LOT tree, o070 at 343d6cf, RampCoreBounds.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, RampCoreBounds.lean.
import Submission.Lib.FiniteMorseApproximation.Family

/-! Bounds during the active unit interval of a ramp with long collars. -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.RampCoreBounds

open Set Submission.Lib.IsolatedRampIndex.FiniteIsolation

variable {P X : Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace X] [T2Space X]
  {φ : P → Flow ℝ X} (U : RampFamily φ 1) {N : Set X}

/-- An open test true on every entire trajectory throughout the unit ramp already
holds on every sufficiently long surviving segment. A single collar works for
every pair of endpoint parameters and every time in the active interval. -/
theorem collar_test (hN : IsCompact N) (G : Set (((P × P) × unitInterval) × X)) (openG : IsOpen G)
    (entire : ∀ i j (t : unitInterval) x,
      (∀ s, (U.ramp i j).evolve () t s x ∈ N) → (((i,j),t),x) ∈ G) :
    ∃ T ≥ (0:ℝ), ∀ i j (t : unitInterval) x,
      (∀ s ∈ Icc (-T) (1+T), (U.ramp i j).evolve () t s x ∈ N) → (((i,j),t),x) ∈ G := by
  classical
  let B := (univ ×ˢ N) \ G
  have compact : IsCompact B := (isCompact_univ.prod hN).diff openG
  let esc (s : ℝ) := {z : ((P × P) × unitInterval) × X |
    (U.ramp z.1.1.1 z.1.1.2).evolve () z.1.2 s z.2 ∉ N}
  have isOpenEsc (s : ℝ) : IsOpen (esc s) := by
    apply hN.isClosed.isOpen_compl.preimage
    exact U.continuous.comp (f := fun z : ((P × P) × unitInterval) × X =>
      (z.1.1,((z.1.2:ℝ),s),z.2)) (by fun_prop)
  have cover : B ⊆ ⋃ s, esc s := by
    rintro ⟨⟨⟨i,j⟩,t⟩,x⟩ hx
    by_contra fail
    apply hx.2 (entire i j t x ?_)
    intro s
    by_contra hs
    exact fail (mem_iUnion.mpr ⟨s,hs⟩)
  obtain ⟨times,htimes⟩ := compact.elim_finite_subcover esc isOpenEsc cover
  let T := ∑ s ∈ times, |s|
  have hT : 0 ≤ T := Finset.sum_nonneg fun s _ => abs_nonneg s
  refine ⟨T,hT,?_⟩
  intro i j t x inside
  by_contra bad
  have ht : (t:ℝ) ∈ Icc (-T) (1+T) := ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  have hx : x ∈ N := (U.ramp i j).refl () t x ▸ inside t ht
  obtain ⟨s,hs⟩ := mem_iUnion.mp (htimes (show (((i,j),t),x) ∈ B from ⟨⟨trivial,hx⟩,bad⟩))
  obtain ⟨mem,hout⟩ := mem_iUnion.mp hs
  have hle : |s| ≤ T := Finset.single_le_sum (f := fun t : ℝ => |t|) (fun t _ => abs_nonneg t) mem
  apply hout
  exact inside s ⟨by linarith [neg_abs_le s],by linarith [le_abs_self s]⟩

/-- It suffices to prove a strict core estimate for entire paths at zero
parameter separation. Uniformly nearby parameter pairs on long finite
segments then satisfy the same open test. -/
theorem near_collar_test (hN : IsCompact N) (gap : P × P → ℝ) (hg : Continuous gap)
    (G : Set (((P × P) × unitInterval) × X)) (hG : IsOpen G)
    (entire : ∀ i j (t : unitInterval) x, gap (i,j) ≤ 0 →
      (∀ s, (U.ramp i j).evolve () t s x ∈ N) → (((i,j),t),x) ∈ G) :
    ∃ κ > (0:ℝ), ∃ T ≥ (0:ℝ), ∀ i j (t : unitInterval) x, gap (i,j) < κ →
      (∀ s ∈ Icc (-T) (1+T), (U.ramp i j).evolve () t s x ∈ N) → (((i,j),t),x) ∈ G := by
  classical
  let Z := ((P × P) × unitInterval) × X
  let d (z : Z) := gap z.1.1
  have cd : Continuous d := hg.comp (continuous_fst.comp continuous_fst)
  let ev (s : ℝ) (z : Z) := (U.ramp z.1.1.1 z.1.1.2).evolve () z.1.2 s z.2
  have ce (s : ℝ) : Continuous (ev s) := U.continuous.comp
    (f := fun z : Z => (z.1.1,((z.1.2:ℝ),s),z.2)) (by fun_prop)
  let bad : Set Z := ((univ ×ˢ N) ∩ ⋂ s, ev s ⁻¹' N) \ G
  have cb : IsCompact bad :=
    ((isCompact_univ.prod hN).inter_right (isClosed_iInter fun s => hN.isClosed.preimage (ce s))).diff hG
  have positive (z : Z) (hz : z ∈ bad) : 0 < d z := by
    by_contra! small
    exact hz.2 (entire _ _ _ _ small (fun s => mem_iInter.mp hz.1.2 s))
  have sep : ∃ κ > (0:ℝ), ∀ z ∈ bad, κ < d z := by
    by_cases ne : bad.Nonempty
    · obtain ⟨z,hz,minimal⟩ := cb.exists_isMinOn ne cd.continuousOn
      exact ⟨d z/2,half_pos (positive z hz),fun y hy => (half_lt_self (positive z hz)).trans_le (minimal hy)⟩
    · exact ⟨1,zero_lt_one,fun z hz => (ne ⟨z,hz⟩).elim⟩
  obtain ⟨κ,hκ,sep⟩ := sep
  obtain ⟨T,hT,test⟩ := collar_test U hN (G ∪ {z | κ < d z}) (hG.union (isOpen_lt continuous_const cd)) (by
    intro i j t x inc
    by_cases good : (((i,j),t),x) ∈ G
    · exact Or.inl good
    · apply Or.inr (sep _ ?_)
      have hx : x ∈ N := (U.ramp i j).refl () t x ▸ inc t
      exact ⟨⟨⟨trivial,hx⟩,mem_iInter.mpr inc⟩,good⟩)
  exact ⟨κ,hκ,T,hT,fun i j t x close inc => (test i j t x inc).resolve_right (not_lt.mpr close.le)⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.RampCoreBounds
