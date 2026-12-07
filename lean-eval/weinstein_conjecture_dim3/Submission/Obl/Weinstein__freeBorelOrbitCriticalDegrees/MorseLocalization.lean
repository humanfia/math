-- From this LOT tree, o064/x0166 at 150d5db, MorseLocalization.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, MorseLocalization.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseFiltration
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.OpenExcision

/-! Deformation and excision at a critical value in a finite action filtration. -/

noncomputable section

namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseFiltration

open Set Topology CellHomology
open scoped Submission.Lib.ModTwoSingularChains.SimplexSet
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports
open Submission.Lib.ModTwoRectangleHomology.BoxShell

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Positive-degree homology of a sublevel pair can be calculated either
in the ambient chains or intrinsically in the upper sublevel. -/
theorem exactPair_iff {U A : Set X} (n : ℕ) :
    ExactPair U A (n+1) ↔ ExactMod ((Subtype.val : U → X) ⁻¹' A) n := by
  let i := subtypeMap U
  constructor
  · intro h z hz
    let c := inducedChain i (n+1) z
    have hc : c ∈ carried U (n+1) := by rw [← range_induced_subtype]; exact ⟨z,rfl⟩
    have hdz : bd X n c ∈ carried A n := by
      rw [show bd X n c = inducedChain i n (bd U n z) from (inducedChain_boundary ..).symm]
      exact (induced_carried_iff i Subtype.val_injective A _).mpr hz
    obtain ⟨_,⟨b,hb,rfl⟩,w,hw,he⟩ := Submodule.mem_sup.mp (h ⟨hc,hdz⟩)
    change b ∈ carried U (n+2) at hb
    rw [← range_induced_subtype] at hb
    obtain ⟨b',rfl⟩ := hb
    refine ⟨b',(induced_carried_iff i Subtype.val_injective A _).mp ?_⟩
    rw [map_sub,inducedChain_boundary]
    change bd X (n+1) (inducedChain i (n+2) b') + w = c at he
    change c - _ ∈ _
    rwa [← he,add_sub_cancel_left]
  · intro h z hz
    obtain ⟨hz₁,hz₂⟩ := hz
    change z ∈ carried U (n+1) at hz₁
    rw [← range_induced_subtype] at hz₁
    obtain ⟨c,rfl⟩ := hz₁
    have hc : bd U n c ∈ carried ((Subtype.val : U → X) ⁻¹' A) n := by
      apply (induced_carried_iff i Subtype.val_injective A _).mp
      rw [inducedChain_boundary]
      exact hz₂
    obtain ⟨b,hb⟩ := h c hc
    have hcar : inducedChain i (n+2) b ∈ carried U (n+2) := by
      rw [← range_induced_subtype]; exact ⟨_,rfl⟩
    have he := (induced_carried_iff i Subtype.val_injective A _).mpr hb
    rw [map_sub,inducedChain_boundary] at he
    exact Submodule.mem_sup.mpr ⟨_,⟨_,hcar,rfl⟩,_,he,add_sub_cancel _ _⟩

/-- A flow need only push the compact support of each chain down in a
finite time. No common time is required near a punctured critical orbit. -/
theorem exact_of_compact_deformation {U A : Set X} {n : ℕ}
    (h : ∀ C ⊆ U, IsCompact C → ∃ f : C(X,X), ∃ H : (ContinuousMap.id X).Homotopy f,
      (∀ t x, x ∈ U → H (t,x) ∈ U) ∧ (∀ t x, x ∈ A → H (t,x) ∈ A) ∧ MapsTo f C A) :
    ExactPair U A (n+1) := by
  intro z hz
  let C := ⋃ σ ∈ z.support, range σ
  have hc : IsCompact C := z.support.finite_toSet.isCompact_biUnion fun σ _ => isCompact_range σ.continuous
  have hcu : C ⊆ U := by
    intro x hx
    obtain ⟨σ,hσ,⟨t,rfl⟩⟩ := mem_iUnion₂.mp hx
    exact hz.1 hσ t
  have hzc : z ∈ carried C (n+1) := fun σ hσ t => mem_iUnion₂.mpr ⟨σ,hσ,t,rfl⟩
  obtain ⟨f,H,hU,hA,hf⟩ := h C hcu hc
  have hb := Submission.Lib.IsolatedRampIndex.Prism.relative_homotopy H hU hA hz
  rw [Submission.Lib.ModTwoRectangleHomology.ReducedChains.induced_id] at hb
  have he : inducedChain f (n+1) z ∈ pairBounds U A (n+1) :=
    (le_sup_right : carried A (n+1) ≤ pairBounds U A (n+1)) (map_carried f hf hzc)
  simpa only [sub_sub_cancel] using (pairBounds U A (n+1)).sub_mem he hb

/-- Replacing the original lower sublevel by the critical sublevel minus
the critical set preserves its homology if the intervening pair contracts
on compact supports. -/
theorem enlarge_lower {A P U : Set X} (ha : A ⊆ P) (hP : P ⊆ U) (k : ℕ)
    (hlo : ExactPair P A k) (hhi : ExactPair P A (k+1)) :
    ExactPair U A (k+1) ↔ ExactPair U P (k+1) := by
  refine ⟨?_,fun h => attach ha hP h hhi⟩
  intro h z hz
  obtain ⟨c,hc,hd⟩ := lift_cycle hP hlo hz
  have hm : pairBounds U A (k+1) ≤ pairBounds U P (k+1) :=
    sup_le_sup_left (Submission.Lib.ModTwoRectangleHomology.ReducedChains.carrier_mono ha _) _
  have he : c-z ∈ pairBounds U P (k+1) :=
    (le_sup_right : Submission.Lib.ModTwoRectangleHomology.ReducedChains.carrier P (k+2) ≤ _) hd
  simpa only [sub_sub_cancel] using (pairBounds U P (k+1)).sub_mem (hm (h hc)) he

/-- Flow a narrow upper band for one fixed time. Surviving endpoints still
above its central level enter any open neighborhood of the stationary set
at that level, provided equality in descent detects those points. -/
theorem narrow_band {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (a : C(X,ℝ)) (f : C(X,X))
    (c : ℝ) (hdescent : ∀ x ∈ K, a (f x) ≤ a x)
    (hequal : ∀ x ∈ K, a x = c → a (f x) = c → f x ∈ U) :
    ∃ ε > 0, ∀ x ∈ K, a x ≤ c+ε → c ≤ a (f x) → f x ∈ U := by
  let B := K ∩ (f ⁻¹' Uᶜ ∩ (a.comp f) ⁻¹' Ici c)
  have hb : IsCompact B := hK.inter_right ((hU.isClosed_compl.preimage f.continuous).inter
    (isClosed_Ici.preimage (a.comp f).continuous))
  by_cases hn : B.Nonempty
  · obtain ⟨x,hx,hm⟩ := hb.exists_isMinOn hn a.continuous.continuousOn
    have hgt : c < a x := by
      by_contra! h
      have he := hdescent x hx.1
      exact hx.2.1 (hequal x hx.1 (by linarith [show c ≤ a (f x) from hx.2.2])
        (by linarith [show c ≤ a (f x) from hx.2.2]))
    refine ⟨(a x-c)/2, by linarith,?_⟩
    intro y hy hi lo
    by_contra h
    have hxy : a x ≤ a y := hm (show y ∈ B from ⟨hy,h,lo⟩)
    linarith
  · exact ⟨1,one_pos,fun y hy _ lo => Classical.byContradiction fun h => hn ⟨y,hy,h,lo⟩⟩

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseFiltration
