-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, OrbitExcision.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow

/-! Computing a single marked filtration step in a common open chart of
the physical sublevel and the pointed index. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.OrbitExcision

open Set Topology MorseFiltration CellHomology
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open StoppedFlow

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure Same (U A : Set X) (V B : Set Y) (n : ℕ) : Prop where
  exactness : ExactPair U A n ↔ ExactPair V B n
  rank : RankPair U A n ↔ RankPair V B n

theorem Same.trans {U A : Set X} {V B : Set Y} {W C : Set Z} {n : ℕ}
    (h : Same U A V B n) (h' : Same V B W C n) : Same U A W C n :=
  ⟨h.exactness.trans h'.exactness,h.rank.trans h'.rank⟩

theorem Same.symm {U A : Set X} {V B : Set Y} {n : ℕ} (h : Same U A V B n) : Same V B U A n :=
  ⟨h.exactness.symm,h.rank.symm⟩

theorem restrict (j : C(Y,X)) (hj : IsOpenEmbedding j) (U K : Set X) (closed : IsClosed K)
    (cover : U ∩ K ⊆ range j) (n : ℕ) :
    Same U (U \ K) (j ⁻¹' U) (j ⁻¹' U \ j ⁻¹' K) (n+1) := by
  let f : C(j ⁻¹' U,U) := ⟨U.restrictPreimage j,(hj.restrictPreimage U).continuous⟩
  let A := (Subtype.val : U → X) ⁻¹' (U \ K)
  have hA : A = (Subtype.val : U → X) ⁻¹' Kᶜ := by
    ext x; exact ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩
  have ha : IsOpen A := by rw [hA]; exact closed.isOpen_compl.preimage continuous_subtype_val
  have hf : ∀ x : U, x ∈ range f ∨ x ∈ A := by
    intro x
    by_cases h : x.val ∈ K
    · obtain ⟨y,hy⟩ := cover ⟨x.property,h⟩
      exact Or.inl ⟨⟨y,show j y ∈ U from hy.symm ▸ x.property⟩,Subtype.ext hy⟩
    · exact Or.inr ⟨x.property,h⟩
  have he := exactMod_excision f (hj.restrictPreimage U) ha (Subset.rfl : A ⊆ A) hf n
  have hr := rank_excision f (hj.restrictPreimage U) ha (Subset.rfl : A ⊆ A) hf n
  let V := j ⁻¹' U
  let B := V \ j ⁻¹' K
  change ExactMod A n ↔ ExactMod ((Subtype.val : V → Y) ⁻¹' B) n at he
  change RankMod A n ↔ RankMod ((Subtype.val : V → Y) ⁻¹' B) n at hr
  exact ⟨(exactPair_iff (U := U) (A := U \ K) n).trans (he.trans (exactPair_iff (U := V) (A := B) n).symm),
    (rank_subtype (U := U) (A := U \ K) n).trans (hr.trans (rank_subtype (U := V) (A := B) n).symm)⟩

/-- The other critical orbits sharing this action may already have been
removed. A closed set disjoint from the orbit has no effect on this step. -/
theorem remove_others (U K R : Set X) (hK : IsClosed K) (hR : IsClosed R) (hd : Disjoint K R) (n : ℕ) :
    Same (U \ R) ((U \ R) \ K) U (U \ K) (n+1) := by
  let j : C(↥(Rᶜ : Set X),X) := ⟨Subtype.val,continuous_subtype_val⟩
  have hj := hR.isOpen_compl.isOpenEmbedding_subtypeVal
  have cov : U ∩ K ⊆ range j := fun x hx => ⟨⟨x,Set.disjoint_left.mp hd hx.2⟩,rfl⟩
  have h₁ := restrict j hj (U \ R) K hK (fun _ h => cov ⟨h.1.1,h.2⟩) n
  have h₂ := restrict j hj U K hK cov n
  have eqn : j ⁻¹' (U \ R) = j ⁻¹' U := by ext x; exact ⟨And.left,fun h => ⟨h,x.property⟩⟩
  rw [eqn] at h₁
  exact h₁.trans h₂.symm

variable (S : CappedSystem X) (p : Parameter)

abbrev region := IndexChart.region (S.flow p) S.block S.T
abbrev chart := IndexChart.chart (S.flow p) S.block S.T S.time_nonneg

def image (K : Set X) : Set (S.Space p) := chart S p '' ((Subtype.val : region S p → X) ⁻¹' K)

theorem image_compact {K : Set X} (hc : IsCompact K) (hK : K ⊆ region S p) : IsCompact (image S p K) :=
by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let f (x : K) := chart S p ⟨x.val,hK x.property⟩
  have hf : Continuous f := (chart S p).continuous.comp (continuous_subtype_val.subtype_mk _)
  have eqn : image S p K = range f := by
    ext v
    exact ⟨fun ⟨x,hx,he⟩ => ⟨⟨x.val,hx⟩,he⟩,fun ⟨x,he⟩ => ⟨⟨x.val,hK x.property⟩,x.property,he⟩⟩
  rw [eqn]
  exact isCompact_range hf

theorem chart_pair [T2Space X] (c : ℝ) {K : Set X} (compact : IsCompact K) (inside : K ⊆ region S p)
    (n : ℕ) : Same (level S p c) (level S p c \ image S p K)
      {x | S.action p x ≤ c} ({x | S.action p x ≤ c} \ K) (n+1) := by
  let : T2Space (S.Space p) := IndexTopology.indexHausdorff S p
  let j : C(region S p,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have hj := (IndexChart.region_open (S.flow p) S.block S.T).isOpenEmbedding_subtypeVal
  have i := IndexChart.chart_isOpenEmbedding (S.flow p) S.block S.T S.time_nonneg
  have h₁ := restrict (chart S p) i (level S p c) (image S p K) (image_compact S p compact inside).isClosed
    (fun _ h => image_subset_range _ _ h.2) n
  have h₂ := restrict j hj {x | S.action p x ≤ c} K compact.isClosed (fun x h => ⟨⟨x,inside h.2⟩,rfl⟩) n
  have hl : chart S p ⁻¹' level S p c = j ⁻¹' {x | S.action p x ≤ c} := by
    ext x
    have ha := IndexChart.chart_action (S.flow p) S.block S.T S.time_nonneg (S.action p) x
    have he := IndexChart.chart_live (S.flow p) S.block S.T S.time_nonneg x
    change (_ → action _ _ _ (S.action p) _ ≤ c) ↔ S.action p x.val ≤ c
    rw [ha]
    exact ⟨fun h => h he,fun h _ => h⟩
  have hm : chart S p ⁻¹' image S p K = j ⁻¹' K := i.injective.preimage_image _
  rw [hl,hm] at h₁
  exact h₁.trans h₂.symm

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.OrbitExcision
