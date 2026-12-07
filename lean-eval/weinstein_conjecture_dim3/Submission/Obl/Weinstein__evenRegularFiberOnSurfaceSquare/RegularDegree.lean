import Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.FundamentalClass

/-! # Counting inverse images by mod-two degree -/

namespace Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegree

open Set Filter Function Topology Module
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains Submission.Lib.ModTwoCompactSupports
open scoped Manifold

noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The map is an open embedding on a neighborhood of each preimage of the point. -/
def RegularFiber (f : C(X,Y)) (q : Y) : Prop :=
  ∀ p, f p = q → ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsOpenEmbedding (f.comp (subtypeMap U))

theorem RegularFiber.finite [CompactSpace X] [T1Space Y] {f : C(X,Y)} {q : Y} (h : RegularFiber f q) :
    (f ⁻¹' {q}).Finite := by
  apply (isClosed_singleton.preimage f.continuous).isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨U, ho, hU, he⟩ := h p hp
  refine ⟨U, ho, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg Subtype.val (he.injective (a₁ := ⟨x, hx.1⟩) (a₂ := ⟨p, hU⟩)
      ((show f x = q from hx.2).trans hp.symm))
  · obtain rfl := mem_singleton_iff.mp hx
    exact ⟨hU, hp⟩

/-- Isolate the local summand at a single point of a regular fiber. -/
private theorem fiber_summand [T1Space X] [T1Space Y] {f : C(X,Y)} {q : Y} (h : RegularFiber f q)
    {p : X} (hp : f p = q) {z : Chains X (n+1)} (hz : GeneratesAt p z) :
    ∃ c : Chains X (n+1), z-c ∈ relBoundaries {p} (n+1) ∧ GeneratesAt q (inducedChain f _ c) ∧
      ∀ x : X, f x = q → x ≠ p → c ∈ relBoundaries {x} (n+1) := by
  obtain ⟨U, ho, hu, he⟩ := h p hp
  let i := subtypeMap U
  let v : U := ⟨p, hu⟩
  have hi : IsOpenEmbedding i := ho.isOpenEmbedding_subtypeVal
  have hI : i '' {v} = {p} := image_singleton
  have hC : IsClosed (i '' {v}) := hI ▸ isClosed_singleton
  obtain ⟨w, _, hw⟩ := openEmbedding_excision_surj i hi hC z (hI ▸ hz.1)
  rw [hI] at hw
  refine ⟨inducedChain i _ w, hw, ?_, fun x hx hxp => ?_⟩
  · have gw := (generatesAt_openEmbedding_iff i hi v w).mp (hz.congr hw)
    have fg := (generatesAt_openEmbedding_iff (f.comp i) he v w).mpr gw
    have hq : (f.comp i) v = q := hp
    rw [hq, inducedChain_comp, LinearMap.comp_apply] at fg
    exact fg
  · apply (le_sup_right : carried _ _ ≤ (bd X _).range ⊔ carried _ _)
    apply map_carried i (U := univ) (fun y _ => ?_) (fun _ _ _ => trivial)
    intro hy
    have hxy : i y = x := hy
    have hev : (f.comp i) y = (f.comp i) v := (congrArg f hxy).trans (hx.trans hp.symm)
    exact hxp (hxy.symm.trans (congrArg i (he.injective hev)))

private theorem map_relBoundary_preimage (f : C(X,Y)) (K : Set Y) {c : Chains X n}
    (hc : c ∈ relBoundaries (f ⁻¹' K) n) : inducedChain f n c ∈ relBoundaries K n := by
  obtain ⟨b, hb⟩ := mem_relBoundaries.mp hc
  apply mem_relBoundaries.mpr
  refine ⟨inducedChain f _ b, ?_⟩
  rw [← inducedChain_boundary, ← map_sub]
  exact map_carried f (fun _ h => h) hb

private theorem quotient_sub_iff {V : Type*} [AddCommGroup V] [Module F V] (B : Submodule F V) (a b : V) :
    a-b ∈ B ↔ B.mkQ a = B.mkQ b := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero B).symm

private theorem even_of_bounding_sum {P : Type*} [Fintype P] (q : Y) (c : P → Chains Y (n+1))
    (hc : ∀ p, GeneratesAt q (c p)) (hs : ∑ p, c p ∈ relBoundaries {q} (n+1)) : Even (Fintype.card P) := by
  classical
  cases isEmpty_or_nonempty P with
  | inl he => simp
  | inr he =>
    obtain ⟨p⟩ := he
    let B := relBoundaries {q} (n+1)
    have hconst (a : P) : B.mkQ (c a) = B.mkQ (c p) :=
      (quotient_sub_iff B _ _).mp (((hc p).2.2 _ (hc a).1).resolve_left (hc a).2.1)
    have hz : B.mkQ (∑ a, c a) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hs
    simp only [map_sum, hconst, Finset.sum_const, Finset.card_univ] at hz
    rw [← Nat.cast_smul_eq_nsmul F] at hz
    exact ZMod.natCast_eq_zero_iff_even.mp (smul_eq_zero.mp hz |>.resolve_right
      (fun h => (hc p).2.1 ((Submodule.Quotient.mk_eq_zero B).mp h)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless] [T2Space M] [CompactSpace M]

include I in
/-- A map from a closed manifold to Euclidean space counts each regular value an even
number of times on every clopen part of the domain. -/
theorem even_regular_fiber (dim : finrank ℝ E = n+1) (f : C(M,ModelSpace n)) (q : ModelSpace n)
    (h : RegularFiber f q) (S : Set M) (hS : IsClopen S) :
    Even (S ∩ f ⁻¹' {q}).ncard := by
  classical
  let T := f ⁻¹' {q}
  let P := S ∩ T
  have hP : P.Finite := h.finite.subset inter_subset_right
  let : Fintype P := hP.fintype
  obtain ⟨z, hz, hG, hZ⟩ := fundamental_cycle I dim hS
  choose c hd hg ho using (fun a : P => fiber_summand h a.2.2 (hG a.1 a.2.1))
  have hrel : z - ∑ a : P, c a ∈ relBoundaries T (n+1) := by
    apply relBoundary_of_pointwise (isClosed_singleton.preimage f.continuous).isCompact _
      (fun L hL _ => above_top_relative I dim L hL)
    intro x hx
    let B := relBoundaries {x} (n+1)
    apply (quotient_sub_iff B _ _).mpr
    rw [map_sum]
    by_cases xs : x ∈ S
    · let p : P := ⟨x, xs, hx⟩
      rw [Finset.sum_eq_single p]
      · exact (quotient_sub_iff B _ _).mp (hd p)
      · intro a _ ha
        apply (Submodule.Quotient.mk_eq_zero B).mpr
        exact ho a x hx (fun hh => ha (Subtype.ext hh.symm))
      · simp
    · have hall (a : P) : B.mkQ (c a) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr
        (ho a x hx (fun he => xs (he ▸ a.2.1)))
      simp only [hall, Finset.sum_const_zero]
      exact (Submodule.Quotient.mk_eq_zero B).mpr (hZ x xs)
  have hz' : bd (ModelSpace n) n (inducedChain f _ z) = 0 := by
    rw [← inducedChain_boundary, hz, map_zero]
  obtain ⟨b, hb⟩ := Lib.ModTwoRectangleHomology.ReducedChains.fill_contractible n _ hz'
  have hzb : inducedChain f _ z ∈ relBoundaries {q} (n+1) :=
    (le_sup_left : (bd _ _).range ≤ (bd _ _).range ⊔ carried _ _) ⟨b, hb⟩
  have hm := map_relBoundary_preimage f {q} hrel
  rw [map_sub, map_sum] at hm
  have hs := (relBoundaries {q} _).sub_mem hzb hm
  rw [sub_sub_cancel] at hs
  change Even P.ncard
  rw [← Set.fintypeCard_eq_ncard]
  exact even_of_bounding_sum q _ hg hs

end
end Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegree
