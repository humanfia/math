-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/PasteCaps.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.WallCaps
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pasting

open Set Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- Paste compact PL charts whose identifications agree, retaining their
exact values and a single finite family of ambient formulas. -/
theorem paste_planar_charts {ι : Type*} [Fintype ι] {T : Set ModelPlane}
    (D : ι → Set ModelPlane) (P : ι → Set R3) (d : ∀ i, D i ≃ₜ P i)
    (hc : ∀ i, IsCompact (D i)) (cover : (⋃ i, D i) = T) (df : ∀ i, ChartFormulas (d i))
    (compat : ∀ i j (x : D i) (y : D j), x.val = y.val ↔ (d i x).val = (d j y).val) :
    ∃ q : T ≃ₜ (⋃ i, P i), ChartFormulas q ∧ ∀ i (x : D i) (hx : x.val ∈ T),
      (q ⟨x.val,hx⟩).val = (d i x).val := by
  classical
  obtain ⟨q,hq⟩ := paste_compact_family D P hc d compat
  let e := (Homeomorph.setCongr cover.symm).trans q
  have val_eq i (x : D i) (hx : x.val ∈ T) : (e ⟨x.val,hx⟩).val = (d i x).val := hq i x
  choose F hF using df
  refine ⟨e,⟨Finset.univ.biUnion F,fun x => ?_⟩,val_eq⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.symm.subset x.2)
  obtain ⟨L,hL,eq⟩ := hF i ⟨x.val,hi⟩
  exact ⟨L,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hL⟩,(val_eq i ⟨x.val,hi⟩ x.2).trans eq⟩

/-- Fill the holes in a planar disk by disjoint marked caps. Their interiors
lie on the other side of a wall from every point retained in the initial
map. Exact agreement on the rims gives a single PL embedding. -/
theorem paste_polygon_caps {ι : Type*} [Fintype ι] (J : ι → PolygonalCircle)
    {T : Set ModelPlane} (tc : IsCompact T) (inside : ∀ i, (J i).closedRegion ⊆ T)
    (dis : Pairwise fun i j => Disjoint (J i).closedRegion (J j).closedRegion)
    (u : ModelPlane → R3) (uc : ContinuousOn u T) (ui : InjOn u T)
    {P : ι → Set R3} (c : ∀ i, (J i).closedRegion ≃ₜ P i) (cf : ∀ i, ChartFormulas (c i))
    (rim : ∀ i (x : (J i).closedRegion), x.val ∈ (J i).carrier → (c i x).val = u x.val)
    (sep : Pairwise fun i j => Disjoint (P i) (P j))
    (O : Set R3) (inner : ∀ i (x : (J i).closedRegion), x.val ∈ (J i).interiorRegion → (c i x).val ∈ O)
    (out : MapsTo u (T \ ⋃ i, (J i).interiorRegion) Oᶜ)
    (F : Finset (ModelPlane →ᵃ[ℝ] R3)) (fU : ∀ x ∈ T \ ⋃ i, (J i).interiorRegion, ∃ L ∈ F, u x = L x) :
    ∃ (Q : Set R3) (d : T ≃ₜ Q), ChartFormulas d ∧
      (∀ x : T, x.val ∉ ⋃ i, (J i).interiorRegion → (d x).val = u x.val) ∧
      (∀ i (x : (J i).closedRegion), (d ⟨x.val,inside i x.2⟩).val = (c i x).val) ∧
      Q = u '' (T \ ⋃ i, (J i).interiorRegion) ∪ ⋃ i, P i := by
  classical
  let K := T \ ⋃ i, (J i).interiorRegion
  have sub : K ⊆ T := sdiff_subset
  have ck : IsCompact K := tc.diff (isOpen_iUnion (fun i => (J i).isOpen_interiorRegion))
  let d₀ := compactImageChart ck u (uc.mono sub) (ui.mono sub) rfl
  have f₀ : ChartFormulas d₀ := ⟨F,fun x => fU x.val x.2⟩
  let D : Option ι → Set ModelPlane | none => K | some i => (J i).closedRegion
  let R : Option ι → Set R3 | none => u '' K | some i => P i
  let v : ∀ i, D i ≃ₜ R i | none => d₀ | some i => c i
  have co (i : Option ι) : IsCompact (D i) := by cases i with
    | none => exact ck
    | some i => exact (J i).isCompact_closedRegion
  have vf (i : Option ι) : ChartFormulas (v i) := by cases i with
    | none => exact f₀
    | some i => exact cf i
  have cov : (⋃ i, D i) = T := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨_|i,hi⟩
      · exact sub hi
      · exact inside i hi
    · intro hx
      by_cases hk : x ∈ ⋃ i, (J i).interiorRegion
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hk
        exact ⟨some i,(J i).closedRegion_eq_union.symm.subset (Or.inl hi)⟩
      · exact ⟨none,hx,hk⟩
  have cross (x : K) (i : ι) (y : (J i).closedRegion) : x.val = y.val ↔ u x.val = (c i y).val := by
    constructor
    · intro he
      have hn : y.val ∉ (J i).interiorRegion := fun hy => x.2.2 (mem_iUnion.mpr ⟨i,he.symm ▸ hy⟩)
      exact (congrArg u he).trans (rim i y (((J i).closedRegion_eq_union.subset y.2).resolve_left hn)).symm
    · intro he
      have hn : y.val ∉ (J i).interiorRegion := fun hy => out x.2 (he.symm ▸ inner i y hy)
      exact ui (sub x.2) (inside i y.2) (he.trans (rim i y (((J i).closedRegion_eq_union.subset y.2).resolve_left hn)))
  have compat (i j : Option ι) (x : D i) (y : D j) : x.val = y.val ↔ (v i x).val = (v j y).val := by
    cases i with
    | none =>
      cases j with
      | none => exact (ui.eq_iff (sub x.2) (sub y.2)).symm
      | some j => exact cross x j y
    | some i =>
      cases j with
      | none => exact eq_comm.trans ((cross y i x).trans eq_comm)
      | some j =>
        by_cases ij : i = j
        · subst j
          exact Subtype.coe_injective.eq_iff.trans ((c i).injective.eq_iff.symm.trans Subtype.ext_iff)
        · exact iff_of_false (fun h => disjoint_left.mp (dis ij) (h ▸ x.2) y.2)
            (fun h => disjoint_left.mp (sep ij) (h ▸ (c i x).2) (c j y).2)
  obtain ⟨d,df,de⟩ := paste_planar_charts D R v co cov vf compat
  refine ⟨_,d,df,fun x hx => de none ⟨x.val,x.2,hx⟩ x.2,fun i x => de (some i) x _,?_⟩
  ext y
  simp only [mem_iUnion,mem_union]
  exact ⟨fun h => by rcases h with ⟨_|i,h⟩; exact Or.inl h; exact Or.inr ⟨i,h⟩,
    fun h => h.elim (fun y => ⟨none,y⟩) (fun ⟨i,y⟩ => ⟨some i,y⟩)⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
