-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/AbsorbRoof.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VariableHeight
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pasting
import Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- The part of a variable-height collar lying over the attaching disk. -/
def roofBlock (D : Set R3) (h : R3 → ℝ) : Set (R3 × ℝ) :=
  {p | p.1 ∈ D ∧ p.2 ∈ Icc 0 (h p.1)}

/-- Glue a parametrized roof to the boundary of an arbitrary unfolded region.
This identifies the original region with the enlarged one and fixes the
part of its frontier outside the attaching set. -/
theorem absorb_parametrized_roof {E D B : Set R3} (hc : IsCompact E) (hB : IsCompact B)
    (c : Unfolding E) (h : R3 → ℝ) (hf : Formulas h) (hcont : ContinuousOn h (frontier E))
    (hb : ∀ x, h x ∈ Icc 0 1) (hD : D ⊆ frontier E) (hz : EqOn h (fun _ => 0) Dᶜ)
    (q : roofBlock D h ≃ₜ B) (w : R3 × ℝ → R3) (hw : Formulas w)
    (hqw : ∀ y : roofBlock D h, (q y).val = w y.val)
    (hbase : ∀ x (hx : x ∈ D), (q ⟨(x,0),hx,le_rfl,(hb x).1⟩).val = x)
    (hinter : E ∩ B ⊆ D) :
    ∃ g : E ≃ₜ (E ∪ B : Set R3), HasAffineFormulas g E ∧
      ∀ (x : E), x.val ∈ frontier E \ D → (g x).val = x.val := by
  classical
  let Z := E ×ˢ ({0} : Set ℝ)
  let R := roofBlock D h
  let e : Z ≃ₜ E := {
    toFun := fun z => ⟨z.val.1,z.2.1⟩
    invFun := fun x => ⟨(x.val,0),x.2,rfl⟩
    left_inv := fun z => Subtype.ext (Prod.ext rfl z.2.2.symm)
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
  have hcross (x : Z) (y : R) : x.val = y.val ↔ (e x).val = (q y).val := by
    constructor
    · intro he
      have hy : y.val.2 = 0 := he ▸ x.2.2
      have hyy : y = ⟨(y.val.1,0),y.2.1,le_rfl,(hb _).1⟩ := Subtype.ext (Prod.ext rfl hy)
      exact (congrArg Prod.fst he).trans ((hbase _ y.2.1).symm.trans (congrArg (fun z : R => (q z).val) hyy.symm))
    · intro he
      change x.val.1 = (q y).val at he
      have hx : x.val.1 ∈ D := hinter ⟨x.2.1,he.symm ▸ (q y).2⟩
      let p : R := ⟨(x.val.1,0),hx,le_rfl,(hb _).1⟩
      have hpy : p = y := q.injective (Subtype.ext ((hbase _ hx).trans he))
      exact (show x.val = p.val from Prod.ext rfl x.2.2).trans (congrArg Subtype.val hpy)
  have hR : IsCompact R := by
    let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
    exact isCompact_iff_compactSpace.mpr q.symm.compactSpace
  obtain ⟨j,hjZ,hjR⟩ := paste_compact_charts (hc.prod isCompact_singleton) hR e q hcross
  have hdecomp : raised E h = Z ∪ R := by
    ext p
    constructor
    · rintro (ha | ⟨hfr,ht⟩)
      · exact Or.inl ha
      · by_cases hd : p.1 ∈ D
        · exact Or.inr ⟨hd,ht⟩
        · exact Or.inl ⟨hc.isClosed.frontier_subset hfr,le_antisymm (ht.2.trans_eq (hz hd)) ht.1⟩
    · rintro (ha | ⟨hd,ht⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨hD hd,ht⟩
  let f (p : R3 × ℝ) := if p ∈ Z then p.1 else w p
  have hfw : Formulas f := (@Formulas.id (R3 × ℝ) _ _).fst.select hw (fun p => by
    by_cases hp : p ∈ Z <;> simp [f,hp])
  have fj (z : (Z ∪ R : Set (R3 × ℝ))) : (j z).val = f z.val := by
    by_cases hZ : z.val ∈ Z
    · rw [show f z.val = z.val.1 from ite_eq_left hZ]
      exact hjZ ⟨z.val,hZ⟩
    · rw [show f z.val = w z.val from ite_eq_right hZ]
      let p : R := ⟨z.val,z.2.resolve_left hZ⟩
      exact (hjR p).trans (hqw p)
  obtain ⟨v,u,hu,hvu,hvt⟩ := attach_variable_height hc c h hf hcont hb
  let H := (v.trans (Homeomorph.setCongr hdecomp)).trans j
  have hval (x : E) : (H x).val = f (u x.val) :=
    (fj ((Homeomorph.setCongr hdecomp) (v x))).trans (congrArg f (hvu x))
  obtain ⟨F,hF⟩ := hfw.comp hu
  refine ⟨H,⟨F,fun x _ => ?_⟩,fun x hx => ?_⟩
  · obtain ⟨a,ha,he⟩ := hF x.val
    exact ⟨a,ha,(hval x).trans he⟩
  · rw [hval,hvt x.val hx.1,hz hx.2]
    exact ite_eq_left (show (x.val,0) ∈ Z from ⟨x.2,rfl⟩)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
