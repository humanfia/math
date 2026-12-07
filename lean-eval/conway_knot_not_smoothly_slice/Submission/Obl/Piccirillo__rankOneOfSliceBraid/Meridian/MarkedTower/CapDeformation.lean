-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CapDeformation.lean.
-- Adapted from o150/x0392 at 715ed45, CapDeformation.lean.
import Submission.Lib.LiftedPolyhedra

open Set Function Topology
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Glue the deformation of a relative regular neighborhood to the identity
on its cap. The common points are fixed at every time. -/
theorem capped_neighborhood_equiv {X : Type*} [TopologicalSpace X] [T2Space X]
    {A D : Set X} (hd : IsCompact D) {U : Set A}
    (N : CollaredNeighborhood (Subtype.val ⁻¹' D : Set A) U) :
    let W := D ∪ Subtype.val '' N.carrier
    ∃ e : ContinuousMap.HomotopyEquiv D W, ∀ d, (e d).val = d.val := by
  let W := D ∪ Subtype.val '' N.carrier
  let i : C(D,W) := ContinuousMap.inclusion subset_union_left
  let j : C(N.carrier,W) := ⟨fun z => ⟨z.val.val,Or.inr ⟨z.val,z.property,rfl⟩⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let P := (unitInterval × D) ⊕ (unitInterval × N.carrier)
  let q : P → unitInterval × W := Sum.elim (fun z => (z.1,i z.2)) (fun z => (z.1,j z.2))
  let h : P → W := Sum.elim (fun z => i z.2) (fun z => j (N.deform z))
  have qcont : Continuous q := (continuous_fst.prodMk (i.continuous.comp continuous_snd)).sumElim
    (continuous_fst.prodMk (j.continuous.comp continuous_snd))
  have hc : Continuous h := (i.continuous.comp continuous_snd).sumElim
    (j.continuous.comp N.continuous_deform)
  have surj : Surjective q := by
    rintro ⟨t,w⟩
    rcases w.property with d|⟨a,ha,aw⟩
    · exact ⟨Sum.inl (t,⟨w.val,d⟩),rfl⟩
    · exact ⟨Sum.inr (t,⟨a,ha⟩),Prod.ext rfl (Subtype.ext aw)⟩
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hd
  let _ : CompactSpace N.carrier := isCompact_iff_compactSpace.mp N.compact
  let Q : C(P,unitInterval × W) := ⟨q,qcont⟩
  have quot : IsQuotientMap Q := .of_surjective_continuous surj qcont
  have mixed (z : unitInterval × D) (w : unitInterval × N.carrier)
      (eq : q (Sum.inl z) = q (Sum.inr w)) : h (Sum.inl z) = h (Sum.inr w) := by
    have at_d : i z.2 = j w.2 := congrArg Prod.snd eq
    have wd : w.2.val ∈ Subtype.val ⁻¹' D := by
      change w.2.val.val ∈ D
      exact (congrArg Subtype.val at_d) ▸ z.2.property
    exact at_d.trans (congrArg j (N.fixed w.1 w.2 wd)).symm
  have compat (a b : P) (hab : Q a = Q b) : h a = h b := by
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Prod.snd hab
    · exact mixed a b hab
    · exact (mixed b a hab.symm).symm
    · have h₁ : a.1 = b.1 := congrArg (fun z : unitInterval × W => z.1) hab
      have h₂ : a.2.val.val = b.2.val.val := congrArg (fun z : unitInterval × W => z.2.val) hab
      exact congrArg (fun z => h (Sum.inr z)) (Prod.ext h₁ (Subtype.ext (Subtype.ext h₂)))
  let F := quot.lift ⟨h,hc⟩ compat
  have left (t) (d : D) : F (t,i d) = i d :=
    ContinuousMap.congr_fun (quot.lift_comp ⟨h,hc⟩ compat) (Sum.inl (t,d))
  have right (t) (z : N.carrier) : F (t,j z) = j (N.deform (t,z)) :=
    ContinuousMap.congr_fun (quot.lift_comp ⟨h,hc⟩ compat) (Sum.inr (t,z))
  have cases (w : W) : (∃ d, w = i d) ∨ (∃ z, w = j z) := by
    rcases w.property with d|⟨a,ha,eq⟩
    · exact Or.inl ⟨⟨w.val,d⟩,rfl⟩
    · exact Or.inr ⟨⟨a,ha⟩,Subtype.ext eq.symm⟩
  apply homotopy_equiv_of_strong_retraction (Z := W) subset_union_left F F.continuous
  · intro w
    rcases cases w with ⟨d,rfl⟩|⟨z,rfl⟩
    · exact left 0 d
    · exact (right 0 z).trans (congrArg j (N.at_zero z))
  · intro w
    rcases cases w with ⟨d,rfl⟩|⟨z,rfl⟩
    · rw [left]
      exact d.property
    · rw [right]
      exact N.at_one z
  · intro t w hw
    exact left t ⟨w.val,hw⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
