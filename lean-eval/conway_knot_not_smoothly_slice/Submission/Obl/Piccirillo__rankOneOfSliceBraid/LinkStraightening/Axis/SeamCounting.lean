-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SeamCounting.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.EdgeCuts
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CrosscutCount

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

namespace OrderedCuts

variable {l r : ℝ} {C : Finset ℝ} (P : OrderedCuts l r C)

theorem internal_card (between : (C : Set ℝ) ⊆ Ioo l r) :
    Nat.card {j : Fin (C.card+2) // P.time j ∈ Ioo l r} = C.card := by
  let toCut (j : {j : Fin (C.card+2) // P.time j ∈ Ioo l r}) : C := ⟨P.time j,by
    rcases P.image.subset (mem_range_self j.val) with h | h | h
    · exact (j.property.1.ne' h).elim
    · exact (j.property.2.ne h).elim
    · exact h⟩
  have inj : Function.Injective toCut := fun _ _ e => Subtype.ext (P.time.injective (congrArg Subtype.val e))
  have sur : Function.Surjective toCut := by
    rintro ⟨t,ht⟩
    obtain ⟨j,eq⟩ := P.image.symm.subset (show t ∈ insert l (insert r (C : Set ℝ)) from Or.inr (Or.inr ht))
    exact ⟨⟨j,eq.symm ▸ between ht⟩,Subtype.ext eq⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_eq_of_bijective toCut ⟨inj,sur⟩

end OrderedCuts

namespace SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

abbrev InteriorHit := {a : D.Hit // D.hitTime a ∈ Ioo 0 1}

theorem interior_count :
    Nat.card D.InteriorHit = ∑ i, (D.gaps i).cuts.card := by
  let T (i : Fin n) := {j : Fin ((D.gaps i).cuts.card+2) // (D.gaps i).order.time j ∈ Ioo 0 1}
  let group : D.InteriorHit ≃ Σ i, T i :=
    ⟨fun x => ⟨x.val.1,⟨x.val.2,x.property⟩⟩,fun x => ⟨⟨x.1,x.2.val⟩,x.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr group,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => (D.gaps i).order.internal_card
    (fun _ h => ((D.gaps i).interior.subset h).1))

abbrev TwoPage (K : Mesh) := {e : CoarseEdge K // Nat.card e.Page = 2}
abbrev GluedSeam := Σ e : TwoPage K, D.EdgeGap e.val

/-- Only edges with two incident coarse triangles glue a pair of polygon
disks. Every internal crossing of a path adds one segment to that count. -/
theorem seam_count (fin : K.faces.Finite)
    (pages : ∀ a : D.Hit, D.hitTime a ∈ Ioo 0 1 ↔ Nat.card (D.hitEdge a).Page = 2) :
    Nat.card D.GluedSeam = Nat.card (TwoPage K) + ∑ i, (D.gaps i).cuts.card := by
  classical
  let := finite_coarse_edges fin
  let := Fintype.ofFinite (TwoPage K)
  have fibers : (∑ e : TwoPage K, Nat.card (D.OnEdge e.val)) = Nat.card D.InteriorHit := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype D.hitEdge pages)
  change Nat.card (Σ e : TwoPage K, Fin ((D.edgeCuts e.val).card+1)) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_fin,D.edgeCuts_card,Finset.sum_add_distrib,fibers,D.interior_count,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
  omega

/-- The two distinct coarse pages of a glued seam. -/
noncomputable def bothPages (e : TwoPage K) : Bool ≃ e.val.Page := by
  have n0 : Nat.card e.val.Page ≠ 0 := by rw [e.property]; decide
  exact (((Nat.equivFinOfCardPos n0).trans (finCongr e.property)).trans finTwoEquiv).symm

end SurfaceCuts
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
