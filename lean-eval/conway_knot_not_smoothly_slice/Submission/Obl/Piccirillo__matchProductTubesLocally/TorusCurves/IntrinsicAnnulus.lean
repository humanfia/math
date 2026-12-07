-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/IntrinsicAnnulus.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicIntercalation
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.PlanarAnnuli

/-! Parametrize the torus cut along a single essential circle by a compact annulus. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane.LiftedDisk

open Set Metric Function Topology Submission.Lib.SquareTubeGeometry

variable {f : C(Square,Torus)}

theorem marked_annulus (d : LiftedDisk f) (fi : Injective f) :
    ∃ H : MeridianAnnulus ≃ₜ d.domain,
      range (fun z => (H (0,z)).val) = frontier (d.region 0) ∧
      range (fun z => (H (1,z)).val) = frontier (d.region 1) := by
  let e := d.chart.trans (dilate 0)
  obtain ⟨P,lo,up⟩ := product_of_nested_meridian_disks e (d.chart.trans (dilate 1))
    (d.nested fi (by decide : (0:ℤ) < 1))
  have fr : e '' sphere 0 1 = frontier (d.region 0) := by
    rw [region,←(d.chart.trans (dilate 0)).image_frontier,frontier_closedBall _ one_ne_zero]
  let t : Square ≃ₜ frontier (d.region 0) := (e.image (sphere 0 1)).trans (Homeomorph.setCongr fr)
  let H := ((Homeomorph.refl unitInterval).prodCongr t).trans P
  have image (c : unitInterval) : range (fun z => (H (c,z)).val) =
      range (fun w => (P (c,w)).val) := t.surjective.range_comp (fun w => (P (c,w)).val)
  exact ⟨H,(image 0).trans lo,(image 1).trans up⟩

theorem level_iff {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (H : MeridianAnnulus ≃ₜ A) {t : unitInterval} {J : Set Y}
    (lev : range (fun z => (H (t,z)).val) = J) (p : MeridianAnnulus) :
    (H p).val ∈ J ↔ p.1 = t := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := lev.symm ▸ h
    exact (congrArg Prod.fst (H.injective (Subtype.ext hz))).symm
  · intro eq
    exact lev ▸ (show (H p).val ∈ range (fun z => (H (t,z)).val) from ⟨p.2,by rw [←eq]⟩)

theorem projection_of_value (d : LiftedDisk f) {x : d.domain} {y : Punctured} (eq : x.val = y.val) :
    d.projection x = quotient y := congrArg quotient (Subtype.ext eq)

theorem projects_rim (d : LiftedDisk f) (H : MeridianAnnulus ≃ₜ d.domain)
    (j : ℤ) (t : unitInterval) (lev : range (fun z => (H (t,z)).val) = frontier (d.region j)) :
    range (fun z => d.projection (H (t,z))) = range f := by
  have rim := lev.trans (d.frontier_region j)
  apply Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := rim ▸ mem_range_self y
    exact ⟨z,((d.projection_of_value hz.symm).trans ((quotient_shift j _).trans (d.projects z))).symm⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨y,hy⟩ := rim.symm ▸ mem_range_self z
    exact ⟨y,(d.projection_of_value hy).trans ((quotient_shift j _).trans (d.projects z))⟩

/-- The intrinsic annulus obtained by cutting a torus along the projected
curve covers the torus. Only the two end circles have multiple representatives. -/
theorem torus_cut_annulus (d : LiftedDisk f) (fi : Injective f) :
    ∃ A : C(MeridianAnnulus,Torus), Surjective A ∧
      range (fun z => A (0,z)) = range f ∧ range (fun z => A (1,z)) = range f ∧
      ∀ p q, A p = A q → p = q ∨ (p.1 = 1 ∧ q.1 = 0) ∨ (p.1 = 0 ∧ q.1 = 1) := by
  obtain ⟨H,lo,up⟩ := d.marked_annulus fi
  let A := d.projection.comp (H : C(MeridianAnnulus,d.domain))
  refine ⟨A,(d.projection_surjective fi).comp H.surjective,d.projects_rim H 0 0 lo,
    d.projects_rim H 1 1 up,fun p q eq => ?_⟩
  rcases d.projection_fibers fi (H p) (H q) eq with same | first | last
  · exact Or.inl (H.injective same)
  · exact Or.inr (Or.inl ⟨(level_iff H up p).mp first.1,(level_iff H lo q).mp first.2⟩)
  · exact Or.inr (Or.inr ⟨(level_iff H lo p).mp last.1,(level_iff H up q).mp last.2⟩)

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane.LiftedDisk
