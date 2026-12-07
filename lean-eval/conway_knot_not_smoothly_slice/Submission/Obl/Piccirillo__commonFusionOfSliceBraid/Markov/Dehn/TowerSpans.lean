import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ProtectRim

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory Lib.PolyhedralPairs

/-- A disk in a lifted neighborhood, with its boundary parametrization and
finite affine formulas in the physical coordinates of the tower. -/
def SpansIn {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)
    (L : LiftedDisk (A.flatDisk.restrict D)) (W : Set L.ambient) : Prop :=
  ∃ (P : Set L.ambient) (e : D ≃ₜ P), P ⊆ W ∩ L.projection ⁻¹' A.side ∧
    (∀ x : D, x.val ∈ frontier B → (e x).val = L.disk x) ∧
    ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x : D, ∃ M ∈ F, L.projection (e x).val = M x.val

def SpansNear {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)
    (L : LiftedDisk (A.flatDisk.restrict D)) : Prop :=
  ∀ W : Set L.ambient, IsOpen W → range L.disk ⊆ W → SpansIn A L W

theorem downward_induction {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)
    (step : ∀ (L : LiftedDisk (A.flatDisk.restrict D)) (S : DoubleCoverStep L), SpansNear A S.next → SpansNear A L)
    (top : SpansNear A A.lift) : SpansNear A (LiftedDisk.inOpen A.openPatch A.bound) := by
  have aux (L : LiftedDisk (A.flatDisk.restrict D))
      (reach : Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) (LiftedDisk.inOpen A.openPatch A.bound) L) :
      SpansNear A L → SpansNear A (LiftedDisk.inOpen A.openPatch A.bound) := by
    induction reach with
    | refl => exact id
    | tail _ single ih =>
      obtain ⟨S,_,rfl⟩ := single
      exact fun upstairs => ih (step _ S upstairs)
  exact aux _ A.reached top

/-- At the bottom level the physical projection is the inclusion of an
open subset of three-space, so its marked disk gives the ambient filling. -/
theorem physical_span {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)
    (base : SpansNear A (LiftedDisk.inOpen A.openPatch A.bound)) :
    ∃ (P : Set R3) (p : D ≃ₜ P), Lib.PolyhedralTorus.HasAffineFormulas p D ∧ P ⊆ (h '' B) ∩ U ∧
      ∀ x : D, x.val ∈ frontier B → (p x).val = h x.val := by
  obtain ⟨P,e,inc,rim,F,eq⟩ := base univ isOpen_univ (subset_univ _)
  let P' : Set A.wallPatch := P
  let m := IsEmbedding.subtypeVal.homeomorphImage P'
  refine ⟨_,e.trans m,⟨F,fun x _ => eq x⟩,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact A.within (inc hy).2
  · intro x hx
    exact (congrArg (fun y : A.wallPatch => y.val) (rim x hx)).trans (A.fixed (A.rimInCollar ⟨x.property,hx⟩))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
