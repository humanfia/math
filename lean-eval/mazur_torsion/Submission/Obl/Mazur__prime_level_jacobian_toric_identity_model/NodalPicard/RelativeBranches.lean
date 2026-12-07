import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.MarkedExcision
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.FrameNaturality
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open AlgebraicGeometry CategoryTheory CommRing TensorProduct
open Submission.Lib.CurvePicard Picard PicardExcision
open scoped TensorProduct
noncomputable section
universe u
theorem product_class_trivial {S T : Type u} [CommRing S] [CommRing T] (M : Pic (S×T)) :
    M = 1 ↔ Pic.mapRingHom (RingHom.fst S T) M = 1 ∧ Pic.mapRingHom (RingHom.snd S T) M = 1 := by
  refine ⟨fun h ↦ by rw [h,map_one,map_one]; exact ⟨rfl,rfl⟩,fun ⟨hs,ht⟩ ↦ ?_⟩
  let R := S×T
  let := (RingHom.fst S T).toAlgebra
  let := (RingHom.snd S T).toAlgebra
  obtain ⟨a⟩ : Nonempty ((S ⊗[R] M) ≃ₗ[S] S) := Pic.mk_eq_one_iff.mp hs
  obtain ⟨b⟩ : Nonempty ((T ⊗[R] M) ≃ₗ[T] T) := Pic.mk_eq_one_iff.mp ht
  let e := (TensorProduct.lid R M).symm ≪≫ₗ TensorProduct.prodLeft R R S T M ≪≫ₗ
    (a.restrictScalars R).prodCongr (b.restrictScalars R)
  exact Pic.mk_eq_self.symm.trans (Pic.mk_eq_one_iff.mpr ⟨e⟩)
variable {S D : Type u} [CommRing S] [CommRing D] (f g : S →+* D)
def branchProjection (s : Bool) : gluedPair f g →+* S :=
  (if s then RingHom.snd S S else RingHom.fst S S).comp (gluedPair f g).subtype
/-- The affine comparison identifies the kernel of the two scheme pullbacks
with the relative Picard group used by the conductor-square computation. -/
def projectedPicard :
    relative (fun s ↦ Spec.map (CommRingCat.ofHom (branchProjection f g s))) ≃*
      relPic (gluedPair f g) (S×S) :=
  restrictEquiv (AffineFrames.specPicard _) _ _ fun L ↦ by
    rw [mem_relative]
    change (∀ s : Bool, pull (Spec.map (CommRingCat.ofHom (branchProjection f g s))) L = 1) ↔
      Pic.mapAlgebra (gluedPair f g) (S×S) (AffineFrames.specPicard _ L) = 1
    rw [← Pic.mapRingHom_algebraMap,product_class_trivial,
      Pic.mapRingHom_mapRingHom,Pic.mapRingHom_mapRingHom,Bool.forall_bool]
    have test (s : Bool) : pull (Spec.map (CommRingCat.ofHom (branchProjection f g s))) L = 1 ↔
        Pic.mapRingHom (branchProjection f g s) (AffineFrames.specPicard _ L) = 1 := by
      have eq := AffineFrames.specPicard_natural (CommRingCat.ofHom (branchProjection f g s)) L
      exact ⟨fun h ↦ eq.symm.trans (by rw [h,map_one]),fun h ↦
        (AffineFrames.specPicard _).injective (eq.trans (h.trans (map_one _).symm))⟩
    exact and_congr (test false) (test true)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
