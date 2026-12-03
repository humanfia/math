-- Adapted from o216/x0811, 8bfbfbb, Reduction.lean.
-- Uses x0858's checked native quotient and unconditional refinement constructors.
import Submission.Obl.hs304_compact_character_class_covariance.QuotientPush
import Submission.Obl.hs304_compact_character_class_covariance.Refinement

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_compact_character_class_covariance.CovarianceAssembly

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_character_class_covariance.Intermediates

noncomputable section

local instance reductionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance reductionTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance reductionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The remaining geometric comparison, entirely in compatible support quotients.
This definition asserts no rigidity or existence result. -/
def QuotientProjectorCovariance {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (X Y : CompactTest) (t : C(C.Orbit, X.space.top)) (g : C(X.space.top, Y.space.top))
    (S : SpectralData T C X.space t) (S' : SpectralData T C Y.space (g.comp t))
    (U : Opens X.space.top) (V : Opens Y.space.top) (hb : t C.infinity ∈ U)
    (hUV : Set.MapsTo g U V)
    (Q : LocalizedTheory T X.space U) (R : LocalizedTheory T Y.space V)
    (G : letI := Q.supportTriangulated; Q.Germs)
    (H : letI := R.supportTriangulated; R.Germs)
    (K : QuotientPush T X.space Y.space g U V Q R),
    letI := Q.supportTriangulated; letI := R.supportTriangulated
    ∀ E : Set (CommGroup.primaryComponent Circle p),
      K.classMap (germProjectorClass Q G (t C.infinity) hb
        (totalForm T C X.space t) S.projectors E) =
      germProjectorClass R H ((g.comp t) C.infinity) (hUV hb)
        (totalForm T C Y.space (g.comp t)) S'.projectors E

theorem compatibleNeighborhood (X Y : CompactTest) (g : C(X.space.top, Y.space.top))
    (b : X.space.top) (U : Opens X.space.top) (hb : b ∈ U)
    (V : Opens Y.space.top) (hgb : g b ∈ V) :
    ∃ U0 : Opens X.space.top, b ∈ U0 ∧ U0 ≤ U ∧
      Set.MapsTo g (U0 : Set X.space.top) (V : Set Y.space.top) ∧
      (U0 : Set X.space.top).Nonempty ∧ ContractibleSpace U0 := by
  obtain ⟨W, hWo, hbW, hWsub, hWcontr⟩ := X.basis b
    ((U : Set X.space.top) ∩ g ⁻¹' (V : Set Y.space.top))
    (U.isOpen.inter (V.isOpen.preimage g.continuous)) ⟨hb, hgb⟩
  refine ⟨⟨W, hWo⟩, hbW, ?_, ?_, ⟨b, hbW⟩, hWcontr⟩
  · exact fun x hx => (hWsub hx).1
  · exact fun x hx => (hWsub hx).2

/-- Native descent and refinement reduce o216 to the geometric quotient-class
comparison, with no extra localization or spectral existence hypotheses. -/
theorem compactCovariance_of_quotientProjectorCovariance {j : ℕ} (T : Geometry j)
    (L : LocalizationSystem T) (h_covariance : QuotientProjectorCovariance T) :
    CompactCovariance T L := by
  intro p hp C hmet X Y t g S S' E
  let b := t C.infinity
  let b' := (g.comp t) C.infinity
  let U := neighborhood X b
  let V := neighborhood Y b'
  have hb : b ∈ U := mem_neighborhood X b
  have hgb : g b ∈ V := mem_neighborhood Y b'
  obtain ⟨U0, hb0, h0U, h0V, hne, hc⟩ := compatibleNeighborhood X Y g b U hb V hgb
  let Q := L.localize X U0 hne hc
  let R := L.atPoint Y b'
  let G : letI := Q.supportTriangulated; Q.Germs := L.germs X U0 hne hc
  let H : letI := R.supportTriangulated; R.Germs := L.pointGerms Y b'
  letI := Q.supportTriangulated
  letI := (L.atPoint X b).supportTriangulated
  letI := R.supportTriangulated
  have hsource : germIntegralLift Q G b hb0 (totalForm T C X.space t) S.projectors E =
      liftedClass T L C X t S E :=
    germIntegralLift_refine T X.space U0 U h0U b hb0 Q
      (L.atPoint X b) G (L.pointGerms X b) (totalForm T C X.space t) S.projectors E
  let K := quotientPush T X.space Y.space g U0 V h0V Q R
  let a := germProjectorClass Q G b hb0 (totalForm T C X.space t) S.projectors E
  let a' := germProjectorClass R H b' (h0V hb0)
    (totalForm T C Y.space (g.comp t)) S'.projectors E
  have hs : Q.wittMap (germIntegralLift Q G b hb0
      (totalForm T C X.space t) S.projectors E) = a :=
    Q.equivalence.apply_symm_apply a
  have ht : R.wittMap (liftedClass T L C Y (g.comp t) S' E) = a' := by
    change R.equivalence (R.equivalence.symm a') = a'
    exact R.equivalence.apply_symm_apply a'
  have hclass : K.classMap a = a' :=
    h_covariance p C X Y t g S S' U0 V hb0 h0V Q R G H K E
  apply R.bijective.1
  calc
    R.wittMap (T.wittPush X.space Y.space g (liftedClass T L C X t S E)) =
        R.wittMap (T.wittPush X.space Y.space g
          (germIntegralLift Q G b hb0 (totalForm T C X.space t) S.projectors E)) := by
      rw [hsource]
    _ = K.classMap (Q.wittMap (germIntegralLift Q G b hb0
        (totalForm T C X.space t) S.projectors E)) := (K.square _).symm
    _ = K.classMap a := congrArg K.classMap hs
    _ = a' := hclass
    _ = R.wittMap (liftedClass T L C Y (g.comp t) S' E) := ht.symm

end
end Submission.Obl.hs304_compact_character_class_covariance.CovarianceAssembly
