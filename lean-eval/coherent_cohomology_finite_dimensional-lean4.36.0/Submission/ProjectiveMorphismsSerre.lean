import Submission.ProjectiveMorphisms

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.ProjectiveMorphisms

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X Y : Scheme.{0}} {f : X ⟶ Y}

  noncomputable def ChartFactorization.twist
    {U : Y.affineOpens} (C : ChartFactorization f U) (d : ℤ) :
    (f ⁻¹ᵁ U.1 : Scheme).Modules :=
  (Scheme.Modules.pullback C.immersion).obj
    (Submission.ProjectiveSpace.twist Γ(Y, U.1) C.dimension d)

/-- Compatible chartwise twists are represented by a global family together
with its identifications with the projective-space twists on every chart. -/
structure TwistData (F : Factorization f) where
  twist : ℤ → X.Modules
  chartIso : ∀ (a : F.ι) (d : ℤ),
    (Scheme.Modules.pullback (f ⁻¹ᵁ (F.chart a).1).ι).obj
        (twist d) ≅
      (F.factorization a).twist d
  chartFinitePresentation : ∀ (a : F.ι) (d : ℤ),
    ((F.factorization a).twist d).IsFinitePresentation

noncomputable def TwistData.globalToChartOver
    {F : Factorization f} (D : TwistData F) (a : F.ι) (d : ℤ)
    (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ (F.chart a).1) :
    (Scheme.Modules.pullback V.ι).obj (D.twist d) ≅
      (Scheme.Modules.pullback (X.homOfLE hV)).obj
        ((F.factorization a).twist d) :=
  (Scheme.Modules.pullbackCongr
      (X.homOfLE_ι hV).symm).app (D.twist d) ≪≫
    (Scheme.Modules.pullbackComp
      (X.homOfLE hV) (f ⁻¹ᵁ (F.chart a).1).ι).symm.app (D.twist d) ≪≫
    (Scheme.Modules.pullback
      (X.homOfLE hV)).mapIso (D.chartIso a d)

/-- The transition between two chart twists on a common refinement.  It is
defined through the common global twist, so no independent cocycle choices are
made. -/
noncomputable def TwistData.transition
    {F : Factorization f} (D : TwistData F) (a b : F.ι) (d : ℤ)
    (V : X.Opens)
    (ha : V ≤ f ⁻¹ᵁ (F.chart a).1)
    (hb : V ≤ f ⁻¹ᵁ (F.chart b).1) :
    (Scheme.Modules.pullback (X.homOfLE ha)).obj
        ((F.factorization a).twist d) ≅
      (Scheme.Modules.pullback (X.homOfLE hb)).obj
        ((F.factorization b).twist d) :=
  (D.globalToChartOver a d V ha).symm ≪≫
    D.globalToChartOver b d V hb

lemma TwistData.transition_self
    {F : Factorization f} (D : TwistData F) (a : F.ι) (d : ℤ)
    (V : X.Opens) (ha : V ≤ f ⁻¹ᵁ (F.chart a).1) :
    D.transition a a d V ha ha = Iso.refl _ := by
  apply Iso.ext
  simp [TwistData.transition]

lemma TwistData.transition_trans
    {F : Factorization f} (D : TwistData F) (a b c : F.ι) (d : ℤ)
    (V : X.Opens)
    (ha : V ≤ f ⁻¹ᵁ (F.chart a).1)
    (hb : V ≤ f ⁻¹ᵁ (F.chart b).1)
    (hc : V ≤ f ⁻¹ᵁ (F.chart c).1) :
    D.transition a b d V ha hb ≪≫
        D.transition b c d V hb hc =
      D.transition a c d V ha hc := by
  apply Iso.ext
  simp [TwistData.transition]

noncomputable def ChartFactorization.twistPushforward
    {U : Y.affineOpens} (C : ChartFactorization f U) (d : ℤ) :
    (Submission.ProjectiveSpace.scheme Γ(Y, U.1) C.dimension).Modules :=
  (Scheme.Modules.pushforward C.immersion).obj (C.twist d)

/-- On a projective chart, the standard finite affine cover computes the
cohomology of the closed-immersion pushforward of the chart twist. -/
noncomputable def twistCechComparison [IsNoetherian Y]
    (F : Factorization f) (D : TwistData F)
    (a : F.ι) (d : ℤ) (n : ℕ) :
    ((Submission.ProjectiveSpace.standardCechComplex
      Γ(Y, (F.chart a).1) (F.factorization a).dimension
        ((F.factorization a).twistPushforward d)).homology n :
        AddCommGrpCat) ≃+
      ((F.factorization a).twistPushforward d).sheaf.H n := by
  let C := F.factorization a
  letI : IsNoetherianRing Γ(Y, (F.chart a).1) :=
    IsLocallyNoetherian.component_noetherian (F.chart a)
  letI : (C.twist d).IsFinitePresentation :=
    D.chartFinitePresentation a d
  letI : (C.twistPushforward d).IsFinitePresentation :=
    closedImmersion_isFinitePresentation C.immersion (C.twist d)
  exact Submission.ProjectiveSpace.standardCechAddEquivSheafH
    Γ(Y, (F.chart a).1) C.dimension (C.twistPushforward d) n

end

end Submission.ProjectiveMorphisms
