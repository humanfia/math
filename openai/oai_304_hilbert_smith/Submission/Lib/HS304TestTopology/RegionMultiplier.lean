-- Adapted from: here:o028
import Submission.Lib.HS304Characters
import Submission.Lib.HS304TestTopology.FiniteRegion

/-!
# Sheet labels on the compactified chart region

The frozen sheet label is only defined on the finite chart. On a region
avoiding infinity it induces an actual locally constant circle multiplier,
with exactly the same equivariance law on the compactified action.
-/

namespace Submission.Lib.HS304TestTopology

open Set
open Submission.Lib.HS304Characters

/-- An invariant region of the compactified chart as an actual subaction. -/
def chartRegionAction {K W Y : Type*} [AddGroup K] [AddAction K (OnePoint W)]
    (q : OnePoint W → Y) (V : Set Y)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x) : SubAddAction K (OnePoint W) where
  carrier := q ⁻¹' V
  vadd_mem' a x hx := by
    change q (a +ᵥ x) ∈ V
    rw [hq]
    exact hx

/-- The finite-chart sheet label, transported to the actual region in the
one-point compactification. -/
noncomputable def liftedRegionSheetLabel {K W Y : Type*} [AddGroup K]
    [TopologicalSpace W] [AddAction K (OnePoint W)]
    (q : OnePoint W → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    {m : ℕ} (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta)) :
    LocallyConstant (chartRegionAction q V hq) (ZMod m) :=
  finitePartRegionExtension q V hinfty ⟨fun w => beta w.1, hbeta⟩

/-- Equivariance survives transport from the finite chart to the whole
region, including its topology as a subspace of the compactification. -/
theorem liftedRegionSheetLabel_vadd {K W Y : Type*} [AddGroup K]
    [TopologicalSpace W] [AddAction K W] [AddAction K (OnePoint W)]
    (q : OnePoint W → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    (hsome : ∀ (a : K) (w : W), a +ᵥ OnePoint.some w = OnePoint.some (a +ᵥ w))
    {m : ℕ} (rho : K →+ ZMod m) (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta))
    (heq : ∀ (a : K) (w : W), q (OnePoint.some w) ∈ V →
      beta (a +ᵥ w) = beta w + rho a) (a : K) (x : chartRegionAction q V hq) :
    liftedRegionSheetLabel q V hinfty hq beta hbeta (a +ᵥ x) =
      liftedRegionSheetLabel q V hinfty hq beta hbeta x + rho a := by
  exact finitePartRegionExtension_intertwines q V hinfty
    (⟨fun w => beta w.1, hbeta⟩ : LocallyConstant {w : W | q (OnePoint.some w) ∈ V} (ZMod m))
    (fun w => a +ᵥ w) (fun y => a +ᵥ y) (hsome a) (hq a)
    (fun b => b + rho a) (fun w => heq a w.1 w.2) x

/-- The actual locally constant unit multiplier on the compactified region. -/
noncomputable def regionSheetMultiplier {K W Y : Type*} [AddGroup K]
    [TopologicalSpace W] [AddAction K (OnePoint W)]
    (q : OnePoint W → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    {m : ℕ} [NeZero m] (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta)) :
    LocallyConstant (chartRegionAction q V hq) Circle :=
  sheetMultiplier (liftedRegionSheetLabel q V hinfty hq beta hbeta)

/-- The finite sheet law gives the precise circle character required to
conjugate the actual character kernel sheaves. -/
theorem regionSheetMultiplier_vadd {K W Y : Type*} [AddGroup K]
    [TopologicalSpace W] [AddAction K W] [AddAction K (OnePoint W)]
    (q : OnePoint W → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    (hsome : ∀ (a : K) (w : W), a +ᵥ OnePoint.some w = OnePoint.some (a +ᵥ w))
    {m : ℕ} [NeZero m] (rho : K →+ ZMod m) (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta))
    (heq : ∀ (a : K) (w : W), q (OnePoint.some w) ∈ V →
      beta (a +ᵥ w) = beta w + rho a) (a : K) (x : chartRegionAction q V hq) :
    regionSheetMultiplier q V hinfty hq beta hbeta (a +ᵥ x) =
      ZMod.toCircle (rho a) * regionSheetMultiplier q V hinfty hq beta hbeta x := by
  exact sheetMultiplier_vadd rho _
    (liftedRegionSheetLabel_vadd q V hinfty hq hsome rho beta hbeta heq) a x

end Submission.Lib.HS304TestTopology
