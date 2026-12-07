import Mathlib
import ChallengeDeps
import Submission.Lib.TangentCircle
import Submission.Lib.CircleRootNaturality
import Submission.Lib.ModTwoCech
import Submission.Obl.Weinstein__finiteGoodOpenRefinement
import Submission.Obl.Weinstein__goodCoverModTwoPairing
import Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.circleRootDetectedOnSurfaces`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__circleRootDetectedOnSurfaces`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__circleRootDetectedOnSurfaces/`
belong to this obligation.
-/

open Set Submission.Lib.TangentCircle Submission.Lib.CircleRootObstruction
open Submission.Lib.CircleRootNaturality Submission.Lib.ModTwoCech
open scoped Manifold ContDiff

namespace Submission.Obl.Weinstein__circleRootDetectedOnSurfaces

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {c : CircleCocycle I M}

def chartCover (A : RootCharts c) : Cover M := ⟨A.size, A.U, A.isOpen, A.cover⟩

def Represents (A : RootCharts c) (w : (chartCover A).TwoCochain) : Prop :=
  ∀ i j k, ∀ x ∈ A.U i ∩ A.U j ∩ A.U k, A.defect i j k x = RootCharts.paritySign (w i j k)

-- Adapted from x0044's exists_represents in Pullback.lean on o026 (1c67129).
theorem exists_representative [CompactSpace M] [T2Space M] (c : CircleCocycle I M) :
    ∃ (A : RootCharts c) (w : (chartCover A).TwoCochain), Represents A w := by
  classical
  obtain ⟨A⟩ := exists_rootCharts c
  obtain ⟨B, h⟩ := A.exists_constant_defects
  choose z hz using h
  let w (i j k : Fin B.size) : ZMod 2 := if z i j k = 1 then 0 else 1
  refine ⟨B, w, fun i j k x hx => ?_⟩
  rcases sq_eq_one_iff.mp (B.defect_sq i j k x hx) with h | h <;>
    simp [w, RootCharts.paritySign, h, (hz i j k x hx).symm.trans h]

private theorem paritySign_injective : Function.Injective RootCharts.paritySign := by
  have cases₂ (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
  intro a b
  rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl <;>
    norm_num [RootCharts.paritySign]

theorem cocycle_of_represents {A : RootCharts c} {w : (chartCover A).TwoCochain}
    (hw : Represents A w) : (chartCover A).IsTwoCocycle w := by
  rintro i j k l ⟨x, ⟨⟨⟨hi, hj⟩, hk⟩, hl⟩⟩
  apply paritySign_injective
  simpa only [RootCharts.paritySign_add, hw j k l x ⟨⟨hj, hk⟩, hl⟩,
    hw i j l x ⟨⟨hi, hj⟩, hl⟩, hw i j k x ⟨⟨hi, hj⟩, hk⟩,
    hw i k l x ⟨⟨hi, hk⟩, hl⟩] using A.defect_cocycle i j k l x hi hj hk hl

theorem exactOver_of_signCoboundary {X : Type*} [TopologicalSpace X] {f : X → M}
    {A : RootCharts c} {w : (chartCover A).TwoCochain} (hw : Represents A w)
    (h : HasSignCoboundary A f) : (chartCover A).ExactOver w f := by
  obtain ⟨n, U, r, b, ho, hc, hsub, hb⟩ := h
  let V : Cover X := ⟨n, U, ho, hc⟩
  refine ⟨V, r, hsub, b, ?_⟩
  rintro i j k ⟨x, hx⟩
  apply paritySign_injective
  exact (hw (r i) (r j) (r k) (f x) ⟨⟨hsub i hx.1.1, hsub j hx.1.2⟩, hsub k hx.2⟩).symm.trans
    (hb i j k x hx)

theorem root_of_coboundary {A : RootCharts c} {w : (chartCover A).TwoCochain}
    (hw : Represents A w) (h : (chartCover A).IsCoboundary w) :
    c.HasSquareRootOver I (id : M → M) := by
  obtain ⟨b, hb⟩ := h
  let e (p : A.Edge) := b p.1 p.2
  apply A.hasSquareRoot_of_coboundary (A.coboundary e) _ ⟨e, rfl⟩
  intro t x hx
  exact (hw _ _ _ x hx).trans (congrArg RootCharts.paritySign (hb _ _ _ t.property))

end Submission.Obl.Weinstein__circleRootDetectedOnSurfaces

open Submission.Obl.Weinstein__circleRootDetectedOnSurfaces

theorem Submission.Weinstein.circleRootDetectedOnSurfaces : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] (c : Submission.Lib.TangentCircle.CircleCocycle I M), Submission.Lib.TangentCircle.CircleCocycle.HasSquareRootsOnSurfaces c → Submission.Lib.TangentCircle.CircleCocycle.HasSquareRootOver c I (id : M → M) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ c hsurfaces
  obtain ⟨A, w, hw⟩ := exists_representative c
  obtain ⟨V, r, hsub, hgood⟩ :=
    Submission.Weinstein.finiteGoodOpenRefinement E H I M (chartCover A)
  let B := A.refine V.patch V.isOpen_patch V.cover r hsub
  let v : V.TwoCochain := fun i j k => w (r i) (r j) (r k)
  have hv : Represents B v := fun i j k x hx =>
    hw _ _ _ x ⟨⟨hsub i hx.1.1, hsub j hx.1.2⟩, hsub k hx.2⟩
  obtain ⟨L, hzero, hrestrict⟩ :=
    Submission.Weinstein.goodCoverModTwoPairing M V v hgood (cocycle_of_represents hv)
  apply root_of_coboundary hv
  apply hzero
  apply LinearMap.ext
  intro z
  obtain ⟨s, charts, smooth, compact, hi, hderiv, y, rfl⟩ :=
    Submission.Weinstein.modTwoHomologyFromEmbeddedSurface E H I M z
  have hsign := (root_iff_signCoboundary B hi).mp (hsurfaces s hi hderiv)
  exact hrestrict s (exactOver_of_signCoboundary hv hsign) y
