-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TraceChart.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.ChartEntry
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.DiskCharacters

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open ColorBundle ColorBundle.Charts PortColors
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical
noncomputable section

attribute [local instance] boundaryFintype ColorBundle.finiteGen ColorBundle.fiberFinite Wiring.finiteLift

def Recorded (n a b : ℕ) : Prop :=
  ∃ h : Specification (edges n [a,b]) (circles n [a,b]) id,
    finalChart (partner (n := n) a) (partner b) = maskChart n a b h

theorem Recorded.count {n a b : ℕ} (h : Recorded n a b) :
    (finalChart (partner (n := n) a) (partner b)).count = (circles n [a,b]).length :=
  congrArg ClosedChart.count h.choose_spec

theorem Matchings.trace_chart (m : Matchings) {n : ℕ} (a b r s : Fin n → Fin n)
    (ha : a = partner m.leftSource) (hb : b = partner m.leftTarget)
    (hr : r = partner m.rightSource) (hs : s = partner m.rightTarget)
    (src : Recorded n m.leftSource m.rightSource) (dst : Recorded n m.leftTarget m.rightTarget)
    (f g : (Fin n → Bool) → ℂ) (x y : ℕ) :
    (∑ u : {c : Fin n → Bool // (Fits b c ∧ Fits s c) ∧ (Fits a c ∧ Fits r c)},
        tensorCoeff ((finalChart b s).colors ⟨u.val,u.property.1⟩) (fun j => y.testBit j) *
          (f u.val * g u.val) *
        dualTensorCoeff ((finalChart a r).colors ⟨u.val,u.property.2⟩) (fun j => x.testBit j)) =
      m.trace n x y f g := by
  subst a b r s
  unfold trace
  apply Fintype.sum_equiv (overlapEdges n m.leftSource m.leftTarget m.rightSource m.rightTarget)
  intro u
  rw [tensor_mask _ dst.choose dst.choose_spec, dual_mask _ src.choose src.choose_spec]
  rfl

def joinedPoint {n : ℕ} {E : Type} (X Y : ColorBundle (Fin n)) {φ : E → Bool}
    (p : Pair (finalCharts n E) X Y φ) (l : ℕ) : (joined (finalCharts n E) X Y).Fiber φ :=
  ((groupJoined (finalCharts n E) X Y φ).symm ⟨p,fun k => l.testBit k⟩)

theorem Matchings.glue_trace (m : Matchings) {n : ℕ} {E : Type} {X X' Y Y' : ColorBundle (Fin n)}
    (f : X.Hom X') (g : Y.Hom Y')
    (v : (Fin n → Bool) → X'.Gen → X.Gen → ℂ) (w : (Fin n → Bool) → Y'.Gen → Y.Gen → ℂ)
    (hf : ∀ φ (z : X'.Fiber φ) (a : X.Fiber φ), f φ z a = v φ z.val a.val)
    (hg : ∀ φ (z : Y'.Fiber φ) (a : Y.Fiber φ), g φ z a = w φ z.val a.val)
    {φ : E → Bool} (z : Pair (finalCharts n E) X' Y' φ) (a : Pair (finalCharts n E) X Y φ)
    (ha : X.mate a.val.1 = partner m.leftSource) (hb : X'.mate z.val.1 = partner m.leftTarget)
    (hr : Y.mate a.val.2 = partner m.rightSource) (hs : Y'.mate z.val.2 = partner m.rightTarget)
    (src : Recorded n m.leftSource m.rightSource) (dst : Recorded n m.leftTarget m.rightTarget)
    (y x : ℕ) :
    Join.map (glue (finalCharts n E) X Y) (glue (finalCharts n E) X' Y') f g φ
        (joinedPoint X' Y' z y) (joinedPoint X Y a x) =
      m.trace n x y (fun c => v c z.val.1 a.val.1) (fun c => w c z.val.2 a.val.2) := by
  unfold joinedPoint
  rw [final_glued_entry f g v w hf hg]
  exact m.trace_chart (X.mate a.val.1) (X'.mate z.val.1) (Y.mate a.val.2) (Y'.mate z.val.2)
    ha hb hr hs src dst (fun c => v c z.val.1 a.val.1) (fun c => w c z.val.2 a.val.2) x y

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
