-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, FamilyIndex.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.EntireRamp
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelFlow

/-! The finite Borel flow carries the two distinct capped action estimates of
the given physical family. All levels on a projected state are physical levels. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FamilyIndex

open Set
open Submission.Lib.FiniteMorseApproximation
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open ProjectiveCell BorelCoordinates
open scoped ContDiff

variable {Q : Type*} (P : Family Q) {L C : ℝ} (iso : P.Isolated L C)

structure Collars (P : Family Q) (L C : ℝ) where
  T : ℝ
  time_nonneg : 0 ≤ T
  window : P.ramps.Window P.block T
  κ : ℝ
  pos : 0 < κ
  leg : ∀ p q : Parameter, |(p.1:ℝ)-(q.1:ℝ)| < κ →
    P.LegBound L T p q C ∧ (p.2 = q.2 → q.1 ≤ p.1 → P.LegBound L T p q 0)

include iso in
theorem has_collars : Nonempty (Collars P L C) := by
  obtain ⟨T,ht,hw,κ,hκ,h⟩ := iso.collars
  exact ⟨⟨T,ht,hw,κ,hκ,h⟩⟩

def potential : C(Parameter × P.Space,ℝ) where
  toFun z := P.action L z.1 z.2
  continuous_toFun := by
    have h₁ := iso.base_cont.comp
      (f := fun z : Parameter × P.Space => (z.1.2,z.2)) (by fun_prop)
    have h₂ := iso.height_smooth.continuous.comp (continuous_snd (X := Parameter) (Y := P.Space))
    exact h₁.add ((((continuous_subtype_val.comp continuous_fst.fst).sub continuous_const).const_mul L).rexp.mul h₂)

theorem invariant (p : Parameter) (z : ℂ) (hz : ‖z‖ = 1) (x : P.Space) :
    potential P iso (p,BorelLift.rotate z x) = potential P iso (p,x) := by
  change P.base _ (rotate _ _) + _ * P.height (rotate _ _) = P.base _ x + _ * P.height x
  rw [iso.base_invariant _ _ hz,iso.height_invariant _ hz]

include iso in
theorem descends (p : Parameter) : Descends (P.flow p) P.block (P.action L p) := by
  intro x t ht hx
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [Flow.map_zero_apply]
  · exact (iso.descent p x t h hx).1

include iso in
theorem equivariance : BorelLift.Equivariant P.ramps := iso.equivariant

abbrev BorelSpace (N : ℕ) := BorelLift.Space (Fin P.realDim → ℝ) (Fin P.complexDim → ℂ) (Coord N)

variable (D : Collars P L C) (N : ℕ)

def observed : C(Parameter × BorelSpace P N,ℝ) :=
  BorelLift.observe (Coord N) (potential P iso) (invariant P iso)

def system : CappedSystem (BorelSpace P N) where
  flow := BorelLift.flow (Coord N) P.ramps (equivariance P iso)
  ramps := BorelLift.family (Coord N) P.ramps (equivariance P iso)
  block := BorelLift.block (Coord N) P.block
  compact := BorelLift.block_compact iso.compact
  closed := BorelLift.block_closed iso.compact.isClosed iso.invariant
  T := D.T
  time_nonneg := D.time_nonneg
  window := BorelLift.window (Coord N) P.ramps (equivariance P iso) iso.invariant D.window
  action p := (observed P iso N).comp ((ContinuousMap.const _ p).prodMk (.id _))
  descends p := BorelLift.descent (Coord N) P.ramps (equivariance P iso) iso.invariant p
    (potential P iso) (invariant P iso) (descends P iso p)

theorem gain {p q : Parameter} {c : ℝ} (h : P.LegBound L D.T p q c) :
    (system P iso D N).LegBound p q c := by
  intro a b ha hb y hy
  obtain ⟨⟨x,w⟩,rfl⟩ := BorelLift.project_open.surjective y
  let R := BorelLift.family (Coord N) P.ramps (equivariance P iso)
  change observed P iso N (q,(R.ramp p q).evolve () a b (BorelLift.project _ _ _ (x,w))) ≤
    observed P iso N (p,BorelLift.project _ _ _ (x,w)) + c
  dsimp only [R]
  erw [BorelLift.family_project (Coord N) P.ramps (equivariance P iso) p q a b x w]
  unfold observed
  rw [BorelLift.observe_project,BorelLift.observe_project]
  apply h a b ha hb x
  intro s hs
  apply (BorelLift.project_mem (W := Coord N) iso.invariant _ w).mp
  simpa only [system,BorelLift.family_project] using hy s hs

def costs (hc : 0 ≤ C) : (system P iso D N).Costs C where
  κ := D.κ
  pos := D.pos
  cost_nonneg := hc
  leg p q h := gain P iso D N (D.leg p q h).1
  down p q h hs ht := gain P iso D N ((D.leg p q h).2 hs ht)

theorem physical {t : unitInterval} {p q : Q} {u v : ℝ}
    (h : ∃ y, (system P iso D N).Crosses (t,P.sample p) (t,P.sample q) u v y) :
    ∃ y, P.Crosses L t p q u v y := by
  obtain ⟨y,hs,hp,hq⟩ := h
  exact BorelLift.physical_crossing (Coord N) P.ramps (equivariance P iso) iso.invariant _ _
    (potential P iso) (invariant P iso) y hs hp hq

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FamilyIndex
