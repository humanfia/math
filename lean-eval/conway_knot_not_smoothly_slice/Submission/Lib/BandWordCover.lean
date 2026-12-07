import Submission.Lib.DiskMeridians

/-! Smooth traces of signed braid words and local sheets over the closed base disk. -/

namespace Submission.Lib.BandWordCover

open LeanEval.KnotTheory Set Function
open scoped ContDiff

noncomputable def turn (t : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (RibbonBoundary.unitCircle t)

/-- A strand of a signed adjacent exchange. The moving points sit still in
collars of both endpoints of the letter interval. -/
noncomputable def exchange {n : ℕ} (g : ℤ) (u : ℝ) (i : Fin n) : ℂ :=
  let t := Real.smoothTransition (2 * u - 1 / 2)
  let w := DiskMeridians.crossingPoint g.natAbs t (i.val + 1)
  (if g < 0 then star w else w) / (n + 2 : ℂ)

/-- The unlabelled trace on the outer face of the bidisk. Each letter uses
one angular interval and all intervals have equal length. -/
noncomputable def wordTrace (n : ℕ) (w : List ℤ) : Set (ℂ × ℂ) :=
  if w = [] then
    Metric.sphere 0 1 ×ˢ range (fun i : Fin n => DiskMeridians.standardPoint i / (n + 2 : ℂ))
  else
    {x | ∃ (j : Fin w.length) (u : ℝ) (i : Fin n), u ∈ Icc 0 1 ∧
      x = (turn ((j.val + u) / w.length), exchange w[j] u i)}

/-- One positively oriented, period-one parametrization per component of K. -/
def Marks {ι : Type*} (γ : ι → ℝ → ℂ × ℂ) (K : Set (ℂ × ℂ)) : Prop :=
  BijOn (fun x : ι × ℝ => γ x.1 x.2) (univ ×ˢ Ico 0 1) K ∧
    ∀ i, ContDiff ℝ ∞ (γ i) ∧ Periodic (γ i) 1 ∧
      ∃ k : ℕ, 0 < k ∧ ∀ t : ℝ, (γ i t).1 = turn (k * t)

/-- The zero-framed solid torus used by BraidedSurface.torusMap. -/
noncomputable def inTorus (x : ℂ × ℂ) : R3 :=
  BraidedSurface.torusMap (fun _ => x.1) (fun _ => x.2) 0

def fiber (S : Set (ℂ × ℂ)) (z : ℂ) : Set ℂ := {w | (z, w) ∈ S}

def boundaryTrace (S : Set (ℂ × ℂ)) : Set (ℂ × ℂ) := {x ∈ S | ‖x.1‖ = 1}

/-- A full fiber neighborhood, also at a regular point of the base circle. -/
def GraphsAt (n : ℕ) (S : Set (ℂ × ℂ)) (a : ℂ) : Prop :=
  ∃ (U : Set ℂ) (f : Fin n → ℂ → ℂ), IsOpen U ∧ a ∈ U ∧
    (∀ i, ContDiffOn ℝ ∞ (f i) U) ∧ ∀ z ∈ U, ‖z‖ ≤ 1 →
      Injective (fun i => f i z) ∧ fiber S z = range (fun i => f i z)

/-- One square sheet plus all the separated constant sheets over its center.
Conjugation changes the sign of the fiber half twist. -/
def SquareAt (n : ℕ) (S : Set (ℂ × ℂ)) (a : ℂ) : Prop :=
  ∃ (c : ℂ) (other : Finset ℂ) (ε : ℝ) (negative : Bool),
    0 < ε ∧ other.card + 2 = n ∧ c ∉ other ∧
      ∀ z ∈ Metric.ball a ε, fiber S z = (other : Set ℂ) ∪
        {w | (w - c) ^ 2 = if negative then star (z - a) else z - a}

/-- An unparametrized connected multisection of degree n with r simple
branch values in the interior. -/
structure SimpleCover (n r : ℕ) (S : Set (ℂ × ℂ)) : Prop where
  compact : IsCompact S
  connected : IsConnected S
  bounds : ∀ x ∈ S, ‖x.1‖ ≤ 1 ∧ ‖x.2‖ < 1
  charts : ∃ V : Finset ℂ, V.card = r ∧ (∀ a ∈ V, ‖a‖ < 1 ∧ SquareAt n S a) ∧
    ∀ a : ℂ, ‖a‖ ≤ 1 → a ∉ V → GraphsAt n S a

end Submission.Lib.BandWordCover
