import Submission.Lib.PantsBlock

/-! Smooth tubular coordinates near a core circle and their extension across floor heights. -/

namespace Submission.Lib.TubeGerms

open Set Function LeanEval.KnotTheory KnotTrace
open PantsBlock (Tube)
open scoped ContDiff

/-- Angular and normal parameters in a tube of width r. -/
def solid (r : ℝ) : Set (Plane × Plane) := circle1 ×ˢ {w | radius w < r}

/-- The open domain for testing smoothness after normalizing the angular parameter. -/
def collar (r : ℝ) : Set (Plane × Plane) :=
  {p | 1 / 2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < r}

/-- The regularity and core-image fields of a framing. -/
def Regular (K : Set R3) (s : Tube) : Prop :=
  ContDiffOn ℝ ∞ (attach s) (collar 2) ∧ InjOn (attach s) (collar 2) ∧
  (∀ p ∈ collar 2, Injective (fderiv ℝ (attach s) p)) ∧
  (fun u => s (u, 0)) '' circle1 = K

/-- A continuous logarithm of the first normal column in old tube coordinates q. -/
def HasNormalLog (q : R3 → Plane × Plane) (v : Tube) : Prop :=
  ∃ l : C(circle1, ℂ), ∀ p : circle1, (l p).exp = Complex.equivRealProdCLM.symm
    (fderiv ℝ (fun w : Plane => (q (v (p.val, w))).2) 0 (1, 0))

/-- Complex conjugation on the parameter plane when the sign is reversed. -/
def flip (reverse : Bool) (v : Plane) : Plane :=
  if reverse then (v.1, -v.2) else v

/-- Independent orientation choices on the two handle disks. -/
def signedTube (a b : Bool) (s : Tube) : Tube :=
  fun p => s (flip a p.1, flip b p.2)

/-- A path of tube germs. The attaching maps are jointly smooth on an open
collar of positive width. Each slice has full rank along its embedded core. -/
structure GermPath (K : Set R3) (v s : Tube) where
  H : ℝ → Tube
  width : ℝ
  positive : 0 < width
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × (Plane × Plane) => attach (H z.1) z.2)
    (Ioo (-1 : ℝ) 2 ×ˢ collar width)
  injective_core : ∀ τ ∈ Icc (0 : ℝ) 1, InjOn (fun u => H τ (u, 0)) circle1
  core_in : ∀ τ ∈ Icc (0 : ℝ) 1, MapsTo (fun u => H τ (u, 0)) circle1 K
  regular : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ circle1,
    Injective (fderiv ℝ (attach (H τ)) (u, 0))
  start : EqOn (H 0) v (solid width)
  finish : EqOn (H 1) s (solid width)

/-- An ambient floor diffeomorphism matching the two tube germs on every
attaching height and supported over W above cap depth. -/
structure CollarMatch (W : Set R3) (v s : Tube) where
  map : FourSpace ≃ₜ FourSpace
  smooth : ContDiff ℝ ∞ map
  smooth_inv : ContDiff ℝ ∞ map.symm
  height : ∀ x, (map x).2 = x.2
  fixed : EqOn map id (W ×ˢ Ioi (-2 : ℝ))ᶜ
  width : ℝ
  positive : 0 < width
  match_tube : ∀ p ∈ solid width, ∀ h ∈ Icc (-1 : ℝ) 0, map (v p, h) = (s p, h)

end Submission.Lib.TubeGerms
