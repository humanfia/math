import Submission.Obl.Clifford__gaussianFirstBarrier.Transfer
import Submission.Obl.Clifford__gaussianFirstBarrier.Peak

/-! ## Strict inclusion in the first-jet region -/
open Set
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (chart)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripSeed (Seed)
open Submission.Lib.CliffordThinTrial (Sharp)
open Submission.Lib.CliffordTrialChart (Model)
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__gaussianFirstBarrier.Drive

def region : Set Position := {x | |x.2.2.1| ≤ 4e-7 ∧ |x.2.2.2| ≤ 1e-7}

theorem closed : IsClosed region :=
  (isClosed_le continuous_snd.snd.fst.abs continuous_const).inter
    (isClosed_le continuous_snd.snd.snd.abs continuous_const)

theorem enters {x : Position} (h : |x.2.2.1| < 4e-7 ∧ |x.2.2.2| < 1e-7) :
    x ∈ interior region :=
  interior_maximal (s := region) (t := {y : Position | |y.2.2.1| < 4e-7 ∧ |y.2.2.2| < 1e-7})
    (fun _ hy => ⟨hy.1.le,hy.2.le⟩)
    ((isOpen_lt continuous_snd.snd.fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.snd.snd.abs continuous_const)) h

theorem cap {V : Function2} (h : Meets region V) (p) (hp : p ∈ domain) :
    |dr V p| ≤ 1/10^5 ∧ |p.1-1| * |dr V p| ≤ 1/10^6 ∧ |dt V p| ≤ 1/10^6 := by
  obtain ⟨ha,hb⟩ : |dr V p| ≤ 4e-7 ∧ |dt V p| ≤ 1e-7 := h _ hp
  have ht : |p.1-1| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [hp.2,hp.1,abs_nonneg p.2])
  exact ⟨ha.trans (by norm_num),
    (mul_le_of_le_one_left (abs_nonneg _) ht).trans (ha.trans (by norm_num)),hb.trans (by norm_num)⟩

variable {a A f : Function2} {t : ℝ}

/-- The mass and the two derivative caps suffice to control the displacement
via `prepare`. This also gives strict inclusion at the initial parameter. -/
theorem strict (hm : Model CliffordFixed.U a) (h : Sharp a) (ha : Seed a f)
    (hζ : ∀ p, |f p| ≤ 1/10^37) (hh : ∀ p, |f p| ≤ 2/10^30 * |p.2|)
    (hf : ∀ p ∈ domain, |f (chart a p)| ≤ 4/10^45)
    (ht : t ∈ Ioc (0:ℝ) 1) (hA : Amplitude A) (hs : Solves 1 f t A)
    (hM : mass (A-a) ≤ 7/10^68) (hc : Meets region (A-a)) :
    Meets (interior region) (A-a) := by
  have hp := prepare hf h ha hm ht hA hc hs hM
  have hg := Cartesian.core hp hh
  have hr := Spoke.radial_strict hp hζ hg
  exact fun p hq => enters (inside hp hg hr p hq)

end Submission.Obl.Clifford__gaussianFirstBarrier.Drive
