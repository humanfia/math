import Submission.Lib.MeridianLinks.PlaneMeridians
import Submission.Lib.StaticSurgeryCoordinates
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Physical meridian moments of a trivalent surgery vertex

Adapted from: here:o050

The two motions have a common return across their deletion parameters. A
leg is evaluated with the flag of the opposite room held at its prescribed
value. The moments integrate the resulting normalized meridians on the
whole drilled page in numbered Cartesian coordinates.
-/

namespace Submission.Lib.SurgeryVertex

open Set Filter Metric MeasureTheory
open Submission.Lib.MeridianLinks.PlaneMeridians
open scoped ContDiff unitInterval ComplexConjugate Topology

noncomputable section

abbrev V := WithLp 2 (ℂ × ℝ)
abbrev Page := ℝ × V
abbrev Controls := ℝ × ℝ × ℝ

-- From TypeIPush and StaticDeletions on o050/x0153, adapted in turn
-- from o005/x0068, TypeIPush.lean. The spatial endpoint is shared.
def wordCenter (t : I) : V := WithLp.toLp 2 ((commutator t).val, 0)

structure Push where
  r : ℝ
  R : ℝ
  positive : 0 < r
  small : r ≤ 1/4
  room : 1 + r < R
  move : I → Equiv.Perm V
  continuous : Continuous (fun z : I × V ↦ move z.1 z.2)
  continuous_inv : Continuous (fun z : I × V ↦ (move z.1).symm z.2)
  smooth : ∀ t, ContDiff ℝ ∞ (move t)
  smooth_inv : ∀ t, ContDiff ℝ ∞ (move t).symm
  start : move 0 = Equiv.refl V
  translate : ∀ t x, ‖x‖ ≤ r → move t x = wordCenter t + x
  exterior : ∀ t x, R-r ≤ ‖x‖ → move t x = x
  tunnels : ∀ t x a, a = 1 ∨ a = -1 → ‖x.fst-a‖ ≤ 2*r → move t x = x

def coords (p : I × I × I) : Controls := (p.1,p.2.1,p.2.2)

structure Stationary where
  push : Push
  perm : Controls → Equiv.Perm V
  smooth : ContDiff ℝ ∞ (fun z : Controls × V ↦ perm z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : Controls × V ↦ (perm z.1).symm z.2)
  start : ∀ m b, perm (coords (m,b,0)) = Equiv.refl V
  finish : ∀ m b, perm (coords (m,b,1)) = push.move 1
  far : ∀ p x, push.R - push.r ≤ ‖x‖ → perm (coords p) x = x
  translates : ∀ p, ∃ a, ∀ x, ‖x‖ ≤ push.r → perm (coords p) x = a+x
  mark : ∀ b t x, ‖x‖ ≤ push.r → perm (coords (1,b,t)) x = x
  tunnel : ∀ (b : Bool) m t x, ‖x.fst-kept b‖ ≤ 2*push.r →
    perm (coords (m,if b then 1 else 0,t)) x = x
  common : ∀ b t x z, z = 1 ∨ z = -1 → ‖x.fst-z‖ ≤ 2*push.r →
    perm (coords (0,b,t)) x = x

namespace MovingCenter

-- Center and its two fillings from TypeIISurface, TypeIIPush and
-- TypeIIFillings on o050/x0153, originating on o005/x0068.
private def bump : ContDiffBump (0 : ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
private def wide : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩
private def denom (z : ℂ) := ‖z‖^2 + (bump z)^2
private def scale (z : ℂ) := 2 * bump z / denom z
private def horiz (z : ℂ) := scale z • z
private def height (z : ℂ) := (‖z‖^2 - (bump z)^2) / denom z
private def left (w : ℂ) := w+3
private def right (w : ℂ) := -conj (w-3)
private def offset (w : ℂ) := (2*Real.pi)*wide (w-3)
def cover (w : ℂ) : ℂ × ℝ :=
  ((offset w : ℂ) + horiz (left w) + horiz (right w), height (left w) + height (right w)-1)
def project (q : ℂ × ℝ) : V := WithLp.toLp 2 (Complex.exp (q.1*Complex.I),q.2)
def surface (w : ℂ) : V := project (cover w)
def mark : V := WithLp.toLp 2 (1,1)
def peg : V := WithLp.toLp 2 (1,0)
def unshifted (w : ℂ) : V :=
  project (horiz (left w)+horiz (right w), height (left w)+height (right w)-1)
def eraseWhisker (z : ℝ × ℂ) : V := (1-z.1) • surface z.2 + z.1 • unshifted z.2
private def foldReal (x : ℝ) := (2*Real.smoothTransition ((x+1)/2)-1)*x
private def fold (w : ℂ) : ℂ := ⟨foldReal w.re,w.im⟩
def erasePair (p : ℝ × ℂ) : V := unshifted (fold p.2 + ((8*p.1 : ℝ):ℂ))
def erasePeg (p : ℝ × ℂ) : V := project ((1-p.1) • cover p.2 + p.1 • ((0,1) : ℂ × ℝ))
def eraseTunnel (p : ℝ × ℂ) : V :=
  eraseWhisker (Real.smoothTransition (3*p.1),p.2) +
    (erasePair (Real.smoothTransition (3*p.1-2),p.2) - unshifted p.2)

def coordinate (p : ℝ × ℝ) : ℂ :=
  ((16*p.1-8 : ℝ) : ℂ) + ((16*p.2-8 : ℝ) : ℂ)*Complex.I

abbrev Q := (ℝ × ℝ) × ℝ

def fillingTrack (b : Bool) (q : Q) : V := (if b then eraseTunnel else erasePeg)
  (q.1.1,coordinate (q.1.2,q.2))

abbrev Params := ℝ × Q

def centers (z : Params) : V :=
  (1 - z.1) • fillingTrack false z.2 + z.1 • fillingTrack true z.2

end MovingCenter

-- CoherentDeletions.Motion on o050/x0153.
structure Moving where
  r : ℝ
  positive : 0 < r
  small : r ≤ 1/8
  R : ℝ
  room : 2+r < R
  move : MovingCenter.Params → Equiv.Perm V
  smooth : ContDiff ℝ ∞ (fun z : MovingCenter.Params × V ↦ move z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : MovingCenter.Params × V ↦ (move z.1).symm z.2)
  common : ∀ b s t, move (b,(0,s),t) = move (0,(0,s),t)
  trivial : ∀ b s t, move (b,(1,s),t) = Equiv.refl V
  start : ∀ b u s, move (b,(u,s),0) = Equiv.refl V
  seam : ∀ b u s t, s ≤ 1/8 ∨ 7/8 ≤ s → move (b,(u,s),t) = Equiv.refl V
  translate : ∀ (b u s t : I) v, ‖v‖ ≤ r →
    move (b,(u,s),t) (MovingCenter.mark+v) = MovingCenter.centers (b,(u,s),t) + v
  exterior : ∀ (b u s t : I) x, R-r ≤ ‖x‖ → move (b,(u,s),t) x = x
  tunnel : ∀ (u s t : I) x, ‖x.fst‖ ≤ 2*r → move (0,(u,s),t) x = x
  peg_fixed : ∀ (u s t : I) x, ‖x-MovingCenter.peg‖ ≤ 2*r → move (1,(u,s),t) x = x

/-- The names refer to the three choices of a retained leaf. For a
stationary vertex the peg label denotes the positive tunnel. -/
inductive Leaf where
  | mark | peg | tunnel
  deriving DecidableEq

def Leaf.bits : Leaf → ℝ × ℝ
  | .mark => (1,0)
  | .peg => (0,1)
  | .tunnel => (0,0)

def radius (r : ℝ) : Leaf → ℝ
  | .mark => r/2
  | _ => r

def clearance (moving : Bool) (c : Leaf) (v : V) : ℝ :=
  match moving, c with
  | false, .mark => ‖v‖
  | false, .peg => ‖v.fst-1‖
  | false, .tunnel => ‖v.fst-(-1)‖
  | true, .mark => ‖v-MovingCenter.mark‖
  | true, .peg => ‖v-MovingCenter.peg‖
  | true, .tunnel => ‖v.fst‖

def slab (R : ℝ) : Set Page := Icc 0 1 ×ˢ closedBall 0 R

def body (moving : Bool) (r R : ℝ) : Set Page :=
  {p | p ∈ slab R ∧ ∀ c, radius r c ≤ clearance moving c p.2}

/-- Smooth controls on the local page. The global placements can choose
different controls. Only the germs near the deleted holes are prescribed. -/
structure Flags (moving : Bool) (r R : ℝ) where
  mark : Page → ℝ
  peg : Page → ℝ
  smooth_mark : ContDiff ℝ ∞ mark
  smooth_peg : ContDiff ℝ ∞ peg
  compact_mark : HasCompactSupport mark
  compact_peg : HasCompactSupport peg
  separated : ∀ p, mark p = 0 ∨ peg p = 0
  germ : ∀ c p, p ∈ slab R → clearance moving c p.2 ≤ radius r c →
    (fun y ↦ (mark y,peg y)) =ᶠ[𝓝 p] fun _ ↦ c.bits

abbrev Stationary.Flags (S : Stationary) := SurgeryVertex.Flags false S.push.r S.push.R
abbrev Moving.Flags (M : Moving) := SurgeryVertex.Flags true M.r M.R

-- PairChoice.eitherFlag with the partner in the room of the incident color.
def Flags.controls {b r R} (F : Flags b r R) (p : Page) (c : Leaf) : ℝ × ℝ :=
  (1 - (1-F.mark p)*(1-c.bits.1), 1 - (1-F.peg p)*(1-c.bits.2))

/-- In switched smooth coordinates, the common upper ball factor of the
static extension cancels on the full body, where 0 ≤ height ≤ 1. -/
def Stationary.position (S : Stationary) (F : S.Flags) (on : Bool) (p : Page) (c : Leaf) : V :=
  if on then
    let w := F.controls p c
    (S.perm (Real.smoothTransition w.1,Real.smoothTransition w.2,
      StaticSurgeryCoordinates.level p.1)).symm p.2
  else p.2

/-- The three time paths have identical start and finish. The choice between
fillings can vary with position. From DeletionPath.Motion.path on o050/x0153. -/
def Moving.position (M : Moving) (F : M.Flags) (t : ℝ) (p : Page) (c : Leaf) : V :=
  let w := F.controls p c
  let u := (1-Real.smoothTransition t) * Real.smoothTransition (2*w.1)
  let v := Real.smoothTransition t + (1-Real.smoothTransition t) * Real.smoothTransition (2*w.1-1)
  M.move (Real.smoothTransition w.2,(u,p.1),v) p.2

abbrev Local (n : ℕ) := Fin n → ℝ
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

def pagePoint (x : Local 4) : Page :=
  (x 3, WithLp.toLp 2 ((⟨x 0,x 1⟩ : ℂ),x 2))

def circle (z : ℂ) : Plane := NormedSpace.normalize (WithLp.toLp 2 ![z.re,z.im])
def sphere (v : V) : Space := NormedSpace.normalize (WithLp.toLp 2 ![v.fst.re,v.fst.im,v.snd])

-- From RoundLink/IntrinsicLink.lean on o050/x0153 and MovingVertices.lean
-- on o012/x0027. The exterior product of the two sphere rows is the
-- outward area form divided by 4π, including where the pivot changes.
def circleRow (u : Plane) : Plane →L[ℝ] ℝ :=
  (2*Real.pi)⁻¹ • (u 0 • EuclideanSpace.proj 1 - u 1 • EuclideanSpace.proj 0)

def sphereRows (v : Space) : Fin 2 → Space →L[ℝ] ℝ :=
  let e := fun i : Fin 3 ↦ (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  if v 0 ≠ 0 then ![e 1 - (v 1/v 0) • e 0, (4*Real.pi)⁻¹ • (v 0 • e 2 - v 2 • e 0)]
  else if v 1 ≠ 0 then ![e 2 - (v 2/v 1) • e 1, (4*Real.pi)⁻¹ • (v 1 • e 0)]
  else ![e 0, (4*Real.pi)⁻¹ • (v 2 • e 1)]

def pullCircle {n : ℕ} (c : Local n → Plane) (x : Local n) : Local n →L[ℝ] ℝ :=
  (circleRow (c x)).comp (fderiv ℝ c x)

def pullSphere {n : ℕ} (s : Local n → Space) (x : Local n) (i : Fin 2) : Local n →L[ℝ] ℝ :=
  (sphereRows (s x) i).comp (fderiv ℝ s x)

def rowDet {n : ℕ} (rows : Fin n → Local n →L[ℝ] ℝ) : ℝ :=
  (Matrix.of (fun i j ↦ rows i (Pi.basisFun ℝ (Fin n) j))).det

def Stationary.density (S : Stationary) (F : S.Flags) (on : Bool) (x : Local 4) : ℝ :=
  let point := fun c y ↦ S.position F on (pagePoint y) c
  let a := pullCircle (fun y ↦ circle ((point .tunnel y).fst - (-1))) x
  let b := pullCircle (fun y ↦ circle ((point .peg y).fst - 1)) x
  let v := pullSphere (fun y ↦ sphere (point .mark y)) x
  rowDet ![a,b,v 0,v 1]

def Stationary.moment (S : Stationary) (F : S.Flags) : ℝ :=
  let D := pagePoint ⁻¹' body false S.push.r S.push.R
  (∫ x in D, S.density F true x) - ∫ x in D, S.density F false x

def Moving.density (M : Moving) (F : M.Flags) (x : Local 5) : ℝ :=
  let point := fun c (y : Local 5) ↦ M.position F (y 0) (pagePoint (Fin.tail y)) c
  let a := pullCircle (fun y ↦ circle (point .tunnel y).fst) x
  let b := pullSphere (fun y ↦ sphere (point .peg y - MovingCenter.peg)) x
  let v := pullSphere (fun y ↦ sphere (point .mark y - MovingCenter.mark)) x
  rowDet ![a,b 0,b 1,v 0,v 1]

def Moving.moment (M : Moving) (F : M.Flags) : ℝ :=
  ∫ x in {y : Local 5 | y 0 ∈ Icc 0 1 ∧ pagePoint (Fin.tail y) ∈ body true M.r M.R}, M.density F x

end

end Submission.Lib.SurgeryVertex
