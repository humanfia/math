-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/HeightChecks.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.LinearMotion
import Submission.Lib.IntegralPolygonMoves

namespace Submission.Obl.Piccirillo__shearedBandToGrid.HeightChecks

open Submission.Lib.KirbyBands Submission.Lib.KirbyEarChecks
open Submission.Lib.IntegralPolygonMoves (Vertex)
open LinearMotion (Track EdgeTrack trackEdge)

/-- Each vertex has a fixed planar location and two heights. All four
numerators in a row use the same positive denominator. -/
structure Row where
  x : ℤ
  y : ℤ
  z₀ : ℤ
  z₁ : ℤ
  den : ℕ
  deriving Inhabited

def Row.point (r : Row) (last : Bool) : Point :=
  ![(r.x : ℚ)/r.den,(r.y : ℚ)/r.den,((if last then r.z₁ else r.z₀ : ℤ) : ℚ)/r.den]

def Row.track (r : Row) : Track := (r.point false,r.point true)

def score (n : Vertex) (last : Bool) (u : Row) : ℤ :=
  n.x*u.x+n.y*u.y+n.z*(if last then u.z₁ else u.z₀)

private theorem projected (n : Vertex) (b : Bool) (u : Row) :
    project n.vector (u.point b) = (score n b u : ℚ)/u.den := by
  cases b <;> simp [project,Vertex.vector,Row.point,score] <;> ring

private def less (n : Vertex) (b : Bool) (u v : Row) : Prop :=
  score n b u * v.den < score n b v * u.den

private def leq (n : Vertex) (b : Bool) (u v : Row) : Prop :=
  score n b u * v.den ≤ score n b v * u.den

private theorem lt_point {n : Vertex} {b : Bool} {u v : Row} (hu : 0 < u.den) (hv : 0 < v.den)
    (h : less n b u v) : project n.vector (u.point b) < project n.vector (v.point b) := by
  rw [projected,projected,div_lt_div_iff₀ (by exact_mod_cast hu) (by exact_mod_cast hv)]
  exact_mod_cast h

private theorem le_point {n : Vertex} {b : Bool} {u v : Row} (hu : 0 < u.den) (hv : 0 < v.den)
    (h : leq n b u v) : project n.vector (u.point b) ≤ project n.vector (v.point b) := by
  rw [projected,projected,div_le_div_iff₀ (by exact_mod_cast hu) (by exact_mod_cast hv)]
  exact_mod_cast h

private def before (n : Vertex) (b : Bool) (u v x y : Row) : Bool :=
  decide (score n b u*x.den < score n b x*u.den ∧ score n b u*y.den ≤ score n b y*u.den ∧
    score n b v*x.den ≤ score n b x*v.den ∧ score n b v*y.den ≤ score n b y*v.den)

def pair (n : Vertex) (u v x y : Row) : Bool := before n false u v x y && before n true u v x y

private theorem before_sound {n : Vertex} {b : Bool} {u v x y : Row} (hu : 0 < u.den) (hv : 0 < v.den)
    (hx : 0 < x.den) (hy : 0 < y.den) (h : before n b u v x y = true) :
    LinearMotion.before (project n.vector) (u.point b,v.point b) (x.point b,y.point b) = true := by
  obtain ⟨a,c,d,e⟩ := of_decide_eq_true h
  apply decide_eq_true
  exact ⟨lt_point hu hx a,le_point hu hy c,le_point hv hx d,le_point hv hy e⟩

private theorem pair_sound {m : Vertex} {u v x y : Row}
    (hu : 0 < u.den) (hv : 0 < v.den) (hx : 0 < x.den) (hy : 0 < y.den)
    (h : pair m u v x y = true) :
    LinearMotion.separates (m.vector,m.vector) (u.track,v.track) (x.track,y.track) = true := by
  apply LinearMotion.constant_sep
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨before_sound hu hv hx hy h0, before_sound hu hv hx hy h1⟩

/-- A verified fixed plane for each pair of half-open edges keeps the linear
height interpolation embedded at every real time. -/
theorem path_and_simple {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n → Row)
    (den : ∀ i, 0 < (v i).den) (normal : Fin n → Fin n → Vertex)
    (safe : ∀ i j : Fin n, i < j → pair (normal i j) (v i) (v (i+1)) (v j) (v (j+1)) = true) :
    Lib.IntegralPolygonMoves.Path (List.ofFn fun i => (v i).point false)
      (List.ofFn fun i => (v i).point true) ∧ Simple (List.ofFn fun i => (v i).point false) := by
  have good : LinearMotion.Separated (fun i => (v i).track) := by
    intro i j hij
    exact ⟨⟨(normal i j).vector,(normal i j).vector⟩,
      pair_sound (m := normal i j) (u := v i) (v := v (i+1)) (x := v j) (y := v (j+1))
        (den _) (den _) (den _) (den _) (safe i j hij)⟩
  let track := fun i => (v i).track
  have hs := LinearMotion.simple_first (v := track) hn good
  exact ⟨LinearMotion.steps_of_motion hs (LinearMotion.simple_last (v := track) hn good)
    (LinearMotion.motion (v := track) hn good), hs⟩

end Submission.Obl.Piccirillo__shearedBandToGrid.HeightChecks
