import Submission.SphereDegreeClose

open scoped Topology unitInterval

noncomputable section

namespace Submission.SphereDegreeInvariant

open Filter Set
open Submission.SphereDegreeClose
open Submission.SphereDegreeIntegral
open Submission.SphereFineApprox
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- The generalized loop obtained by freezing the time variable of a
boundary-relative homotopy. -/
def homotopySlice
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (H : p.1.HomotopyRel q.1 (Cube.boundary (Fin (m + 1))))
    (s : I) :
    GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m) :=
  ⟨H.toHomotopy.curry s, fun t ht =>
    (H.eq_fst s ht).trans (p.property t ht)⟩

@[simp]
theorem homotopySlice_apply
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (H : p.1.HomotopyRel q.1 (Cube.boundary (Fin (m + 1))))
    (s : I) (t : Fin (m + 1) → I) :
    homotopySlice H s t = H (s, t) :=
  rfl

@[simp]
theorem homotopySlice_zero
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (H : p.1.HomotopyRel q.1 (Cube.boundary (Fin (m + 1)))) :
    homotopySlice H 0 = p := by
  apply GenLoop.ext
  intro t
  simp

@[simp]
theorem homotopySlice_one
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (H : p.1.HomotopyRel q.1 (Cube.boundary (Fin (m + 1)))) :
    homotopySlice H 1 = q := by
  apply GenLoop.ext
  intro t
  simp

/-- The integral degree of controlled approximations of the slices of a
relative homotopy. -/
def sliceDegree
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (H : p.1.HomotopyRel q.1 (Cube.boundary (Fin (m + 1))))
    (s : I) : ℝ :=
  degree (chosenApproximation (homotopySlice H s))

/-- Uniform continuity of a relative homotopy and the close-loop degree
lemma make the degree of its slices locally fixed in time. -/
theorem isLocallyConstant_sliceDegree
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (H : p.1.HomotopyRel q.1 (Cube.boundary (Fin (m + 1)))) :
    IsLocallyConstant (sliceDegree H) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  obtain ⟨δ, hδ, hmodulus⟩ :=
    H.toHomotopy.toContinuousMap.uniform_continuity
      (1 / 4 : ℝ) (by norm_num)
  filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
  apply degree_eq_of_close
  intro t
  apply hmodulus
  simpa [Metric.mem_ball, Prod.dist_eq] using hr

/-- The controlled integral degree is independent of the representative of a
boundary-relative cubical homotopy class. -/
theorem degree_chosenApproximation_eq_of_homotopic
    {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)}
    (hpq : GenLoop.Homotopic p q) :
    degree (chosenApproximation p) =
      degree (chosenApproximation q) := by
  obtain ⟨H⟩ := hpq
  have hdegree :=
    (isLocallyConstant_sliceDegree H).apply_eq_of_preconnectedSpace
      (0 : I) 1
  change
    degree (chosenApproximation (homotopySlice H 0)) =
      degree (chosenApproximation (homotopySlice H 1)) at hdegree
  rw [
    show homotopySlice H 0 = p from homotopySlice_zero H,
    show homotopySlice H 1 = q from homotopySlice_one H] at hdegree
  exact hdegree

/-- Integral degree as a function on the positive-dimensional sphere
homotopy group. -/
def classDegree :
    HomotopyGroup.Pi (m + 1) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m) → ℝ :=
  Quotient.lift
    (fun p => degree (chosenApproximation p))
    (fun _ _ hpq =>
      degree_chosenApproximation_eq_of_homotopic hpq)

@[simp]
theorem classDegree_mk
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    classDegree (Quotient.mk' p) =
      degree (chosenApproximation p) :=
  rfl

end Submission.SphereDegreeInvariant
