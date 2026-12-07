import Submission.Seed.Quadrisecant.Basic
import Submission.Seed.Quadrisecant.StandardCircle
import Submission.Seed.Quadrisecant.DirtySet
import Submission.Seed.Quadrisecant.ChordArc
import Submission.Seed.Quadrisecant.LocalGraph
import Submission.Seed.Quadrisecant.TrigApprox
import Submission.Seed.Quadrisecant.ChildA
import Submission.Seed.Quadrisecant.Hex
import Submission.Seed.Quadrisecant.StripPath
import Submission.Seed.Quadrisecant.C1Family
import Submission.Seed.Quadrisecant.Reparam
import Submission.Seed.Quadrisecant.PlanarCircle
import Submission.Seed.Quadrisecant.Frames

/-!
# Seed library for `smooth_knot_has_quadrisecant` (umbrella module)

Namespace `Submission.Seed.Quadrisecant`. See the seed package's `NOTES.md` for the route
(δ-clean chord band) and what each module is for.

* `Basic`: regularity of `IsSmoothKnot`, injectivity mod `2π`, the `HasQuadrisecant` bridges,
  the farthest point (P3, P5, B1c).
* `StandardCircle`: `standardCircle_isSmoothKnot`, x-axis rotations (B2g ingredients).
* `DirtySet`: δ-dirty chords form a closed periodic set; unique, continuous hit point (B1b).
* `ChordArc`: uniform chord–arc bound and C¹ stability of embeddings (A1).
* `LocalGraph`: speed bounds, uniform continuity, local graph lemma (B2a).
* `TrigApprox`: trigonometric polynomials, Stone–Weierstrass on the cylinder, analytic periodic
  approximation in `C¹_t` (A2, scalar).
* `ChildA`: vector A2, endpoint correction A3, and child A `isUnknotted_of_c1_isotopy`.

Ported from our team's earlier runs (see `NOTES.md` §2b and the manifest provenance):

* `Hex`: the Hex lemma on a triangulated grid, `qsc_strip_finite_rectangular_crossing` (B1a).
* `StripPath`: polygonal chain in a closed strip ⇒ bottom-to-top path with interior in the open
  strip, `qsc_strip_polygonal_trimming` (B1d).
* `C1Family`: pasting and reparametrizing C¹ families, affine transport, strip-family C¹
  stability `uniform_c1_stability`, chord estimates (B2b–B2d, B2g).
* `Reparam`: linear homotopy of orientation-preserving circle reparametrizations, C¹ version
  (B2g).
* `PlanarCircle`: planar circle data, circles in a C¹ embedded disk, C¹ gluing (B2f/B2g).
* `Frames`: plane QR normalisation, reflections, orthonormal frames (B2g).
-/
