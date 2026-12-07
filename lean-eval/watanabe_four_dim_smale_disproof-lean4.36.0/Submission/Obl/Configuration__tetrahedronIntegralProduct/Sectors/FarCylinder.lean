import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderCoordinates
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarDomain
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FiniteFlux
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarEdge

/-! # Cylinder forms on a sector with one vertex at infinity -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.DiskGraphCalculus
open CylinderSector NormedSpace Set Filter Topology
open scoped ContDiff

noncomputable section

/-- A smooth form on the whole direction space that equals the angular form on
the annulus containing all directions encountered in the one-point end. -/
def cutoffAngular (z : E) : E [⋀^Fin 3]→L[ℝ] ℝ :=
  Real.smoothTransition (8 * ‖z‖ ^ 2 - 1) • DiskAngular.normalizedAngular z

theorem cutoffAngular_eq {z : E} (hz : 1 / 2 ≤ ‖z‖) :
    cutoffAngular z = DiskAngular.normalizedAngular z := by
  rw [cutoffAngular,Real.smoothTransition.one_of_one_le,one_smul]
  nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) hz]

theorem smooth_cutoffAngular : ContDiff ℝ ∞ cutoffAngular := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : cutoffAngular =ᶠ[𝓝 (0:E)] (fun _ ↦ 0) := by
      filter_upwards [Metric.ball_mem_nhds (0:E) (by norm_num : (0:ℝ) < 1/4)] with y hy
      have h : ‖y‖ < 1/4 := by simpa [Metric.mem_ball] using hy
      rw [cutoffAngular,Real.smoothTransition.zero_of_nonpos,zero_smul]
      nlinarith [mul_self_le_mul_self (norm_nonneg y) h.le]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hs := (DiskAngular.smoothAt_angular hz).const_smul (2 * Real.pi ^ 2)⁻¹
    exact (Real.smoothTransition.contDiffAt.comp z
      ((contDiffAt_const.mul (contDiff_norm_sq ℝ (E := E)).contDiffAt).sub contDiffAt_const)).smul hs

namespace FarSector

variable (c : FarSector)

abbrev sector := coordinateSector c.projection.1 c.order c.ranks

/-- Inverse norm and direction of the far vertex. They extend across the
collision between the auxiliary vertex and its finite anchor. -/
def invLength (x : Coord 19) : ℝ := c.sector.scale c.distinct x * ‖c.sector.vector c.distinct x‖
def direction (x : Coord 19) : E := normalize (c.sector.vector c.distinct x)

theorem smoothAt_invLength {x : Coord 19} (hx : c.sector.valid x) :
    ContDiffAt ℝ ∞ c.invLength x :=
  (c.sector.smooth_scale c.distinct).contDiffAt.mul ((contDiffAt_norm ℝ (c.sector.vector_ne c.distinct hx)).comp x
    (c.sector.smooth_vector c.distinct).contDiffAt)

theorem smoothAt_direction {x : Coord 19} (hx : c.sector.valid x) :
    ContDiffAt ℝ ∞ c.direction x := by
  have hn := c.sector.vector_ne c.distinct hx
  have hv := (c.sector.smooth_vector c.distinct).contDiffAt (x := x)
  exact (((contDiffAt_norm ℝ hn).comp x hv).inv (norm_ne_zero_iff.mpr hn)).smul hv

@[simp] theorem norm_direction {x : Coord 19} (hx : c.sector.valid x) :
    ‖c.direction x‖ = 1 := norm_normalize_eq_one_iff.mpr (c.sector.vector_ne c.distinct hx)

theorem invLength_pos {x : Coord 19} (hx : c.sector.valid x) (hr : ∀ l, 0 < c.sector.ratios x l) :
    0 < c.invLength x := mul_pos (sectorScale_pos _ hr _) (norm_pos_iff.mpr (c.sector.vector_ne _ hx))

def decode (x : Coord 19) : Coord 19 := cylinderPack (x 0) (c.toConfiguration (cylinderSpace x))

@[simp] theorem time_decode (x : Coord 19) : c.decode x 0 = x 0 := rfl
@[simp] theorem space_decode (x : Coord 19) : cylinderSpace (c.decode x) = c.toConfiguration (cylinderSpace x) :=
  cylinderSpace_pack _ _

theorem point_eq_position (k : Fin 4) (x : Coord 19) :
    c.sector.point k x = c.position k (cylinderSpace x) := (c.position_eq k _).symm

theorem farPoint_eq (x : Coord 19) (hr : ∀ l, 0 < c.sector.ratios x l) :
    vertex (cylinderSpace (c.decode x)) c.far = (c.invLength x)⁻¹ • c.direction x := by
  have hr' : 0 < c.sector.scale c.distinct x := sectorScale_pos _ hr _
  rw [space_decode,c.vertex_far,← c.point_eq_position,← c.point_eq_position,
    c.sector.chord c.distinct, spatialInversion_smul hr']
  simp only [direction,invLength,NormedSpace.normalize,spatialInversion,EuclideanGeometry.inversion,
    dist_zero_right,one_div,vsub_eq_sub,sub_zero,vadd_eq_add,add_zero,smul_smul,mul_inv_rev]
  ring_nf

theorem nearPoint_eq {k : Fin 4} (hk : k ≠ c.far) (x : Coord 19) :
    vertex (cylinderSpace (c.decode x)) k = c.sector.point k x := by
  rw [space_decode,c.vertex_near hk,c.point_eq_position]

theorem smoothAt_decode {x : Coord 19} (hx : c.sector.valid x) (hr : ∀ l, 0 < c.sector.ratios x l) :
    ContDiffAt ℝ ∞ c.decode x := by
  have hn : c.position c.far (cylinderSpace x) ≠ c.position c.anchor (cylinderSpace x) := by
    rw [← c.point_eq_position,← c.point_eq_position]
    exact c.sector.points_separated c.distinct.symm hx hr
  exact smooth_cylinderPack.contDiffAt.comp x ((contDiff_apply ℝ (fun _ : Fin 19 ↦ ℝ) 0).contDiffAt.prodMk
    (((smoothAt_openFarChart _ _ hn).comp _ c.smooth_auxiliary.contDiffAt).comp x smooth_cylinderSpace.contDiffAt))

variable {p q : SmoothLoop} (H : SmoothFamily p q)

def transformed (k : Fin 4) (x : Coord 19) : E :=
  interpolatedVertex (H.slice (c.sector.time x)) (c.sector.base x) (c.sector.point k x)

theorem smooth_transformed (k : Fin 4) : ContDiff ℝ ∞ (c.transformed H k) :=
  (c.sector.smooth_point k).add (c.sector.smooth_base.fst.smul
    ((H.smooth_motion.comp (c.sector.smooth_time.prodMk (c.sector.smooth_base.snd.prodMk
      (c.sector.smooth_point k)))).sub (c.sector.smooth_point k)))

def crossDirection (k : Fin 4) (x : Coord 19) : E :=
  c.direction x - c.invLength x • c.transformed H k x

theorem smoothAt_crossDirection (k : Fin 4) {x : Coord 19} (hx : c.sector.valid x) :
    ContDiffAt ℝ ∞ (c.crossDirection H k) x :=
  (c.smoothAt_direction hx).sub ((c.smoothAt_invLength hx).smul (c.smooth_transformed H k).contDiffAt)

def crossForm (k : Fin 4) : ThreeForm (Coord 19) := pull (c.crossDirection H k) cutoffAngular

/-- Incident edges are always oriented toward the vertex at infinity.
The symmetric pair trace permits this for either edge ordering. -/
def endEdge (A : ThreeForm (ℝ × PolarChart)) (e : Fin 6) : ThreeForm (Coord 19) :=
  if firstVertex e = c.far then c.crossForm H (lastVertex e)
  else if lastVertex e = c.far then c.crossForm H (firstVertex e)
  else c.sector.edge A (endpoints_distinct e)

def endWedge (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) : Coord 19 [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ :=
  DiskGraphForms.edgeWedge (fun e ↦ c.endEdge H A e x)

def endGraph (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) : Coord 19 [⋀^Fin 18]→L[ℝ] ℝ :=
  reindexSlots finProdFinEquiv (c.endWedge H A x)

theorem smoothAt_endEdge {u : Propagator p} {v : Propagator q} (w : Extension H u v)
    {x : Coord 19} (hx : c.sector.valid x) (e : Fin 6) :
    ContDiffAt ℝ ∞ (c.endEdge H w.form e) x := by
  unfold endEdge
  split_ifs
  · exact smoothAt_pull (c.smoothAt_crossDirection H _ hx) smooth_cutoffAngular.contDiffAt
  · exact smoothAt_pull (c.smoothAt_crossDirection H _ hx) smooth_cutoffAngular.contDiffAt
  · exact c.sector.smoothAt_edge w _ hx

theorem smoothAt_endWedge {u : Propagator p} {v : Propagator q} (w : Extension H u v)
    {x : Coord 19} (hx : c.sector.valid x) : ContDiffAt ℝ ∞ (c.endWedge H w.form) x :=
  smoothAt_edge_product (c.endEdge H w.form) (c.smoothAt_endEdge H w hx)

theorem smoothAt_endGraph {u : Propagator p} {v : Propagator q} (w : Extension H u v)
    {x : Coord 19} (hx : c.sector.valid x) : ContDiffAt ℝ ∞ (c.endGraph H w.form) x :=
  (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)).contDiff.contDiffAt.comp x
    (c.smoothAt_endWedge H w hx)

end FarSector
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
