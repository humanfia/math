import Submission.Obl.Surgery__cutTorusClutchingPeriod.ConfigurationChart

/- Adapted from this LOT tree, o020, x0089 at f23bbde, GraphChart.lean. -/

/-!
# Naturality of the scalar tetrahedron integral under a disk chart

A relation on distinct pairs suffices. The six edge projections commute
with the simultaneous change of base and fiber coordinates. Their product
picks up the determinant of the configuration coordinate map in exactly
the basis used by the frozen scalar density.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree
open Submission.Lib.DiskGraphForms
open DiskCoordinates RoundDisk Set Function MeasureTheory
open scoped ContDiff

noncomputable section

def diskPairs (a : DiskCoordinates Base) (z : PairChart) : PairChart :=
  (chart z.1, a.map z.1 z.2.1, a.map z.1 z.2.2)

theorem smooth_diskPairs (a : DiskCoordinates Base) : ContDiff ℝ ∞ (diskPairs a) :=
  (smooth_chart.comp contDiff_fst).prodMk
    ((a.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
     (a.smooth.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))

theorem edge_diskChart (a : DiskCoordinates Base) (e : Fin 6) :
    edgeProjection e ∘ diskChart a = diskPairs a ∘ edgeProjection e := by
  funext z
  simp [edgeProjection,diskPairs,(diskChart_blocks a z).1,(diskChart_blocks a z).2]

private theorem wedge_basis_eval {k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : Fin k → X [⋀^Fin 3]→L[ℝ] ℝ) (L : X →L[ℝ] X)
    (b : Module.Basis (Fin k × Fin 3) ℝ X) (v : Fin k × Fin 3 → X) (hv : v = b) (h : ∀ i, A i = (B i).compContinuousLinearMap L) :
    edgeWedge A v = L.det * edgeWedge B v := by
  rw [hv, funext h, edgeWedge_pullback]
  generalize edgeWedge B = W
  have he := congrArg (fun (form : AlternatingMap ℝ X ℝ (Fin k × Fin 3)) ↦
    form (L.toLinearMap ∘ b)) (W.toAlternatingMap.eq_smul_basis_det b)
  change W.toAlternatingMap (L.toLinearMap ∘ b) = LinearMap.det L.toLinearMap * W.toAlternatingMap b
  simpa only [smul_apply, smul_eq_mul, Module.Basis.det_comp, Module.Basis.det_self,
    one_mul, mul_one, mul_comm] using he

private theorem frozen_wedge_eval (A B : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ) (L : Total →L[ℝ] Total)
    (h : ∀ i, A i = (B i).compContinuousLinearMap L) :
    edgeWedge A (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) =
      L.det * edgeWedge B (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) := by
  let b := (EuclideanSpace.basisFun (Fin 18) ℝ).toBasis.reindex
    (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18).symm
  have hb : (fun i : Fin 6 × Fin 3 ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) = b := by
    funext i
    simp [b, Module.Basis.reindex_apply]
  with_reducible_and_instances exact wedge_basis_eval _ B L b _ hb h

/-- The scalar density is natural when the six edge pullbacks use the same tangent map. -/
theorem density_of_edge_pullbacks (η θ : ThreeForm PolarChart) (z w : Total)
    (L : Total →L[ℝ] Total) (h : ∀ i, pull (edgeProjection i) (interior η) z =
      (pull (edgeProjection i) (interior θ) w).compContinuousLinearMap L) :
    density η z = L.det * density θ w := by
  unfold density
  with_reducible_and_instances exact frozen_wedge_eval _ _ L h

/-- Naturality as an equality of top-degree coefficients at an interior configuration. -/
theorem density_chart (a : DiskCoordinates Base) (η θ : ThreeForm PolarChart)
    (hform : ∀ z : PairChart, z.1 ∈ openSquare → z.2.1 ≠ z.2.2 →
      interior η z = pull (diskPairs a) (interior θ) z)
    {z : Total} (hz : z ∈ configurationInterior) :
    density η z = (fderiv ℝ (diskChart a) z).det * density θ (diskChart a z) := by
  let F := diskChart a
  let L := fderiv ℝ F z
  let A (i : Fin 6) := pull (edgeProjection i) (interior θ) (F z)
  have hedge (i : Fin 6) : ContDiff ℝ ∞ (edgeProjection i) := by
    unfold edgeProjection parameter vertex
    fun_prop
  have he (i : Fin 6) :
      pull (edgeProjection i) (interior η) z = (A i).compContinuousLinearMap L := by
    let g := edgeProjection i
    have hn : (g z).2.1 ≠ (g z).2.2 := hz.2.ne (by fin_cases i <;> decide)
    have h := congrArg (fun f : Total → PairChart ↦ fderiv ℝ f z) (edge_diskChart a i)
    rw [fderiv_comp z ((hedge i).differentiable (by simp) _) ((smooth_diskChart a).differentiable (by simp) _),
      fderiv_comp z ((smooth_diskPairs a).differentiable (by simp) _) ((hedge i).differentiable (by simp) _)] at h
    change (interior η (g z)).compContinuousLinearMap (fderiv ℝ g z) = _
    rw [hform (g z) hz.1 hn]
    have hp : g (F z) = diskPairs a (g z) := congrFun (edge_diskChart a i) z
    ext v
    change interior θ (diskPairs a (g z)) (_ ∘ _) = interior θ (g (F z)) (_ ∘ _)
    rw [hp]
    apply congrArg
    exact funext fun j ↦ (DFunLike.congr_fun h (v j)).symm
  exact density_of_edge_pullbacks η θ z (diskChart a z) (fderiv ℝ (diskChart a) z) he

/-- The actual frozen integral agrees with its round chart counterpart. -/
theorem graph_integral_chart (a : DiskCoordinates Base) {r : ℝ} (hr : r < 1)
    (ha : ∀ q ∈ square, FixedOutside (a.map q) r) (η θ : ThreeForm PolarChart)
    (hform : ∀ z : PairChart, z.1 ∈ openSquare → z.2.1 ≠ z.2.2 →
      interior η z = pull (diskPairs a) (interior θ) z) :
    (∫ z in configurations, density η z) = ∫ w in diskConfigurations, density θ w := by
  rw [integral_diskChart a hr ha, setIntegral_congr_set
    Submission.Obl.Configuration__tetrahedronSignedAreaFormula.configurations_ae_interior,
    setIntegral_congr_set Submission.Obl.Configuration__tetrahedronSignedAreaFormula.configurations_ae_interior]
  exact setIntegral_congr_fun Submission.Obl.Configuration__tetrahedronSignedAreaFormula.open_configurationInterior.measurableSet
    (fun _ hz ↦ density_chart a η θ hform hz)

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod
