import Submission.Obl.Configuration__poweredAngularComparison.Stokes
import Submission.Obl.Configuration__poweredAngularComparison.GraphCoordinates
import Submission.Lib.TetrahedronLocalization.Chambers

/-! The comparison on the frozen configuration integrals for a general pair cylinder. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter MeasureTheory
open Submission.Lib TetrahedronIntegral CubicalGraphStokes DiskGraphCalculus ClutchingCylinder
open scoped ContDiff Topology

noncomputable section

def pairRegular (A : ThreeForm (ℝ × PolarChart)) : Prop :=
  ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    ContDiffAt ℝ 1 (pairForm A) z ∧ extDeriv (pairForm A) z = 0

theorem good_graph {A : ThreeForm (ℝ × PolarChart)} (hA : pairRegular A) :
    GoodField (OrderedGapStokes.graph A) := by
  rw [libGraph_eq]
  intro x hx hn
  let a (e : Fin 6) := pull (graphEdge e) (pairForm A)
  have H (e : Fin 6) := hA (graphEdge e x) (hx 0) ⟨hx 1,hx 2⟩ (sub_ne_zero.mp (hn e)).symm
  have hs (e : Fin 6) : ContDiffAt ℝ 1 (a e) x := by
    have hf := (smooth_graphEdge e).contDiffAt (x := x)
    have hd : ContDiffAt ℝ 1 (fderiv ℝ (graphEdge e)) x := hf.fderiv_right (by simp)
    have hL := ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin 3) (G := ℝ) (univ : Set (Coords 19 →L[ℝ] ℝ × PairChart))
    exact (hL.contDiff.contDiffAt.comp x hd).clm_apply ((H e).1.comp x (hf.of_le (by simp)))
  refine ⟨smooth_numbered finProdFinEquiv a hs, ?_⟩
  apply extDeriv_numberedEdgeWedge (n := 17) finProdFinEquiv a (fun e ↦ (hs e).differentiableAt one_ne_zero)
  intro e
  change extDeriv (fun y ↦ (pairForm A (graphEdge e y)).compContinuousLinearMap (fderiv ℝ (graphEdge e) y)) x = 0
  rw [extDeriv_pullback ((H e).1.differentiableAt one_ne_zero) (smooth_graphEdge e).contDiffAt (by simp),(H e).2]
  ext; rfl

private theorem edge_cases (i j : Fin 4) (h : i ≠ j) :
    ∃ e, (edgeLeft e = i ∧ edgeRight e = j) ∨ (edgeLeft e = j ∧ edgeRight e = i) := by
  revert i j
  decide

theorem total_config {x : Coords 19} (hx : x ∈ closedDomain 3) (hn : regular 3 x) :
    OrderedGapStokes.total x ∈ configurations := by
  refine ⟨⟨hx 1,hx 2⟩, ?_⟩
  intro i j he
  by_contra hij
  rw [physicalVertex,physicalVertex] at he
  obtain ⟨e,h | h⟩ := edge_cases i j hij
  · exact hn e (sub_eq_zero.mpr (by simpa only [target,source,Sum.elim_inl,h.1,h.2] using he.symm))
  · exact hn e (sub_eq_zero.mpr (by simpa only [target,source,Sum.elim_inl,h.1,h.2] using he))

theorem zeroSides_of_lib {A : Field} (h : OrderedGapStokes.ZeroSides A) : zeroSides A :=
  fun x hx hn ↦ h x (hx 0) (total_config hx hn)

theorem chartConditions_of_lib (A : Field)
    (h : ∀ O, ∃ B, OrderedGapStokes.Extends O A B ∧ OrderedGapStokes.ZeroFaces O B) :
    ∀ O, ∃ B, chartConditions O A B := by
  intro O
  let Q : OrderedGapStokes.Order := ⟨O.place,O.rank⟩
  obtain ⟨B,he,hb⟩ := h Q
  refine ⟨B,he.1,he.2,?_⟩
  intro j i hi x hx hz
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
  apply hb k _ x hx hz
  cases j with
  | inr v => exact Or.inl (Finset.mem_filter.mp hk).2.1
  | inl e =>
    refine Or.inr ⟨edgeLeft e,edgeRight e,fun he ↦ source_ne_target (.inl e) (congrArg Fin.succ he),?_⟩
    intro g hg
    exact Nat.le_trans (rank_le_peak O hg) (Finset.mem_filter.mp hk).2.1

theorem total_face (t : ℝ) (x : Coords 18) :
    OrderedGapStokes.total (faceMap 0 t x) = WithLp.toLp 2 x := by
  ext j
  change faceMap 0 t x j.succ = x j
  rw [faceMap_time, Fin.cons_succ]

private def embedTime (t : ℝ) (z : Total) : Coords 19 := faceMap 0 t z.ofLp

private theorem embedTime_frame (t : ℝ) (z : Total) (j : Fin 18) :
    fderiv ℝ (embedTime t) z (EuclideanSpace.basisFun (Fin 18) ℝ j) = (0 : Fin 19).removeNth coordinateFrame j := by
  let L := EuclideanSpace.equiv (Fin 18) ℝ
  change fderiv ℝ (faceMap 0 t ∘ L) z _ = _
  rw [fderiv_comp _ ((smooth_faceMap (0 : Fin 19) t).differentiable (by simp) _) L.differentiableAt,
    deriv_faceMap, show fderiv ℝ L z = L.toContinuousLinearMap from L.toContinuousLinearMap.fderiv]
  change faceLinear 0 (L (EuclideanSpace.basisFun (Fin 18) ℝ j)) = _
  have h : L (EuclideanSpace.basisFun (Fin 18) ℝ j) = coordinateFrame j := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [h]
  exact faceLinear_frame _ _

private theorem eval_cartesian_edges {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m k n : ℕ} (b : Fin k × Fin 3 ≃ Fin n)
    (M : Coords m [⋀^Fin n]→L[ℝ] ℝ) (C : Fin k → Coords m [⋀^Fin 3]→L[ℝ] ℝ)
    (D : Fin k → X [⋀^Fin 3]→L[ℝ] ℝ) (L : X →L[ℝ] Coords m)
    (u : Fin n → Coords m) (v : Fin k × Fin 3 → X)
    (hm : M = numberedEdgeWedge b C) (he : ∀ i, (C i).compContinuousLinearMap L = D i)
    (hu : ∀ i, L (v i) = u (b i)) :
    M u = DiskGraphForms.edgeWedge D v := by
  rw [hm, ← funext he, DiskGraphForms.edgeWedge_pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change DiskGraphForms.edgeWedge C (u ∘ b) = DiskGraphForms.edgeWedge C (L ∘ v)
  exact congrArg (DiskGraphForms.edgeWedge C) (funext fun i ↦ (hu i).symm)

private theorem trace_density_total {A : ThreeForm (ℝ × PolarChart)} {η : ThreeForm PolarChart} {t : ℝ}
    (h : EndTrace A t η) {z : Total} (hz : z ∈ configurations) :
    traceValue (OrderedGapStokes.graph A) t z.ofLp = density η z := by
  let P (e : Fin 6) (y : Coords 19) := (y 0,edgeProjection e (OrderedGapStokes.total y))
  have hp (e : Fin 6) : P e = graphEdge e := by
    funext y
    change (y 0,(y 1,y 2),vertex (OrderedGapStokes.total y) (edgeLeft e),vertex (OrderedGapStokes.total y) (edgeRight e)) = _
    rw [physicalVertex,physicalVertex]; rfl
  have hf : DifferentiableAt ℝ (embedTime t) z :=
    ((smooth_faceMap (0 : Fin 19) t).differentiable (by simp) _).comp z
      (EuclideanSpace.equiv (Fin 18) ℝ).differentiableAt
  have he (e : Fin 6) : P e ∘ embedTime t = Prod.mk t ∘ edgeProjection e := by
    funext y
    change (faceMap 0 t y.ofLp 0,edgeProjection e (OrderedGapStokes.total (faceMap 0 t y.ofLp))) = _
    rw [total_face,faceMap_time,Fin.cons_zero]
    rfl
  have hed (e : Fin 6) : (pull (P e) (pairForm A) (embedTime t z)).compContinuousLinearMap
      (fderiv ℝ (embedTime t) z) = pull (edgeProjection e) (interior η) z := by
    have hd : ContDiff ℝ ∞ (edgeProjection e) := by unfold edgeProjection parameter vertex; fun_prop
    have hn : (edgeProjection e z).2.1 ≠ (edgeProjection e z).2.2 :=
      hz.2.ne (fun eq ↦ source_ne_target (Sum.inl e) (congrArg Fin.succ eq))
    change pull (embedTime t) (pull (P e) (pairForm A)) z = _
    rw [Submission.Obl.Configuration__existsClutchingPropagator.pull_compose _ hf
      (hp e ▸ (smooth_graphEdge e).differentiable (by simp) _), he,
      ← Submission.Obl.Configuration__existsClutchingPropagator.pull_compose (g := Prod.mk t) (f := edgeProjection e) _ (hd.differentiable (by simp) z)
        ((differentiableAt_const t).prodMk differentiableAt_id)]
    exact congrArg (fun (w : PairChart [⋀^Fin 3]→L[ℝ] ℝ) ↦ w.compContinuousLinearMap (fderiv ℝ (edgeProjection e) z)) (h _ hz.1 hn)
  unfold traceValue density
  refine eval_cartesian_edges (X := Total) (m := 19) (n := 18) finProdFinEquiv _
    (fun e ↦ pull (P e) (pairForm A) (embedTime t z)) _ (fderiv ℝ (embedTime t) z) _ _ ?_ hed ?_
  · rfl
  · intro i
    exact embedTime_frame t z (finProdFinEquiv i)

theorem trace_density {A : ThreeForm (ℝ × PolarChart)} {η : ThreeForm PolarChart} {t : ℝ}
    (h : EndTrace A t η) {x : Coords 18} (hx : WithLp.toLp 2 x ∈ configurations) :
    traceValue (OrderedGapStokes.graph A) t x = density η (WithLp.toLp 2 x) := by
  simpa only [WithLp.ofLp_toLp] using trace_density_total h hx

theorem ae_domain_config :
    domain 2 =ᵐ[volume] (WithLp.toLp 2 : Coords 18 → Total) ⁻¹' configurations := by
  have hn (i : Fin 18) (t : ℝ) : ∀ᵐ x : Coords 18, x i ≠ t :=
    Measure.ae_eval_ne (fun _ : Fin 18 ↦ (volume : Measure ℝ)) i t
  filter_upwards [ae_generic 18,hn 0 0,hn 0 1,hn 1 0,hn 1 1] with x h h00 h01 h10 h11
  constructor
  · intro hdom
    have hr : regular 3 (faceMap 0 0 x) := by
      intro e he
      have he' := sub_eq_zero.mp he
      rw [point_time,point_time] at he'
      have hh := congrArg (fun a : E ↦ a 0) he'
      exact source_ne_target (.inl e) ((axis_injective h.2 h.1 0) (a₁ := target (.inl e))
        (a₂ := source (.inl e)) hh).symm
    change WithLp.toLp 2 x ∈ configurations
    rw [← total_face 0 x]
    exact total_config (closedDomain_time (left_mem_Icc.mpr zero_le_one)
      (domain_subset_closedDomain 2 hdom)) hr
  · intro hcfg i
    have hbase : (x 0,x 1) ∈ square := hcfg.1
    fin_cases i
    · exact ⟨lt_of_le_of_ne hbase.1.1 h00.symm,lt_of_le_of_ne hbase.1.2 h01⟩
    · exact ⟨lt_of_le_of_ne hbase.2.1 h10.symm,lt_of_le_of_ne hbase.2.2 h11⟩

theorem end_integral_density {A : ThreeForm (ℝ × PolarChart)} {η : ThreeForm PolarChart} {t : ℝ}
    (h : EndTrace A t η) :
    (∫ x in domain 2, traceValue (OrderedGapStokes.graph A) t x) = ∫ z in configurations, density η z := by
  have hm := TetrahedronLocalization.measurableSet_configurations
  let E₀ := (EuclideanSpace.equiv (Fin 18) ℝ).symm
  have he : MeasurableEmbedding (WithLp.toLp 2 : Coords 18 → Total) := E₀.toHomeomorph.measurableEmbedding
  rw [← (PiLp.volume_preserving_toLp (Fin 18)).setIntegral_preimage_emb he (density η) configurations,
    setIntegral_congr_set ae_domain_config]
  exact setIntegral_congr_fun (hm.preimage he.measurable) (fun x hx ↦ trace_density h hx)

theorem comparison_of_chart_data (A : ThreeForm (ℝ × PolarChart)) (η₀ η₁ : ThreeForm PolarChart)
    (hA : pairRegular A) (h₀ : EndTrace A 0 η₀) (h₁ : EndTrace A 1 η₁)
    (hs : OrderedGapStokes.ZeroSides (OrderedGapStokes.graph A))
    (hc : ∀ O, ∃ B, OrderedGapStokes.Extends O (OrderedGapStokes.graph A) B ∧ OrderedGapStokes.ZeroFaces O B) :
    (∫ z in configurations, density η₀ z) = ∫ z in configurations, density η₁ z := by
  rw [← end_integral_density h₀, ← end_integral_density h₁]
  exact (end_integrals_eq (good_graph hA) (zeroSides_of_lib hs) (chartConditions_of_lib _ hc)).symm

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
