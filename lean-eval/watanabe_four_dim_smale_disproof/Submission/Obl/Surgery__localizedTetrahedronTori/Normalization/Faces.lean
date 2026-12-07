-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/Faces.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Slices

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Face

open Submission.Lib TetrahedronIntegral ClutchingCylinder CubicalGraphStokes GraphCutoffFlux
open Surgery__cutTorusClutchingPeriod.Panels
open Configuration__tetrahedronIntegralProduct.Comparison
open Configuration__tetrahedronIntegralProduct.Sectors
open Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section
set_option maxRecDepth 6000

def index (i : Fin 3) : Fin 19 := i.castAdd 16

def pack (i : Fin 3) (b : ℝ) (z : Total) : Coord 19 := (index i).insertNth b (fun j ↦ z j)

private def derivative (i : Fin 3) : Total →L[ℝ] Coord 19 :=
  ContinuousLinearMap.pi ((index i).insertNth (α := fun _ ↦ Total →L[ℝ] ℝ) 0
    (PiLp.proj 2 (fun _ : Fin 18 ↦ ℝ)))

theorem deriv_pack (i : Fin 3) (b : ℝ) (z : Total) : HasFDerivAt (pack i b) (derivative i) z := by
  apply hasFDerivAt_pi.mpr
  intro j
  induction j using (index i).succAboveCases
  · simpa [pack,derivative] using hasFDerivAt_const (𝕜 := ℝ) b z
  · rename_i k
    simpa [pack,derivative] using (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 18 ↦ ℝ) k).hasFDerivAt (x := z)

theorem derivative_basis (i : Fin 3) (k : Fin 18) :
    derivative i (EuclideanSpace.basisFun (Fin 18) ℝ k) = coordinateFrame ((index i).succAbove k) := by
  funext j
  induction j using (index i).succAboveCases
  · simp [derivative,coordinateFrame]
  · rename_i l
    simp [derivative,coordinateFrame,EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.single_apply,Pi.single_apply]

theorem pack_base (i : Fin 3) (b : ℝ) (z : Total) :
    (pack i b z 0, parameter (cylinderSpace (pack i b z))) = base i b (parameter z) := by
  fin_cases i <;> rfl

theorem pack_vertex (i : Fin 3) (b : ℝ) (z : Total) : vertex (cylinderSpace (pack i b z)) = vertex z := by
  funext v
  apply WithLp.ofLp_injective
  funext j
  let k : Fin 18 := ⟨2+4*v.val+j.val,by omega⟩
  have he : (index i).succAbove k = k.succ := Fin.succAbove_of_le_castSucc _ _
    (by change i.val ≤ 2+4*v.val+j.val; omega)
  change (index i).insertNth (α := fun _ : Fin 19 ↦ ℝ) b (fun l : Fin 18 ↦ z l) k.succ = z k
  rw [← he,Fin.insertNth_apply_succAbove]

theorem edge_pack (i : Fin 3) (b : ℝ) (e : Fin 6) :
    cylinderEdge e ∘ pack i b = liftBase (base i b) ∘ edgeProjection e := by
  funext z
  have h := pack_base i b z
  simp only [Function.comp_apply,cylinderEdge,edgeProjection,pack_vertex,liftBase,← h]

theorem pack_slab (i : Fin 3) {b : ℝ} (hb : b ∈ Icc 0 1) {z : Total} :
    pack i b z ∈ cylinderSlab ↔ parameter z ∈ square := by
  change (pack i b z 0,parameter (cylinderSpace (pack i b z))) ∈ cube ↔ _
  rw [pack_base]
  refine ⟨?_,fun h ↦ maps_base i hb h⟩
  intro hm
  fin_cases i
  · exact hm.2
  · exact ⟨hm.1,hm.2.2⟩
  · exact ⟨hm.1,hm.2.1⟩

theorem pack_weight (i : Fin 3) (b : ℝ) (m : ℕ) (z : Total) :
    physicalWeight m (pack i b z) = physicalWeight m (cylinderPack b z) := by
  simp only [physicalWeight,plainCutoff,cylinderScale,pack_vertex,cylinderSpace_pack]

private theorem evaluate_pull {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {k : ℕ} {U : Prism.Form Q k} {V : Prism.Form P k}
    {f : P → Q} {x : P} (eqv : Prism.pull f U x = V x) (v : Fin k → P) :
    U (f x) (fderiv ℝ f x ∘ v) = V x v := congrArg (fun w : P [⋀^Fin k]→L[ℝ] ℝ ↦ w v) eqv

private theorem weighted_eval {n : ℕ} (u : Coord (n+1) → ℝ)
    (G : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (x v) :
    weightedField u G x v = u x * G x v := rfl

private theorem eval_numbered {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k n : ℕ} (e : Fin k × Fin 3 ≃ Fin n) (a b : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin n → P) (w : Fin k × Fin 3 → P) (he : ∀ i, a i = b i) (hw : ∀ i, v (e i) = w i) :
    DiskGraphCalculus.numberedEdgeWedge e a v = DiskGraphForms.edgeWedge b w := by
  change DiskGraphForms.edgeWedge a (fun i ↦ v (e i)) = _
  rw [funext he,funext hw]

private theorem graph_density {A : ThreeForm Polars} {B : ThreeForm PolarChart} (f : Fin 6 → Total → Pairs)
    (z : Total) (h : ∀ e, pull (f e) (pairForm A) z = pull (edgeProjection e) (interior B) z) :
    cylinderGraphForm A f z (EuclideanSpace.basisFun (Fin 18) ℝ) = density B z := by
  unfold cylinderGraphForm density
  apply eval_numbered
  · exact h
  · intro i
    rfl

private theorem graph_evaluate {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (A : ThreeForm Polars) (j : Fin 6 → Q → Pairs)
    (g : Fin 6 → P → Pairs) {f : P → Q} {x : P} (hf : DifferentiableAt ℝ f x)
    (hj : ∀ e, DifferentiableAt ℝ (j e) (f x)) (he : (fun e ↦ j e ∘ f) = g)
    (u : Fin 18 → P) (v : Fin 18 → Q) (hv : fderiv ℝ f x ∘ u = v) :
    cylinderGraphForm A j (f x) v = cylinderGraphForm A g x u := by
  rw [← hv]
  apply evaluate_pull (k := 18) (U := cylinderGraphForm A j) (V := cylinderGraphForm A g)
  exact (AngularGraph.pull_graph A hf hj).trans (congrArg (fun k ↦ cylinderGraphForm A k x) he)

theorem value (A : ThreeForm Polars) (i : Fin 3) (b : ℝ) {z : Total} (hz : z ∈ configurations) :
    cylinderGraphForm A cylinderEdge (pack i b z) ((index i).removeNth coordinateFrame) =
      density (sliced A (base i b)) z := by
  have he : fderiv ℝ (pack i b) z ∘ (EuclideanSpace.basisFun (Fin 18) ℝ) = (index i).removeNth coordinateFrame := by
    rw [(deriv_pack i b z).fderiv]
    exact funext (derivative_basis i)
  refine (graph_evaluate A cylinderEdge (fun e ↦ cylinderEdge e ∘ pack i b) (deriv_pack i b z).differentiableAt
    (fun e ↦ (smooth_cylinderEdge e).differentiable (by simp) _) rfl _ _ he).trans (graph_density _ _ ?_)
  intro e
  show pull (cylinderEdge e ∘ pack i b) (pairForm A) z =
      pull (edgeProjection e) (interior (sliced A (base i b))) z
  rw [edge_pack]
  apply (pull_interior_sliced _ (smooth_base i b) _ _).symm
  · suffices hh : ContDiff ℝ ∞ (edgeProjection e) from hh.differentiable (by simp) _
    unfold edgeProjection vertex parameter
    fun_prop
  · exact hz.2.ne (by fin_cases e <;> decide)

def weighted (A : ThreeForm Polars) (m : ℕ) (j : Fin 19) (b : ℝ) :=
  faceIntegral (physicalLower m) (physicalUpper m)
    (weightedField (n := 18) (physicalWeight m) (cylinderGraphForm A cylinderEdge)) j b

private theorem weighted_eq_of_values (G : OrderedGapStokes.Field) (d : Total → ℝ)
    (i : Fin 3) {b : ℝ} (hb : b ∈ Icc 0 1) (m : ℕ)
    (he : ∀ z ∈ configurations, G (pack i b z) ((index i).removeNth coordinateFrame) = d z) :
    faceIntegral (physicalLower m) (physicalUpper m) (weightedField (n := 18) (physicalWeight m) G)
      (index i) b = ∫ z in configurations, physicalWeight m (cylinderPack b z) * d z := by
  let j := index i
  let S : Set (Coord 18) := Icc (physicalLower m ∘ j.succAbove) (physicalUpper m ∘ j.succAbove)
  let f (y : Coord 18) := physicalWeight m (j.insertNth b y) * G (j.insertNth b y) (j.removeNth coordinateFrame)
  let g (z : Total) := physicalWeight m (cylinderPack b z) * d z
  have hb' : b ∈ Icc (physicalLower m j) (physicalUpper m j) := by
    simpa [physicalLower,physicalUpper,j,index] using hb
  have eqv (y : Coord 18) : S.indicator f y = configurations.indicator g (WithLp.toLp 2 y) := by
    let z : Total := WithLp.toLp 2 y
    have hp : pack i b z = j.insertNth b y := rfl
    have hw : f y = physicalWeight m (pack i b z) * G
      (pack i b z) (j.removeNth coordinateFrame) := rfl
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy,hw]
      have hx : pack i b z ∈ Icc (physicalLower m) (physicalUpper m) := by
        rw [hp]; exact Fin.insertNth_mem_Icc.mpr ⟨hb',hy⟩
      have hq := (pack_slab i hb).mp (physicalBox_subset m hx)
      by_cases h : z ∈ configurations
      · rw [indicator_of_mem h,he z h,pack_weight]
      · rw [indicator_of_notMem h]
        have hn : ¬ Injective (vertex (cylinderSpace (pack i b z))) := by
          rw [pack_vertex]; exact fun hd ↦ h ⟨hq,hd⟩
        rw [(weight_zero_near_collision m hn).self_of_nhds,Pi.zero_apply,zero_mul]
    · rw [indicator_of_notMem hy]
      by_cases h : z ∈ configurations
      · rw [indicator_of_mem h]
        change 0 = physicalWeight m (cylinderPack b z) * d z
        rw [← pack_weight i b]
        by_contra ne
        have hn : physicalWeight m (pack i b z) ≠ 0 := fun hw ↦ ne (by rw [hw,zero_mul])
        have hx := weight_mem_physicalBox m ((pack_slab i hb).mpr h.1) hn
        exact hy (Fin.insertNth_mem_Icc.mp (hp ▸ hx)).2
      · exact (indicator_of_notMem h g).symm
  unfold faceIntegral
  simp only [weighted_eval]
  change (∫ y in S, f y) = ∫ z in configurations, g z
  rw [← integral_indicator measurableSet_Icc,← integral_indicator TetrahedronLocalization.measurableSet_configurations]
  exact (integral_congr_ae (Eventually.of_forall eqv)).trans
    ((PiLp.volume_preserving_toLp (Fin 18)).integral_comp (MeasurableEquiv.toLp 2 (Coord 18)).measurableEmbedding _)

theorem weighted_eq (A : ThreeForm Polars) (i : Fin 3) {b : ℝ} (hb : b ∈ Icc 0 1) (m : ℕ) :
    weighted A m (index i) b = ∫ z in configurations, physicalWeight m (cylinderPack b z) * density (sliced A (base i b)) z := by
  exact weighted_eq_of_values (cylinderGraphForm A cylinderEdge) (density (sliced A (base i b))) i hb m (fun z hz ↦ value A i b (z := z) hz)

def integral (A : ThreeForm Polars) (i : Fin 3) (b : ℝ) :=
  ∫ z in configurations, density (sliced A (base i b)) z

theorem weighted_limit {A} (H : Cylinder A) (i : Fin 3) {b : ℝ} (hb : b ∈ Icc 0 1) :
    Tendsto (fun m ↦ weighted A m (index i) b) atTop (𝓝 (integral A i b)) :=
  (tendsto_weighted_end hb (H.integrable_sliced (smooth_base i b) (maps_base i hb))).congr
    (fun m ↦ (weighted_eq A i hb m).symm)

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Face
