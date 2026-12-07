-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Collar.lean.
import Submission.Lib.SquareTubeGeometry.Concentric
import Submission.Lib.TorusChartGluing

/-! Two angular coordinates and an open transverse coordinate on a chart frontier. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Topology Metric LeanEval.KnotTheory Submission.Lib.PolyhedralTorus
  Submission.Lib.SquareTubeGeometry Submission.Lib.TorusChartGluing

abbrev Torus := Square × Square

local instance : Nonempty Square := ⟨⟨(1, 0), by simp [Prod.norm_def]⟩⟩

/-- Polar coordinates in the transverse punctured plane, with logarithmic radius. -/
private def normalPolar : Square × ℝ ≃ₜ ({0}ᶜ : Set Plane) :=
  ((Homeomorph.refl Square).prodCongr Real.expOrderIso.toHomeomorph).trans
    (homeomorphUnitSphereProd Plane).symm

private def normalPoint (q : Square × ℝ) : Plane := normalPolar q

private theorem normalPoint_apply (q : Square × ℝ) :
    normalPoint q = Real.exp q.2 • q.1.val := by
  change ((homeomorphUnitSphereProd Plane).symm (q.1, Real.expOrderIso q.2)).val = _
  rw [homeomorphUnitSphereProd_symm_apply_coe, Real.coe_expOrderIso_apply]

private theorem normalPoint_open : IsOpenEmbedding normalPoint :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp normalPolar.isOpenEmbedding

/-- The transverse coordinate is the logarithm of depth. Its zero section
is the frontier of the model tube. -/
def modelCollar : OpenPartialHomeomorph (Torus × ℝ) R3 :=
  let e := (OpenPartialHomeomorph.refl Square).prod
    (normalPoint_open.toOpenPartialHomeomorph normalPoint)
  (Homeomorph.prodAssoc Square Square ℝ).toOpenPartialHomeomorph.trans (e.trans squareChart)

theorem modelCollar_apply (a : Torus) (t : ℝ) :
    modelCollar (a, t) = shellPoint (Real.exp t) a := by
  change squareChart (a.1, normalPoint (a.2,t)) = _
  rw [normalPoint_apply]
  rfl

theorem modelCollar_source (a : Torus) {t : ℝ} (h : Real.exp t < 2) :
    (a, t) ∈ modelCollar.source := by
  refine ⟨trivial, ⟨trivial, trivial⟩, ?_⟩
  change (a.1, normalPoint (a.2,t)) ∈ squareChart.source
  rw [normalPoint_apply]
  apply productDisk_source h
  refine ⟨trivial, mem_closedBall_zero_iff.mpr ?_⟩
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mem_sphere_zero_iff_norm.mp a.2.property]

/-- The fixed-radius torus inherits its two angular coordinates from the collar. -/
def levelHomeomorph {r : ℝ} (hr : 0 < r) (h₂ : r < 2) :
    Torus ≃ₜ frontier (sublevel r) :=
  let f (a : Torus) := (a, Real.log r)
  have hs : MapsTo f univ modelCollar.source := fun a _ =>
    modelCollar_source a ((Real.exp_log hr).symm ▸ h₂)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hc : Continuous (shellPoint r) := by
    have h := continuousOn_univ.mp (modelCollar.continuousOn.comp hf.continuousOn hs)
    exact h.congr (fun a => (modelCollar_apply a _).trans (by rw [Real.exp_log hr]))
  ((hc.isClosedEmbedding (shellPoint_injective hr h₂)).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (range_shellPoint hr h₂))

theorem chart_frontier {D : Set R3} (p : Chart D) :
    p.coord '' frontier tube = frontier p.carrier := by
  have hi : p.coord.IsImage tube p.carrier := by
    intro x hx
    exact ⟨fun ⟨y,hy,he⟩ => p.coord.injOn (p.definedOn hy) hx he ▸ hy, mem_image_of_mem _⟩
  have h₀ := model_tube_compact.isClosed.frontier_subset.trans p.definedOn
  have h₁ : frontier p.carrier ⊆ p.coord.target :=
    (chart_carrier_compact p).isClosed.frontier_subset.trans
      (image_subset_iff.mpr fun _ hx => p.coord.map_source (p.definedOn hx))
  simpa only [inter_eq_right.mpr h₀, inter_eq_right.mpr h₁] using hi.frontier.image_eq

/-- An open chart of a neighborhood of the whole embedded frontier, with
parameter zero exactly on that frontier. -/
theorem chart_bicollar {D : Set R3} (p : Chart D) :
    ∃ b : OpenPartialHomeomorph (Torus × ℝ) R3,
      (∀ a, (a, 0) ∈ b.source) ∧ range (fun a => b (a, 0)) = frontier p.carrier := by
  have h₁ : (1 : ℝ) < 2 := by norm_num
  have hzero (a : Torus) : modelCollar (a, 0) = shellPoint 1 a := by simp [modelCollar_apply]
  have hfront : range (fun a : Torus => modelCollar (a, 0)) = frontier tube := by
    simpa only [hzero, sublevel_one] using range_shellPoint zero_lt_one h₁
  refine ⟨modelCollar.trans p.coord, fun a => ⟨modelCollar_source _ (by simp), ?_⟩, ?_⟩
  · exact p.definedOn (model_tube_compact.isClosed.frontier_subset (hfront ▸ mem_range_self a))
  · change range (p.coord ∘ (fun a : Torus => modelCollar (a, 0))) = _
    rw [range_comp, hfront, chart_frontier]

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
