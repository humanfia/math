import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.LocalEquations
import Submission.Obl.parabolic_basin_boundary_unbranched
import Submission.Obl.parabolic_boundary_conjugacy_germs.Dynamics

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

/-- The usual graph equation has a nonzero vertical germ at every point. -/
lemma graph_equation_nonvertical (b : ℂ → ℂ) (p : ℂ × ℂ) :
    ¬ ∀ᶠ y in 𝓝 p.2, y - b p.1 = 0 := by
  intro he
  have hd : HasDerivAt (fun y : ℂ => y - b p.1) 1 p.2 :=
    (hasDerivAt_id p.2).sub_const (b p.1)
  have hz : HasDerivAt (fun y : ℂ => y - b p.1) 0 p.2 :=
    (hasDerivAt_const p.2 (0 : ℂ)).congr_of_eventuallyEq he
  have h := hd.unique hz
  exact one_ne_zero h

/-- A graph over a neighbourhood has its expected local equation. -/
theorem graph_local_equation {b : ℂ → ℂ} {x : ℂ} {D : Set ℂ}
    (hb : AnalyticAt ℂ b x) (hD : D ∈ 𝓝 x) :
    ∃ h : (ℂ × ℂ) → ℂ, AnalyticAt ℂ h (x, b x) ∧
      (∀ᶠ q in 𝓝 (x, b x), q ∈ (fun t => (t, b t)) '' D ↔ h q = 0) ∧
      ¬ ∀ᶠ y in 𝓝 (b x), h (x, y) = 0 := by
  refine ⟨fun q => q.2 - b q.1, analyticAt_snd.sub (hb.comp analyticAt_fst), ?_,
    graph_equation_nonvertical b (x, b x)⟩
  filter_upwards [continuousAt_fst.eventually hD] with q hq
  constructor
  · rintro ⟨t, ht, he⟩
    cases he
    simp
  · intro he
    exact ⟨q.1, hq, Prod.ext rfl (sub_eq_zero.mp he).symm⟩

/-- An analytic parametrized curve with regular first coordinate is locally a graph.
The source is shrunk before taking its image: this gives an equation for this
branch, without asserting that other branches of a saturation are absent. -/
theorem regular_image_local_equation {f g : ℂ → ℂ} {w : ℂ} {W : Set ℂ}
    (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w)
    (hfd : deriv f w ≠ 0) (hW : W ∈ 𝓝 w) :
    ∃ S : Set ℂ, IsOpen S ∧ w ∈ S ∧ S ⊆ W ∧
      ∃ h : (ℂ × ℂ) → ℂ, AnalyticAt ℂ h (f w, g w) ∧
        (∀ᶠ q in 𝓝 (f w, g w),
          q ∈ (fun t => (f t, g t)) '' S ↔ h q = 0) ∧
        ¬ ∀ᶠ y in 𝓝 (g w), h (f w, y) = 0 := by
  let i := hf.hasStrictDerivAt.localInverse _ _ _ hfd
  have hia : AnalyticAt ℂ i (f w) := hf.analyticAt_localInverse hfd
  have hiw : i (f w) = w := HasStrictFDerivAt.localInverse_apply_image ..
  have hil : ∀ᶠ t in 𝓝 w, i (f t) = t :=
    hf.hasStrictDerivAt.eventually_left_inverse hfd
  obtain ⟨S, hSsub, hSo, hwS⟩ := mem_nhds_iff.mp (inter_mem hW hil)
  have hSW : S ⊆ W := fun t ht => (hSsub ht).1
  have hiS : ∀ t ∈ S, i (f t) = t := fun t ht => (hSsub ht).2
  have hfS : f '' S ∈ 𝓝 (f w) := by
    rw [← hf.hasStrictDerivAt.map_nhds_eq hfd]
    exact Filter.mem_map.mpr <| Filter.mem_of_superset (hSo.mem_nhds hwS)
      (fun t ht => mem_image_of_mem f ht)
  have hga : AnalyticAt ℂ (fun t => g (i t)) (f w) := by
    apply AnalyticAt.comp _ hia
    simpa only [hiw] using hg
  have himage : (fun t => (f t, g t)) '' S =
      (fun t => (t, g (i t))) '' (f '' S) := by
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨f t, mem_image_of_mem f ht, by simp only [hiS t ht]⟩
    · rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by simp only [hiS t ht]⟩
  obtain ⟨h, ha, he, hv⟩ := graph_local_equation hga hfS
  rw [hiw] at ha he hv
  exact ⟨S, hSo, hwS, hSW, h, ha, by simpa only [himage] using he, hv⟩

/-- Every finite forward image of the initial graph has a regular analytic
branch at each point parametrized by the basin frontier. This does not yet
assert a local equation for the closure of the union of all images. -/
theorem frontier_iterate_image_branch {c z : ℂ} {U V : Set ℂ}
    (hU : U = connectedComponentIn
      (interior {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hc : c ∈ U) (hV : IsOpen V) (hUV : closure U ⊆ V)
    {E : ℂ → ℂ} (hE : AnalyticOnNhd ℂ E V) {w : ℂ}
    (hw : w ∈ frontier U) (n : ℕ) :
    ∃ S : Set ℂ, IsOpen S ∧ w ∈ S ∧ S ⊆ V ∧
      ∃ h : (ℂ × ℂ) → ℂ,
        AnalyticAt ℂ h ((Tantibar c)^[10 * n] w,
          (Tantibar (starRingEnd ℂ c))^[10 * n] (E w)) ∧
        (∀ᶠ q in 𝓝 ((Tantibar c)^[10 * n] w,
            (Tantibar (starRingEnd ℂ c))^[10 * n] (E w)),
          q ∈ (fun t => ((Tantibar c)^[10 * n] t,
            (Tantibar (starRingEnd ℂ c))^[10 * n] (E t))) '' S ↔ h q = 0) ∧
        ¬ ∀ᶠ y in 𝓝 ((Tantibar (starRingEnd ℂ c))^[10 * n] (E w)),
          h ((Tantibar c)^[10 * n] w, y) = 0 := by
  have hwV : w ∈ V := hUV (frontier_subset_closure hw)
  apply regular_image_local_equation
  · exact parabolic_boundary_conjugacy_germs.analytic_tantibar_ten_mul c n w (mem_univ w)
  · exact (parabolic_boundary_conjugacy_germs.analytic_tantibar_ten_mul
      (starRingEnd ℂ c) n (E w) (mem_univ _)).comp (hE w hwV)
  · exact parabolic_basin_boundary_unbranched.deriv_iterate_ne_zero hU hc hw n
  · exact hV.mem_nhds hwV

end Submission.Obl.basin_graph_saturation_local_equations
