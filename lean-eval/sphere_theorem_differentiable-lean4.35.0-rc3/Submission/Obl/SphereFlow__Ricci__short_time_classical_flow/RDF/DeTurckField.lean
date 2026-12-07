import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.ChristoffelChart
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Smooth

/-!
# The global DeTurck vector field

For a basis `b` of `E` and smooth metrics `h`, `g₀`, the DeTurck vector field
`deTurckField b h g₀ : (x : M) → TangentSpace I x` of `h` relative to the background `g₀`:
at `y` it is the vector `W^k = Σ_ij h^{ij} (Γ(h)^k_ij − Γ(g₀)^k_ij)` computed in the chart at `y`
(`deTVec`, the jet formula `deT` of `RDF/Jet.lean`). By the transformation law of the
Christoffel symbols (`RDF/Christoffel.lean`, `RDF/ChristoffelChart.lean`) the same formula holds
in every chart (`deTurckField_eq`). Results:

* `fldJ0_deTurckField`: in the chart at any `x₀`, at any `y` of its domain, the components of the
  field are `deT` of the coordinate 1-jets of `h` and `g₀`;
* `fldJ1_deTurckField`: their first derivatives are `ddeT` of the coordinate 2-jets;
* `deTurckField_contMDiff`: the field is smooth (`deTurckFields : Fields I M`);
* `deTurckField_jointlySmooth`: for a jointly smooth family `h` on any time set `D`, the family of
  DeTurck fields is jointly smooth on `D × M` (`JointlySmoothField`);
* `rdfJ_quadratic_eq_deTurck`: the bridge `rdfJ_quadratic_eq` instantiated with this field.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology BigOperators

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

variable (b : Module.Basis (Fin d) ℝ E)

/-- **The DeTurck vector field** of `h` relative to the background metric `g₀`: at `y`, the
vector `W^k = Σ_ij h^{ij} (Γ(h)^k_ij − Γ(g₀)^k_ij)` computed in the chart at `y` (in the basis
`b`). By `frameMap_deTVec` it is given by the same formula in every chart. -/
noncomputable def deTurckField (h g₀ : RiemannianMetric (TangentSpace I : M → Type _)) :
    (x : M) → TangentSpace I x :=
  fun y => frameMap I y y (deTVec b h g₀ y (extChartAt I y y))

/-- The DeTurck field, written in the coordinate frame of any chart containing the point. -/
lemma deTurckField_eq (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) {x₀ y : M}
    (hy : y ∈ (chartAt H x₀).source) :
    deTurckField b h g₀ y = frameMap I x₀ y (deTVec b h g₀ x₀ (extChartAt I x₀ y)) :=
  (frameMap_deTVec b h g₀ hh hg₀ hy (mem_chart_source H y)).symm

lemma trivializationAt_frameMap {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (v : E) :
    (trivializationAt E (TangentSpace I) x₀ ⟨y, frameMap I x₀ y v⟩).2 = v := by
  have hb := mem_baseSet_of_mem_chart (I := I) hy
  simp only [frameMap]
  rw [Trivialization.symmL_apply _ hb, Trivialization.apply_mk_symm _ hb]

lemma trivializationAt_deTurckField (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) {x₀ y : M}
    (hy : y ∈ (chartAt H x₀).source) :
    (trivializationAt E (TangentSpace I) x₀ ⟨y, deTurckField b h g₀ y⟩).2 =
      deTVec b h g₀ x₀ (extChartAt I x₀ y) := by
  rw [deTurckField_eq b h g₀ hh hg₀ hy]
  exact trivializationAt_frameMap hy _

/-- In the chart at `x₀`, the DeTurck field is `deTVec` on the whole chart target. -/
lemma chartVector_deTurckField (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    chartVector x₀ (deTurckField b h g₀) z = deTVec b h g₀ x₀ z := by
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    have h0 := (extChartAt I x₀).map_target hz
    rwa [extChartAt_source] at h0
  unfold chartVector
  rw [trivializationAt_deTurckField b h g₀ hh hg₀ hy, (extChartAt I x₀).right_inv hz]

lemma deTVec_contDiffOn (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) (x₀ : M) :
    ContDiffOn ℝ ∞ (deTVec b h g₀ x₀) (extChartAt I x₀).target := by
  have hk := deT_inv_contDiffOn (H0 := metJ0 b h x₀) (H1 := metJ1 b h x₀)
    (B0 := metJ0 b g₀ x₀) (B1 := metJ1 b g₀ x₀)
    (metJ0_contDiffOn b h hh x₀) (metJ1_contDiffOn b h hh x₀) (metJ0_contDiffOn b g₀ hg₀ x₀)
    (metJ1_contDiffOn b g₀ hg₀ x₀) (fun _ hz => metJ0_det_ne_zero b h x₀ hz)
    (fun _ hz => metJ0_det_ne_zero b g₀ x₀ hz)
  unfold deTVec
  exact ContDiffOn.sum fun k _ => (hk k).smul contDiffOn_const

/-! ### The coordinate jets of the DeTurck field -/

/-- **Item 1**: the components of the DeTurck field in the chart at `x₀` are `deT` of the
coordinate jets of `h` and `g₀`. -/
theorem fldJ0_deTurckField (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) (x₀ : M) {y : M}
    (hy : y ∈ (chartAt H x₀).source) :
    fldJ0 b x₀ (deTurckField b h g₀) (extChartAt I x₀ y) =
      deT (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
        (inv (metJ0 b g₀ x₀ (extChartAt I x₀ y))) (metJ1 b g₀ x₀ (extChartAt I x₀ y)) := by
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  funext r
  simp only [fldJ0, chartVector_deTurckField b h g₀ hh hg₀ hz, deTVec, b.repr_sum_self]

/-- **Item 2**: the first derivatives of the components of the DeTurck field in the chart at
`x₀` are `ddeT` of the coordinate 2-jets of `h` and `g₀`. -/
theorem fldJ1_deTurckField (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) (x₀ : M) {y : M}
    (hy : y ∈ (chartAt H x₀).source) :
    fldJ1 b x₀ (deTurckField b h g₀) (extChartAt I x₀ y) =
      ddeT (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
        (metJ2 b h x₀ (extChartAt I x₀ y)) (inv (metJ0 b g₀ x₀ (extChartAt I x₀ y)))
        (metJ1 b g₀ x₀ (extChartAt I x₀ y)) (metJ2 b g₀ x₀ (extChartAt I x₀ y)) := by
  set z := extChartAt I x₀ y with hzdef
  have hz : z ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  have hT := isOpen_extChartAt_target (I := I) x₀
  have hev : chartVector x₀ (deTurckField b h g₀) =ᶠ[𝓝 z] deTVec b h g₀ x₀ := by
    filter_upwards [hT.mem_nhds hz] with z' hz'
    exact chartVector_deTurckField b h g₀ hh hg₀ hz'
  have hf := deT_inv_contDiffOn (H0 := metJ0 b h x₀) (H1 := metJ1 b h x₀)
    (B0 := metJ0 b g₀ x₀) (B1 := metJ1 b g₀ x₀)
    (metJ0_contDiffOn b h hh x₀) (metJ1_contDiffOn b h hh x₀) (metJ0_contDiffOn b g₀ hg₀ x₀)
    (metJ1_contDiffOn b g₀ hg₀ x₀) (fun _ hz => metJ0_det_ne_zero b h x₀ hz)
    (fun _ hz => metJ0_det_ne_zero b g₀ x₀ hz)
  have hfd : ∀ k, DifferentiableAt ℝ (fun z' => deT (inv (metJ0 b h x₀ z')) (metJ1 b h x₀ z')
      (inv (metJ0 b g₀ x₀ z')) (metJ1 b g₀ x₀ z') k) z := fun k =>
    ((hf k).contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
  have hVd : DifferentiableAt ℝ (deTVec b h g₀ x₀) z :=
    ((deTVec_contDiffOn b h g₀ hh hg₀ x₀).contDiffAt (hT.mem_nhds hz)).differentiableAt
      (by simp)
  have hJ0 : ∀ (g : RiemannianMetric (TangentSpace I : M → Type _)), SmoothMetric g →
      ∀ (j a c : Fin d), HasDerivAt (fun τ : ℝ => metJ0 b g x₀ (z + τ • b j) a c)
        (metJ1 b g x₀ z j a c) 0 := fun g hg j a c =>
    hasDerivAt_line (f := fun z' => coordMetric1 g x₀ z' (b a) (b c)) (b j)
      (coordMetric1_differentiableAt g hg x₀ (b a) (b c) hz)
  have hJ1 : ∀ (g : RiemannianMetric (TangentSpace I : M → Type _)), SmoothMetric g →
      ∀ (j a' a c : Fin d), HasDerivAt (fun τ : ℝ => metJ1 b g x₀ (z + τ • b j) a' a c)
        (metJ2 b g x₀ z j a' a c) 0 := fun g hg j a' a c =>
    hasDerivAt_line (f := fun z' => fderiv ℝ (fun z'' => coordMetric1 g x₀ z'' (b a) (b c)) z'
      (b a')) (b j) (fderiv_coordMetric1_differentiableAt g hg x₀ (b a) (b c) (b a') hz)
  funext j r
  simp only [fldJ1]
  rw [hev.fderiv_eq]
  have hL := (LinearMap.toContinuousLinearMap (b.coord r)).hasFDerivAt.comp z hVd.hasFDerivAt
  have hcomp : (LinearMap.toContinuousLinearMap (b.coord r)) ∘ deTVec b h g₀ x₀ =
      fun z' => deT (inv (metJ0 b h x₀ z')) (metJ1 b h x₀ z') (inv (metJ0 b g₀ x₀ z'))
        (metJ1 b g₀ x₀ z') r := by
    funext z'
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      deTVec, b.repr_sum_self]
  rw [hcomp] at hL
  have e1 : b.repr (fderiv ℝ (deTVec b h g₀ x₀) z (b j)) r =
      fderiv ℝ (fun z' => deT (inv (metJ0 b h x₀ z')) (metJ1 b h x₀ z')
        (inv (metJ0 b g₀ x₀ z')) (metJ1 b g₀ x₀ z') r) z (b j) := by
    rw [hL.fderiv]
    rfl
  rw [e1]
  have hline := hasDerivAt_line (b j) (hfd r)
  have hcalc := hasDerivAt_deT_ddeT (H0 := fun τ : ℝ => metJ0 b h x₀ (z + τ • b j))
    (H1 := fun τ : ℝ => metJ1 b h x₀ (z + τ • b j))
    (B0 := fun τ : ℝ => metJ0 b g₀ x₀ (z + τ • b j))
    (B1 := fun τ : ℝ => metJ1 b g₀ x₀ (z + τ • b j))
    (H2 := metJ2 b h x₀ z) (B2 := metJ2 b g₀ x₀ z) (t := 0) j
    (by simp) (by simp) (by simp) (by simp) (hJ0 h hh j) (hJ1 h hh j) (hJ0 g₀ hg₀ j)
    (hJ1 g₀ hg₀ j) (metJ0_det_ne_zero b h x₀ hz) (metJ0_det_ne_zero b g₀ x₀ hz) r
  exact hline.unique hcalc

/-! ### Smoothness -/

/-- **Item 3**: the DeTurck field of a smooth metric is a smooth vector field. -/
theorem deTurckField_contMDiff (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) :
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (deTurckField b h g₀ x)) := by
  intro x
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  rw [(trivializationAt E (TangentSpace I) x).contMDiffAt_section_iff
    (mem_baseSet_of_mem_chart (I := I) hx)]
  have hz : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hV : ContDiffAt ℝ ∞ (deTVec b h g₀ x) (extChartAt I x x) :=
    (deTVec_contDiffOn b h g₀ hh hg₀ x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)
  have hcomp : ContMDiffAt I 𝓘(ℝ, E) ∞ (deTVec b h g₀ x ∘ extChartAt I x) x :=
    hV.comp_contMDiffAt contMDiffAt_extChartAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds hx] with y hy
  exact trivializationAt_deTurckField b h g₀ hh hg₀ hy

/-- The DeTurck field of a smooth metric, as a smooth section. -/
noncomputable def deTurckFields (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) : Fields I M :=
  ⟨deTurckField b h g₀, deTurckField_contMDiff b h g₀ hh hg₀⟩

@[simp] lemma deTurckFields_apply (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀) (x : M) :
    deTurckFields b h g₀ hh hg₀ x = deTurckField b h g₀ x := rfl

/-! ### Joint smoothness for families of metrics -/

lemma metJ0_family_contDiffOn {h : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : Set ℝ} (hh : JointlySmooth h D) (x₀ : M) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => metJ0 b (h p.1) x₀ p.2 i j)
      (D ×ˢ (extChartAt I x₀).target) :=
  coordMetric_contDiffOn h D hh x₀ (b i) (b j)

lemma metJ1_family_contDiffOn {h : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : Set ℝ} (hh : JointlySmooth h D) (x₀ : M) (a i j : Fin d) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => metJ1 b (h p.1) x₀ p.2 a i j)
      (D ×ˢ (extChartAt I x₀).target) := by
  set T := (extChartAt I x₀).target with hTdef
  have hT : IsOpen T := isOpen_extChartAt_target x₀
  have hF := metJ0_family_contDiffOn b hh x₀ i j
  intro q hq
  have hf : ContDiffWithinAt ℝ ∞ (Function.uncurry fun (q' : ℝ × E) (z' : E) =>
      coordMetric1 (h q'.1) x₀ z' (b i) (b j)) (insert q (D ×ˢ T) ×ˢ T) (q, q.2) := by
    have h1 : ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => metJ0 b (h p.1) x₀ p.2 i j) (D ×ˢ T)
        (q.1, q.2) := hF (q.1, q.2) hq
    have h2 : ContDiffWithinAt ℝ ∞ (fun w : (ℝ × E) × E => (w.1.1, w.2))
        (insert q (D ×ˢ T) ×ˢ T) (q, q.2) :=
      (contDiff_fst.fst.prodMk contDiff_snd).contDiffWithinAt
    refine h1.comp (q, q.2) h2 fun w hw => ?_
    rcases hw with ⟨hw1, hw2⟩
    rw [Set.insert_eq_of_mem hq] at hw1
    exact ⟨hw1.1, hw2⟩
  have hd := hf.fderivWithin'' (m := ∞) (g := Prod.snd) contDiffWithinAt_snd
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by
      rw [Set.insert_eq_of_mem hq] at hx
      exact hT.uniqueDiffWithinAt hx.2) (by simp)
    (mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hq.2))
  have hd' := hd.clm_apply (contDiffWithinAt_const (c := b a))
  refine hd'.congr (fun p hp => ?_) ?_
  · simp only [metJ1]
    rw [fderivWithin_of_isOpen hT hp.2]
  · simp only [metJ1]
    rw [fderivWithin_of_isOpen hT hq.2]

lemma deTVec_family_contDiffOn {h : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : Set ℝ} (hh : JointlySmooth h D) (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg₀ : SmoothMetric g₀) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => deTVec b (h p.1) g₀ x₀ p.2)
      (D ×ˢ (extChartAt I x₀).target) := by
  have hB0 : ∀ a c, ContDiffOn ℝ ∞ (fun p : ℝ × E => metJ0 b g₀ x₀ p.2 a c)
      (D ×ˢ (extChartAt I x₀).target) := fun a c =>
    (metJ0_contDiffOn b g₀ hg₀ x₀ a c).comp contDiffOn_snd fun p hp => hp.2
  have hB1 : ∀ e a c, ContDiffOn ℝ ∞ (fun p : ℝ × E => metJ1 b g₀ x₀ p.2 e a c)
      (D ×ˢ (extChartAt I x₀).target) := fun e a c =>
    (metJ1_contDiffOn b g₀ hg₀ x₀ e a c).comp contDiffOn_snd fun p hp => hp.2
  have hk := deT_inv_contDiffOn (H0 := fun p : ℝ × E => metJ0 b (h p.1) x₀ p.2)
    (H1 := fun p : ℝ × E => metJ1 b (h p.1) x₀ p.2) (B0 := fun p : ℝ × E => metJ0 b g₀ x₀ p.2)
    (B1 := fun p : ℝ × E => metJ1 b g₀ x₀ p.2)
    (metJ0_family_contDiffOn b hh x₀) (metJ1_family_contDiffOn b hh x₀) hB0 hB1
    (fun p hp => metJ0_det_ne_zero b (h p.1) x₀ hp.2)
    (fun p hp => metJ0_det_ne_zero b g₀ x₀ hp.2)
  unfold deTVec
  exact ContDiffOn.sum fun k _ => (hk k).smul contDiffOn_const

/-- **Item 4**: the DeTurck field of a jointly smooth family of metrics is jointly smooth. -/
theorem deTurckField_jointlySmooth {h : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : Set ℝ} (hh : JointlySmooth h D) (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg₀ : SmoothMetric g₀) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (deTurckField b (h p.1) g₀ p.2))
      (D ×ˢ Set.univ) := by
  intro p hp
  set x := p.2 with hxdef
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  have hS : D ×ˢ (chartAt H x).source ∈ 𝓝[D ×ˢ univ] p := by
    have h1 : Prod.snd ⁻¹' (chartAt H x).source ∈ 𝓝 p :=
      continuous_snd.continuousAt.preimage_mem_nhds ((chartAt H x).open_source.mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with p' hp' hp'2
    exact ⟨hp'.1, hp'2⟩
  have hloc : (fun p' : ℝ × M => (trivializationAt E (TangentSpace I) x
      (TotalSpace.mk' E p'.2 (deTurckField b (h p'.1) g₀ p'.2))).2) =ᶠ[𝓝[D ×ˢ univ] p]
      fun p' => deTVec b (h p'.1) g₀ x (extChartAt I x p'.2) := by
    filter_upwards [hS] with p' hp'
    exact trivializationAt_deTurckField b (h p'.1) g₀ (hh.slice hp'.1) hg₀ hp'.2
  refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ hloc (hloc.eq_of_nhdsWithin hp)
  have hΨ := deTVec_family_contDiffOn b hh g₀ hg₀ x
  have hι : ContMDiffWithinAt ((modelWithCornersSelf ℝ ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun p' : ℝ × M => (p'.1, extChartAt I x p'.2)) (D ×ˢ (chartAt H x).source) p :=
    contMDiffWithinAt_fst.prodMk_space
      ((contMDiffAt_extChartAt.comp p contMDiffAt_snd).contMDiffWithinAt)
  have hc : ContMDiffWithinAt ((modelWithCornersSelf ℝ ℝ).prod I) 𝓘(ℝ, E) ∞
      ((fun q : ℝ × E => deTVec b (h q.1) g₀ x q.2) ∘
        fun p' : ℝ × M => (p'.1, extChartAt I x p'.2)) (D ×ˢ (chartAt H x).source) p :=
    ContDiffWithinAt.comp_contMDiffWithinAt (f := fun p' : ℝ × M => (p'.1, extChartAt I x p'.2))
      (x := p) (hΨ _ ⟨hp.1, mem_extChartAt_target x⟩) hι fun p' hp' =>
        ⟨hp'.1, (extChartAt I x).map_source (by rw [extChartAt_source]; exact hp'.2)⟩
  exact hc.mono_of_mem_nhdsWithin hS

/-- **Item 4** in the form of `JointlySmoothField`. -/
theorem deTurckField_jointlySmoothField
    {h : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {D : Set ℝ} (hh : JointlySmooth h D)
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hg₀ : SmoothMetric g₀) :
    JointlySmoothField (fun t => deTurckField b (h t) g₀) D :=
  deTurckField_jointlySmooth b hh g₀ hg₀

/-! ### The Ricci–DeTurck bridge for the DeTurck field -/

/-- `rdfJ_quadratic_eq` for the DeTurck field: the quadratic form of the Ricci–DeTurck jet
operator on the coordinate 2-jets of `h` (relative to the 2-jets of `g₀`) in the chart at `x₀` is
`-2 Ric(h) + gaugeTerm h c (deTurckField b h g₀)`. -/
theorem rdfJ_quadratic_eq_deTurck [CompactSpace M]
    (h g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (hg₀ : SmoothMetric g₀)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness h c R)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt H x₀).source) (v : Fin d → ℝ) :
    ∑ j, ∑ k, v j * v k *
        rdfJ (metJ0 b h x₀ (extChartAt I x₀ y)) (metJ1 b h x₀ (extChartAt I x₀ y))
          (metJ2 b h x₀ (extChartAt I x₀ y)) (metJ0 b g₀ x₀ (extChartAt I x₀ y))
          (metJ1 b g₀ x₀ (extChartAt I x₀ y)) (metJ2 b g₀ x₀ (extChartAt I x₀ y)) j k =
      -2 * ricciForm h hh y (frameMap I x₀ y (∑ j, v j • b j)) +
        gaugeTerm h c (deTurckField b h g₀) y (frameMap I x₀ y (∑ j, v j • b j)) :=
  rdfJ_quadratic_eq b h hh hG (deTurckFields b h g₀ hh hg₀) x₀ hy _ _ _
    (fldJ0_deTurckField b h g₀ hh hg₀ x₀ hy) (fldJ1_deTurckField b h g₀ hh hg₀ x₀ hy) v

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
