import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.MetricVariation
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.CompactGaugeFlow
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.GaugeStatements

/-! Removal of the gauge by actual compact-manifold flows of diffeomorphisms. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

lemma JointlySmoothField.neg {D : Set ℝ} {W : ℝ → (x : M) → TangentSpace I x}
    (hW : JointlySmoothField W D) : JointlySmoothField (fun t x => -W t x) D := by
  intro p hp
  have hh := contMDiffWithinAt_smul_totalSpace
    (show ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun _ : ℝ × M => (-1 : ℝ)) (D ×ˢ univ) p from contMDiffWithinAt_const) (hW p hp)
  simpa only [neg_one_smul] using hh

lemma gaugeTerm_neg (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (W : (x : M) → TangentSpace I x)
    (hW : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (W x)))
    (x : M) (v : TangentSpace I x) :
    gaugeTerm g c (fun y => -W y) x v = -gaugeTerm g c W x v := by
  have hc := c.isCovariantDerivativeOnUniv.leibniz (hW.mdifferentiable (by simp) x)
    (mdifferentiableAt_const (c := (-1 : ℝ)))
  have hw : (fun y => -W y) = (fun _ : M => (-1 : ℝ)) • W := by
    funext y
    simp
  unfold gaugeTerm
  rw [hw, hc]
  simp [mvfderiv, mfderiv_const]

variable [CompactSpace M]

lemma ricciForm_congr {g g' : RiemannianMetric (TangentSpace I : M → Type _)}
    (hg : SmoothMetric g) (hg' : SmoothMetric g') (heq : g = g')
    (x : M) (v : TangentSpace I x) : ricciForm g hg x v = ricciForm g' hg' x v := by
  subst g'
  rfl

lemma pullbackMetric_eq_of_eq_id (f : M → M)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible) (heq : f = id)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) : pullbackMetric f hi g = g := by
  subst f
  exact pullbackMetric_id g

/-- A jointly smooth gauged solution gives a genuine Ricci flow on a positive
smaller interval, with the same initial metric. -/
theorem GaugedFlow.remove_gauge {T : ℝ}
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    {W : ℝ → (x : M) → TangentSpace I x}
    (hT : 0 < T) (h : GaugedFlow T g c R W) :
    ∃ (S : ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      0 < S ∧ g' 0 = g 0 ∧ ClassicalFlow S g' c' R' := by
  classical
  have hhalf : 0 < T / 2 := half_pos hT
  have hsub : Icc (0 : ℝ) (T / 2) ⊆ timeDomain (T : WithTop ℝ) := by
    rw [timeDomain_coe]
    intro t ht
    exact ⟨ht.1, lt_of_le_of_lt ht.2 (half_lt_self hT)⟩
  have hWc : JointlySmoothField (fun t x => -W t x) (Icc 0 (T / 2)) :=
    h.2.1.neg.mono (prod_mono hsub subset_rfl)
  obtain ⟨S, hS, hST, ⟨F⟩⟩ := ChartFlow.exists_compactManifold_flow (T / 2) hhalf
    (fun t x => -W t x) hWc
  let D := Ico (0 : ℝ) S
  have hDc : D ⊆ Icc (0 : ℝ) S := fun t ht => ⟨ht.1, ht.2.le⟩
  have hDT : D ⊆ timeDomain (T : WithTop ℝ) :=
    fun t ht => hsub ⟨ht.1, (le_of_lt ht.2).trans hST⟩
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_Ico 0 S
  have h0 : (0 : ℝ) ∈ D := ⟨le_rfl, hS⟩
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F.map) (D ×ˢ univ) :=
    F.smooth.mono (prod_mono hDc subset_rfl)
  have hFode : ChartFlow.Solves (fun t x => -W t x) F.map D := F.solves.mono hDc
  have hW : JointlySmoothField W D := h.2.1.mono (prod_mono hDT subset_rfl)
  have hg : JointlySmooth g D := h.1.mono (prod_mono hDT subset_rfl)
  let gp : ℝ → RiemannianMetric (TangentSpace I : M → Type _) := fun t =>
    if ht : t ∈ D then pullbackMetric (F.map t) (F.invertible (hDc ht)) (g t) else g 0
  have hgp (t : ℝ) (ht : t ∈ D) : gp t =
      pullbackMetric (F.map t) (F.invertible (hDc ht)) (g t) := dite_eq_left ht
  have hinner (t : ℝ) (ht : t ∈ D) (x : M) (v w : TangentSpace I x) :
      (gp t).inner x v w = (g t).inner (F.map t x)
        (mfderiv I I (F.map t) x v) (mfderiv I I (F.map t) x w) := by
    rw [hgp t ht]
    rfl
  have hgpSm : JointlySmooth gp D := hg.pullback_of_inner hD F.map hF hinner
  have hgpSm' : JointlySmooth gp (timeDomain (S : WithTop ℝ)) := by
    simpa only [timeDomain_coe] using hgpSm
  have hevol : MetricEvolution S gp hgpSm' := by
    intro t ht x v
    have htD : t ∈ D := by simpa only [timeDomain_coe] using ht
    have htc : t ∈ closure (interior D) := by
      rw [show D = Ico (0 : ℝ) S from rfl, interior_Ico, closure_Ioo (ne_of_lt hS)]
      exact hDc htD
    have htG := h.2.2 t (hDT htD)
    have hk := (htG.2 (F.map t x) (mfderiv I I (F.map t) x v)).mono hDT
    have hv := hFode.metric_hasDerivWithinAt hD hF hW.neg hg htD htc htG.1 x v hk
    rw [gaugeTerm_neg (g t) (c t) (W t) (hW.slice htD)] at hv
    have hFs : ContMDiff I I ∞ (F.map t) := hF.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun q => ⟨htD, mem_univ q⟩)
    have hric : ricciForm (gp t) (hgpSm'.slice ht) x v =
        LinearMap.trace ℝ E (((R t (F.map t x)).flip (mfderiv I I (F.map t) x v)).flip
          (mfderiv I I (F.map t) x v)) := by
      refine (ricciForm_congr (hgpSm'.slice ht)
        ((hg.slice htD).pullbackMetric (F.map t) hFs (F.invertible (hDc htD))) (hgp t htD) x v).trans ?_
      exact (ricciForm_pullback (g t) (hg.slice htD) (F.map t) hFs (F.invertible (hDc htD)) x v).trans
        (ricciForm_eq (g t) (hg.slice htD) htG.1 (F.map t x) (mfderiv I I (F.map t) x v))
    have hv' : HasDerivWithinAt (fun s => (gp s).inner x v v)
        (-2 * LinearMap.trace ℝ E
          (((R t (F.map t x)).flip (mfderiv I I (F.map t) x v)).flip
            (mfderiv I I (F.map t) x v))) D t := by
      have heq := hv.congr_of_mem (fun s hs => hinner s hs x v v) htD
      convert heq using 1 <;> ring
    rw [hric]
    simpa only [timeDomain_coe] using hv'
  obtain ⟨cp, Rp, hflow⟩ := classicalFlow_of_metricEvolution (by exact_mod_cast hS) gp hgpSm' hevol
  refine ⟨S, gp, cp, Rp, hS, ?_, hflow⟩
  rw [hgp 0 h0]
  have heq : F.map 0 = id := funext F.initial
  exact pullbackMetric_eq_of_eq_id _ _ heq (g 0)

/-- The closed gauge-removal statement, with all geometric and ODE steps proved. -/
theorem gauge_removal_statement : GaugeRemovalStatement := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ T g c R W hT h
  exact GaugedFlow.remove_gauge hT h

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
