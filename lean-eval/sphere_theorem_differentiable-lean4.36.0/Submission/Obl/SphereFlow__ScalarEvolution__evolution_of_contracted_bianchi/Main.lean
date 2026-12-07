import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
import Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi.Chart
import Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi.Flow

/-!
# Assembly

At an interior time `t` and a point `x`, in the chart at `x`: the accepted coordinate identity
`scal_evolution_at` gives `∂ₜ S = Δ S + 2 |Ric|²` for the coordinate scalar curvature `S`,
which is `R` near `(t, x)`. In a frame orthonormal at `x`, the covariant Hessian trace is the
coordinate Laplacian (`cov_chart`, `hess_chart`) and the sum of squared Ricci entries is the
coordinate `|Ric|²`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

section Algebra

theorem hess_trace_algebra {n : ℕ} (V F2 : Fin n → Fin n → ℝ) (Γ : Fin n → Fin n → Fin n → ℝ)
    (F1 : Fin n → ℝ) :
    ∑ i, ((∑ a, ∑ c, V i a * V i c * F2 a c) - ∑ a, ∑ c, ∑ k, V i a * V i c * Γ k a c * F1 k) =
      ∑ a, ∑ c, (∑ i, V i a * V i c) * (F2 a c - ∑ k, Γ k a c * F1 k) := by
  have h : ∀ i, ((∑ a, ∑ c, V i a * V i c * F2 a c) -
      ∑ a, ∑ c, ∑ k, V i a * V i c * Γ k a c * F1 k) =
      ∑ a, ∑ c, V i a * V i c * (F2 a c - ∑ k, Γ k a c * F1 k) := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]

theorem sum_comm4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ x, ∑ a, ∑ c, ∑ a', ∑ c', f x a c a' c' = ∑ a, ∑ c, ∑ a', ∑ c', ∑ x, f x a c a' c' := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]

theorem ric_sq_algebra {n : ℕ} (V Rr : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (∑ a, ∑ c, V i a * V j c * Rr a c) ^ 2 =
      ∑ a, ∑ c, ∑ a', ∑ c', (∑ i, V i a * V i a') * (∑ j, V j c * V j c') * Rr a c * Rr a' c' := by
  have h1 : ∀ i j, (∑ a, ∑ c, V i a * V j c * Rr a c) ^ 2 =
      ∑ a, ∑ c, ∑ a', ∑ c', V i a * V i a' * (V j c * V j c') * Rr a c * Rr a' c' := by
    intro i j
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    ring
  simp only [h1]
  have h2 : ∀ i, ∑ j, ∑ a, ∑ c, ∑ a', ∑ c',
      V i a * V i a' * (V j c * V j c') * Rr a c * Rr a' c' =
      ∑ a, ∑ c, ∑ a', ∑ c', ∑ j, V i a * V i a' * (V j c * V j c') * Rr a c * Rr a' c' :=
    fun i => sum_comm4 _
  simp only [h2]
  rw [sum_comm4]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

end Algebra

/-- The scalar evolution at an interior time, for a nontrivial model space. -/
theorem main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [Nontrivial E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ)
    (hflow : ∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (Bundle.RiemannianBundle.mk (g t)) (D t))
    (hsmooth : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞)
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ))
    (hev : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) →
      ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) →
      HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x))
        (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x))
        (Set.Ico (0 : ℝ) T) t)
    (R : ℝ → M → ℝ)
    (hRsm : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞)
      (fun p : ℝ × M => R p.1 p.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ))
    (htrace : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0) →
      R t x = ∑ i, ∑ j, (g t).inner x
        (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X j) x) (X i x))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (he : ∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x)))
    (x : M) (hON : ∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) :
    HasDerivAt (fun s : ℝ => R s x)
      ((∑ i, (mvfderiv I (fun y : M => mvfderiv I (R t) y (e i y)) x (e i x)
          - mvfderiv I (R t) x ((D t) (e i) x (e i x))))
        + 2 * ∑ i, ∑ j, (∑ k, (g t).inner x
          (LeanEval.Geometry.SphereTheorem.curv (D t) (e k) (e i) (e j) x) (e k x)) ^ 2) t := by
  have ht' : t ∈ Ico (0 : ℝ) T := Ioo_subset_Ico_self ht
  have htor : ∀ s ∈ Ico (0 : ℝ) T, (D s).torsion = 0 := fun s hs => (hflow s hs).1
  have hmet : ∀ s ∈ Ico (0 : ℝ) T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I
      M _ _ _ (Bundle.RiemannianBundle.mk (g s)) (D s) := fun s hs => (hflow s hs).2
  have hsmT := metric_bundle_smooth g (Ico 0 T) hsmooth
  have hslice : ∀ s ∈ Ico (0 : ℝ) T, ContMDiff I
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((g s).inner x)) :=
    fun s hs => metric_slice_smooth g (Ico 0 T) hsmT hs
  have hcs : ∀ s ∈ Ico (0 : ℝ) T,
      CovariantDerivative.ContMDiffCovariantDerivative (D s) (⊤ : ℕ∞) :=
    fun s hs => Submission.SphereFlow.connection_regularity (g s) (hslice s hs) (D s) (htor s hs)
      (hmet s hs)
  have hex : ∀ s, ∃ Rt : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E, s ∈ Ico (0 : ℝ) T →
      ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, Rt x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D s) X Y Z x := by
    intro s
    by_cases hs : s ∈ Ico (0 : ℝ) T
    · obtain ⟨Rt, hRt⟩ := exists_curvTensor_of_metric (g s) (hslice s hs) (D s) (htor s hs)
        (hmet s hs)
      exact ⟨Rt, fun _ => hRt⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Rc hRc using hex
  set b := Module.finBasis ℝ E with hb
  have hz₀U : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hU : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  set S := scal (Do I b T x) (gco b g x) (invMat (gco b g x)) with hSdef
  have hS : ContDiffOn ℝ ∞ S (odom I T x) := scal_contDiffOn_o b g T hsmT x
  -- `R` in the chart
  have hRS : ∀ s ∈ Ioo (0 : ℝ) T, ∀ q ∈ (chartAt H x).source, R s q = S (s, extChartAt I x q) := by
    intro s hs q hq
    obtain ⟨X, hX, hXON⟩ := exists_orthonormal_fields (g s) q
    rw [htrace s (Ioo_subset_Ico_self hs) X hX q hXON]
    exact scal_frame_o b g T hsmT D Rc hcs htor hmet hRc x hs hq X hX hXON
  -- the evolution identity in coordinates
  have hs₀ : odom I T x ∈ 𝓝 (t, extChartAt I x x) := (isOpen_odom T x).mem_nhds ⟨ht, hz₀U⟩
  have hevo : pd (odom I T x) ((1 : ℝ), (0 : E)) S (t, extChartAt I x x) =
      lap (Do I b T x) (gco b g x) (invMat (gco b g x)) S (t, extChartAt I x x)
        + 2 * ricSq (Do I b T x) (gco b g x) (invMat (gco b g x)) (t, extChartAt I x x) :=
    scal_evolution_at (odom I T x) (t, extChartAt I x x) hs₀ b (gco b g x)
      (gco_contDiffOn_o b g T hsmT x) (fun i j p _ => gco_symm b g x i j p)
      (det_ne_zero_o b g T x) (gco_flow_o b g T hsmT D Rc hcs htor hmet hRc hev x)
  -- the time derivative
  have hderiv : HasDerivAt (fun s => R s x)
      (pd (odom I T x) ((1 : ℝ), (0 : E)) S (t, extChartAt I x x)) t := by
    have hd : DifferentiableAt ℝ S (t, extChartAt I x x) :=
      (hS.contDiffAt hs₀).differentiableAt (by simp)
    have h1 := hasDerivAt_time_open isOpen_Ioo hU ht hz₀U hd
    apply h1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hRS s hs x (mem_chart_source H x)
  -- the slice `R t` is smooth
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (R t) := by
    have hRopen : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ)
        (⊤ : ℕ∞) (fun p : ℝ × M => R p.1 p.2) {p | p.1 ∈ Set.Ioo (0 : ℝ) T} :=
      hRsm.mono fun p hp => ⟨⟨hp.1.le, hp.2⟩, Set.mem_univ _⟩
    exact contMDiff_slice isOpen_Ioo hRopen ht
  -- `R t` read in the chart
  have hFS' : (R t ∘ (extChartAt I x).symm) =ᶠ[𝓝 (extChartAt I x x)] fun z => S (t, z) := by
    filter_upwards [hU.mem_nhds hz₀U] with z hz
    have hq : (extChartAt I x).symm z ∈ (chartAt H x).source := mem_source_of_mem_target hz
    show R t ((extChartAt I x).symm z) = S (t, z)
    rw [hRS t ht _ hq, (extChartAt I x).right_inv hz]
  have hF1 : ∀ k, fderiv ℝ (R t ∘ (extChartAt I x).symm) (extChartAt I x x) (b k) =
      Do I b T x k S (t, extChartAt I x x) := by
    intro k
    rw [hFS'.fderiv_eq]
    exact pd_slice_open isOpen_Ioo hU ht hS hz₀U (b k)
  have hSt : ContDiffAt ℝ ∞ (fun z => S (t, z)) (extChartAt I x x) := by
    have h1 : ContDiffAt ℝ ∞ S (t, extChartAt I x x) := hS.contDiffAt hs₀
    exact h1.comp (extChartAt I x x) (contDiffAt_const.prodMk contDiffAt_id)
  have hF2 : ∀ a c, fderiv ℝ (fderiv ℝ (R t ∘ (extChartAt I x).symm)) (extChartAt I x x)
      (b a) (b c) = Do I b T x a (Do I b T x c S) (t, extChartAt I x x) := by
    intro a c
    rw [hFS'.fderiv.fderiv_eq]
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun z => S (t, z))) (extChartAt I x x) :=
      (hSt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have h4 : fderiv ℝ (fun y' => fderiv ℝ (fun z => S (t, z)) y' (b c)) (extChartAt I x x) (b a)
        = fderiv ℝ (fderiv ℝ (fun z => S (t, z))) (extChartAt I x x) (b a) (b c) := by
      rw [fderiv_clm_apply hd2 (differentiableAt_const (b c))]
      simp
    rw [← h4]
    exact pd_pd_slice_open isOpen_Ioo hU ht hS hz₀U (b a) (b c)
  -- the metric `g t` as the Riemannian structure on the tangent bundle
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, hslice t ht', fun _ _ _ => rfl⟩
  have hHi : ∀ i, mvfderiv I (fun y => mvfderiv I (R t) y (e i y)) x (e i x)
      - mvfderiv I (R t) x ((D t) (e i) x (e i x)) =
      (∑ a, ∑ c, b.repr (e i x) a * b.repr (e i x) c *
        fderiv ℝ (fderiv ℝ (R t ∘ (extChartAt I x).symm)) (extChartAt I x x) (b a) (b c)) -
      ∑ a, ∑ c, ∑ k, b.repr (e i x) a * b.repr (e i x) c * chartChrist I b x k a c *
        fderiv ℝ (R t ∘ (extChartAt I x).symm) (extChartAt I x x) (b k) := by
    intro i
    have e1 := hess_chart x (he i) hf
    have e2 := mvfderiv_chart_self x hf ((D t) (e i) x (e i x))
    have e3 := cov_chart (D t) (htor t ht') (hmet t ht') b x (he i) (e i x)
    have h2 : fderiv ℝ (fderiv ℝ (R t ∘ (extChartAt I x).symm)) (extChartAt I x x) (e i x) (e i x)
        = ∑ a, ∑ c, b.repr (e i x) a * b.repr (e i x) c *
          fderiv ℝ (fderiv ℝ (R t ∘ (extChartAt I x).symm)) (extChartAt I x x) (b a) (b c) :=
      bilin_expand b (bil (fderiv ℝ (fderiv ℝ (R t ∘ (extChartAt I x).symm)) (extChartAt I x x)))
        (e i x) (e i x)
    have h5 := congrArg (fderiv ℝ (R t ∘ (extChartAt I x).symm) (extChartAt I x x)) e3
    simp only [map_add, map_sum, map_smul, smul_eq_mul] at h5
    linear_combination e1 - e2 - h5 + h2
  have hsumV : ∀ a c, ∑ i, b.repr (e i x) a * b.repr (e i x) c =
      invMat (gco b g x) a c (t, extChartAt I x x) := by
    intro a c
    have hM : (Matrix.of fun a c => bil (E := E) ((g t).inner x) (b a) (b c)) =
        Matrix.of fun a c => gco b g x a c (t, extChartAt I x x) := by
      ext a' c'
      have h := gco_eq_frame b g x t (mem_chart_source H x) a' c'
      simp only [frameBasis_apply, frameMap_self] at h
      simp only [Matrix.of_apply, bil_apply]
      exact h.symm
    have h := sum_repr_mul_repr b (bil (E := E) ((g t).inner x)) (fun i => e i x) hON a c
    rw [hM] at h
    exact h
  have hchrist : ∀ k a c, chartChrist I b x k a c =
      christ (Do I b T x) (gco b g x) (invMat (gco b g x)) k a c (t, extChartAt I x x) :=
    fun k a c => christ_slice_open isOpen_Ioo hU b (gco_contDiffOn_o b g T hsmT x) ht hz₀U k a c
  have hlap : (∑ i, (mvfderiv I (fun y : M => mvfderiv I (R t) y (e i y)) x (e i x)
      - mvfderiv I (R t) x ((D t) (e i) x (e i x)))) =
      lap (Do I b T x) (gco b g x) (invMat (gco b g x)) S (t, extChartAt I x x) := by
    rw [Finset.sum_congr rfl fun i _ => hHi i,
      hess_trace_algebra (fun i a => b.repr (e i x) a)
        (fun a c => fderiv ℝ (fderiv ℝ (R t ∘ (extChartAt I x).symm)) (extChartAt I x x)
          (b a) (b c))
        (fun k a c => chartChrist I b x k a c)
        (fun k => fderiv ℝ (R t ∘ (extChartAt I x).symm) (extChartAt I x x) (b k)),
      lap_apply_point]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hsumV a c, hF2 a c]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF1 k, hchrist k a c]
  have hric : ∑ i, ∑ j, (∑ k, (g t).inner x
      (LeanEval.Geometry.SphereTheorem.curv (D t) (e k) (e i) (e j) x) (e k x)) ^ 2 =
      ricSq (Do I b T x) (gco b g x) (invMat (gco b g x)) (t, extChartAt I x x) := by
    have h4 : ∀ a c, ricInt (Rc t) x (b a) (b c) =
        ricci (Do I b T x) (gco b g x) (invMat (gco b g x)) a c (t, extChartAt I x x) := by
      intro a c
      have h := ricInt_frame_o b g T hsmT D Rc hcs htor hmet hRc x ht (mem_chart_source H x) a c
      simp only [frameMap_self] at h
      exact h
    have h1 : ∀ i j, ∑ k, (g t).inner x
        (LeanEval.Geometry.SphereTheorem.curv (D t) (e k) (e i) (e j) x) (e k x) =
        ∑ a, ∑ c, b.repr (e i x) a * b.repr (e j x) c *
          ricci (Do I b T x) (gco b g x) (invMat (gco b g x)) a c (t, extChartAt I x x) := by
      intro i j
      have h2 : ∑ k, (g t).inner x
          (LeanEval.Geometry.SphereTheorem.curv (D t) (e k) (e i) (e j) x) (e k x) =
          ricInt (Rc t) x (e i x) (e j x) := by
        refine (Finset.sum_congr rfl fun k _ => ?_).trans
          (ricInt_eq_sum_orthonormal (g t) (Rc t) x (fun k => e k x) hON (e i x) (e j x)).symm
        exact congrArg (fun w => (g t).inner x w (e k x))
          (hRc t ht' (e k) (e i) (e j) (he k) (he i) (he j) x).symm
      have h3 : ricInt (Rc t) x (e i x) (e j x) = ∑ a, ∑ c, b.repr (e i x) a * b.repr (e j x) c *
          ricInt (Rc t) x (b a) (b c) :=
        bilin_expand b (ricBil (Rc t) x) (e i x) (e j x)
      rw [h2, h3]
      simp only [h4]
    simp only [h1]
    rw [ric_sq_algebra (fun i a => b.repr (e i x) a)
      (fun a c => ricci (Do I b T x) (gco b g x) (invMat (gco b g x)) a c (t, extChartAt I x x)),
      ricSq_apply_point]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [hsumV a a', hsumV c c']
  rw [hlap, hric, ← hevo]
  exact hderiv

end Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi
