import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Glued
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorEncoding
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Bridge
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.SystemOpJet

/-!
# The Ricci–DeTurck system: frame coefficients in the charts of a system atlas

A `FrameSetup` fixes a linear identification `e : E ≃L[ℝ] Rn d` and a basis `b` of `E` with
`e (b c) = eb c`, a system atlas `A` whose charts are `euclideanChart e (pt k)` (the manifold
charts at the points `pt k`, followed by `e`), a smooth spanning frame `F` (fields `X_p`,
coefficients `S_p`, `Σ_p S_p(v) X_p = v`) indexed by `κ = A.ι × Fin d`, and an enumeration
`eN : Fin N ≃ κ × κ` of the pairs of frame indices. The unknown of the system is the tuple
`U : Fin N → ℝ` of values `h(X_p, X_q)` of a metric.

In chart `k`, at `z` (with `y = (A.ch k).symm z`), with `∂_c = frameMap I (pt k) y (b c)`:
* `S k z p c = S_p(∂_c)`, `Am k z c p` = the components of `X_p(y)` in the coordinate frame;
  `Σ_p Am_jp S_pi = δ_ji` (`Am_S`);
* `T k z α i j = (S_pi S_qj + S_qi S_pj) / 2` for `(p, q) = eN α`, so that the metric coefficients
  of the decoded tensor are `Σ_α U_α T_αij` (`jH0_eq_decode`); `dT`, `ddT` are its chart
  derivatives; `Rd k z α j l = Am_jp Am_lq` is dual to `T` (`Rd_T`);
* `B0`, `B1`, `B2` are the coordinate jets of the background metric `g₀`, and `u0` its encoding:
  `jH0 (T k z) (u0 at y) = B0 k z` (`jH0_u0`), which is positive definite (`B0_posDef`).
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology BigOperators

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

variable (I M d) in
/-- The data of the frame-trick system: a linear identification with `Rn d` and a matching basis,
a system atlas by Euclidean charts, a smooth spanning frame and an enumeration of pairs. -/
structure FrameSetup where
  e : E ≃L[ℝ] Rn d
  b : Module.Basis (Fin d) ℝ E
  he : ∀ c, e (b c) = eb c
  A : Atlas d M
  pt : A.ι → M
  hA : ∀ i, A.ch i = euclideanChart (I := I) e (pt i)
  F : SmoothSpanningFrame (I := I) (M := M) (A.ι × Fin d)
  N : ℕ
  eN : Fin N ≃ (A.ι × Fin d) × (A.ι × Fin d)

namespace FrameSetup

variable (D : FrameSetup I M d)

/-! ### Charts -/

lemma ch_symm_eq (k : D.A.ι) (z : Rn d) :
    (D.A.ch k).symm z = (extChartAt I (D.pt k)).symm (D.e.symm z) := by
  rw [D.hA k]
  rfl

lemma ch_eq (k : D.A.ι) (y : M) : D.A.ch k y = D.e (extChartAt I (D.pt k) y) := by
  rw [D.hA k]
  rfl

lemma ch_source (k : D.A.ι) : (D.A.ch k).source = (chartAt H (D.pt k)).source := by
  rw [D.hA k]
  exact euclideanChart_source D.e (D.pt k)

lemma mem_target_iff (k : D.A.ι) (z : Rn d) :
    z ∈ (D.A.ch k).target ↔ D.e.symm z ∈ (extChartAt I (D.pt k)).target := by
  rw [D.hA k, euclideanChart_target]
  rfl

lemma symm_mem_chart {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) :
    (D.A.ch k).symm z ∈ (chartAt H (D.pt k)).source := by
  rw [← D.ch_source k]
  exact (D.A.ch k).map_target hz

lemma ext_ch_symm {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) :
    extChartAt I (D.pt k) ((D.A.ch k).symm z) = D.e.symm z := by
  rw [D.ch_symm_eq k z]
  exact (extChartAt I (D.pt k)).right_inv ((D.mem_target_iff k z).mp hz)

lemma ch_mem_target {k : D.A.ι} {y : M} (hy : y ∈ (chartAt H (D.pt k)).source) :
    D.A.ch k y ∈ (D.A.ch k).target := by
  rw [← D.ch_source k] at hy
  exact (D.A.ch k).map_source hy

lemma symm_ch {k : D.A.ι} {y : M} (hy : y ∈ (chartAt H (D.pt k)).source) :
    (D.A.ch k).symm (D.A.ch k y) = y := by
  rw [← D.ch_source k] at hy
  exact (D.A.ch k).left_inv hy

lemma symm_contMDiffAt {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) :
    ContMDiffAt 𝓘(ℝ, Rn d) I ∞ (D.A.ch k).symm z := by
  have hz' := hz
  rw [D.hA k] at hz' ⊢
  exact euclideanChart_symm_contMDiffAt D.e (D.pt k) hz'

lemma contMDiffAt_ch {k : D.A.ι} {y : M} (hy : y ∈ (chartAt H (D.pt k)).source) :
    ContMDiffAt I 𝓘(ℝ, Rn d) ∞ (D.A.ch k) y := by
  rw [D.hA k]
  exact euclideanChart_contMDiffAt D.e (D.pt k) (by simpa using hy)

/-! ### Frame matrices -/

/-- `S k z p c = S_p(∂_c)`: the frame coefficients of the coordinate vectors of chart `k`. -/
noncomputable def S (k : D.A.ι) (z : Rn d) (p : D.A.ι × Fin d) (c : Fin d) : ℝ :=
  D.F.coefficients ((D.A.ch k).symm z) (frameMap I (D.pt k) ((D.A.ch k).symm z) (D.b c)) p

/-- `Am k z c p`: the components (in the basis `b`) of `X_p` in the coordinates of chart `k`. -/
noncomputable def Am (k : D.A.ι) (z : Rn d) (c : Fin d) (p : D.A.ι × Fin d) : ℝ :=
  fldJ0 D.b (D.pt k) (D.F.field p) (D.e.symm z) c

/-- The coefficients of the metric coefficients in the unknown:
`T α i j = (S_pi S_qj + S_qi S_pj) / 2` for `(p, q) = eN α`. -/
noncomputable def T (k : D.A.ι) (z : Rn d) (α : Fin D.N) (i j : Fin d) : ℝ :=
  (D.S k z (D.eN α).1 i * D.S k z (D.eN α).2 j + D.S k z (D.eN α).2 i * D.S k z (D.eN α).1 j) / 2

/-- The first chart derivatives `∂_a T α i j`. -/
noncomputable def dT (k : D.A.ι) (z : Rn d) (α : Fin D.N) (a i j : Fin d) : ℝ :=
  fderiv ℝ (fun z' => D.T k z' α i j) z (eb a)

/-- The second chart derivatives `∂_a ∂_a' T α i j`. -/
noncomputable def ddT (k : D.A.ι) (z : Rn d) (α : Fin D.N) (a a' i j : Fin d) : ℝ :=
  fderiv ℝ (fun z' => fderiv ℝ (fun z'' => D.T k z'' α i j) z' (eb a')) z (eb a)

/-- The dual coefficients `Rd α j l = Am_jp Am_lq` for `(p, q) = eN α`. -/
noncomputable def Rd (k : D.A.ι) (z : Rn d) (α : Fin D.N) (j l : Fin d) : ℝ :=
  D.Am k z j (D.eN α).1 * D.Am k z l (D.eN α).2

/-- The matrix of a tuple. -/
def umat (L : Fin D.N → ℝ) : (D.A.ι × Fin d) → (D.A.ι × Fin d) → ℝ :=
  fun p q => L (D.eN.symm (p, q))

variable (g₀ : RiemannianMetric (TangentSpace I : M → Type _))

/-- The background 0-jet in chart `k`. -/
noncomputable def B0 (k : D.A.ι) (z : Rn d) : Fin d → Fin d → ℝ := metJ0 D.b g₀ (D.pt k) (D.e.symm z)

/-- The background 1-jet in chart `k`. -/
noncomputable def B1 (k : D.A.ι) (z : Rn d) : Fin d → Fin d → Fin d → ℝ :=
  metJ1 D.b g₀ (D.pt k) (D.e.symm z)

/-- The background 2-jet in chart `k`. -/
noncomputable def B2 (k : D.A.ι) (z : Rn d) : Fin d → Fin d → Fin d → Fin d → ℝ :=
  metJ2 D.b g₀ (D.pt k) (D.e.symm z)

/-- The encoding of the background metric. -/
noncomputable def u0 (α : Fin D.N) (x : M) : ℝ :=
  g₀.inner x (D.F.field (D.eN α).1 x) (D.F.field (D.eN α).2 x)

/-! ### Smoothness -/

lemma S_contDiffOn (k : D.A.ι) (p : D.A.ι × Fin d) (c : Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.S k z p c) (D.A.ch k).target := by
  intro z hz
  have hy := D.symm_mem_chart hz
  obtain ⟨X, hX, hXe⟩ := crl_exists_field (I := I) (D.pt k) ((D.A.ch k).symm z) hy (D.b c)
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => D.F.coefficients y (X y) p) :=
    D.F.smooth_coefficients p ⟨X, hX⟩
  have h1 : ContDiffAt ℝ ∞
      (fun z => D.F.coefficients ((D.A.ch k).symm z) (X ((D.A.ch k).symm z)) p) z :=
    contMDiffAt_iff_contDiffAt.mp ((hsm _).comp z (D.symm_contMDiffAt hz))
  refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [((D.A.ch k).continuousAt_symm hz).eventually hXe] with z' hz'
  simp only [S, hz']

lemma Am_contDiffOn (k : D.A.ι) (c : Fin d) (p : D.A.ι × Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.Am k z c p) (D.A.ch k).target :=
  (fldJ0_contDiffOn D.b (D.pt k) (D.F.field p) c).comp D.e.symm.contDiff.contDiffOn
    (fun z hz => (D.mem_target_iff k z).mp hz)

lemma T_contDiffOn (k : D.A.ι) (α : Fin D.N) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.T k z α i j) (D.A.ch k).target := by
  unfold T
  exact ((((D.S_contDiffOn k _ i).mul (D.S_contDiffOn k _ j)).add
    ((D.S_contDiffOn k _ i).mul (D.S_contDiffOn k _ j))).div_const 2)

lemma dT_contDiffOn (k : D.A.ι) (α : Fin D.N) (a i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.dT k z α a i j) (D.A.ch k).target :=
  ((D.T_contDiffOn k α i j).fderiv_of_isOpen (D.A.ch k).open_target (by simp)).clm_apply
    contDiffOn_const

lemma ddT_contDiffOn (k : D.A.ι) (α : Fin D.N) (a a' i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.ddT k z α a a' i j) (D.A.ch k).target :=
  ((D.dT_contDiffOn k α a' i j).fderiv_of_isOpen (D.A.ch k).open_target (by simp)).clm_apply
    contDiffOn_const

lemma Rd_contDiffOn (k : D.A.ι) (α : Fin D.N) (j l : Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.Rd k z α j l) (D.A.ch k).target :=
  (D.Am_contDiffOn k j _).mul (D.Am_contDiffOn k l _)

lemma B0_contDiffOn (hg₀ : SmoothMetric g₀) (k : D.A.ι) (a c : Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.B0 g₀ k z a c) (D.A.ch k).target :=
  (metJ0_contDiffOn D.b g₀ hg₀ (D.pt k) a c).comp D.e.symm.contDiff.contDiffOn
    (fun z hz => (D.mem_target_iff k z).mp hz)

lemma B1_contDiffOn (hg₀ : SmoothMetric g₀) (k : D.A.ι) (a c e : Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.B1 g₀ k z a c e) (D.A.ch k).target :=
  (metJ1_contDiffOn D.b g₀ hg₀ (D.pt k) a c e).comp D.e.symm.contDiff.contDiffOn
    (fun z hz => (D.mem_target_iff k z).mp hz)

lemma B2_contDiffOn (hg₀ : SmoothMetric g₀) (k : D.A.ι) (a a' c e : Fin d) :
    ContDiffOn ℝ ∞ (fun z => D.B2 g₀ k z a a' c e) (D.A.ch k).target :=
  (metJ2_contDiffOn D.b g₀ hg₀ (D.pt k) a a' c e).comp D.e.symm.contDiff.contDiffOn
    (fun z hz => (D.mem_target_iff k z).mp hz)

lemma B0_det_ne_zero {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) :
    (Matrix.of (D.B0 g₀ k z)).det ≠ 0 :=
  metJ0_det_ne_zero D.b g₀ (D.pt k) ((D.mem_target_iff k z).mp hz)

lemma B0_posDef {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) :
    (Matrix.of (D.B0 g₀ k z)).PosDef := by
  have hz' : D.e.symm z ∈ (extChartAt I (D.pt k)).target := (D.mem_target_iff k z).mp hz
  have hq : (extChartAt I (D.pt k)).symm (D.e.symm z) ∈ (chartAt H (D.pt k)).source := by
    simpa using (extChartAt I (D.pt k)).map_target hz'
  set fb := frameBasis (I := I) D.b (D.pt k) _ hq
  have he : ∀ i, fb i = frameMap I (D.pt k) ((extChartAt I (D.pt k)).symm (D.e.symm z)) (D.b i) :=
    frameBasis_apply D.b (D.pt k) _ hq
  let Bf : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := ContinuousLinearMap.toLinearMap₁₂
    (g₀.inner ((extChartAt I (D.pt k)).symm (D.e.symm z)))
  have hgram : (Matrix.of fun a c => Bf (fb a) (fb c)) = Matrix.of (D.B0 g₀ k z) := by
    ext a c
    rw [Matrix.of_apply, Matrix.of_apply, he a, he c]
    rfl
  rw [← hgram]
  exact gram_posDef fb Bf (fun v w => g₀.symm _ v w) (fun v hv => g₀.pos _ v hv)

/-! ### Symmetries -/

lemma T_symm (k : D.A.ι) (z : Rn d) (α : Fin D.N) (i j : Fin d) :
    D.T k z α i j = D.T k z α j i := by
  unfold T
  ring

lemma dT_symm (k : D.A.ι) (z : Rn d) (α : Fin D.N) (a i j : Fin d) :
    D.dT k z α a i j = D.dT k z α a j i := by
  have h : (fun z' => D.T k z' α i j) = fun z' => D.T k z' α j i :=
    funext fun z' => D.T_symm k z' α i j
  simp only [dT, h]

lemma ddT_symm (k : D.A.ι) (z : Rn d) (α : Fin D.N) (a a' i j : Fin d) :
    D.ddT k z α a a' i j = D.ddT k z α a a' j i := by
  have h : (fun z' => D.T k z' α i j) = fun z' => D.T k z' α j i :=
    funext fun z' => D.T_symm k z' α i j
  simp only [ddT, h]

/-- Symmetry of second derivatives (Schwarz). -/
lemma fderiv_fderiv_comm {f : Rn d → ℝ} {z : Rn d} (hf : ContDiffAt ℝ ∞ f z) (u v : Rn d) :
    fderiv ℝ (fun z' => fderiv ℝ f z' v) z u = fderiv ℝ (fun z' => fderiv ℝ f z' u) z v := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply (u := fun _ => v) hdiff (differentiableAt_const _),
    fderiv_clm_apply (u := fun _ => u) hdiff (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hf.isSymmSndFDerivAt (by simp) u v

lemma ddT_comm {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) (α : Fin D.N)
    (a a' i j : Fin d) : D.ddT k z α a a' i j = D.ddT k z α a' a i j :=
  fderiv_fderiv_comm ((D.T_contDiffOn k α i j).contDiffAt ((D.A.ch k).open_target.mem_nhds hz))
    (eb a) (eb a')

/-! ### Frame algebra -/

lemma Am_eq {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) (c : Fin d)
    (p : D.A.ι × Fin d) :
    D.Am k z c p = D.b.repr ((trivializationAt E (TangentSpace I : M → Type _) (D.pt k)).continuousLinearMapAt ℝ
      ((D.A.ch k).symm z) (D.F.field p ((D.A.ch k).symm z))) c := by
  have hb := mem_baseSet_of_mem_chart (I := I) (D.symm_mem_chart hz)
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb]
  simp only [Am, fldJ0, chartVector]
  rw [D.ch_symm_eq k z]

/-- `Σ_p Am_jp S_pi = δ_ij`: the frame coefficients invert the frame on coordinate vectors. -/
lemma Am_S {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) (j i : Fin d) :
    ∑ p, D.Am k z j p * D.S k z p i = if i = j then 1 else 0 := by
  set y := (D.A.ch k).symm z with hy
  have hb := mem_baseSet_of_mem_chart (I := I) (D.symm_mem_chart hz)
  set L := (trivializationAt E (TangentSpace I : M → Type _) (D.pt k)).continuousLinearMapAt ℝ y
    with hL
  have hrec := D.F.reconstruct y (frameMap I (D.pt k) y (D.b i))
  have h1 : D.b.repr (L (∑ p, D.F.coefficients y (frameMap I (D.pt k) y (D.b i)) p •
      D.F.field p y)) j = D.b.repr (L (frameMap I (D.pt k) y (D.b i))) j := by
    rw [hrec]
  rw [map_sum, map_sum] at h1
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul] at h1
  rw [hL, frameMap, Bundle.Trivialization.continuousLinearMapAt_symmL _ hb, D.b.repr_self,
    Finsupp.single_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [D.Am_eq hz, mul_comm]
  rfl

/-- The quadratic form of `T α` is the product of the coefficients. -/
lemma T_quad (k : D.A.ι) (z : Rn d) (α : Fin D.N) (v : Fin d → ℝ) :
    ∑ i, ∑ i', v i * v i' * D.T k z α i i' =
      (∑ i, v i * D.S k z (D.eN α).1 i) * (∑ i, v i * D.S k z (D.eN α).2 i) := by
  set p := (D.eN α).1
  set q := (D.eN α).2
  have h1 : ∑ i, ∑ i', v i * v i' * D.T k z α i i' =
      (∑ i, ∑ i', v i * v i' * (D.S k z p i * D.S k z q i') +
        ∑ i, ∑ i', v i * v i' * (D.S k z q i * D.S k z p i')) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [T, p, q]
    ring
  have h2 : ∑ i, ∑ i', v i * v i' * (D.S k z q i * D.S k z p i') =
      ∑ i, ∑ i', v i * v i' * (D.S k z p i * D.S k z q i') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    ring
  rw [h1, h2, Finset.sum_mul_sum]
  have h3 : ∀ i i', v i * v i' * (D.S k z p i * D.S k z q i') =
      v i * D.S k z p i * (v i' * D.S k z q i') := fun i i' => by ring
  simp only [h3]
  ring

/-- Reindexing a double sum over frame indices by the enumeration of pairs. -/
lemma sum_pairs (f : (D.A.ι × Fin d) → (D.A.ι × Fin d) → ℝ) :
    ∑ α, f (D.eN α).1 (D.eN α).2 = ∑ p, ∑ q, f p q := by
  rw [Equiv.sum_comp D.eN (fun x => f x.1 x.2), Fintype.sum_prod_type]

/-- **Duality of `Rd` and `T`**. -/
lemma Rd_T {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) (v : Fin d → ℝ) (j l : Fin d) :
    ∑ α, D.Rd k z α j l * (∑ i, ∑ i', v i * v i' * D.T k z α i i') = v j * v l := by
  have hA1 : ∀ j, ∑ p, D.Am k z j p * (∑ i, v i * D.S k z p i) = v j := by
    intro j
    calc ∑ p, D.Am k z j p * (∑ i, v i * D.S k z p i)
        = ∑ p, ∑ i, v i * (D.Am k z j p * D.S k z p i) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, v i * ∑ p, D.Am k z j p * D.S k z p i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = v j := by
          simp only [D.Am_S hz j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
  simp only [T_quad, Rd]
  rw [D.sum_pairs (fun p q => D.Am k z j p * D.Am k z l q *
    ((∑ i, v i * D.S k z p i) * (∑ i, v i * D.S k z q i)))]
  rw [← hA1 j, ← hA1 l, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Decoding the matrix of a tuple. -/
lemma decode_umat (y : M) (L : Fin D.N → ℝ) (v w : TangentSpace I y) :
    D.F.decode y (D.umat L) v w =
      ∑ α, L α * D.F.coefficients y v (D.eN α).1 * D.F.coefficients y w (D.eN α).2 := by
  rw [SmoothSpanningFrame.decode_apply]
  rw [← D.sum_pairs (fun p q => D.umat L p q * D.F.coefficients y v p *
    D.F.coefficients y w q)]
  simp only [umat, Prod.mk.eta, Equiv.symm_apply_apply]

/-- The coefficients of a vector in the coordinate frame of chart `k`. -/
lemma coeff_frame {k : D.A.ι} {y : M} (vc : Fin d → ℝ) (p : D.A.ι × Fin d)
    (hy : y ∈ (chartAt H (D.pt k)).source) :
    D.F.coefficients y (frameMap I (D.pt k) y (∑ i, vc i • D.b i)) p =
      ∑ i, vc i * D.S k (D.A.ch k y) p i := by
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S]
  rw [D.symm_ch hy]

/-- The metric coefficients of a decoded tuple are `jH0 T U`. -/
lemma jH0_eq_decode {k : D.A.ι} {z : Rn d} (U : Fin D.N → ℝ) (i j : Fin d) :
    jH0 (D.T k z) U i j = D.F.decode ((D.A.ch k).symm z) (SmoothSpanningFrame.symmetrize (D.umat U))
      (frameMap I (D.pt k) ((D.A.ch k).symm z) (D.b i))
      (frameMap I (D.pt k) ((D.A.ch k).symm z) (D.b j)) := by
  rw [SmoothSpanningFrame.decode_symmetrize, D.decode_umat, D.decode_umat, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [T, S]
  ring

/-- The decoded quadratic form of a tuple in the coordinates of chart `k`. -/
lemma decode_umat_quad {k : D.A.ι} {y : M} (hy : y ∈ (chartAt H (D.pt k)).source)
    (L : Fin D.N → ℝ) (vc : Fin d → ℝ) :
    D.F.decode y (D.umat L) (frameMap I (D.pt k) y (∑ i, vc i • D.b i))
        (frameMap I (D.pt k) y (∑ i, vc i • D.b i)) =
      ∑ α, L α * ∑ i, ∑ i', vc i * vc i' * D.T k (D.A.ch k y) α i i' := by
  rw [D.decode_umat]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [D.coeff_frame vc _ hy, D.coeff_frame vc _ hy, T_quad, mul_assoc]

/-- At the background encoding, the metric coefficients are those of the background metric. -/
lemma jH0_u0 {k : D.A.ι} {z : Rn d} :
    jH0 (D.T k z) (fun α => D.u0 g₀ α ((D.A.ch k).symm z)) = D.B0 g₀ k z := by
  funext i j
  rw [D.jH0_eq_decode]
  have h : D.umat (fun α => D.u0 g₀ α ((D.A.ch k).symm z)) =
      D.F.encode ((D.A.ch k).symm z) (g₀.inner ((D.A.ch k).symm z)).toLinearMap₁₂ := by
    funext p q
    simp [umat, u0, SmoothSpanningFrame.encode]
  rw [h, SmoothSpanningFrame.decode_symmetrize_encode _ _ _ (fun v w => g₀.symm _ v w)]
  simp only [B0, metJ0, coordMetric1]
  rw [← D.ch_symm_eq k z]
  rfl

/-- The frame fields in the coordinates of chart `k`. -/
lemma field_eq_frame {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) (p : D.A.ι × Fin d) :
    D.F.field p ((D.A.ch k).symm z) =
      frameMap I (D.pt k) ((D.A.ch k).symm z) (∑ i, D.Am k z i p • D.b i) := by
  have hb := mem_baseSet_of_mem_chart (I := I) (D.symm_mem_chart hz)
  simp only [D.Am_eq hz]
  rw [D.b.sum_repr, frameMap, Bundle.Trivialization.symmL_continuousLinearMapAt _ hb]

/-- The background encoding in the coordinates of chart `k`. -/
lemma u0_eq {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) (α : Fin D.N) :
    D.u0 g₀ α ((D.A.ch k).symm z) = ∑ i, ∑ j, D.Am k z i (D.eN α).1 * D.Am k z j (D.eN α).2 *
      D.B0 g₀ k z i j := by
  have h := coordMetric1_sum g₀ (D.pt k) (D.e.symm z) D.b (fun i => D.Am k z i (D.eN α).1)
    (fun j => D.Am k z j (D.eN α).2)
  beta_reduce at h
  simp only [B0, metJ0]
  rw [← h]
  simp only [u0, coordMetric1]
  rw [← D.ch_symm_eq k z, ← D.field_eq_frame hz, ← D.field_eq_frame hz]

lemma u0_contDiffOn (hg₀ : SmoothMetric g₀) (k : D.A.ι) (α : Fin D.N) :
    ContDiffOn ℝ ∞ (fun z => D.u0 g₀ α ((D.A.ch k).symm z)) (D.A.ch k).target := by
  refine ContDiffOn.congr ?_ (fun z hz => D.u0_eq g₀ hz α)
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((D.Am_contDiffOn k i _).mul (D.Am_contDiffOn k j _)).mul (D.B0_contDiffOn g₀ hg₀ k i j)

lemma u0_smooth (hg₀ : SmoothMetric g₀) (α : Fin D.N) : D.A.Smooth (D.u0 g₀ α) :=
  fun k => D.u0_contDiffOn g₀ hg₀ k α

end FrameSetup

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
