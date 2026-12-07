import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
import Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi.Coord
import Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi.Frame

/-!
# The flow in the chart at `x₀`, on the open set `(0, T) × target`

With `G = gco b g x₀` (the metric coefficients of the accepted
`SphereFlow__ThreeD__positive_ricci_finite_lifetime`) and spatial partial derivatives `Do` on the
open set `odom = (0, T) × target`:

* `ricInt_frame_o`: the Ricci form of the curvature tensor on the coordinate frame is the
  coordinate Ricci tensor;
* `scal_frame_o`: the double curvature trace in a frame orthonormal at a point is the coordinate
  scalar curvature;
* `gco_flow_o`: the test-field Ricci flow equation gives `∂ₜ G = -(Ric + Ricᵀ)` on `odom`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

variable (I) in
/-- The open domain `(0, T) × target` of the chart at `x₀`. -/
noncomputable def odom (T : ℝ) (x₀ : M) : Set (ℝ × E) := Ioo (0 : ℝ) T ×ˢ (extChartAt I x₀).target

theorem isOpen_odom (T : ℝ) (x₀ : M) : IsOpen (odom I T x₀) :=
  isOpen_Ioo.prod (isOpen_extChartAt_target x₀)

variable (I) in
/-- Spatial partial derivatives on `odom`. -/
noncomputable def Do {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (T : ℝ) (x₀ : M) :
    Fin n → (ℝ × E → ℝ) → ℝ × E → ℝ :=
  fun k => pd (odom I T x₀) ((0 : ℝ), b k)

section Flow

variable (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (T : ℝ)
  (hsm : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Ico (0 : ℝ) T ×ˢ univ))

include hsm in
theorem gco_contDiffOn_o (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (gco b g x₀ i j) (odom I T x₀) :=
  (coordMetric_contDiffOn g (Ico 0 T) hsm x₀ (b i) (b j)).mono
    (prod_mono Ioo_subset_Ico_self subset_rfl)

theorem det_ne_zero_o (x₀ : M) :
    ∀ p ∈ odom I T x₀, (Matrix.of fun i j => gco b g x₀ i j p).det ≠ 0 :=
  fun _ hp => det_ne_zero_of_mem b g x₀ hp.2

include hsm in
theorem scal_contDiffOn_o (x₀ : M) :
    ContDiffOn ℝ ∞ (scal (Do I b T x₀) (gco b g x₀) (invMat (gco b g x₀))) (odom I T x₀) :=
  scal_contDiffOn (isOpen_odom T x₀).uniqueDiffOn b (gco_contDiffOn_o b g T hsm x₀)
    (det_ne_zero_o b g T x₀)

variable (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
  (Rc : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hcs : ∀ s ∈ Ico (0 : ℝ) T,
    CovariantDerivative.ContMDiffCovariantDerivative (D s) (⊤ : ℕ∞))
  (htor : ∀ s ∈ Ico (0 : ℝ) T, (D s).torsion = 0)
  (hmet : ∀ s ∈ Ico (0 : ℝ) T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M
      _ _ _ (Bundle.RiemannianBundle.mk (g s)) (D s))
  (hR : ∀ s ∈ Ico (0 : ℝ) T, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, Rc s x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D s) X Y Z x)

include hsm hcs htor hmet hR in
/-- The Ricci form on the coordinate frame is the coordinate Ricci tensor. -/
theorem ricInt_frame_o (x₀ : M) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) {q : M}
    (hq : q ∈ (chartAt H x₀).source) (j k : Fin (Module.finrank ℝ E)) :
    ricInt (Rc s) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k)) =
      ricci (Do I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) j k (s, extChartAt I x₀ q) := by
  have hs' : s ∈ Ico (0 : ℝ) T := Ioo_subset_Ico_self hs
  set e := frameBasis (I := I) b x₀ q hq with he
  have hGs : ∀ v w, bil (E := E) ((g s).inner q) v w = bil (E := E) ((g s).inner q) w v :=
    fun v w => (g s).symm q v w
  have hgram : (Matrix.of fun a c => bil (E := E) ((g s).inner q) (e a) (e c)) =
      Matrix.of fun a c => gco b g x₀ a c (s, extChartAt I x₀ q) := by
    ext a c
    simp only [Matrix.of_apply]
    exact (gco_eq_frame b g x₀ s hq a c).symm
  have hdet : (Matrix.of fun a c => bil (E := E) ((g s).inner q) (e a) (e c)).det ≠ 0 := by
    rw [hgram]; exact (gram_frame_posDef b g x₀ s hq).det_pos.ne'
  have htr := trace_eq_sum_gram e (bil (E := E) ((g s).inner q)) hGs hdet
    (((Rc s q).flip (e j)).flip (e k))
  have hslice := slice_contMDiff g (Ico 0 T) hsm hs'
  rw [ricci_apply_point]
  have hej : e j = frameMap I x₀ q (b j) := by rw [he, frameBasis_apply]
  have hek : e k = frameMap I x₀ q (b k) := by rw [he, frameBasis_apply]
  have hy : extChartAt I x₀ q ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hq)
  have key : ricInt (Rc s) q (e j) (e k) = _ := htr
  rw [hej, hek] at key
  rw [key, hgram]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hcoord := coord_riemLow (g s) hslice (D s) (hcs s hs') (htor s hs') (hmet s hs') (Rc s)
    (hR s hs') b x₀ q hq i j k l
  have hei : e i = frameMap I x₀ q (b i) := by rw [he, frameBasis_apply]
  have hel : e l = frameMap I x₀ q (b l) := by rw [he, frameBasis_apply]
  show (g s).inner q (Rc s q (e i) (frameMap I x₀ q (b j)) (frameMap I x₀ q (b k))) (e l) = _
  rw [hei, hel, hcoord]
  exact riemLow_slice_open isOpen_Ioo (isOpen_extChartAt_target x₀) b
    (gco_contDiffOn_o b g T hsm x₀) hs hy i j k l

include hsm hcs htor hmet hR in
/-- The double curvature trace in a frame orthonormal at `q` is the coordinate scalar
curvature. -/
theorem scal_frame_o (x₀ : M) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) {q : M}
    (hq : q ∈ (chartAt H x₀).source)
    (X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (hX : ∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X i x)))
    (hON : ∀ i j, (g s).inner q (X i q) (X j q) = if i = j then 1 else 0) :
    ∑ i, ∑ j, (g s).inner q (LeanEval.Geometry.SphereTheorem.curv (D s) (X i) (X j) (X j) q)
        (X i q) =
      scal (Do I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (s, extChartAt I x₀ q) := by
  have hs' : s ∈ Ico (0 : ℝ) T := Ioo_subset_Ico_self hs
  rw [← traceForm_frame (g s) (D s) (Rc s) (hR s hs') b X hX q hON]
  set e := frameBasis (I := I) b x₀ q hq with he
  have hGb : (Matrix.of fun i j => bil (E := E) ((g s).inner q) (b i) (b j)).det ≠ 0 :=
    (gram_posDef b (bil (E := E) ((g s).inner q)) (fun v w => (g s).symm q v w)
      (fun v hv => (g s).pos q v hv)).det_pos.ne'
  have h := traceForm_eq_basis b e (bil (E := E) ((g s).inner q)) (ricBil (Rc s) q) hGb
  have hgram : (Matrix.of fun a c => bil (E := E) ((g s).inner q) (e a) (e c)) =
      Matrix.of fun a c => gco b g x₀ a c (s, extChartAt I x₀ q) := by
    ext a c
    simp only [Matrix.of_apply]
    exact (gco_eq_frame b g x₀ s hq a c).symm
  refine h.trans ?_
  rw [scal_apply_point, hgram]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hej : e j = frameMap I x₀ q (b j) := by rw [he, frameBasis_apply]
  have hek : e k = frameMap I x₀ q (b k) := by rw [he, frameBasis_apply]
  rw [ricBil_apply, hej, hek]
  exact ricInt_frame_o b g T hsm D Rc hcs htor hmet hR x₀ hs hq j k

variable (hev : ∀ s ∈ Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (Y x)) →
    ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
    (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (e i x))) →
    ∀ x : M, (∀ i j, (g s).inner x (e i x) (e j x) = if i = j then 1 else 0) →
    HasDerivWithinAt (fun s' : ℝ => (g s').inner x (X x) (Y x))
      (-2 * ∑ i, (g s).inner x (LeanEval.Geometry.SphereTheorem.curv (D s) (e i) X Y x) (e i x))
      (Ico (0 : ℝ) T) s)

include hsm hcs htor hmet hR hev in
/-- The Ricci flow equation in coordinates. -/
theorem gco_flow_o (x₀ : M) : ∀ p ∈ odom I T x₀, ∀ i j,
    pd (odom I T x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) p =
      -(ricci (Do I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p
        + ricci (Do I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) j i p) := by
  rintro ⟨s, y⟩ ⟨hs, hy⟩ i j
  have hs' : s ∈ Ico (0 : ℝ) T := Ioo_subset_Ico_self hs
  set q := (extChartAt I x₀).symm y with hqdef
  have hq : q ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have hyq : extChartAt I x₀ q = y := (extChartAt I x₀).right_inv hy
  have hd : ∀ i j, HasDerivAt (fun s' => gco b g x₀ i j (s', y))
      (-2 * ricci (Do I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j (s, y)) s := by
    intro i j
    obtain ⟨X, hX, hXq⟩ :=
      Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (frameMap I x₀ q (b i))
    obtain ⟨Y, hY, hYq⟩ :=
      Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (frameMap I x₀ q (b j))
    obtain ⟨e, he, hON⟩ := exists_orthonormal_fields (g s) q
    have h := hev s hs' X Y hX hY e he q hON
    have hsum : ∑ a, (g s).inner q (LeanEval.Geometry.SphereTheorem.curv (D s) (e a) X Y q)
        (e a q) = ricInt (Rc s) q (X q) (Y q) := by
      refine (Finset.sum_congr rfl fun a _ => ?_).trans
        (ricInt_eq_sum_orthonormal (g s) (Rc s) q (fun a => e a q) hON (X q) (Y q)).symm
      exact congrArg (fun w => (g s).inner q w (e a q)) (hR s hs' (e a) X Y (he a) hX hY q).symm
    rw [hsum, hXq, hYq, ricInt_frame_o b g T hsm D Rc hcs htor hmet hR x₀ hs hq, hyq] at h
    exact h.hasDerivAt (Ico_mem_nhds hs.1 hs.2)
  have hpd : ∀ i j, pd (odom I T x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) (s, y) =
      -2 * ricci (Do I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j (s, y) := by
    intro i j
    have hdiff : DifferentiableAt ℝ (gco b g x₀ i j) (s, y) :=
      ((gco_contDiffOn_o b g T hsm x₀ i j).contDiffAt
        ((isOpen_odom T x₀).mem_nhds ⟨hs, hy⟩)).differentiableAt (by simp)
    exact (hasDerivAt_time_open isOpen_Ioo (isOpen_extChartAt_target x₀) hs hy hdiff).unique
      (hd i j)
  have hsym : gco b g x₀ i j = gco b g x₀ j i := funext fun p => gco_symm b g x₀ i j p
  have e1 := hpd i j
  have e2 := hpd j i
  rw [← hsym] at e2
  linarith

end Flow

end Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi
