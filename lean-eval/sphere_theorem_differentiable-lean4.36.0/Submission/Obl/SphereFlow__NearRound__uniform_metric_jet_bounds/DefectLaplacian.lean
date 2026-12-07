import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureDefect
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CurvatureLaplacian

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi Shi.Intr LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

noncomputable def curvatureDefectLaplacian (κ t : ℝ) (x : M) : ℝ :=
  lap (Dco I (energyBasis b g t x) x) (gco (energyBasis b g t x) g x)
    (invMat (gco (energyBasis b g t x) g x))
    (fun p : ℝ × E => curvatureDefectEnergy b (g := g) (D := D) (R := R) κ p.1
      ((extChartAt I x).symm p.2)) (t,extChartAt I x x)

variable (hF : NormalizedFlow g D R ρ) (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

lemma chartDefect_val (x : M) (κ : ℝ) (a : Fin 4 → Fin n) :
    (smoothAlg (chartDomain I x)).val
      (((normalizedChartData b hF hρ x).N 0-κ • roundArray (normalizedChartData b hF hρ x).g) a) =
      resU _ (tensorTimeChart b (curvatureDefect (g := g) (D := D) (R := R) κ) x a) := by
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, chartN_val]
  funext p
  change tensorTimeChart b (curvatureJet (g := g) (D := D) (R := R) 0) x a p -
      κ*(gco b g x (a 1) (a 2) p*gco b g x (a 0) (a 3) p-
        gco b g x (a 0) (a 2) p*gco b g x (a 1) (a 3) p) = _
  exact (curvatureDefect_chart b hF κ x (chartDomain_sub_dom x p.2) a).symm

lemma chartDefectEnergy_val (x : M) (κ : ℝ) (p : chartDomain I x) :
    (Shi.inner (normalizedChartData b hF hρ x).P
      ((normalizedChartData b hF hρ x).N 0-κ • roundArray (normalizedChartData b hF hρ x).g)
      ((normalizedChartData b hF hρ x).N 0-κ • roundArray (normalizedChartData b hF hρ x).g)).1 p =
      curvatureDefectEnergy b (g := g) (D := D) (R := R) κ p.1.1 ((extChartAt I x).symm p.1.2) := by
  rw [inner_val]
  have hs (a : Fin 4 → Fin n) :
      (((normalizedChartData b hF hρ x).N 0-κ • roundArray (normalizedChartData b hF hρ x).g) a).1 p =
        tensorTimeChart b (curvatureDefect (g := g) (D := D) (R := R) κ) x a p :=
    congrFun (chartDefect_val b hF hρ x κ a) p
  simp only [hs]
  rw [curvatureDefectEnergy, tensorNormSq_chart b (g p.1.1) _ x p.2.2, TensorNorm.pair_eq_inner]
  rfl

lemma defectFrame_val (κ t : ℝ) (x : M) :
    (Shi.inner (normalizedChartData (energyBasis b g t x) hF hρ x).P
      ((normalizedChartData (energyBasis b g t x) hF hρ x).N 0-
        κ • roundArray (normalizedChartData (energyBasis b g t x) hF hρ x).g)
      ((normalizedChartData (energyBasis b g t x) hF hρ x).N 0-
        κ • roundArray (normalizedChartData (energyBasis b g t x) hF hρ x).g)).1 =
      resU _ (fun p : ℝ × E => curvatureDefectEnergy b (g := g) (D := D) (R := R) κ p.1
        ((extChartAt I x).symm p.2)) := by
  funext p
  rw [chartDefectEnergy_val]
  exact curvatureDefectEnergy_eq_basis _ _ κ _ _

lemma defectFrame_energy (κ : ℝ) {t : ℝ} (ht : 0 < t) (x : M) :
    (Shi.inner (normalizedChartData (energyBasis b g t x) hF hρ x).P
      ((normalizedChartData (energyBasis b g t x) hF hρ x).N 0-
        κ • roundArray (normalizedChartData (energyBasis b g t x) hF hρ x).g)
      ((normalizedChartData (energyBasis b g t x) hF hρ x).N 0-
        κ • roundArray (normalizedChartData (energyBasis b g t x) hF hρ x).g)).1 (energyPoint ht x) =
      curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x := by
  rw [defectFrame_val]
  change curvatureDefectEnergy b κ t ((extChartAt I x).symm (extChartAt I x x)) = _
  rw [extChartAt_to_inv]

lemma defectFrame_laplacian (κ : ℝ) {t : ℝ} (ht : 0 < t) (x : M) :
    chartEval x (energyPoint ht x)
      ((normalizedChartData (energyBasis b g t x) hF hρ x).lap0
        (Shi.inner (normalizedChartData (energyBasis b g t x) hF hρ x).P
          ((normalizedChartData (energyBasis b g t x) hF hρ x).N 0-
            κ • roundArray (normalizedChartData (energyBasis b g t x) hF hρ x).g)
          ((normalizedChartData (energyBasis b g t x) hF hρ x).N 0-
            κ • roundArray (normalizedChartData (energyBasis b g t x) hF hρ x).g))) =
      curvatureDefectLaplacian b (g := g) (D := D) (R := R) κ t x :=
  congrFun (chart_laplacian_val _ hF hρ x _ _ (defectFrame_val b hF hρ κ t x)) (energyPoint ht x)

lemma defectFrame_component (κ : ℝ) {t : ℝ} (ht : 0 < t) (x : M) (a : Fin 4 → Fin n) :
    |(((normalizedChartData (energyBasis b g t x) hF hρ x).N 0-
      κ • roundArray (normalizedChartData (energyBasis b g t x) hF hρ x).g) a).1 (energyPoint ht x)| ≤
        Real.sqrt (curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x) := by
  let e := energyBasis b g t x
  let A := normalizedChartData e hF hρ x
  let p := energyPoint (I := I) ht x
  let S := A.N 0-κ • roundArray A.g
  have hG : (Matrix.of fun i j => (A.g i j).1 p).PosDef := by
    change (Matrix.of fun i j => gco e g x i j (t,extChartAt I x x)).PosDef
    exact gram_posDef_of_mem e g x (mem_extChartAt_target x)
  have hGP (i j : Fin n) : ∑ k, (A.g i k).1 p*(A.P k j).1 p = if i=j then 1 else 0 := by
    change ∑ k, gco (energyBasis b g t x) g x i k (t,extChartAt I x x)*
      invMat (gco (energyBasis b g t x) g x) k j (t,extChartAt I x x) = _
    simp only [energyBasis_orthonormal, energyBasis_inverse]
    simp
  have hs := sq_le_inner (fun i j => (A.g i j).1 p) (fun i j => (A.P i j).1 p)
    hG hGP (fun a => (S a).1 p) a
  have hgg (i : Fin n) : (A.g i i).1 p = 1 := by
    exact (energyBasis_orthonormal b t x i i).trans (ite_eq_left rfl)
  rw [← inner_val, defectFrame_energy b hF hρ κ ht x] at hs
  simp only [hgg, Finset.prod_const_one, mul_one] at hs
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs

include hF hρ

lemma defect_laplacian_at_max (κ a : ℝ) {t : ℝ} (ht : 0 < t) (x : M)
    (hmax : ∀ y, curvatureEnergy b (g := g) (D := D) (R := R) 1 t y +
      a*curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t y ≤
        curvatureEnergy b (g := g) (D := D) (R := R) 1 t x +
          a*curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x) :
    curvatureEnergyLaplacian b (g := g) (D := D) (R := R) 1 t x +
      a*curvatureDefectLaplacian b (g := g) (D := D) (R := R) κ t x ≤ 0 := by
  let e := energyBasis b g t x
  let A := normalizedChartData e hF hρ x
  let p := energyPoint (I := I) ht x
  let S := A.N 0-κ • roundArray A.g
  let F := Shi.inner A.P (A.N 1) (A.N 1)
  let Q := Shi.inner A.P S S
  let f (q : ℝ × E) := curvatureEnergy b (g := g) (D := D) (R := R) 1 q.1
    ((extChartAt I x).symm q.2)
  let u (q : ℝ × E) := curvatureDefectEnergy b (g := g) (D := D) (R := R) κ q.1
    ((extChartAt I x).symm q.2)
  have hFv : (smoothAlg (chartDomain I x)).val F = resU _ f := energyFrame_val b hF hρ 1 t x
  have hQv : (smoothAlg (chartDomain I x)).val Q = resU _ u := defectFrame_val b hF hρ κ t x
  have hval : ((1 : ℝ) • F+a • Q).1 = resU _ (fun q => 1*f q+a*u q) := by
    change (smoothAlg (chartDomain I x)).val ((1 : ℝ) • F+a • Q) = _
    rw [map_add,map_smul,map_smul,hFv,hQv]
    rfl
  have hdiff : ContDiffOn ℝ ∞ (fun q => 1*f q+a*u q) (dom I x) :=
    (contDiffOn_const.mul (curvatureEnergy_chart_contDiffOn b hF 1 x)).add
      (contDiffOn_const.mul (curvatureDefectEnergy_chart_contDiffOn b hF κ x))
  have hloc : IsLocalMax (fun z => 1*f (t,z)+a*u (t,z)) (extChartAt I x x) := by
    apply Eventually.of_forall
    intro z
    dsimp only [f,u]
    rw [extChartAt_to_inv]
    simpa only [one_mul] using hmax ((extChartAt I x).symm z)
  have hl := chart_laplacian_nonpos e (g := g) x _ hdiff ht (mem_extChartAt_target x) hloc
  have he := congrFun (chart_laplacian_val e hF hρ x _ _ hval) p
  change chartEval x p (A.lap0 ((1 : ℝ) • F+a • Q)) = _ at he
  rw [normalized_laplacian_linear,map_add,map_smul,map_smul] at he
  rw [energyFrame_laplacian b hF hρ 1 ht x,defectFrame_laplacian b hF hρ κ ht x] at he
  simpa only [smul_eq_mul,one_mul] using he.trans_le hl

lemma curvatureDefect_laplacian_lower (κ : ℝ) {t : ℝ} (ht : 0 < t) (x : M) :
    2*curvatureEnergy b (g := g) (D := D) (R := R) 1 t x -
      (2*(n : ℝ)^4*(n : ℝ)^4*n*n*Real.sqrt
        (curvatureEnergy b (g := g) (D := D) (R := R) 2 t x))*
        Real.sqrt (curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x) ≤
      curvatureDefectLaplacian b (g := g) (D := D) (R := R) κ t x := by
  let e := energyBasis b g t x
  let A := normalizedChartData e hF hρ x
  let p := energyPoint (I := I) ht x
  let ev := chartEval x p
  let S := A.N 0-κ • roundArray A.g
  obtain ⟨q,r,hqr,hq,hqt,heq⟩ := chart_normalizing_factor e hF hρ x p
  have hP (i j : Fin n) : |ev (A.P i j)| ≤ 1 := by
    change |invMat (gco (energyBasis b g t x) g x) i j (t,extChartAt I x x)| ≤ 1
    rw [energyBasis_inverse]
    split_ifs <;> norm_num
  have hcv : A.cv S = A.N 1 :=
    normalized_cv_defect A κ (normalized_metric_derivative A q r hqr hq hqt)
  have hcv₂ : A.cv (A.cv S) = A.N 2 := by rw [hcv]; rfl
  have hid := normalized_tensor_laplacian A q r hqr hq hqt ev heq S
  have he₁ : ev (Shi.inner A.P (A.N 1) (A.N 1)) =
      curvatureEnergy b (g := g) (D := D) (R := R) 1 t x :=
    energyFrame_energy b hF hρ 1 ht x
  rw [hcv,he₁,defectFrame_laplacian b hF hρ κ ht x] at hid
  have hb := tensor_laplacian_pair_bound A ev S
    (Real.sqrt_nonneg (curvatureDefectEnergy b (g := g) (D := D) (R := R) κ t x)) hP
    (defectFrame_component b hF hρ κ ht x)
    (by rw [hcv₂]; exact energyFrame_component b hF hρ 2 ht x)
  have hl := (neg_le_neg hb).trans (neg_abs_le (ev (Shi.inner A.P S (A.lp S))))
  rw [hid]
  norm_num only at hl
  nlinarith only [hl]

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
