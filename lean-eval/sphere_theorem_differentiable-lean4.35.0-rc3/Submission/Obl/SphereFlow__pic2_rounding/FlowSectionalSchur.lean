import Submission.Obl.SphereFlow__pic2_rounding.FlowSchur
import Submission.Obl.SphereFlow__pic2_rounding.CenterShift
import Submission.Obl.SphereFlow__pic2_rounding.SectionalTensor
import Submission.Obl.SphereFlow__pic2_rounding.StaticScalar
import Submission.Obl.SphereFlow__pic2_rounding.ScalarMean

/-! A smooth almost-constant sectional center on a Ricci-flow slice. -/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

set_option linter.style.haveILetI false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Shi.Flow T g c R)

/-- A pointwise sectional center and a Shi Hessian bound give a smooth center
with sectional error `2ε` and gradient at most `140 √(ε B)`. -/
theorem flow_sectional_schur (hn : 3 ≤ Module.finrank ℝ E)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hnear : ∀ x : M, ∃ q : ℝ, ∀ U V : Fields I M,
      (g t).inner x (U x) (U x) = 1 → (g t).inner x (V x) (V x) = 1 →
      (g t).inner x (U x) (V x) = 0 →
      |(g t).inner x (R t x (U x) (V x) (V x)) (U x) - q| ≤ ε)
    (hHess : ∀ x : M, Shi.uI b hF 2 t x ≤ B ^ 2) :
    ∃ κ : Scalars I M,
      (∀ U V : Fields I M, ∀ x,
        (g t).inner x (U x) (U x) = 1 → (g t).inner x (V x) (V x) = 1 →
        (g t).inner x (U x) (V x) = 0 →
        |(g t).inner x (R t x (U x) (V x) (V x)) (U x) - κ x| ≤ 2 * ε) ∧
      (∀ (x : M) (v : TangentSpace I x), (g t).inner x v v = 1 →
        |mvfderiv I κ x v| ≤ 140 * Real.sqrt (ε * B)) := by
  letI := RiemannianBundle.mk (g t)
  letI : (c t).ContMDiffCovariantDerivative ∞ := hF.cs t ⟨ht.1.le, ht.2⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, slice_contMDiff g (Ico 0 T) hF.sm ⟨ht.1.le, ht.2⟩, fun _ _ _ => rfl⟩
  have hcurv (X Y Z W : Fields I M) (x : M) :
      (g t).inner x (R t x (X x) (Y x) (Z x)) (W x) = rm (c t) X Y Z W x := by
    rw [hF.curv t ⟨ht.1.le, ht.2⟩ X Y Z X.contMDiff Y.contMDiff Z.contMDiff x]
    rw [rm_apply, curvatureForm_apply, curvature_eq (c t) (hF.tor t ⟨ht.1.le, ht.2⟩)]
    rfl
  have hunit (x : M) (v : TangentSpace I x) : (g t).inner x v v = 1 ↔ ‖v‖ = 1 := by
    change inner ℝ v v = 1 ↔ ‖v‖ = 1
    rw [real_inner_self_eq_norm_sq]
    constructor <;> intro h
    · nlinarith [norm_nonneg v]
    · rw [h, one_pow]
  have hnear' : ∀ x : M, ∃ q : ℝ, ∀ U V : Fields I M,
      ‖U x‖ = 1 → ‖V x‖ = 1 → inner ℝ (U x) (V x) = 0 →
      |rm (c t) U V V U x - q| ≤ ε := by
    intro x
    obtain ⟨q, hq⟩ := hnear x
    refine ⟨q, fun U V hU hV hUV => ?_⟩
    rw [← hcurv]
    exact hq U V ((hunit x _).mpr hU) ((hunit x _).mpr hV) hUV
  obtain ⟨q, hq, htrace⟩ := exists_static_normalized_scalar (by omega) (g t) (c t)
    (fun X Y hX hY => (pairing (⟨X, hX⟩ : Fields I M) ⟨Y, hY⟩).contMDiff)
    (hF.tor t ⟨ht.1.le, ht.2⟩) (hF.met t ⟨ht.1.le, ht.2⟩)
  let κ : Scalars I M := ⟨q, hq⟩
  have htrace' (e : Fin (Module.finrank ℝ E) → Fields I M) (x : M)
      (he : ∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) :
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ x =
        ∑ i, ∑ j, rm (c t) (e i) (e j) (e j) (e i) x := by
    have h := htrace (fun i => e i) (fun i => (e i).contMDiff) x he
    simp only [rm_apply, curvatureForm_apply, curvature_eq (c t) (hF.tor t ⟨ht.1.le, ht.2⟩)]
    exact h
  refine ⟨κ, ?_, ?_⟩
  · intro U V x hU hV hUV
    obtain ⟨a, ha⟩ := hnear' x
    rw [hcurv]
    exact sectional_near_normalized_scalar (c t) (by omega) x hε a (κ x)
      (fun e he => htrace' e x he) ha U V ((hunit x _).mp hU) ((hunit x _).mp hV) hUV
  · intro x v hv
    have hnear4 : ∀ y : M, ∃ a : ℝ, ∀ X : Fin 4 → Fields I M,
        (∀ i, (g t).inner y (X i y) (X i y) = 1) →
        |(g t).inner y (R t y (X 0 y) (X 1 y) (X 3 y)) (X 2 y) -
          a * ((g t).inner y (X 0 y) (X 2 y) * (g t).inner y (X 1 y) (X 3 y) -
            (g t).inner y (X 0 y) (X 3 y) * (g t).inner y (X 1 y) (X 2 y))| ≤ 6 * ε := by
      intro y
      obtain ⟨a, ha⟩ := hnear' y
      refine ⟨a, fun X hX => ?_⟩
      rw [hcurv]
      exact rm_defect_bound_of_sectional (c t) (hF.tor t ⟨ht.1.le, ht.2⟩)
        (hF.met t ⟨ht.1.le, ht.2⟩) y hε a ha X (fun i => (hunit y _).mp (hX i))
    have htraceR (e : Fin (Module.finrank ℝ E) → Fields I M) (y : M)
        (he : ∀ i j, (g t).inner y (e i y) (e j y) = if i = j then 1 else 0) :
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ y =
          ∑ i, ∑ j, (g t).inner y (R t y (e i y) (e j y) (e j y)) (e i y) := by
      simpa only [hcurv] using htrace' e y he
    have h := flow_schur_gradient_bound b hF hn ht hB hnear4 hHess κ htraceR x v hv
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)] at h
    have hsix : Real.sqrt 6 ≤ (5 : ℝ) / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg (6 : ℝ)]
    exact h.trans (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsix) (Real.sqrt_nonneg (ε * B))])


/-- At a point where a unit sectional curvature is one, the scalar center
can be normalized additively, retaining the same metric and gradient bound. -/
theorem flow_sectional_schur_at_unit_section (hn : 3 ≤ Module.finrank ℝ E)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hnear : ∀ x : M, ∃ q : ℝ, ∀ U V : Fields I M,
      (g t).inner x (U x) (U x) = 1 → (g t).inner x (V x) (V x) = 1 →
      (g t).inner x (U x) (V x) = 0 →
      |(g t).inner x (R t x (U x) (V x) (V x)) (U x) - q| ≤ ε)
    (hHess : ∀ x : M, Shi.uI b hF 2 t x ≤ B ^ 2)
    (x₀ : M) (U₀ V₀ : Fields I M)
    (hU₀ : (g t).inner x₀ (U₀ x₀) (U₀ x₀) = 1)
    (hV₀ : (g t).inner x₀ (V₀ x₀) (V₀ x₀) = 1)
    (hUV₀ : (g t).inner x₀ (U₀ x₀) (V₀ x₀) = 0)
    (hK₀ : (g t).inner x₀ (R t x₀ (U₀ x₀) (V₀ x₀) (V₀ x₀)) (U₀ x₀) = 1) :
    ∃ q : Scalars I M, q x₀ = 1 ∧
      (∀ U V : Fields I M, ∀ x,
        (g t).inner x (U x) (U x) = 1 → (g t).inner x (V x) (V x) = 1 →
        (g t).inner x (U x) (V x) = 0 →
        |(g t).inner x (R t x (U x) (V x) (V x)) (U x) - q x| ≤ 4 * ε) ∧
      (∀ (x : M) (v : TangentSpace I x), (g t).inner x v v = 1 →
        |mvfderiv I q x v| ≤ 140 * Real.sqrt (ε * B)) := by
  obtain ⟨κ, hκsec, hκgrad⟩ := flow_sectional_schur b hF hn ht hε hB hnear hHess
  have hbase : |1 - κ x₀| ≤ 2 * ε := by
    simpa only [hK₀] using hκsec U₀ V₀ x₀ hU₀ hV₀ hUV₀
  obtain ⟨q, hq₀, hqsec, hqgrad⟩ := scalar_center_shift κ x₀ hbase
  refine ⟨q, hq₀, ?_, ?_⟩
  · intro U V x hU hV hUV
    have h := hqsec x _ (hκsec U V x hU hV hUV)
    linarith
  · intro x v hv
    rw [hqgrad]
    exact hκgrad x v hv

end Submission.Obl.SphereFlow__pic2_rounding
