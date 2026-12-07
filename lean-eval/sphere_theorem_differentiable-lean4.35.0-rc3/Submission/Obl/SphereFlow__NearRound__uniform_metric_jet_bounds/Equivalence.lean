import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Geometry
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Scalar
import Submission.Obl.SphereFlow__metric_regularity

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Exponentially small sectional and normalization defects give one comparison
constant for the metric on the entire nonnegative time axis. -/
theorem uniform_equivalence_of_normalized_flow
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (ρ : ℝ → ℝ) (κ C μ : ℝ) (hC : 0 < C) (hμ : 0 < μ)
    (hjoint : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Ici (0 : ℝ) ×ˢ univ))
    (hD : ∀ t ∈ Ici (0 : ℝ), CovariantDerivative.ContMDiffCovariantDerivative (D t) ∞ ∧
      (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g t)) (D t))
    (hflow : ∀ t ∈ Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (T% (e i))) → ∀ x : M,
      (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) →
      HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x))
        (-2 * (∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x)
          (e i x)) + 2 * ρ t * (g t).inner x (X x) (Y x)) (Ici (0 : ℝ)) t)
    (hρ : ∀ t ∈ Ici (0 : ℝ),
      |ρ t - ((Module.finrank ℝ E : ℝ) - 1) * κ| ≤ C * Real.exp (-μ * t))
    (hdecay : ∀ t ∈ Ici (0 : ℝ), ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x : M, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 →
        (g t).inner x (X x) (Y x) = 0 →
        |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x) - κ| ≤
          C * Real.exp (-μ * t)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ Ici (0 : ℝ), ∀ x : M, ∀ v : TangentSpace I x,
      L⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ L * (g 0).inner x v v := by
  classical
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set a : ℝ := 2 * (n + 1) * C with ha_def
  have ha : 0 ≤ a := by positivity
  refine ⟨Real.exp (a / μ), Real.one_le_exp (div_nonneg ha hμ.le), fun t ht x v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp
  obtain ⟨X, hX, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
  have hderiv : ∀ s ∈ Ici (0 : ℝ), ∃ d : ℝ,
      HasDerivWithinAt (fun s => (g s).inner x v v) d (Ici 0) s ∧
        |d| ≤ a * Real.exp (-μ * s) * (g s).inner x v v := by
    intro s hs
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g s⟩
    let : CovariantDerivative.ContMDiffCovariantDerivative (D s) ∞ := (hD s hs).1
    have hg : ∀ A B : (y : M) → TangentSpace I y,
        ContMDiff I I.tangent ∞ (T% A) → ContMDiff I I.tangent ∞ (T% B) →
        ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
          (fun y => (g s).inner y (A y) (B y)) := by
      intro A B hA hB
      exact (hjoint A B hA hB).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨hs, mem_univ y⟩)
    let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
      ⟨(g s).inner, Submission.SphereFlow.metric_regularity (g s) hg, fun _ _ _ => rfl⟩
    let ob : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
      (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr rfl)
    choose e he hex using fun i => Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (ob i)
    have hon : ∀ i j, (g s).inner x (e i x) (e j x) = if i = j then 1 else 0 := by
      intro i j
      rw [hex i, hex j]
      exact orthonormal_iff_ite.mp ob.orthonormal i j
    have hfl := hflow s hs X X hX hX e he x hon
    rw [hXx] at hfl
    refine ⟨_, hfl, ?_⟩
    have hric := ricci_defect_fields (D s) (hD s hs).2.1 (hD s hs).2.2
      (κ := κ) (by positivity : 0 ≤ C * Real.exp (-μ * s)) (hdecay s hs)
      x ob e he hex X hX
    change |(∑ i, (g s).inner x (LeanEval.Geometry.SphereTheorem.curv (D s) (e i) X X x)
      (e i x)) - (n - 1) * κ * (g s).inner x (X x) (X x)| ≤
      n * (C * Real.exp (-μ * s)) * (g s).inner x (X x) (X x) at hric
    rw [hXx] at hric
    have hpos := (g s).pos x v hv
    have h1 := hρ s hs
    set f := (g s).inner x v v
    set Ric := ∑ i, (g s).inner x (LeanEval.Geometry.SphereTheorem.curv (D s) (e i) X X x) (e i x)
    set ε := C * Real.exp (-μ * s)
    have hA : |(ρ s - (n - 1) * κ) * f| ≤ ε * f := by
      rw [abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right h1 hpos.le
    have hB : |Ric - (n - 1) * κ * f| ≤ n * ε * f := hric
    have hid : -2 * Ric + 2 * ρ s * f =
        2 * ((ρ s - (n - 1) * κ) * f) - 2 * (Ric - (n - 1) * κ * f) := by ring
    rw [hid]
    have hA' := abs_le.mp hA
    have hB' := abs_le.mp hB
    have hgoal : a * Real.exp (-μ * s) * f = 2 * (ε * f) + 2 * (n * ε * f) := by
      simp only [ha_def, ε]
      ring
    rw [hgoal, abs_le]
    constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]
  choose d hd hdb using hderiv
  let f' : ℝ → ℝ := fun s => if hs : s ∈ Ici (0 : ℝ) then d s hs else 0
  exact exponential_rate_comparison (q := fun s => (g s).inner x v v) (q' := f')
    ha hμ ((g 0).pos x v hv).le
    (fun s hs => by simpa only [f', dite_eq_left hs] using hd s hs)
    (fun s hs => by simpa only [f', dite_eq_left hs] using hdb s hs) t ht

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
