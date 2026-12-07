import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Scaling
import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__connection_regularity

/-!
# Assembly of the frozen o120 statement from a qualitative Schur core

`SchurCore C` is the analytic content of o120 (quantitative Schur + interpolation): for every
`η > 0` there is `ε > 0` such that pointwise `ε`-isotropic curvature with `|K| ≤ 1` and the
six-field second-derivative bound `C` has a smooth `q₀` with `|K - q₀| ≤ η` and `|dq₀| ≤ η`.
`o120Body_of_core` does the rest of o120: the point where `|K| = 1` is attained has `K = 1`
(isotropy with `κ ≥ 0`), so `c = q₀ x₁ ≥ 1/2`; the metric `c • h` with `q = q₀ / c` has
sectional defect `≤ 2η` and gradient `≤ 2√2 η`.  Rescaling uses the accepted o119 helpers.
-/

set_option linter.unusedVariables false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__pic2_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- A globally smooth vector field. -/
def SmoothField (X : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x))

variable (I M) in
/-- The six-field second covariant curvature-derivative bound of o119/o120. -/
def SixFieldBound (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _)) (C : ℝ) : Prop :=
  (fun (Smooth : ((x : M) → TangentSpace I x) → Prop) => ((fun (R:((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ M→ ℝ)=>(fun (dR:((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ M→ ℝ)=>∀ U V X Y Z W:((x:M)→ TangentSpace I x),Smooth U→ Smooth V→ Smooth X→ Smooth Y→ Smooth Z→ Smooth W→ ∀ x:M,h.inner x (U x) (U x)=1→ h.inner x (V x) (V x)=1→ h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (Z x) (Z x)=1→ h.inner x (W x) (W x)=1→ |mvfderiv I (dR V X Y Z W) x (U x) - dR (fun z:M=>A V z (U z)) X Y Z W x - dR V (fun z:M=>A X z (U z)) Y Z W x - dR V X (fun z:M=>A Y z (U z)) Z W x - dR V X Y (fun z:M=>A Z z (U z)) W x - dR V X Y Z (fun z:M=>A W z (U z)) x|≤C) (fun V X Y Z W y=>mvfderiv I (R X Y Z W) y (V y) - R (fun z:M=>A X z (V z)) Y Z W y - R X (fun z:M=>A Y z (V z)) Z W y - R X Y (fun z:M=>A Z z (V z)) W y - R X Y Z (fun z:M=>A W z (V z)) y)) (fun X Y Z W y=>h.inner y (LeanEval.Geometry.SphereTheorem.curv A X Y W y) (Z y)))) (fun X : (x : M) → TangentSpace I x => ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)))

variable (I M) in
/-- The body of the frozen o120 statement (after its instance binders). -/
def O120Body : Prop := (fun (Smooth:((x:M)→ TangentSpace I x)→ Prop)=>3≤Module.finrank ℝ E→ ∀ C:ℝ,0<C→ ∀ δ:ℝ,0<δ→ ∃ ε:ℝ,0<ε∧∀ (h:Bundle.RiemannianMetric (TangentSpace I:M→ Type _)) (A:CovariantDerivative I E (TangentSpace I:M→ Type _)),(∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun x:M=>h.inner x (X x) (Y x)))→ A.torsion=0→ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A→ (∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ∀ x:M,h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (X x) (Y x)=0→ |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)|≤1)→ (∃ x:M,∃ X Y:((x:M)→ TangentSpace I x),Smooth X∧Smooth Y∧h.inner x (X x) (X x)=1∧h.inner x (Y x) (Y x)=1∧h.inner x (X x) (Y x)=0∧|h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)|=1)→ ((fun (R:((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ M→ ℝ)=>(fun (dR:((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ M→ ℝ)=>∀ U V X Y Z W:((x:M)→ TangentSpace I x),Smooth U→ Smooth V→ Smooth X→ Smooth Y→ Smooth Z→ Smooth W→ ∀ x:M,h.inner x (U x) (U x)=1→ h.inner x (V x) (V x)=1→ h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (Z x) (Z x)=1→ h.inner x (W x) (W x)=1→ |mvfderiv I (dR V X Y Z W) x (U x) - dR (fun z:M=>A V z (U z)) X Y Z W x - dR V (fun z:M=>A X z (U z)) Y Z W x - dR V X (fun z:M=>A Y z (U z)) Z W x - dR V X Y (fun z:M=>A Z z (U z)) W x - dR V X Y Z (fun z:M=>A W z (U z)) x|≤C) (fun V X Y Z W y=>mvfderiv I (R X Y Z W) y (V y) - R (fun z:M=>A X z (V z)) Y Z W y - R X (fun z:M=>A Y z (V z)) Z W y - R X Y (fun z:M=>A Z z (V z)) W y - R X Y Z (fun z:M=>A W z (V z)) y)) (fun X Y Z W y=>h.inner y (LeanEval.Geometry.SphereTheorem.curv A X Y W y) (Z y)))→ (∀ x:M,∃ κ:ℝ,0≤κ∧∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (X x) (Y x)=0→ |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - κ|≤ε)→ ∃ c:ℝ,0<c∧∃ (hnew:Bundle.RiemannianMetric (TangentSpace I:M→ Type _)) (q:M→ ℝ),(∀ (x:M) (v w:TangentSpace I x),hnew.inner x v w=c * h.inner x v w)∧(∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun x:M=>hnew.inner x (X x) (Y x)))∧A.torsion=0∧@LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk hnew) A∧ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) q∧(∃ x:M,q x=1)∧(∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ∀ x:M,hnew.inner x (X x) (X x)=1→ hnew.inner x (Y x) (Y x)=1→ hnew.inner x (X x) (Y x)=0→ |hnew.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x|≤δ)∧(∀ (x:M) (v:TangentSpace I x),hnew.inner x v v=1→ |mvfderiv I q x v|≤δ)) (fun X:(x:M)→ TangentSpace I x=>ContMDiff I I.tangent (⊤:ℕ∞) (fun x:M=>Bundle.TotalSpace.mk' E x (X x)))

variable (I M) in
/-- The qualitative Schur core of o120. -/
def SchurCore (C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
    ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
      (A : CovariantDerivative I E (TangentSpace I : M → Type _)),
    (∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) →
    A.torsion = 0 →
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk h) A →
    (∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y → ∀ x : M,
      h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 →
      |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)| ≤ 1) →
    SixFieldBound I M h A C →
    (∀ x : M, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ X Y : (x : M) → TangentSpace I x, SmoothField X →
      SmoothField Y → h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - κ| ≤ ε) →
    ∃ q₀ : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) q₀ ∧
      (∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y → ∀ x : M,
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 →
        |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q₀ x| ≤ η) ∧
      (∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 → |mvfderiv I q₀ x v| ≤ η)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I (⊤ : ℕ∞) M] in
/-- Scaling both arguments of a metric pairing. -/
theorem inner_smul_smul (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (a : ℝ) (v w : TangentSpace I x) : g.inner x (a • v) (a • w) = a ^ 2 * g.inner x v w := by
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

open Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
  Submission.Obl.SphereFlow__quarter_pinched_pic2 in
/-- **o120 from its Schur core.** -/
theorem o120Body_of_core [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hcore : ∀ C : ℝ, 0 < C → SchurCore I M C) : O120Body I M := by
  unfold O120Body
  intro hn C hC δ hδ
  set η : ℝ := min (δ / 3) (1 / 2) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hη3 : η ≤ δ / 3 := min_le_left _ _
  obtain ⟨ε₀, hε₀, hcε⟩ := hcore C hC η hη
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), ?_⟩
  intro h A hsm htor hcomp hK1 hatt hsix hiso
  obtain ⟨q₀, hq₀, hKq, hdq⟩ := hcε h A hsm htor hcomp hK1 hsix (fun x => by
    obtain ⟨κ, hκ, hb⟩ := hiso x
    exact ⟨κ, hκ, fun X Y hX hY h1 h2 h3 => (hb X Y hX hY h1 h2 h3).trans (min_le_left _ _)⟩)
  obtain ⟨x₁, X₁, Y₁, hX₁, hY₁, h11, h22, h12, habs⟩ := hatt
  -- the attained absolute value one is `K = 1`, since `K ≥ κ - 1/2 ≥ -1/2`
  have hK₁ : h.inner x₁ (LeanEval.Geometry.SphereTheorem.curv A X₁ Y₁ Y₁ x₁) (X₁ x₁) = 1 := by
    obtain ⟨κ, hκ, hb⟩ := hiso x₁
    have hb1 := hb X₁ Y₁ hX₁ hY₁ h11 h22 h12
    have hm : min ε₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    rw [abs_le] at hb1
    rcases (abs_eq zero_le_one).mp habs with h1 | h1
    · exact h1
    · linarith
  have hc : 1 / 2 ≤ q₀ x₁ := by
    have h1 := hKq X₁ Y₁ hX₁ hY₁ x₁ h11 h22 h12
    rw [hK₁, abs_le] at h1
    linarith
  set c := q₀ x₁ with hc_def
  have hc0 : 0 < c := by linarith
  have hsmooth := Submission.SphereFlow.metric_regularity h hsm
  have : A.ContMDiffCovariantDerivative ∞ :=
    Submission.SphereFlow.connection_regularity h hsmooth A htor hcomp
  have hSP : SmoothPairings h := fun X Y => hsm X Y X.contMDiff Y.contMDiff
  set k := Real.sqrt c with hk_def
  have hk : 0 < k := Real.sqrt_pos.mpr hc0
  have hk2 : k ^ 2 = c := Real.sq_sqrt hc0.le
  have hck : 1 / 3 ≤ c * k := by nlinarith
  refine ⟨c, hc0, scaledMetric h c hc0, fun x => c⁻¹ * q₀ x, fun x v w => rfl, ?_, htor, ?_,
    contMDiff_const.mul hq₀, ⟨x₁, inv_mul_cancel₀ hc0.ne'⟩, ?_, ?_⟩
  · intro X Y hX hY
    exact contMDiff_const.mul (hsm X Y hX hY)
  · exact compatible_scale h _ hSP A hcomp c (fun x v w => rfl)
  · intro X Y hX hY x hXX hYY hXY
    change c * h.inner x (X x) (X x) = 1 at hXX
    change c * h.inner x (Y x) (Y x) = 1 at hYY
    change c * h.inner x (X x) (Y x) = 0 at hXY
    let X' : Fields I M := ⟨X, hX⟩
    let Y' : Fields I M := ⟨Y, hY⟩
    let Xk : (x : M) → TangentSpace I x := fun y => k • X y
    let Yk : (x : M) → TangentSpace I x := fun y => k • Y y
    have hXk : SmoothField Xk := (k • X').contMDiff
    have hYk : SmoothField Yk := (k • Y').contMDiff
    have hsec : h.inner x (LeanEval.Geometry.SphereTheorem.curv A Xk Yk Yk x) (Xk x) =
        k ^ 4 * h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) :=
      sectional_smul_fields h A htor k X' Y' x
    have hK := hKq Xk Yk hXk hYk x
      (by show h.inner x (k • X x) (k • X x) = 1; rw [inner_smul_smul, hk2]; exact hXX)
      (by show h.inner x (k • Y x) (k • Y x) = 1; rw [inner_smul_smul, hk2]; exact hYY)
      (by show h.inner x (k • X x) (k • Y x) = 0; rw [inner_smul_smul, hk2]; exact hXY)
    rw [hsec] at hK
    change |c * h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) -
      c⁻¹ * q₀ x| ≤ δ
    have hk4 : k ^ 4 = c ^ 2 := by rw [← hk2]; ring
    rw [hk4] at hK
    have hrw : c * h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) -
        c⁻¹ * q₀ x = c⁻¹ * (c ^ 2 * h.inner x
          (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q₀ x) := by
      field_simp
    rw [hrw, abs_mul, abs_of_pos (inv_pos.mpr hc0)]
    calc c⁻¹ * |c ^ 2 * h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) -
          q₀ x| ≤ c⁻¹ * η := mul_le_mul_of_nonneg_left hK (inv_pos.mpr hc0).le
      _ ≤ 2 * η := by
          rw [inv_mul_le_iff₀ hc0]; nlinarith
      _ ≤ δ := by linarith
  · intro x v hv
    change c * h.inner x v v = 1 at hv
    have hdiff : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) q₀ x :=
      (hq₀.mdifferentiable (by simp)) x
    have hd : mvfderiv I (fun x => c⁻¹ * q₀ x) x v = c⁻¹ * mvfderiv I q₀ x v := by
      rw [mvfderiv_fun_mul mdifferentiableAt_const hdiff, mvfderiv_const]
      simp
    have hv' : h.inner x (k • v) (k • v) = 1 := by
      rw [inner_smul_smul, hk2]; exact hv
    have hdv := hdq x (k • v) hv'
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hk] at hdv
    rw [hd, abs_mul, abs_of_pos (inv_pos.mpr hc0)]
    have h1 : |mvfderiv I q₀ x v| ≤ η / k := by
      rw [le_div_iff₀ hk]; linarith
    calc c⁻¹ * |mvfderiv I q₀ x v| ≤ c⁻¹ * (η / k) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc0).le
      _ = η / (c * k) := by field_simp
      _ ≤ 3 * η := by rw [div_le_iff₀ (by positivity)]; nlinarith
      _ ≤ δ := by linarith

end Submission.Obl.SphereFlow__pic2_rounding
