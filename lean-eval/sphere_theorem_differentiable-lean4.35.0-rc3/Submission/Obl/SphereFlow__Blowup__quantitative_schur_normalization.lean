import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Blowup.quantitative_schur_normalization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Blowup__quantitative_schur_normalization/`
belong to this obligation.
-/

theorem Submission.SphereFlow.Blowup.quantitative_schur_normalization : ∀ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H} {M:Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤:ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M],(fun (Smooth:((x:M)→ TangentSpace I x)→ Prop)=>3≤Module.finrank ℝ E→ ∀ C:ℝ,0<C→ ∀ δ:ℝ,0<δ→ ∃ ε:ℝ,0<ε∧∀ (h:Bundle.RiemannianMetric (TangentSpace I:M→ Type _)) (A:CovariantDerivative I E (TangentSpace I:M→ Type _)),(∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun x:M=>h.inner x (X x) (Y x)))→ A.torsion=0→ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A→ (∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ∀ x:M,h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (X x) (Y x)=0→ |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)|≤1)→ (∃ x:M,∃ X Y:((x:M)→ TangentSpace I x),Smooth X∧Smooth Y∧h.inner x (X x) (X x)=1∧h.inner x (Y x) (Y x)=1∧h.inner x (X x) (Y x)=0∧|h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)|=1)→ ((fun (R:((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ M→ ℝ)=>(fun (dR:((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ M→ ℝ)=>∀ U V X Y Z W:((x:M)→ TangentSpace I x),Smooth U→ Smooth V→ Smooth X→ Smooth Y→ Smooth Z→ Smooth W→ ∀ x:M,h.inner x (U x) (U x)=1→ h.inner x (V x) (V x)=1→ h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (Z x) (Z x)=1→ h.inner x (W x) (W x)=1→ |mvfderiv I (dR V X Y Z W) x (U x) - dR (fun z:M=>A V z (U z)) X Y Z W x - dR V (fun z:M=>A X z (U z)) Y Z W x - dR V X (fun z:M=>A Y z (U z)) Z W x - dR V X Y (fun z:M=>A Z z (U z)) W x - dR V X Y Z (fun z:M=>A W z (U z)) x|≤C) (fun V X Y Z W y=>mvfderiv I (R X Y Z W) y (V y) - R (fun z:M=>A X z (V z)) Y Z W y - R X (fun z:M=>A Y z (V z)) Z W y - R X Y (fun z:M=>A Z z (V z)) W y - R X Y Z (fun z:M=>A W z (V z)) y)) (fun X Y Z W y=>h.inner y (LeanEval.Geometry.SphereTheorem.curv A X Y W y) (Z y)))→ (∀ x:M,∃ κ:ℝ,0≤κ∧∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (X x) (Y x)=0→ |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - κ|≤ε)→ ∃ c:ℝ,0<c∧∃ (hnew:Bundle.RiemannianMetric (TangentSpace I:M→ Type _)) (q:M→ ℝ),(∀ (x:M) (v w:TangentSpace I x),hnew.inner x v w=c * h.inner x v w)∧(∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun x:M=>hnew.inner x (X x) (Y x)))∧A.torsion=0∧@LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk hnew) A∧ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) q∧(∃ x:M,q x=1)∧(∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ∀ x:M,hnew.inner x (X x) (X x)=1→ hnew.inner x (Y x) (Y x)=1→ hnew.inner x (X x) (Y x)=0→ |hnew.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x|≤δ)∧(∀ (x:M) (v:TangentSpace I x),hnew.inner x v v=1→ |mvfderiv I q x v|≤δ)) (fun X:(x:M)→ TangentSpace I x=>ContMDiff I I.tangent (⊤:ℕ∞) (fun x:M=>Bundle.TotalSpace.mk' E x (X x))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _
  beta_reduce
  intro hn C hC δ hδ
  obtain ⟨ε, hε, hmain⟩ :=
    Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.main_core
      (I := I) (M := M) hn C hC δ hδ
  refine ⟨ε, hε, ?_⟩
  intro h A hsm htor hmet hK hmax hddR hround
  exact hmain h A hsm htor hmet hmax hddR hround
