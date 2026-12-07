import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling.Geometry
import Submission.Obl.constant_curvature_sphere.CurvatureTensor
import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Algebra
import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__connection_regularity
set_option linter.unusedVariables false

/-!
Bounded algebraic tensors with only nonnegative round vanishing-scale limits are
uniformly close to the round ray at sufficiently large scales. For a metric
rescaling, an orthonormal frame multiplied by the square root of the scale realizes
the original metric's tensor. Polarization bounds its rescaled coefficients by 8;
the contraction estimate transfers coefficient closeness to all sectional curvatures.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling

open Submission.Obl.SphereFlow__PIC2__curvature_compact
open Submission.Obl.constant_curvature_sphere

theorem _root_.Submission.SphereFlow.Blowup.roundness_of_large_rescaling : ∀ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H} {M:Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤:ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M],(fun (Smooth:((x:M)→ TangentSpace I x)→ Prop)=>3≤Module.finrank ℝ E→ ∀ F:Set (Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ ℝ),(∀ (R:ℕ→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ ℝ) (a:ℕ→ ℝ) (S:Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ ℝ),(∀ m:ℕ,R m ∈ F)→ (∀ m:ℕ,0≤a m)→ Filter.Tendsto a Filter.atTop (nhds (0:ℝ))→ Filter.Tendsto (fun m i j k l=>a m * R m i j k l) Filter.atTop (nhds S)→ ((∀ i j k l,S i j k l=-S j i k l)∧(∀ i j k l,S i j k l=S k l i j)∧∀ i j k l,S i j k l + S j k i l + S k i j l=0)→ ∃ κ:ℝ,0≤κ∧∀ i j k l,S i j k l=κ * ((if i=k then 1 else 0) * (if j=l then 1 else 0) - (if i=l then 1 else 0) * (if j=k then 1 else 0)))→ ∀ ε:ℝ,0<ε→ ∃ B:ℝ,0<B∧∀ (g0 h:Bundle.RiemannianMetric (TangentSpace I:M→ Type _)) (A:CovariantDerivative I E (TangentSpace I:M→ Type _)) (b:ℝ),0<b→ B≤b→ (∀ (x:M) (v w:TangentSpace I x),h.inner x v w=b * g0.inner x v w)→ (∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun x:M=>h.inner x (X x) (Y x)))→ A.torsion=0→ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A→ (∀ X:Fin (Module.finrank ℝ E)→ ((x:M)→ TangentSpace I x),(∀ i,Smooth (X i))→ ∀ x:M,(∀ i j,g0.inner x (X i x) (X j x)=if i=j then 1 else 0)→ (fun i j k l=>g0.inner x (LeanEval.Geometry.SphereTheorem.curv A (X i) (X j) (X l) x) (X k x)) ∈ F)→ (∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ∀ x:M,h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (X x) (Y x)=0→ |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x)|≤1)→ (∀ x:M,∃ κ:ℝ,0≤κ∧∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (X x) (Y x)=0→ |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - κ|≤ε)) (fun X:(x:M)→ TangentSpace I x=>ContMDiff I I.tangent (⊤:ℕ∞) (fun x:M=>Bundle.TotalSpace.mk' E x (X x))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _
  beta_reduce
  intro hn F hF ε hε
  classical
  let N : ℝ := (Module.finrank ℝ E : ℝ)^4
  have hN : 0 < N := pow_pos (by exact_mod_cast (show 0 < Module.finrank ℝ E by omega)) 4
  have hFlim : RoundLimit F := by
    intro R a S hR ha ha0 hS halg
    obtain ⟨κ, hκ, heq⟩ := hF R a S hR ha ha0 hS halg
    exact ⟨κ, hκ, funext fun i => funext fun j => funext fun k => funext fun l => heq i j k l⟩
  obtain ⟨B, hB, hround⟩ := uniform_round hFlim 8 (ε / N) (div_pos hε hN)
  refine ⟨B, hB, ?_⟩
  intro g0 h A b hb hBb hscale hsm htor hmet hframe hsec x
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  have hmetric := Submission.SphereFlow.metric_regularity h hsm
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨h.inner, hmetric, fun _ _ _ => rfl⟩
  let : A.ContMDiffCovariantDerivative ∞ :=
    Submission.SphereFlow.connection_regularity h hmetric A htor hmet
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr rfl)
  let R := curvatureForm A htor x
  obtain ⟨hfirst, hlast, hcyc⟩ := curvatureForm_symmetries A htor hmet x
  have hsecR : ∀ u v : TangentSpace I x, inner ℝ u u = 1 → inner ℝ v v = 1 →
      inner ℝ u v = 0 → |R u v v u| ≤ 1 :=
    curvatureForm_sectional_bound A htor hsec x
  have halg := tensorOf_algebraic R hfirst hlast hcyc e
  have hnorm := tensorOf_norm_le R hfirst hlast hcyc hsecR e
  obtain ⟨Xg, hXg, horthg, hTg⟩ := rescaled_frame A htor x e g0 b hb hscale
  have hmem : b • tensorOf R e ∈ F := by
    rw [← hTg]
    exact hframe Xg hXg x horthg
  have hcancel : b⁻¹ • (b • tensorOf R e) = tensorOf R e := by
    simp [smul_smul, hb.ne']
  obtain ⟨κ, hκ, hclose⟩ := hround (b • tensorOf R e) b hmem hb hBb
    (by simpa only [hcancel] using halg) (by simpa only [hcancel] using hnorm)
  rw [hcancel] at hclose
  refine ⟨κ, hκ, ?_⟩
  intro X Y hX hY hXX hYY hXY
  have herror := sectional_error_bound R e κ (X x) (Y x) hXX hYY hXY
  calc
    |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - κ| =
        |R (X x) (Y x) (Y x) (X x) - κ| := by
      rw [curvatureForm_apply A htor hX hY hY]
      rfl
    _ ≤ N * ‖tensorOf R e - κ • roundTensor (Module.finrank ℝ E)‖ := herror
    _ ≤ N * (ε / N) := mul_le_mul_of_nonneg_left hclose hN.le
    _ = ε := by field_simp

end Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling
