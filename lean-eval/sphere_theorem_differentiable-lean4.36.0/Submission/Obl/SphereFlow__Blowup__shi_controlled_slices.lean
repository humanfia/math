import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Core
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Records
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Sectional
import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Intrinsic
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Heat
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Maximum
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Bernstein
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Flow
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Evolution
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Blowup.shi_controlled_slices`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Blowup__shi_controlled_slices/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

set_option backward.isDefEq.respectTransparency false

theorem Submission.SphereFlow.Blowup.shi_controlled_slices : ∀ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H} {M:Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤:ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M],(fun (Smooth:((x:M)→ TangentSpace I x)→ Prop)=>3≤Module.finrank ℝ E→ ∀ (g:ℝ→ Bundle.RiemannianMetric (TangentSpace I:M→ Type _)) (D:ℝ→ CovariantDerivative I E (TangentSpace I:M→ Type _)) (T:ℝ),(∀ t ∈ Set.Ico (0:ℝ) T,(D t).torsion=0∧@LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t))→ (∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun p:ℝ × M=>(g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0:ℝ) T ×ˢ Set.univ))→ (∀ t ∈ Set.Ico (0:ℝ) T,∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ∀ e:Fin (Module.finrank ℝ E)→ ((x:M)→ TangentSpace I x),(∀ i,Smooth (e i))→ ∀ x:M,(∀ i j,(g t).inner x (e i x) (e j x)=if i=j then 1 else 0)→ HasDerivWithinAt (fun s:ℝ=>(g s).inner x (X x) (Y x)) (-2 * ∑ i,(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0:ℝ) T) t)→ (∀ K:ℝ,∃ t ∈ Set.Ico (0:ℝ) T,∃ x:M,∃ X Y:((x:M)→ TangentSpace I x),Smooth X∧Smooth Y∧(g t).inner x (X x) (X x)=1∧(g t).inner x (Y x) (Y x)=1∧(g t).inner x (X x) (Y x)=0∧K< |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)|)→ ∃ C:ℝ,0<C∧∀ B:ℝ,∃ t ∈ Set.Ico (0:ℝ) T,∃ b:ℝ,0<b∧B≤b∧∃ h:Bundle.RiemannianMetric (TangentSpace I:M→ Type _),(∀ (x:M) (v w:TangentSpace I x),h.inner x v w=b * (g t).inner x v w)∧(∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun x:M=>h.inner x (X x) (Y x)))∧(D t).torsion=0∧@LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) (D t)∧(∀ X Y:((x:M)→ TangentSpace I x),Smooth X→ Smooth Y→ ∀ x:M,h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (X x) (Y x)=0→ |h.inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)|≤1)∧(∃ x:M,∃ X Y:((x:M)→ TangentSpace I x),Smooth X∧Smooth Y∧h.inner x (X x) (X x)=1∧h.inner x (Y x) (Y x)=1∧h.inner x (X x) (Y x)=0∧|h.inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)|=1)∧((fun (R:((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ M→ ℝ)=>(fun (dR:((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ ((x:M)→ TangentSpace I x)→ M→ ℝ)=>∀ U V X Y Z W:((x:M)→ TangentSpace I x),Smooth U→ Smooth V→ Smooth X→ Smooth Y→ Smooth Z→ Smooth W→ ∀ x:M,h.inner x (U x) (U x)=1→ h.inner x (V x) (V x)=1→ h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (Z x) (Z x)=1→ h.inner x (W x) (W x)=1→ |mvfderiv I (dR V X Y Z W) x (U x) - dR (fun z:M=>(D t) V z (U z)) X Y Z W x - dR V (fun z:M=>(D t) X z (U z)) Y Z W x - dR V X (fun z:M=>(D t) Y z (U z)) Z W x - dR V X Y (fun z:M=>(D t) Z z (U z)) W x - dR V X Y Z (fun z:M=>(D t) W z (U z)) x|≤C) (fun V X Y Z W y=>mvfderiv I (R X Y Z W) y (V y) - R (fun z:M=>(D t) X z (V z)) Y Z W y - R X (fun z:M=>(D t) Y z (V z)) Z W y - R X Y (fun z:M=>(D t) Z z (V z)) W y - R X Y Z (fun z:M=>(D t) W z (V z)) y)) (fun X Y Z W y=>h.inner y (LeanEval.Geometry.SphereTheorem.curv (D t) X Y W y) (Z y)))) (fun X:(x:M)→ TangentSpace I x=>ContMDiff I I.tangent (⊤:ℕ∞) (fun x:M=>Bundle.TotalSpace.mk' E x (X x))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ hn g D T hD hg hev hsing
  classical
  have hlarge : ∀ A : ℝ, ∃ t ∈ Set.Ico (0 : ℝ) T, ∃ r,
      SectionalValue (g t) (D t) r ∧ A < r := by
    intro A
    obtain ⟨t, ht, x, X, Y, hX, hY, hXX, hYY, hXY, hA⟩ := hsing A
    exact ⟨t, ht, _, ⟨x, X, Y, hX, hY, hXX, hYY, hXY, rfl⟩, hA⟩
  obtain ⟨C, hC, hslices⟩ := controlled_slices_core (by omega) g D T hg hD hev hlarge
  refine ⟨C, hC, ?_⟩
  intro B
  obtain ⟨t, ht, b, hb, hB, h, hscale, hsm, htor, hmet, hsec, hatt, hderiv⟩ := hslices B
  refine ⟨t, ht, b, hb, hB, h, hscale, ?_, htor, hmet, ?_, hatt, ?_⟩
  · intro X Y hX hY
    exact hsm ⟨X, hX⟩ ⟨Y, hY⟩
  · intro X Y hX hY x hXX hYY hXY
    exact hsec _ ⟨x, X, Y, hX, hY, hXX, hYY, hXY, rfl⟩
  · intro U V X Y Z W hU hV hX hY hZ hW x hu hv hx hy hz hw
    change |rawR6 h (D t) U V X Y Z W x| ≤ C
    exact hderiv ⟨U, hU⟩ ⟨V, hV⟩ ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ ⟨W, hW⟩ x hu hv hx hy hz hw
