import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Blowup__roundness_of_large_rescaling
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

set_option linter.unusedVariables false

/-! Compose the algebraic rescaling, parabolic slice, and static Schur children. -/

theorem Submission.SphereFlow.Rounding.almost_parallel_slice : ∀ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H} {M:Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤:ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M],3≤Module.finrank ℝ E→ ∀ (g:ℝ→ Bundle.RiemannianMetric (TangentSpace I:M→ Type _)) (D:ℝ→ CovariantDerivative I E (TangentSpace I:M→ Type _)) (T:ℝ),(∀ t ∈ Set.Ico (0:ℝ) T,(D t).torsion=0∧@LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t))→ (∀ X Y:(x:M)→ TangentSpace I x,ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (X x))→ ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (Y x))→ ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun p:ℝ × M=>(g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0:ℝ) T ×ˢ Set.univ))→ (∀ t ∈ Set.Ico (0:ℝ) T,∀ X Y:(x:M)→ TangentSpace I x,ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (X x))→ ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (Y x))→ ∀ e:Fin (Module.finrank ℝ E)→ (x:M)→ TangentSpace I x,(∀ i,ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (e i x)))→ ∀ x:M,(∀ i j,(g t).inner x (e i x) (e j x)=if i=j then 1 else 0)→ HasDerivWithinAt (fun s:ℝ=>(g s).inner x (X x) (Y x)) (-2 * ∑ i,(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0:ℝ) T) t)→ (∀ K:ℝ,∃ t ∈ Set.Ico (0:ℝ) T,∃ x:M,∃ X Y:(x:M)→ TangentSpace I x,ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (X x))∧ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (Y x))∧(g t).inner x (X x) (X x)=1∧(g t).inner x (Y x) (Y x)=1∧(g t).inner x (X x) (Y x)=0∧K< |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)|)→ ∀ F:Set (Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ ℝ),(∀ (R:ℕ→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ ℝ) (a:ℕ→ ℝ) (S:Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ Fin (Module.finrank ℝ E)→ ℝ),(∀ m:ℕ,R m ∈ F)→ (∀ m:ℕ,0≤a m)→ Filter.Tendsto a Filter.atTop (nhds (0:ℝ))→ Filter.Tendsto (fun m i j k l=>a m * R m i j k l) Filter.atTop (nhds S)→ ((∀ i j k l,S i j k l=-S j i k l)∧(∀ i j k l,S i j k l=S k l i j)∧∀ i j k l,S i j k l + S j k i l + S k i j l=0)→ ∃ κ:ℝ,0≤κ∧∀ i j k l,S i j k l=κ * ((if i=k then 1 else 0) * (if j=l then 1 else 0) - (if i=l then 1 else 0) * (if j=k then 1 else 0)))→ (∀ t ∈ Set.Ico (0:ℝ) T,(∀ X:Fin (Module.finrank ℝ E)→ (x:M)→ TangentSpace I x,(∀ i,ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (X i x)))→ ∀ x:M,(∀ i j,(g t).inner x (X i x) (X j x)=if i=j then 1 else 0)→ (fun i j k l=>(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (X i) (X j) (X l) x) (X k x)) ∈ F))→ ∀ δ:ℝ,0<δ→ ∃ t ∈ Set.Ico (0:ℝ) T,∃ b:ℝ,0<b∧∃ (h:Bundle.RiemannianMetric (TangentSpace I:M→ Type _)) (q:M→ ℝ),(∀ (x:M) (v w:TangentSpace I x),h.inner x v w=b * (g t).inner x v w)∧(∀ X Y:(x:M)→ TangentSpace I x,ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (X x))→ ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (Y x))→ ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) (fun x=>h.inner x (X x) (Y x)))∧(D t).torsion=0∧@LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) (D t)∧ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤:ℕ∞) q∧(∃ x:M,q x=1)∧(∀ X Y:(x:M)→ TangentSpace I x,ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (X x))→ ContMDiff I I.tangent (⊤:ℕ∞) (fun x=>Bundle.TotalSpace.mk' E x (Y x))→ ∀ x:M,h.inner x (X x) (X x)=1→ h.inner x (Y x) (Y x)=1→ h.inner x (X x) (Y x)=0→ |h.inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x) - q x|≤δ)∧(∀ (x:M) (v:TangentSpace I x),h.inner x v v=1→ |mvfderiv I q x v|≤δ) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ hn g D T hLC hsm hRF hsing F hF hmem δ hδ
  obtain ⟨C, hC, hslices⟩ :=
    Submission.SphereFlow.Blowup.shi_controlled_slices hn g D T hLC hsm hRF hsing
  obtain ⟨ε, hε, hschur⟩ :=
    Submission.SphereFlow.Blowup.quantitative_schur_normalization (I := I) (M := M)
      hn C hC δ hδ
  obtain ⟨B, hB, hround⟩ :=
    Submission.SphereFlow.Blowup.roundness_of_large_rescaling (I := I) (M := M)
      hn F hF ε hε
  obtain ⟨t, ht, b, hb, hBb, h, hscale, hhsm, htor, hmet, hsec, hpeak, hdd⟩ := hslices B
  have hnear := hround (g t) h (D t) b hb hBb hscale hhsm htor hmet (hmem t ht) hsec
  obtain ⟨c, hc, hnew, q, hnewscale, hnewsm, hnewtor, hnewmet, hq, hqone, hdef, hgrad⟩ :=
    hschur h (D t) hhsm htor hmet hsec hpeak hdd hnear
  refine ⟨t, ht, c * b, mul_pos hc hb, hnew, q, ?_, hnewsm, hnewtor, hnewmet,
    hq, hqone, hdef, hgrad⟩
  intro x v w
  rw [hnewscale, hscale, mul_assoc]
