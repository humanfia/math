import Submission.Lib.ReebFlow

/-! # Restriction of contact dynamics to a connected component -/

namespace Submission.Obl.Root

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open TopologicalSpace Set Filter Function Bundle
open scoped Manifold ContDiff Topology

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {U : Opens M}

private theorem incl_coordChange (a b z : U) (hz : z ∈ (extChartAt I a).source) :
    tangentCoordChange I a b z = tangentCoordChange I a.val b.val z.val := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  let e := extChartAt I a
  have heq : (extChartAt I b ∘ e.symm) =ᶠ[𝓝[range I] (e z)]
      (extChartAt I b.val ∘ (extChartAt I a.val).symm) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin' hz] with q hq
    have hq' : I.symm q ∈ (chartAt H a).target := ((extChartAt_target I a) ▸ hq).1
    change I (chartAt H b.val (Subtype.val ((chartAt H a).symm (I.symm q)))) =
      I (chartAt H b.val ((chartAt H a.val).symm (I.symm q)))
    exact congrArg (fun y : M ↦ I (chartAt H b.val y))
      ((chartAt H a.val).subtypeRestr_symm_apply ⟨a⟩ hq')
  exact heq.fderivWithin_eq (heq.eq_of_nhdsWithin (mem_range_self _))

private theorem mfderiv_open_val (x : U) :
    mfderiv I I (Subtype.val : U → M) x = (ContinuousLinearMap.id ℝ E) := by
  have h := (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiable (by simp) x
  delta mfderiv
  simp only [h, ↓reduceIte]
  change tangentCoordChange I x x x = _
  ext v
  exact tangentCoordChange_self (mem_extChartAt_source x)

private theorem cotrivialize (a z : M) (hz : z ∈ (chartAt H a).source)
    (l : TangentSpace I z →L[ℝ] ℝ) (v : E) :
    (trivializationAt (E →L[ℝ] ℝ) (fun b : M ↦ TangentSpace I b →L[ℝ] ℝ) a
      ⟨z,l⟩).2 v = l (tangentCoordChange I a z z v) := by
  change (trivializationAt ℝ (Trivial M ℝ) a).continuousLinearMapAt ℝ z
    (l ((trivializationAt E (TangentSpace I) a).symmL ℝ z v)) = _
  rw [TangentBundle.symmL_trivializationAt_eq_core hz]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by simp)]
  rfl

private theorem twoTrivialize (a z : M) (hz : z ∈ (chartAt H a).source)
    (l : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun b : M ↦ TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) a ⟨z,l⟩).2 v w =
      l (tangentCoordChange I a z z v) (tangentCoordChange I a z z w) := by
  let C := fun b : M ↦ TangentSpace I b →L[ℝ] ℝ
  let e := trivializationAt (E →L[ℝ] ℝ) C a
  change (e.continuousLinearMapAt ℝ z (l ((trivializationAt E (TangentSpace I) a).symmL ℝ z v))) w = _
  rw [TangentBundle.symmL_trivializationAt_eq_core hz]
  have hz' : z ∈ e.baseSet := by simpa [e,C] using hz
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hz', cotrivialize a z hz]
  rfl

omit [IsManifold I ∞ M] in
private theorem chart_mem_val {a z : U} (hz : z ∈ (extChartAt I a).source) :
    z.val ∈ (chartAt H a.val).source := hz.1.2


private noncomputable def restrictOneForm (U : Opens M) (α : OneForm I (M := M)) :
    OneForm I (M := U) := by
  refine ⟨fun z ↦ α z.val, fun a ↦ (Bundle.contMDiffAt_section_iff a).mpr ?_⟩
  have hα := (Bundle.contMDiffAt_section_iff a.val).mp (α.contMDiff a.val)
  apply (hα.comp a ((contMDiff_subtype_val (U := U) (I := I) (n := ∞)) a)).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) a] with z hz
  ext v
  exact (cotrivialize a z hz.1 _ v).trans ((congrArg (fun L : E →L[ℝ] E ↦ α z.val (L v))
    (incl_coordChange a z z hz)).trans (cotrivialize a.val z.val (chart_mem_val hz) _ v).symm)

private noncomputable def restrictTwoForm (U : Opens M) (dα : TwoForm I (M := M)) :
    TwoForm I (M := U) := by
  refine ⟨fun z ↦ dα z.val, fun a ↦ (Bundle.contMDiffAt_section_iff a).mpr ?_⟩
  have hd := (Bundle.contMDiffAt_section_iff a.val).mp (dα.contMDiff a.val)
  apply (hd.comp a ((contMDiff_subtype_val (U := U) (I := I) (n := ∞)) a)).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) a] with z hz
  ext v w
  exact (twoTrivialize a z hz.1 _ v w).trans
    ((congrArg (fun L : E →L[ℝ] E ↦ dα z.val (L v) (L w)) (incl_coordChange a z z hz)).trans
      (twoTrivialize a.val z.val (chart_mem_val hz) _ v w).symm)

private theorem exists_extend_field (hU : IsClosed (U : Set M))
    (X : SmoothVectorField I (M := U)) :
    ∃ V : SmoothVectorField I (M := M), ∀ x : U, V x.val = X x := by
  classical
  let V (x : M) : TangentSpace I x := if h : x ∈ U then X ⟨x,h⟩ else 0
  have hV (x : U) : V x.val = X x := by simp only [V, x.property, ↓reduceDIte]; rfl
  refine ⟨⟨V, fun x ↦ ?_⟩, hV⟩
  by_cases hx : x ∈ U
  · let z : U := ⟨x,hx⟩
    apply (contMDiffAt_subtype_iff (U := U) (f := fun y : M ↦ (⟨y,V y⟩ : TangentBundle I M))
      (x := z)).mp
    have hi := (contMDiff_subtype_val (U := U) (I := I) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)
    apply ((hi.comp X.contMDiff) z).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro y
    change (⟨y.val,V y.val⟩ : TangentBundle I M) = ⟨y.val,mfderiv I I Subtype.val y (X y)⟩
    rw [hV, mfderiv_open_val]
    rfl
  · apply (contMDiff_zeroSection (IB := I) ℝ (TangentSpace I) x).congr_of_eventuallyEq
    filter_upwards [hU.isOpen_compl.mem_nhds hx] with y hy
    have hy' : y ∉ U := hy
    simp [V, hy', zeroSection]

set_option backward.isDefEq.respectTransparency false in
private theorem open_mpullback (V : (x : M) → TangentSpace I x) (x : U) :
    VectorField.mpullback I I Subtype.val V x = V x.val := by
  rw [VectorField.mpullback_apply, mfderiv_open_val]
  change (ContinuousLinearMap.id ℝ E).inverse (V x.val) = _
  rw [ContinuousLinearMap.inverse_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_open_eval (α : OneForm I (M := M))
    (X : SmoothVectorField I (M := U)) (V : SmoothVectorField I (M := M))
    (hVX : ∀ y : U, V y.val = X y) (x : U) :
    mfderiv I 𝓘(ℝ) (fun y ↦ restrictOneForm U α y (X y)) x =
      mfderiv I 𝓘(ℝ) (fun y ↦ α y (V y)) x.val := by
  have heq : (fun y ↦ restrictOneForm U α y (X y)) =
      (fun y ↦ α y (V y)) ∘ (Subtype.val : U → M) := by
    funext y
    change α y.val (X y) = α y.val (V y.val)
    rw [hVX]
  rw [heq, mfderiv_comp x ((Lib.ReebFlow.contMDiff_oneForm_apply α V).mdifferentiable (by simp) _)
    ((contMDiff_subtype_val (U := U) (I := I) (n := ∞)).mdifferentiable (by simp) x),
    mfderiv_open_val]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem restrictContact [CompleteSpace E] {α : OneForm I (M := M)} {dα : TwoForm I (M := M)}
    (hU : IsClosed (U : Set M)) (hα : IsContactForm3 I α dα) :
    IsContactForm3 I (restrictOneForm U α) (restrictTwoForm U dα) := by
  refine ⟨?_, fun z ↦ hα.2 z.val⟩
  intro X Y x
  obtain ⟨V, hV⟩ := exists_extend_field hU X
  obtain ⟨W, hW⟩ := exists_extend_field hU Y
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hbr := VectorField.mpullback_mlieBracket
    (V.contMDiff.mdifferentiable (by simp) x.val) (W.contMDiff.mdifferentiable (by simp) x.val)
    ((contMDiff_subtype_val (U := U) (I := I) (n := ∞)) x) (by simp)
  have eV : VectorField.mpullback I I Subtype.val (⇑V) = ⇑X :=
    funext fun y ↦ (open_mpullback _ y).trans (hV y)
  have eW : VectorField.mpullback I I Subtype.val (⇑W) = ⇑Y :=
    funext fun y ↦ (open_mpullback _ y).trans (hW y)
  rw [eV, eW, open_mpullback] at hbr
  change dα x.val (X x) (Y x) = _ - _ - α x.val _
  rw [mfderiv_open_eval α Y W hW, mfderiv_open_eval α X V hV, ← hbr, ← hV, ← hW]
  exact hα.1 V W x.val

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of an open submanifold carries a closed orbit of the restricted
field to a closed orbit of the original field. -/
theorem hasClosedReebOrbit_of_open {R : (x : M) → TangentSpace I x}
    (h : HasClosedReebOrbit I (fun x : U ↦ (R x.val : TangentSpace I x))) :
    HasClosedReebOrbit I R := by
  obtain ⟨γ, T, hT, hp, hγ, s, t, hst⟩ := h
  have hi := contMDiff_subtype_val (U := U) (I := I) (n := ∞)
  refine ⟨Subtype.val ∘ γ, T, hT, fun t ↦ congrArg Subtype.val (hp t),
    ⟨hi.comp hγ.1, ?_⟩, s, t, fun heq ↦ hst (Subtype.ext heq)⟩
  intro t
  rw [mfderiv_comp t (hi.mdifferentiable (by simp) _) (hγ.1.mdifferentiable (by simp) t),
    mfderiv_open_val]
  exact hγ.2 t

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]

/-- The closed-orbit theorem on connected manifolds implies the theorem on
arbitrary nonempty compact manifolds with the same model. -/
theorem hasClosedReebOrbit_of_connected {α : OneForm I (M := M)}
    {dα : TwoForm I (M := M)} {R : (x : M) → TangentSpace I x}
    (hα : IsContactForm3 I α dα) (hR : IsReebVectorField I α dα R)
    (h : ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
      [T2Space N] [CompactSpace N] [ConnectedSpace N] (a : OneForm I (M := N))
      (da : TwoForm I (M := N)) (V : (y : N) → TangentSpace I y),
      IsContactForm3 I a da → IsReebVectorField I a da V → HasClosedReebOrbit I V) :
    HasClosedReebOrbit I R := by
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let p := Classical.arbitrary M
  let U : Opens M := ⟨connectedComponent p, isOpen_connectedComponent⟩
  have hc : IsClosed (U : Set M) := isClosed_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.mp hc.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  apply hasClosedReebOrbit_of_open (U := U)
  exact h U _ _ _ (restrictContact hc hα) (fun x ↦ hR x.val)

end Submission.Obl.Root
