import Submission.Obl.SphereFlow__connected_rounding_assembly.Metric

set_option linter.unusedSectionVars false

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__connected_rounding_assembly

noncomputable section

section Components
variable {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]

def componentOpen (c : ConnectedComponents M) : Opens M :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩

lemma componentOpen_closed (c : ConnectedComponents M) : IsClosed (componentOpen c : Set M) :=
  isClosed_singleton.preimage ConnectedComponents.continuous_coe

lemma componentOpen_connected (c : ConnectedComponents M) : ConnectedSpace (componentOpen c) := by
  apply isConnected_iff_connectedSpace.mp
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

lemma componentOpen_compact [CompactSpace M] (c : ConnectedComponents M) :
    CompactSpace (componentOpen c) :=
  isCompact_iff_compactSpace.mp (componentOpen_closed c).isCompact

def componentPoint (x : M) : componentOpen (ConnectedComponents.mk x) := ⟨x, rfl⟩

lemma componentOpen_mk (c : ConnectedComponents M) (x : componentOpen c) :
    ConnectedComponents.mk x.val = c := x.property

lemma component_curvature_locallyConstant (k : ConnectedComponents M → ℝ) :
    IsLocallyConstant (fun x : M ↦ k (ConnectedComponents.mk x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(componentOpen (ConnectedComponents.mk x)).isOpen.mem_nhds (show
    x ∈ componentOpen (ConnectedComponents.mk x) from rfl)] with y hy
  exact congrArg k hy
end Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [LocallyConnectedSpace M]

variable (G : ∀ c : ConnectedComponents M,
  RiemannianMetric (TangentSpace I : componentOpen c → Type _))

def glueMetric : RiemannianMetric (TangentSpace I : M → Type _) where
  inner x := (G (ConnectedComponents.mk x)).inner (componentPoint x)
  symm x := (G (ConnectedComponents.mk x)).symm (componentPoint x)
  pos x := (G (ConnectedComponents.mk x)).pos (componentPoint x)
  continuousAt x := (G (ConnectedComponents.mk x)).continuousAt (componentPoint x)
  isVonNBounded x := (G (ConnectedComponents.mk x)).isVonNBounded (componentPoint x)

lemma glueMetric_inner (c : ConnectedComponents M) (x : componentOpen c) :
    (glueMetric G).inner x.val = (G c).inner x := by
  rcases x with ⟨x, hx⟩
  change ConnectedComponents.mk x = c at hx
  cases hx
  rfl

lemma glueMetric_smooth [T2Space M] [CompactSpace M]
    (hG : ∀ c, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((G c).inner x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((glueMetric G).inner x)) := by
  apply Submission.SphereFlow.metric_regularity
  intro X Y hX hY x
  let c := ConnectedComponents.mk x
  apply (contMDiffAt_subtype_iff (U := componentOpen c) (x := componentPoint x)).mp
  have h := metric_pair_smooth (G c) (hG c) (fun y ↦ X y.val) (fun y ↦ Y y.val)
    (fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) X y).mpr (hX y.val))
    (fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) Y y).mpr (hY y.val))
  have he : (fun y : componentOpen c ↦ (glueMetric G).inner y.val (X y.val) (Y y.val)) =
      (fun y ↦ (G c).inner y (X y.val) (Y y.val)) := by
    funext y
    exact congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B (X y.val) (Y y.val)) (glueMetric_inner G c y)
  rw [he]
  exact h (componentPoint x)

variable (D : ∀ c : ConnectedComponents M,
  CovariantDerivative I E (TangentSpace I : componentOpen c → Type _))

def glueCov : CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun X x := D (ConnectedComponents.mk x) (fun y ↦ X y.val) (componentPoint x)
  isCovariantDerivativeOnUniv := {
    add := by
      intro X Y x hX hY _
      exact (D (ConnectedComponents.mk x)).isCovariantDerivativeOnUniv.add
        ((mdifferentiableAt_restrict_iff _ X (componentPoint x)).mpr hX)
        ((mdifferentiableAt_restrict_iff _ Y (componentPoint x)).mpr hY)
    leibniz := by
      intro X f x hX hf _
      have h := (D (ConnectedComponents.mk x)).isCovariantDerivativeOnUniv.leibniz
        ((mdifferentiableAt_restrict_iff _ X (componentPoint x)).mpr hX)
        ((mdiff_val_iff (I := I) _ (x := componentPoint x)).mpr hf)
      have hd := mvfderiv_restrict (componentOpen (ConnectedComponents.mk x)) f (componentPoint x) hf
      rw [hd] at h
      exact h }

lemma glueCov_apply (c : ConnectedComponents M) (X : (x : M) → TangentSpace I x)
    (x : componentOpen c) :
    glueCov D X x.val = D c (fun y ↦ X y.val) x := by
  rcases x with ⟨x, hx⟩
  change ConnectedComponents.mk x = c at hx
  cases hx
  rfl

lemma glueCov_torsion (hD : ∀ c, (D c).torsion = 0) : (glueCov D).torsion = 0 := by
  apply (glueCov D).torsion_eq_zero_iff.mpr
  intro X Y x hX hY
  let c := ConnectedComponents.mk x
  have h := (D c).torsion_eq_zero_iff.mp (hD c)
    ((mdifferentiableAt_restrict_iff _ X (componentPoint x)).mpr hX)
    ((mdifferentiableAt_restrict_iff _ Y (componentPoint x)).mpr hY)
  exact h.trans (mlieBracket_restrict (componentOpen c) X Y (componentPoint x) hX hY)


lemma glueCov_compatible [T2Space M] [CompactSpace M]
    (hG : ∀ c, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((G c).inner x)))
    (hm : ∀ c, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I
      (componentOpen c) _ _ _ ⟨G c⟩ (D c)) :
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      ⟨glueMetric G⟩ (glueCov D) := by
  intro X Y hX hY x v
  let c := ConnectedComponents.mk x
  have h := hm c (fun y ↦ X y.val) (fun y ↦ Y y.val)
    (fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) X y).mpr (hX y.val))
    (fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) Y y).mpr (hY y.val))
    (componentPoint x) v
  change mvfderiv I (fun y ↦ (G c).inner y (X y.val) (Y y.val)) (componentPoint x) v = _ at h
  have hd := mvfderiv_restrict (componentOpen c)
    (fun y ↦ (glueMetric G).inner y (X y) (Y y)) (componentPoint x)
    ((metric_pair_smooth _ (glueMetric_smooth G hG) X Y hX hY x).mdifferentiableAt (by simp))
  have he : (fun y : componentOpen c ↦ (glueMetric G).inner y.val (X y.val) (Y y.val)) =
      (fun y ↦ (G c).inner y (X y.val) (Y y.val)) := by
    funext y
    exact congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B (X y.val) (Y y.val)) (glueMetric_inner G c y)
  rw [he] at hd
  exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd).symm.trans h

lemma glueCov_curv (c : ConnectedComponents M)
    (X Y Z : (x : M) → TangentSpace I x) (x : componentOpen c)
    (hX : MDifferentiableAt I I.tangent (T% X) x.val)
    (hY : MDifferentiableAt I I.tangent (T% Y) x.val) :
    LeanEval.Geometry.SphereTheorem.curv (glueCov D) X Y Z x.val =
      LeanEval.Geometry.SphereTheorem.curv (D c)
        (fun y ↦ X y.val) (fun y ↦ Y y.val) (fun y ↦ Z y.val) x := by
  have he1 : (fun y : componentOpen c ↦
      (glueCov D Z y.val (Y y.val) : TangentSpace I y)) =
      (fun y ↦ D c (fun z ↦ Z z.val) y (Y y.val)) := by
    funext y
    exact congrArg (fun L : E →L[ℝ] E ↦ L (Y y.val)) (glueCov_apply D c Z y)
  have he2 : (fun y : componentOpen c ↦
      (glueCov D Z y.val (X y.val) : TangentSpace I y)) =
      (fun y ↦ D c (fun z ↦ Z z.val) y (X y.val)) := by
    funext y
    exact congrArg (fun L : E →L[ℝ] E ↦ L (X y.val)) (glueCov_apply D c Z y)
  have h1 := (glueCov_apply D c (fun y ↦ glueCov D Z y (Y y)) x).trans
    (congrArg (fun W : (y : componentOpen c) → TangentSpace I y ↦ D c W x) he1)
  have h2 := (glueCov_apply D c (fun y ↦ glueCov D Z y (X y)) x).trans
    (congrArg (fun W : (y : componentOpen c) → TangentSpace I y ↦ D c W x) he2)
  have h3 := congrArg₂ (fun (L : E →L[ℝ] E) (v : E) ↦ L v)
    (glueCov_apply D c Z x) (mlieBracket_restrict (componentOpen c) X Y x hX hY).symm
  exact congrArg₂ (fun a b : E ↦ a - b)
    (congrArg₂ (fun a b : E ↦ a - b)
      (congrArg (fun L : E →L[ℝ] E ↦ L (X x.val)) h1)
      (congrArg (fun L : E →L[ℝ] E ↦ L (Y x.val)) h2)) h3

end
end Submission.Obl.SphereFlow__connected_rounding_assembly
