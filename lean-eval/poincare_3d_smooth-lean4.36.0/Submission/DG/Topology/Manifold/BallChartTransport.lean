-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/QuotientTransport.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/TransportDiffeomorphism.lean, DifferentialGeometry/Topology/Manifold/BallChartTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Construction
import Submission.DG.Topology.ThreeManifold.StandardSphere
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Finite
import Submission.DG.Topology.ThreeManifold.ConnectedSum.LocalDiffeomorphism
import Submission.DG.Topology.Manifold.EmbeddedBallStraightening
import Submission.DG.Topology.Manifold.PartialChartSupportedExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/QuotientTransport.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u v w u' v' w'

def adjunctionSpaceHomeomorphOfHomeomorph
    {A : Type u} {B : Type v} {X : Type w}
    {A' : Type u'} {B' : Type v'} {X' : Type w'}
    [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace B'] [TopologicalSpace X']
    (i : A → B) (φ : A → X) (i' : A' → B') (φ' : A' → X')
    (eA : A ≃ₜ A') (eB : B ≃ₜ B') (eX : X ≃ₜ X')
    (hi : ∀ a, eB (i a) = i' (eA a)) (hφ : ∀ a, eX (φ a) = φ' (eA a)) :
    AdjunctionSpace i φ ≃ₜ AdjunctionSpace i' φ' := by
  classical
  have hcoh : ∀ a, adjunctionCell i' φ' (eB (i a)) = adjunctionLower φ' (eX (φ a)) :=
    fun a => (congrArg (adjunctionCell i' φ') (hi a)).trans
      ((adjunction_coherence i' φ' (eA a)).trans
        (congrArg (adjunctionLower φ') (hφ a)).symm)
  let Ffun : B ⊕ X → AdjunctionSpace i' φ' :=
    Sum.elim (fun b => adjunctionCell i' φ' (eB b)) (fun x => adjunctionLower φ' (eX x))
  have hFrel : ∀ a b, adjunctionRel i φ a b → Ffun a = Ffun b := by
    rintro a b ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hcoh z
    · exact (hcoh z).symm
  let F : AdjunctionSpace i φ → AdjunctionSpace i' φ' := Quot.lift Ffun hFrel
  have hFcont : Continuous F :=
    continuous_adjunction_lift i φ hFrel
      (Continuous.sumElim ((continuous_adjunctionCell i' φ').comp eB.continuous)
        ((continuous_adjunctionLower i' φ').comp eX.continuous))
  have hisymm : ∀ a', eB.symm (i' a') = i (eA.symm a') := by
    intro a'
    refine eB.symm_apply_eq.mpr ?_
    rw [hi (eA.symm a'), eA.apply_symm_apply]
  have hφsymm : ∀ a', eX.symm (φ' a') = φ (eA.symm a') := by
    intro a'
    refine eX.symm_apply_eq.mpr ?_
    rw [hφ (eA.symm a'), eA.apply_symm_apply]
  have hcoh' : ∀ a', adjunctionCell i φ (eB.symm (i' a')) =
      adjunctionLower φ (eX.symm (φ' a')) :=
    fun a' => (congrArg (adjunctionCell i φ) (hisymm a')).trans
      ((adjunction_coherence i φ (eA.symm a')).trans
        (congrArg (adjunctionLower φ) (hφsymm a')).symm)
  let Gfun : B' ⊕ X' → AdjunctionSpace i φ :=
    Sum.elim (fun b => adjunctionCell i φ (eB.symm b)) (fun x => adjunctionLower φ (eX.symm x))
  have hGrel : ∀ a b, adjunctionRel i' φ' a b → Gfun a = Gfun b := by
    rintro a b ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hcoh' z
    · exact (hcoh' z).symm
  let G : AdjunctionSpace i' φ' → AdjunctionSpace i φ := Quot.lift Gfun hGrel
  have hGcont : Continuous G :=
    continuous_adjunction_lift i' φ' hGrel
      (Continuous.sumElim ((continuous_adjunctionCell i φ).comp eB.symm.continuous)
        ((continuous_adjunctionLower i φ).comp eX.symm.continuous))
  have hFcell : ∀ b, F (adjunctionCell i φ b) = adjunctionCell i' φ' (eB b) := fun b => rfl
  have hFlower : ∀ x, F (adjunctionLower φ x) = adjunctionLower φ' (eX x) := fun x => rfl
  have hGcell : ∀ b', G (adjunctionCell i' φ' b') = adjunctionCell i φ (eB.symm b') := fun b' => rfl
  have hGlower : ∀ x', G (adjunctionLower φ' x') = adjunctionLower φ (eX.symm x') := fun x' => rfl
  have hleft : Function.LeftInverse G F := by
    intro z
    induction z using Quot.induction_on with
    | _ s =>
      cases s with
      | inl b =>
        change G (F (adjunctionCell i φ b)) = adjunctionCell i φ b
        rw [hFcell, hGcell, eB.symm_apply_apply]
      | inr x =>
        change G (F (adjunctionLower φ x)) = adjunctionLower φ x
        rw [hFlower, hGlower, eX.symm_apply_apply]
  have hright : Function.RightInverse G F := by
    intro z
    induction z using Quot.induction_on with
    | _ s =>
      cases s with
      | inl b =>
        change F (G (adjunctionCell i' φ' b)) = adjunctionCell i' φ' b
        rw [hGcell, hFcell, eB.apply_symm_apply]
      | inr x =>
        change F (G (adjunctionLower φ' x)) = adjunctionLower φ' x
        rw [hGlower, hFlower, eX.apply_symm_apply]
  exact Homeomorph.mk
    { toFun := F, invFun := G, left_inv := hleft, right_inv := hright } hFcont hGcont

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u v w u' v' w'

def adjunctionSpaceHomeomorphOfRelHomeomorph
    {A : Type u} {B : Type v} {X : Type w}
    {A' : Type u'} {B' : Type v'} {X' : Type w'}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace B'] [TopologicalSpace X']
    (i : A → B) (φ : A → X) (i' : A' → B') (φ' : A' → X')
    (e : B ⊕ X ≃ₜ B' ⊕ X')
    (h : ∀ u v, adjunctionRel i φ u v → adjunctionRel i' φ' (e u) (e v))
    (h' : ∀ u v, adjunctionRel i' φ' u v → adjunctionRel i φ (e.symm u) (e.symm v)) :
    AdjunctionSpace i φ ≃ₜ AdjunctionSpace i' φ' := by
  classical
  have hFrel : ∀ u v, adjunctionRel i φ u v →
      adjunctionMk i' φ' (e u) = adjunctionMk i' φ' (e v) :=
    fun u v huv => Quot.sound (h u v huv)
  let F : AdjunctionSpace i φ → AdjunctionSpace i' φ' :=
    Quot.lift (fun s => adjunctionMk i' φ' (e s)) hFrel
  have hFcont : Continuous F :=
    continuous_adjunction_lift i φ hFrel ((continuous_adjunctionMk i' φ').comp e.continuous)
  have hGrel : ∀ u v, adjunctionRel i' φ' u v →
      adjunctionMk i φ (e.symm u) = adjunctionMk i φ (e.symm v) :=
    fun u v huv => Quot.sound (h' u v huv)
  let G : AdjunctionSpace i' φ' → AdjunctionSpace i φ :=
    Quot.lift (fun s => adjunctionMk i φ (e.symm s)) hGrel
  have hGcont : Continuous G :=
    continuous_adjunction_lift i' φ' hGrel ((continuous_adjunctionMk i φ).comp e.symm.continuous)
  have hleft : Function.LeftInverse G F := by
    intro z
    induction z using Quot.induction_on with
    | _ s =>
      change Quot.mk (adjunctionRel i φ) (e.symm (e s)) = Quot.mk (adjunctionRel i φ) s
      rw [e.symm_apply_apply]
  have hright : Function.RightInverse G F := by
    intro z
    induction z using Quot.induction_on with
    | _ s =>
      change Quot.mk (adjunctionRel i' φ') (e (e.symm s)) = Quot.mk (adjunctionRel i' φ') s
      rw [e.apply_symm_apply]
  exact Homeomorph.mk
    { toFun := F, invFun := G, left_inv := hleft, right_inv := hright } hFcont hGcont

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u v

variable {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

def commHomeomorph (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ConnectedSumQuotient c d a ≃ₜ ConnectedSumQuotient d c a.symm := by
  refine adjunctionSpaceHomeomorphOfRelHomeomorph c.boundaryMap (d.boundaryMap ∘ a)
    d.boundaryMap (c.boundaryMap ∘ a.symm)
    (Homeomorph.sumComm _ _) ?_ ?_
  · rintro u v ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨a z, Or.inr ⟨?_, ?_⟩⟩
      · simp only [Function.comp_apply, Homeomorph.coe_sumComm, Sum.swap_inr]
      · simp only [Function.comp_apply, Homeomorph.coe_sumComm, Sum.swap_inl]
        rw [a.symm_apply_apply]
    · refine ⟨a z, Or.inl ⟨?_, ?_⟩⟩
      · simp only [Function.comp_apply, Homeomorph.coe_sumComm, Sum.swap_inr]
      · simp only [Function.comp_apply, Homeomorph.coe_sumComm, Sum.swap_inl]
        rw [a.symm_apply_apply]
  · rintro u v ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨a.symm z, Or.inr ⟨?_, ?_⟩⟩
      · simp only [Function.comp_apply, Homeomorph.sumComm_symm, Homeomorph.coe_sumComm,
          Sum.swap_inr]
      · simp only [Function.comp_apply, Homeomorph.sumComm_symm, Homeomorph.coe_sumComm,
          Sum.swap_inl]
        rw [a.apply_symm_apply]
    · refine ⟨a.symm z, Or.inl ⟨?_, ?_⟩⟩
      · simp only [Function.comp_apply, Homeomorph.sumComm_symm, Homeomorph.coe_sumComm,
          Sum.swap_inr]
      · simp only [Function.comp_apply, Homeomorph.sumComm_symm, Homeomorph.coe_sumComm,
          Sum.swap_inl]
        rw [a.apply_symm_apply]

end DifferentialGeometry.Topology.ConnectedSumQuotient

namespace DifferentialGeometry.Topology.BallChart

universe u u'

def puncturedHomeomorphOfImage {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {M' : Type u'} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
    (c : BallChart n (𝓡 n) M) (c' : BallChart n (𝓡 n) M') (Φ : M ≃ₜ M')
    (hΦ : Φ '' (c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    c.Punctured ≃ₜ c'.Punctured := by
  have key : ∀ x : M, Φ x ∈ c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      x ∈ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x
    rw [← hΦ]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rwa [Φ.injective hyx] at hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hmem : ∀ x : c.Punctured, Φ (x : M) ∉
      c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun x h => x.2 ((key x).mp h)
  have hmem' : ∀ y : c'.Punctured, Φ.symm (y : M') ∉
      c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun y h => y.2 (by
      rw [← Φ.apply_symm_apply y]
      exact (key (Φ.symm y)).mpr h)
  refine Homeomorph.mk
    { toFun := fun x => ⟨Φ x, hmem x⟩
      invFun := fun y => ⟨Φ.symm y, hmem' y⟩
      left_inv := fun x => Subtype.ext (Φ.left_inv x)
      right_inv := fun y => Subtype.ext (Φ.right_inv y) }
    (Continuous.subtype_mk (Φ.continuous.comp continuous_subtype_val) hmem)
    (Continuous.subtype_mk (Φ.symm.continuous.comp continuous_subtype_val) hmem')

end DifferentialGeometry.Topology.BallChart

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u v u' v'

variable {M : Type u} {N : Type v} {M' : Type u'} {N' : Type v'}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

def homeomorphOfPuncturedHomeomorph
    (c : BallChart 3 (𝓡 3) M) (c' : BallChart 3 (𝓡 3) M')
    (d : BallChart 3 (𝓡 3) N) (d' : BallChart 3 (𝓡 3) N')
    (a a' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (eB : c.Punctured ≃ₜ c'.Punctured) (eX : d.Punctured ≃ₜ d'.Punctured)
    (eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hB : ∀ z, eB (c.boundaryMap z) = c'.boundaryMap (eS z))
    (hX : ∀ z, eX (d.boundaryMap (a z)) = d'.boundaryMap (a' (eS z))) :
    ConnectedSumQuotient c d a ≃ₜ ConnectedSumQuotient c' d' a' :=
  adjunctionSpaceHomeomorphOfHomeomorph c.boundaryMap (d.boundaryMap ∘ a)
    c'.boundaryMap (d'.boundaryMap ∘ a') eS eB eX hB hX

def homeomorphOfBallImage
    (c : BallChart 3 (𝓡 3) M) (c' : BallChart 3 (𝓡 3) M')
    (d : BallChart 3 (𝓡 3) N) (d' : BallChart 3 (𝓡 3) N')
    (a a' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Φ : M ≃ₜ M') (Ψ : N ≃ₜ N')
    (hΦ : Φ '' (c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hΨ : Ψ '' (d.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      d'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hB : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Φ (c.chart z) = c'.chart (eS z))
    (hX : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Ψ (d.chart (a z)) = d'.chart (a' (eS z))) :
    ConnectedSumQuotient c d a ≃ₜ ConnectedSumQuotient c' d' a' := by
  refine homeomorphOfPuncturedHomeomorph c c' d d' a a'
    (BallChart.puncturedHomeomorphOfImage c c' Φ hΦ)
    (BallChart.puncturedHomeomorphOfImage d d' Ψ hΨ) eS ?_ ?_
  · intro z
    apply Subtype.ext
    change Φ (c.chart z) = c'.chart (eS z)
    exact hB z
  · intro z
    apply Subtype.ext
    change Ψ (d.chart (a z)) = d'.chart (a' (eS z))
    exact hX z

end DifferentialGeometry.Topology.ConnectedSumQuotient

namespace DifferentialGeometry.Topology

universe u v u' v'

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem connectedSum_homeomorph_of_ballChart_agreement
    (M : ConnectedClosedOrientedManifold.{u} 3) (M' : ConnectedClosedOrientedManifold.{u'} 3)
    (N : ConnectedClosedOrientedManifold.{v} 3) (N' : ConnectedClosedOrientedManifold.{v'} 3)
    (Φ : M.Carrier ≃ₜ M'.Carrier) (Ψ : N.Carrier ≃ₜ N'.Carrier)
    (hΦ : ∀ x ∈ Metric.closedBall (0 : E3) 1,
      Φ ((orientedBallChart M).toBallChart.chart x) =
        (orientedBallChart M').toBallChart.chart x)
    (hΨ : ∀ x ∈ Metric.closedBall (0 : E3) 1,
      Ψ ((orientedBallChart N).toBallChart.chart x) =
        (orientedBallChart N').toBallChart.chart x) :
    Nonempty ((connectedSum M N).Carrier ≃ₜ (connectedSum M' N').Carrier) := by
  let c := (orientedBallChart M).toBallChart
  let c' := (orientedBallChart M').toBallChart
  let d := (orientedBallChart N).toBallChart
  let d' := (orientedBallChart N').toBallChart
  let a := boundaryAttachment.1.toHomeomorph
  have hclosed : ∀ z : Metric.sphere (0 : E3) 1, (z : E3) ∈ Metric.closedBall (0 : E3) 1 :=
    fun z => Metric.sphere_subset_closedBall z.2
  have hballM : Φ '' (c.chart '' Metric.ball (0 : E3) 1) =
      c'.chart '' Metric.ball (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hΦ x (Metric.ball_subset_closedBall hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c.chart x, ⟨x, hx, rfl⟩, hΦ x (Metric.ball_subset_closedBall hx)⟩
  have hballN : Ψ '' (d.chart '' Metric.ball (0 : E3) 1) =
      d'.chart '' Metric.ball (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hΨ x (Metric.ball_subset_closedBall hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨d.chart x, ⟨x, hx, rfl⟩, hΨ x (Metric.ball_subset_closedBall hx)⟩
  have hB : ∀ z : Metric.sphere (0 : E3) 1,
      Φ (c.chart (z : E3)) = c'.chart ((Homeomorph.refl (Metric.sphere (0 : E3) 1)) z : E3) :=
    fun z => hΦ (z : E3) (hclosed z)
  have hX : ∀ z : Metric.sphere (0 : E3) 1,
      Ψ (d.chart (a z : E3)) =
        d'.chart (a ((Homeomorph.refl (Metric.sphere (0 : E3) 1)) z) : E3) :=
    fun z => hΨ (a z : E3) (hclosed (a z))
  exact ⟨ConnectedSumQuotient.homeomorphOfBallImage c c' d d' a a Φ Ψ hballM hballN
    (Homeomorph.refl _) hB hX⟩

theorem connectedSum_homeomorph_comm (M : ConnectedClosedOrientedManifold.{u} 3)
    (N : ConnectedClosedOrientedManifold.{v} 3) :
    Nonempty ((connectedSum M N).Carrier ≃ₜ (connectedSum N M).Carrier) := by
  have hsymm : (boundaryAttachment.1.toHomeomorph).symm = boundaryAttachment.1.toHomeomorph := by
    rw [← Diffeomorph.symm_toHomeomorph, boundaryAttachment_symm]
  have h := ConnectedSumQuotient.commHomeomorph (orientedBallChart M).toBallChart
    (orientedBallChart N).toBallChart boundaryAttachment.1.toHomeomorph
  rw [hsymm] at h
  exact ⟨h⟩

end DifferentialGeometry.Topology

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

theorem chart_image_ball_of_closedBall_two
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c c' : BallChart 3 (𝓡 3) M) (Φ : M → M)
    (hΦ : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 →
      Φ (c.chart x) = c'.chart x) :
    Φ '' (c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      c'.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (hΦ x (Metric.closedBall_subset_closedBall (by norm_num)
      (Metric.ball_subset_closedBall hx))).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c.chart x, ⟨x, hx, rfl⟩,
      hΦ x (Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hx))⟩

theorem chart_sphere_agreement_of_closedBall_two
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c c' : BallChart 3 (𝓡 3) M) (Φ : M → M)
    (hΦ : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 →
      Φ (c.chart x) = c'.chart x)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Φ (c.chart (z : EuclideanSpace ℝ (Fin 3))) = c'.chart (z : EuclideanSpace ℝ (Fin 3)) :=
  hΦ (z : EuclideanSpace ℝ (Fin 3)) (Metric.closedBall_subset_closedBall (by norm_num)
    (Metric.sphere_subset_closedBall z.2))

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace csModel M]
  [TopologicalSpace N] [ChartedSpace csModel N]
  (c c' : BallChart 3 (𝓡 3) M) (d d' : BallChart 3 (𝓡 3) N)
  (a : csSphere ≃ₜ csSphere)
  (Φ : Diffeomorph (𝓡 3) (𝓡 3) M M ∞) (Ψ : Diffeomorph (𝓡 3) (𝓡 3) N N ∞)
  (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 →
    Φ (c.chart x) = c'.chart x)
  (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 →
    Ψ (d.chart x) = d'.chart x)

def homeomorphOfClosedBallTwoAgreement :
    ConnectedSumQuotient c d a ≃ₜ ConnectedSumQuotient c' d' a :=
  homeomorphOfBallImage c c' d d' a a Φ.toHomeomorph Ψ.toHomeomorph
    (chart_image_ball_of_closedBall_two c c' Φ hΦ)
    (chart_image_ball_of_closedBall_two d d' Ψ hΨ)
    (Homeomorph.refl csSphere)
    (fun z => by simpa using chart_sphere_agreement_of_closedBall_two c c' Φ hΦ z)
    (fun z => by simpa using chart_sphere_agreement_of_closedBall_two d d' Ψ hΨ (a z))

theorem homeomorphOfClosedBallTwoAgreement_inl (y : c.Punctured) :
    homeomorphOfClosedBallTwoAgreement c c' d d' a Φ Ψ hΦ hΨ (inl c d a y)
      = inl c' d' a
        (BallChart.puncturedHomeomorphOfImage c c' Φ.toHomeomorph
          (chart_image_ball_of_closedBall_two c c' Φ hΦ) y) :=
  rfl

theorem homeomorphOfClosedBallTwoAgreement_inr (y : d.Punctured) :
    homeomorphOfClosedBallTwoAgreement c c' d d' a Φ Ψ hΦ hΨ (inr c d a y)
      = inr c' d' a
        (BallChart.puncturedHomeomorphOfImage d d' Ψ.toHomeomorph
          (chart_image_ball_of_closedBall_two d d' Ψ hΨ) y) :=
  rfl

theorem homeomorphOfClosedBallTwoAgreement_seamLeft (x : Seam) :
    homeomorphOfClosedBallTwoAgreement c c' d d' a Φ Ψ hΦ hΨ (seamLeft c d a x)
      = seamLeft c' d' a x := by
  have hball : (max 1 ‖(x : csModel)‖) • (seamDir x : csModel)
      ∈ Metric.closedBall (0 : csModel) 2 := by
    have hr0 : 0 ≤ max 1 ‖(x : csModel)‖ := le_trans zero_le_one (le_max_left _ _)
    have hrmax : max 1 ‖(x : csModel)‖ ≤ 3 / 2 := max_le (by norm_num) (le_of_lt x.2.2)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0,
      norm_coe_sphere, mul_one]
    exact le_trans hrmax (by norm_num)
  simp only [seamLeft]
  rw [homeomorphOfClosedBallTwoAgreement_inl]
  refine congrArg (inl c' d' a) ?_
  refine Subtype.ext ?_
  exact hΦ _ hball

theorem homeomorphOfClosedBallTwoAgreement_seamRight (x : Seam) :
    homeomorphOfClosedBallTwoAgreement c c' d d' a Φ Ψ hΦ hΨ (seamRight c d a x)
      = seamRight c' d' a x := by
  have hz : ‖(a (seamDir x) : csModel)‖ = 1 := norm_coe_sphere _
  have hball : (max 1 (2 - ‖(x : csModel)‖)) • (a (seamDir x) : csModel)
      ∈ Metric.closedBall (0 : csModel) 2 := by
    have hr0 : 0 ≤ max 1 (2 - ‖(x : csModel)‖) := le_trans zero_le_one (le_max_left _ _)
    have hrmax : max 1 (2 - ‖(x : csModel)‖) ≤ 3 / 2 :=
      max_le (by norm_num) (by linarith [x.2.1])
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0, hz, mul_one]
    exact le_trans hrmax (by norm_num)
  simp only [seamRight]
  rw [homeomorphOfClosedBallTwoAgreement_inr]
  refine congrArg (inr c' d' a) ?_
  refine Subtype.ext ?_
  exact hΨ _ hball

theorem homeomorphOfClosedBallTwoAgreement_seamMap (x : Seam) :
    homeomorphOfClosedBallTwoAgreement c c' d d' a Φ Ψ hΦ hΨ (seamMap c d a x)
      = seamMap c' d' a x := by
  simp only [seamMap]
  split_ifs
  · exact homeomorphOfClosedBallTwoAgreement_seamLeft c c' d d' a Φ Ψ hΦ hΨ x
  · exact homeomorphOfClosedBallTwoAgreement_seamRight c c' d d' a Φ Ψ hΦ hΨ x

end DifferentialGeometry.Topology.ConnectedSumQuotient


namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace csModel M]
  [TopologicalSpace N] [ChartedSpace csModel N]
  (c c' : BallChart 3 (𝓡 3) M) (d d' : BallChart 3 (𝓡 3) N)
  (a : csSphere ≃ₜ csSphere)
  (Φ : Diffeomorph (𝓡 3) (𝓡 3) M M ∞) (Ψ : Diffeomorph (𝓡 3) (𝓡 3) N N ∞)
  (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 →
    Φ (c.chart x) = c'.chart x)
  (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 →
    Ψ (d.chart x) = d'.chart x)

theorem seamChartX_comp_homeomorphOfClosedBallTwoAgreement (y : ConnectedSumQuotient c d a)
    (hy : y ∈ (seamChartX c d a).source) :
    seamChartX c' d' a
        (homeomorphOfClosedBallTwoAgreement c c' d d' a Φ Ψ hΦ hΨ y)
      = seamChartX c d a y := by
  rw [seamChartX_source] at hy
  obtain ⟨x, rfl⟩ := hy
  rw [homeomorphOfClosedBallTwoAgreement_seamMap]
  rw [seamChartX_apply_seamMap, seamChartX_apply_seamMap]

end DifferentialGeometry.Topology.ConnectedSumQuotient
end
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/QuotientTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/TransportDiffeomorphism.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.ConnectedSumQuotient

namespace DifferentialGeometry.Topology

universe u v u' v'

private theorem isLocalDiffeomorphAt_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}
    {f g : M → N} {x : M} (h : f =ᶠ[𝓝 x] g)
    (hg : IsLocalDiffeomorphAt I J n g x) : IsLocalDiffeomorphAt I J n f x := by
  obtain ⟨φ, hx, hφ⟩ := hg
  obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp h
  have hsm : ∀ y ∈ φ.toPartialEquiv.source ∩ W, f y = φ.toPartialEquiv.toFun y :=
    fun y hy => (hWsub hy.2).trans (hφ hy.1)
  refine ⟨{ toFun := f
            invFun := φ.toPartialEquiv.invFun
            source := φ.toPartialEquiv.source ∩ W
            target := φ.toPartialEquiv.toFun '' (φ.toPartialEquiv.source ∩ W)
            map_source' := fun y hy => ⟨y, hy, (hsm y hy).symm⟩
            map_target' := fun y hy => by
              obtain ⟨z, hz, rfl⟩ := hy
              rw [φ.toPartialEquiv.left_inv' hz.1]
              exact hz
            left_inv' := fun y hy => by
              rw [hsm y hy]
              exact φ.toPartialEquiv.left_inv' hy.1
            right_inv' := fun y hy => by
              obtain ⟨z, hz, rfl⟩ := hy
              rw [φ.toPartialEquiv.left_inv' hz.1]
              exact hsm z hz
            open_source := φ.open_source.inter hWopen
            open_target := φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
              (φ.open_source.inter hWopen) inter_subset_left
            contMDiffOn_toFun := (φ.contMDiffOn_toFun.mono inter_subset_left).congr
              (fun y hy => hsm y hy)
            contMDiffOn_invFun := φ.contMDiffOn_invFun.mono
              (by rintro z ⟨w, hw, rfl⟩; exact φ.map_source hw.1) },
    ⟨hx, hxW⟩, fun y hy => rfl⟩

section SubtypeMap

variable {M : Type u} [TopologicalSpace M] [ChartedSpace csModel M] [IsManifold (𝓡 3) ∞ M]
  {M' : Type u'} [TopologicalSpace M'] [ChartedSpace csModel M'] [IsManifold (𝓡 3) ∞ M']

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
theorem isLocalDiffeomorph_subtypeMap
    (Φd : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens M') (hUV : ∀ x : U, Φd (x : M) ∈ V)
    (hVU : ∀ y : V, Φd.symm (y : M') ∈ U) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (fun x : U => (⟨Φd (x : M), hUV x⟩ : V)) := by
  let φ : PartialDiffeomorph (𝓡 3) (𝓡 3) U V ∞ :=
    { toFun := fun x : U => (⟨Φd (x : M), hUV x⟩ : V)
      invFun := fun y : V => (⟨Φd.symm (y : M'), hVU y⟩ : U)
      source := Set.univ
      target := Set.univ
      map_source' := fun x _ => Set.mem_univ _
      map_target' := fun y _ => Set.mem_univ _
      left_inv' := fun x _ => Subtype.ext (Φd.left_inv (x : M))
      right_inv' := fun y _ => Subtype.ext (Φd.right_inv (y : M'))
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := by
        intro x _
        rw [← ContMDiffWithinAt.subtypeVal_comp_iff (U := V)]
        exact Φd.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
          (contMDiff_subtype_val (U := U)).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := by
        intro y _
        rw [← ContMDiffWithinAt.subtypeVal_comp_iff (U := U)]
        exact Φd.symm.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
          (contMDiff_subtype_val (U := V)).contMDiffAt.contMDiffWithinAt }
  exact fun x => ⟨φ, Set.mem_univ x, fun y _ => rfl⟩

end SubtypeMap

section Transport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace csModel M]
  {M' : Type u'} [TopologicalSpace M'] [ChartedSpace csModel M']
  {N : Type v} [TopologicalSpace N] [ChartedSpace csModel N]
  {N' : Type v'} [TopologicalSpace N'] [ChartedSpace csModel N']

variable (c : BallChart 3 (𝓡 3) M) (c' : BallChart 3 (𝓡 3) M')
variable (d : BallChart 3 (𝓡 3) N) (d' : BallChart 3 (𝓡 3) N')
variable (aD : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
variable (Φ : M ≃ₜ M') (Ψ : N ≃ₜ N')
variable (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
variable (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)

omit [ChartedSpace csModel M] [ChartedSpace csModel M'] [ChartedSpace csModel N]
  [ChartedSpace csModel N'] in
theorem closedBall_two_subset_iff' {x : csModel} (hx : x ∈ Metric.closedBall (0 : csModel) 1) :
    x ∈ Metric.closedBall (0 : csModel) 2 :=
  Metric.closedBall_subset_closedBall (by norm_num) hx

theorem chart_image_ball_of_closedBall_two'
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x) :
    Φ '' (c.chart '' Metric.ball (0 : csModel) 1) = c'.chart '' Metric.ball (0 : csModel) 1 := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (hΦ x (closedBall_two_subset_iff' (Metric.ball_subset_closedBall hx))).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c.chart x, ⟨x, hx, rfl⟩,
      hΦ x (closedBall_two_subset_iff' (Metric.ball_subset_closedBall hx))⟩

theorem chart_sphere_agreement_of_closedBall_two'
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (z : csSphere) : Φ (c.chart (z : csModel)) = c'.chart (z : csModel) :=
  hΦ (z : csModel) (closedBall_two_subset_iff' (Metric.sphere_subset_closedBall z.2))

def csTransport
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x) :
    ConnectedSumQuotient c d aD.toHomeomorph ≃ₜ ConnectedSumQuotient c' d' aD.toHomeomorph :=
  homeomorphOfBallImage c c' d d' aD.toHomeomorph aD.toHomeomorph Φ Ψ
    (chart_image_ball_of_closedBall_two' c c' Φ hΦ)
    (chart_image_ball_of_closedBall_two' d d' Ψ hΨ)
    (Homeomorph.refl csSphere)
    (fun z => by simpa using chart_sphere_agreement_of_closedBall_two' c c' Φ hΦ z)
    (fun z => by simpa using chart_sphere_agreement_of_closedBall_two' d d' Ψ hΨ (aD z))

theorem puncturedHomeomorphOfImage_val (Φ : M ≃ₜ M')
    (h : Φ '' (c.chart '' Metric.ball (0 : csModel) 1) =
      c'.chart '' Metric.ball (0 : csModel) 1) (y : c.Punctured) :
    ((BallChart.puncturedHomeomorphOfImage c c' Φ h y : c'.Punctured) : M') = Φ y := rfl

theorem csTransport_inl
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)
    (y : c.Punctured) :
    csTransport c c' d d' aD Φ Ψ hΦ hΨ (inl c d aD.toHomeomorph y)
      = inl c' d' aD.toHomeomorph (BallChart.puncturedHomeomorphOfImage c c' Φ
          (chart_image_ball_of_closedBall_two' c c' Φ hΦ) y) := rfl

theorem csTransport_inr
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)
    (y : d.Punctured) :
    csTransport c c' d d' aD Φ Ψ hΦ hΨ (inr c d aD.toHomeomorph y)
      = inr c' d' aD.toHomeomorph (BallChart.puncturedHomeomorphOfImage d d' Ψ
          (chart_image_ball_of_closedBall_two' d d' Ψ hΨ) y) := rfl

end Transport

section Interior

variable {M : Type u} [TopologicalSpace M] [ChartedSpace csModel M]
  {M' : Type u'} [TopologicalSpace M'] [ChartedSpace csModel M']
  {N : Type v} [TopologicalSpace N] [ChartedSpace csModel N]
  {N' : Type v'} [TopologicalSpace N'] [ChartedSpace csModel N']

variable (c : BallChart 3 (𝓡 3) M) (c' : BallChart 3 (𝓡 3) M')
variable (d : BallChart 3 (𝓡 3) N) (d' : BallChart 3 (𝓡 3) N')
variable (aD : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
variable (Φ : M ≃ₜ M') (Ψ : N ≃ₜ N')
variable (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
variable (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)

variable [T2Space M] [T2Space M'] [T2Space N] [T2Space N']

theorem map_mem_interior'
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (x : c.interior) : Φ (x : M) ∈ c'.interior := by
  rw [BallChart.mem_interior]
  rintro ⟨w, hw, hweq⟩
  have hw2 : w ∈ Metric.closedBall (0 : csModel) 2 := closedBall_two_subset_iff' hw
  have hxw : Φ (x : M) = Φ (c.chart w) := by
    rw [← hweq]
    exact (hΦ w hw2).symm
  exact x.2 ⟨w, hw, (Φ.injective hxw).symm⟩

theorem symm_map_mem_interior'
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (y : c'.interior) : Φ.symm (y : M') ∈ c.interior := by
  rw [BallChart.mem_interior]
  rintro ⟨w, hw, hweq⟩
  have hw2 : w ∈ Metric.closedBall (0 : csModel) 2 := closedBall_two_subset_iff' hw
  have hyw : (y : M') = c'.chart w := by
    calc (y : M') = Φ (Φ.symm (y : M')) := (Φ.apply_symm_apply _).symm
      _ = Φ (c.chart w) := by rw [← hweq]
      _ = c'.chart w := hΦ w hw2
  exact y.2 ⟨w, hw, hyw.symm⟩

theorem map_mem_interior_right'
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)
    (x : d.interior) : Ψ (x : N) ∈ d'.interior := by
  rw [BallChart.mem_interior]
  rintro ⟨w, hw, hweq⟩
  have hw2 : w ∈ Metric.closedBall (0 : csModel) 2 := closedBall_two_subset_iff' hw
  have hxw : Ψ (x : N) = Ψ (d.chart w) := by
    rw [← hweq]
    exact (hΨ w hw2).symm
  exact x.2 ⟨w, hw, (Ψ.injective hxw).symm⟩

theorem symm_map_mem_interior_right'
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)
    (y : d'.interior) : Ψ.symm (y : N') ∈ d.interior := by
  rw [BallChart.mem_interior]
  rintro ⟨w, hw, hweq⟩
  have hw2 : w ∈ Metric.closedBall (0 : csModel) 2 := closedBall_two_subset_iff' hw
  have hyw : (y : N') = d'.chart w := by
    calc (y : N') = Ψ (Ψ.symm (y : N')) := (Ψ.apply_symm_apply _).symm
      _ = Ψ (d.chart w) := by rw [← hweq]
      _ = d'.chart w := hΨ w hw2
  exact y.2 ⟨w, hw, hyw.symm⟩

omit [T2Space N] [T2Space N'] in
theorem csTransport_interiorLeft
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)
    (x : c.interior) :
    csTransport c c' d d' aD Φ Ψ hΦ hΨ (interiorLeft c d aD x)
      = interiorLeft c' d' aD ⟨Φ (x : M), map_mem_interior' c c' Φ hΦ x⟩ := by
  rw [interiorLeft, Function.comp_apply, csTransport_inl]
  refine congrArg (inl c' d' aD.toHomeomorph) (Subtype.ext ?_)
  rfl

omit [T2Space M] [T2Space M'] in
theorem csTransport_interiorRight
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)
    (x : d.interior) :
    csTransport c c' d d' aD Φ Ψ hΦ hΨ (interiorRight c d aD x)
      = interiorRight c' d' aD ⟨Ψ (x : N), map_mem_interior_right' d d' Ψ hΨ x⟩ := by
  rw [interiorRight, Function.comp_apply, csTransport_inr]
  refine congrArg (inr c' d' aD.toHomeomorph) (Subtype.ext ?_)
  rfl

end Interior

section Collar

variable {M : Type u} [TopologicalSpace M] [ChartedSpace csModel M]
  {M' : Type u'} [TopologicalSpace M'] [ChartedSpace csModel M']
  {N : Type v} [TopologicalSpace N] [ChartedSpace csModel N]
  {N' : Type v'} [TopologicalSpace N'] [ChartedSpace csModel N']

variable (c : BallChart 3 (𝓡 3) M) (c' : BallChart 3 (𝓡 3) M')
variable (d : BallChart 3 (𝓡 3) N) (d' : BallChart 3 (𝓡 3) N')
variable (aD : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
variable (Φ : M ≃ₜ M') (Ψ : N ≃ₜ N')
variable (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
variable (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)

theorem norm_radial_le (z : csSphere) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (z : csModel)‖ = r := BallChart.norm_radial z hr

theorem csTransport_collarMap
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Φ (c.chart x) = c'.chart x)
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 → Ψ (d.chart x) = d'.chart x)
    (p : CollarDomain) :
    csTransport c c' d d' aD Φ Ψ hΦ hΨ (collarMap c d aD p) = collarMap c' d' aD p := by
  rcases p with ⟨z, t⟩
  by_cases ht : 0 ≤ (t : ℝ)
  · rw [collarMap_of_nonneg c d aD _ ht, collarMap_of_nonneg c' d' aD _ ht, csTransport_inl]
    refine congrArg (inl c' d' aD.toHomeomorph) (Subtype.ext ?_)
    have hmem : (1 + (t : ℝ)) • (z : csModel) ∈ Metric.closedBall (0 : csModel) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_radial_le z (by linarith [t.2.1])]
      linarith [t.2.2]
    rw [puncturedHomeomorphOfImage_val]
    exact hΦ _ hmem
  · rw [collarMap_of_neg c d aD _ (lt_of_not_ge ht),
      collarMap_of_neg c' d' aD _ (lt_of_not_ge ht), csTransport_inr]
    refine congrArg (inr c' d' aD.toHomeomorph) (Subtype.ext ?_)
    have hmem : (1 - (t : ℝ)) • (aD z : csModel) ∈ Metric.closedBall (0 : csModel) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_radial_le _ (by linarith [t.2.2])]
      linarith [t.2.1]
    rw [puncturedHomeomorphOfImage_val]
    exact hΨ _ hmem


end Collar

section LocalDiff

variable {M : ConnectedClosedOrientedManifold.{u} 3} {M' : ConnectedClosedOrientedManifold.{u'} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3} {N' : ConnectedClosedOrientedManifold.{v'} 3}
variable (c : OrientedBallChart M.toClosedOrientedManifold)
variable (c' : OrientedBallChart M'.toClosedOrientedManifold)
variable (d : OrientedBallChart N.toClosedOrientedManifold)
variable (d' : OrientedBallChart N'.toClosedOrientedManifold)
variable (a : BoundaryAttachment)
variable (Φd : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.Carrier)
  (Ψd : N.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'.Carrier)
variable (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 →
  Φd.toHomeomorph (c.toBallChart.chart x) = c'.toBallChart.chart x)
variable (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 →
  Ψd.toHomeomorph (d.toBallChart.chart x) = d'.toBallChart.chart x)

theorem isLocalDiffeomorph_csTransport :
    letI := csChartedSpace c.toBallChart d.toBallChart a.1.toHomeomorph
    letI := csIsManifold c.toBallChart d.toBallChart a.1.toHomeomorph
      (contDiffOn_reflectMap a.1) (contDiffOn_reflectMapInv a.1)
    letI := csChartedSpace c'.toBallChart d'.toBallChart a.1.toHomeomorph
    letI := csIsManifold c'.toBallChart d'.toBallChart a.1.toHomeomorph
      (contDiffOn_reflectMap a.1) (contDiffOn_reflectMapInv a.1)
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart a.1
        Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ) := by
  let _ : ChartedSpace csModel (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph) :=
    csChartedSpace c.toBallChart d.toBallChart a.1.toHomeomorph
  let _ : IsManifold (𝓡 3) ∞ (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph) :=
    csIsManifold c.toBallChart d.toBallChart a.1.toHomeomorph
      (contDiffOn_reflectMap a.1) (contDiffOn_reflectMapInv a.1)
  let _ : ChartedSpace csModel (ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) :=
    csChartedSpace c'.toBallChart d'.toBallChart a.1.toHomeomorph
  let _ : IsManifold (𝓡 3) ∞ (ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) :=
    csIsManifold c'.toBallChart d'.toBallChart a.1.toHomeomorph
      (contDiffOn_reflectMap a.1) (contDiffOn_reflectMapInv a.1)
  intro z
  rcases interior_collar_cover c.toBallChart d.toBallChart a.1 z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨p, rfl⟩
  · have hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (interiorLeft c.toBallChart d.toBallChart a.1) u :=
      (smoothConnectedSum M N c d a).interiorLeft_localDiffeomorph u
    have hΦint : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun x : c.toBallChart.interior =>
          (⟨Φd.toHomeomorph (x : M.Carrier),
            map_mem_interior' c.toBallChart c'.toBallChart Φd.toHomeomorph hΦ x⟩ :
              c'.toBallChart.interior)) u :=
      isLocalDiffeomorph_subtypeMap Φd c.toBallChart.interior c'.toBallChart.interior
        (map_mem_interior' c.toBallChart c'.toBallChart Φd.toHomeomorph hΦ)
        (symm_map_mem_interior' c.toBallChart c'.toBallChart Φd.toHomeomorph hΦ) u
    have hcomposite : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun x : c.toBallChart.interior =>
          interiorLeft c'.toBallChart d'.toBallChart a.1
            (⟨Φd.toHomeomorph (x : M.Carrier),
              map_mem_interior' c.toBallChart c'.toBallChart Φd.toHomeomorph hΦ x⟩ :
                c'.toBallChart.interior)) u :=
      hΦint.comp (K := 𝓡 3)
        (P := ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph)
        ((smoothConnectedSum M' N' c' d' a).interiorLeft_localDiffeomorph
          (⟨Φd.toHomeomorph (u : M.Carrier),
            map_mem_interior' c.toBallChart c'.toBallChart Φd.toHomeomorph hΦ u⟩ :
              c'.toBallChart.interior))
    have hEq : (fun x : c.toBallChart.interior =>
        csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart a.1
          Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
          (interiorLeft c.toBallChart d.toBallChart a.1 x))
        = fun x : c.toBallChart.interior =>
          interiorLeft c'.toBallChart d'.toBallChart a.1
            (⟨Φd.toHomeomorph (x : M.Carrier),
              map_mem_interior' c.toBallChart c'.toBallChart Φd.toHomeomorph hΦ x⟩ :
                c'.toBallChart.interior) := by
      funext x
      exact csTransport_interiorLeft c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
        a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ x
    have hFcomp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun x : c.toBallChart.interior =>
          csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart a.1
            Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
            (interiorLeft c.toBallChart d.toBallChart a.1 x)) u := hEq ▸ hcomposite
    have hpt : hg.localInverse (interiorLeft c.toBallChart d.toBallChart a.1 u) = u :=
      hg.localInverse_left_inv hg.localInverse_mem_target
    have hFcomp' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun x : c.toBallChart.interior =>
          csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart a.1
            Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
            (interiorLeft c.toBallChart d.toBallChart a.1 x))
        (hg.localInverse (interiorLeft c.toBallChart d.toBallChart a.1 u)) :=
      (by rw [hpt]; exact hFcomp)
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun y => csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
          a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
          (interiorLeft c.toBallChart d.toBallChart a.1 (hg.localInverse y)))
        (interiorLeft c.toBallChart d.toBallChart a.1 u) :=
      (hg.localInverse_isLocalDiffeomorphAt).comp (K := 𝓡 3)
        (P := ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) hFcomp'
    refine isLocalDiffeomorphAt_of_eventuallyEq ?_ h2
    filter_upwards [hg.localInverse_eventuallyEq_right] with y hy
    simpa only [Function.comp_apply, id_eq] using
      (congrArg (csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
        a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ) hy).symm
  · have hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (interiorRight c.toBallChart d.toBallChart a.1) v :=
      (smoothConnectedSum M N c d a).interiorRight_localDiffeomorph v
    have hΨint : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun x : d.toBallChart.interior =>
          (⟨Ψd.toHomeomorph (x : N.Carrier),
            map_mem_interior_right' d.toBallChart d'.toBallChart Ψd.toHomeomorph hΨ x⟩ :
              d'.toBallChart.interior)) v :=
      isLocalDiffeomorph_subtypeMap Ψd d.toBallChart.interior d'.toBallChart.interior
        (map_mem_interior_right' d.toBallChart d'.toBallChart Ψd.toHomeomorph hΨ)
        (symm_map_mem_interior_right' d.toBallChart d'.toBallChart Ψd.toHomeomorph hΨ) v
    have hcomposite : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun x : d.toBallChart.interior =>
          interiorRight c'.toBallChart d'.toBallChart a.1
            (⟨Ψd.toHomeomorph (x : N.Carrier),
              map_mem_interior_right' d.toBallChart d'.toBallChart Ψd.toHomeomorph hΨ x⟩ :
                d'.toBallChart.interior)) v :=
      hΨint.comp (K := 𝓡 3)
        (P := ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph)
        ((smoothConnectedSum M' N' c' d' a).interiorRight_localDiffeomorph
          (⟨Ψd.toHomeomorph (v : N.Carrier),
            map_mem_interior_right' d.toBallChart d'.toBallChart Ψd.toHomeomorph hΨ v⟩ :
              d'.toBallChart.interior))
    have hEq : (fun x : d.toBallChart.interior =>
        csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart a.1
          Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
          (interiorRight c.toBallChart d.toBallChart a.1 x))
        = fun x : d.toBallChart.interior =>
          interiorRight c'.toBallChart d'.toBallChart a.1
            (⟨Ψd.toHomeomorph (x : N.Carrier),
              map_mem_interior_right' d.toBallChart d'.toBallChart Ψd.toHomeomorph hΨ x⟩ :
                d'.toBallChart.interior) := by
      funext x
      exact csTransport_interiorRight c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
        a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ x
    have hFcomp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun x : d.toBallChart.interior =>
          csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart a.1
            Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
            (interiorRight c.toBallChart d.toBallChart a.1 x)) v := hEq ▸ hcomposite
    have hpt : hg.localInverse (interiorRight c.toBallChart d.toBallChart a.1 v) = v :=
      hg.localInverse_left_inv hg.localInverse_mem_target
    have hFcomp' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun x : d.toBallChart.interior =>
          csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart a.1
            Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
            (interiorRight c.toBallChart d.toBallChart a.1 x))
        (hg.localInverse (interiorRight c.toBallChart d.toBallChart a.1 v)) :=
      (by rw [hpt]; exact hFcomp)
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun y => csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
          a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
          (interiorRight c.toBallChart d.toBallChart a.1 (hg.localInverse y)))
        (interiorRight c.toBallChart d.toBallChart a.1 v) :=
      (hg.localInverse_isLocalDiffeomorphAt).comp (K := 𝓡 3)
        (P := ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) hFcomp'
    refine isLocalDiffeomorphAt_of_eventuallyEq ?_ h2
    filter_upwards [hg.localInverse_eventuallyEq_right] with y hy
    simpa only [Function.comp_apply, id_eq] using
      (congrArg (csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
        a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ) hy).symm
  · have hg : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (collarMap c.toBallChart d.toBallChart a.1) p :=
      (smoothConnectedSum M N c d a).collar_localDiffeomorph p
    have hEq : (fun x => csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
          a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
          (collarMap c.toBallChart d.toBallChart a.1 x))
        = fun x => collarMap c'.toBallChart d'.toBallChart a.1 x :=
      funext fun x => csTransport_collarMap c.toBallChart c'.toBallChart d.toBallChart
        d'.toBallChart a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ x
    have hFcomp : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun x => csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
          a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
          (collarMap c.toBallChart d.toBallChart a.1 x)) p := by
      rw [hEq]
      exact (smoothConnectedSum M' N' c' d' a).collar_localDiffeomorph p
    have hpt : hg.localInverse (collarMap c.toBallChart d.toBallChart a.1 p) = p :=
      hg.localInverse_left_inv hg.localInverse_mem_target
    have hFcomp' : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun x => csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
          a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
          (collarMap c.toBallChart d.toBallChart a.1 x))
        (hg.localInverse (collarMap c.toBallChart d.toBallChart a.1 p)) :=
      (by rw [hpt]; exact hFcomp)
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun y => csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
          a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ
          (collarMap c.toBallChart d.toBallChart a.1 (hg.localInverse y)))
        (collarMap c.toBallChart d.toBallChart a.1 p) :=
      (hg.localInverse_isLocalDiffeomorphAt).comp (K := 𝓡 3)
        (P := ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) hFcomp'
    refine isLocalDiffeomorphAt_of_eventuallyEq ?_ h2
    filter_upwards [hg.localInverse_eventuallyEq_right] with y hy
    simpa only [Function.comp_apply, id_eq] using
      (congrArg (csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart
        a.1 Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ) hy).symm

theorem csTransportDiffeomorph
    (Φd : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.Carrier) (Ψd : N.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'.Carrier)
    (hΦ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 →
      Φd.toHomeomorph (c.toBallChart.chart x) = c'.toBallChart.chart x)
    (hΨ : ∀ x : csModel, x ∈ Metric.closedBall (0 : csModel) 2 →
      Ψd.toHomeomorph (d.toBallChart.chart x) = d'.toBallChart.chart x) :
    letI := csChartedSpace c.toBallChart d.toBallChart a.1.toHomeomorph
    letI := csIsManifold c.toBallChart d.toBallChart a.1.toHomeomorph
      (contDiffOn_reflectMap a.1) (contDiffOn_reflectMapInv a.1)
    letI := csChartedSpace c'.toBallChart d'.toBallChart a.1.toHomeomorph
    letI := csIsManifold c'.toBallChart d'.toBallChart a.1.toHomeomorph
      (contDiffOn_reflectMap a.1) (contDiffOn_reflectMapInv a.1)
    Nonempty (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph ≃ₘ⟮𝓡 3, 𝓡 3⟯
      ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) := by
  let _ : ChartedSpace csModel (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph) :=
    csChartedSpace c.toBallChart d.toBallChart a.1.toHomeomorph
  let _ : IsManifold (𝓡 3) ∞ (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph) :=
    csIsManifold c.toBallChart d.toBallChart a.1.toHomeomorph
      (contDiffOn_reflectMap a.1) (contDiffOn_reflectMapInv a.1)
  let _ : ChartedSpace csModel (ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) :=
    csChartedSpace c'.toBallChart d'.toBallChart a.1.toHomeomorph
  let _ : IsManifold (𝓡 3) ∞ (ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) :=
    csIsManifold c'.toBallChart d'.toBallChart a.1.toHomeomorph
      (contDiffOn_reflectMap a.1) (contDiffOn_reflectMapInv a.1)
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective
    (isLocalDiffeomorph_csTransport c c' d d' a Φd Ψd hΦ hΨ)
    (csTransport c.toBallChart c'.toBallChart d.toBallChart d'.toBallChart a.1
      Φd.toHomeomorph Ψd.toHomeomorph hΦ hΨ).bijective⟩

end LocalDiff
end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/TransportDiffeomorphism.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BallChartTransport.lean ======
section


noncomputable section
open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def diffeomorphOfContDiff (f g : E → E) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) :
    Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  { toEquiv := { toFun := f, invFun := g, left_inv := hl, right_inv := hr }
    contMDiff_toFun := hf.contMDiff
    contMDiff_invFun := hg.contMDiff }

omit [FiniteDimensional ℝ E] in
private theorem diffeomorphOfContDiff_apply (f g : E → E) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (y : E) : diffeomorphOfContDiff f g hf hg hl hr y = f y := rfl

private def modelTranslateDiffeomorph (t : E) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  diffeomorphOfContDiff (fun y => y + t) (fun y => y - t)
    (contDiff_id.add contDiff_const) (contDiff_id.sub contDiff_const)
    (fun y => by simp) (fun y => by simp)

omit [FiniteDimensional ℝ E] in
private theorem modelTranslateDiffeomorph_apply (t y : E) :
    modelTranslateDiffeomorph t y = y + t := rfl

private def modelScaleDiffeomorph (c : ℝ) (hc : c ≠ 0) :
    Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  diffeomorphOfContDiff (fun y => c • y) (fun y => c⁻¹ • y)
    (contDiff_const_smul c) (contDiff_const_smul c⁻¹)
    (fun y => by simp only [smul_smul, inv_mul_cancel₀ hc, one_smul])
    (fun y => by simp only [smul_smul, mul_inv_cancel₀ hc, one_smul])

omit [FiniteDimensional ℝ E] in
private theorem modelScaleDiffeomorph_apply (c : ℝ) (hc : c ≠ 0) (y : E) :
    modelScaleDiffeomorph c hc y = c • y := rfl

private def modelLinearDiffeomorph (A : E ≃L[ℝ] E) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  diffeomorphOfContDiff (fun y => A y) (fun y => A.symm y) A.contDiff A.symm.contDiff
    (fun y => A.symm_apply_apply y) (fun y => A.apply_symm_apply y)

omit [FiniteDimensional ℝ E] in
private theorem modelLinearDiffeomorph_apply (A : E ≃L[ℝ] E) (y : E) :
    modelLinearDiffeomorph A y = A y := rfl

private def modelAffineDiffeomorph (A₀ A₁ : E ≃L[ℝ] E) (ε₀ ε₁ : ℝ) (hε₀ : ε₀ ≠ 0)
    (hε₁ : ε₁ ≠ 0) (p₀ p₁ : E) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  (modelTranslateDiffeomorph (-p₀)).trans
    ((modelLinearDiffeomorph A₀.symm).trans
      ((modelScaleDiffeomorph ε₀⁻¹ (inv_ne_zero hε₀)).trans
        ((modelLinearDiffeomorph A₁).trans
          ((modelScaleDiffeomorph ε₁ hε₁).trans (modelTranslateDiffeomorph p₁)))))

omit [FiniteDimensional ℝ E] in
private theorem modelAffineDiffeomorph_apply (A₀ A₁ : E ≃L[ℝ] E) (ε₀ ε₁ : ℝ)
    (hε₀ : ε₀ ≠ 0) (hε₁ : ε₁ ≠ 0) (p₀ p₁ : E) (y : E) :
    modelAffineDiffeomorph A₀ A₁ ε₀ ε₁ hε₀ hε₁ p₀ p₁ y =
      ε₁ • A₁ (ε₀⁻¹ • A₀.symm (y - p₀)) + p₁ := by
  simp only [modelAffineDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    modelTranslateDiffeomorph_apply, modelScaleDiffeomorph_apply, modelLinearDiffeomorph_apply,
    sub_eq_add_neg]

theorem exists_diffeomorph_eqOn_closedBall_of_partialDiffeomorphs
    (φ₀ φ₁ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    (h₀ : closedBall (0 : E) 2 ⊆ φ₀.source) (h₁ : closedBall (0 : E) 2 ⊆ φ₁.source) :
    ∃ F : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ∀ x ∈ closedBall (0 : E) 2, F (φ₀ x) = φ₁ x := by
  obtain ⟨A₀, ε₀, F₀, -, hε₀, -, hF₀, -⟩ :=
    exists_diffeomorph_straightening_embedded_closedBall φ₀ (by norm_num) h₀
      isOpen_univ (subset_univ _)
  obtain ⟨A₁, ε₁, F₁, -, hε₁, -, hF₁, -⟩ :=
    exists_diffeomorph_straightening_embedded_closedBall φ₁ (by norm_num) h₁
      isOpen_univ (subset_univ _)
  have hε₀' : ε₀ ≠ 0 := ne_of_gt hε₀
  have hε₁' : ε₁ ≠ 0 := ne_of_gt hε₁
  refine ⟨(F₀.trans (modelAffineDiffeomorph A₀ A₁ ε₀ ε₁ hε₀' hε₁' (φ₀ 0) (φ₁ 0))).trans
    F₁.symm, ?_⟩
  intro x hx
  have key : modelAffineDiffeomorph A₀ A₁ ε₀ ε₁ hε₀' hε₁' (φ₀ 0) (φ₁ 0) (F₀ (φ₀ x)) =
      F₁ (φ₁ x) := by
    rw [modelAffineDiffeomorph_apply, hF₀ x hx, hF₁ x hx]
    have h1 : (ε₀ • A₀ x + φ₀ 0) - φ₀ 0 = ε₀ • A₀ x := by abel
    rw [h1]
    simp only [ContinuousLinearEquiv.map_smul, A₀.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ hε₀', one_smul]
  simp only [Diffeomorph.coe_trans, Function.comp_apply]
  rw [key, F₁.symm_apply_apply]

abbrev ballChartModel : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ballChartModel M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace ballChartModel M']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace ballChartModel M'']

def BallChartTransport (c : BallChart 3 (𝓡 3) M) (c' : BallChart 3 (𝓡 3) M') : Prop :=
  ∃ Φ : Diffeomorph (𝓡 3) (𝓡 3) M M' ∞,
    ∀ x ∈ Metric.closedBall (0 : ballChartModel) 2, Φ (c.chart x) = c'.chart x

theorem BallChartTransport.refl (c : BallChart 3 (𝓡 3) M) : BallChartTransport c c :=
  ⟨Diffeomorph.refl (𝓡 3) M ∞, fun _ _ => rfl⟩

theorem BallChartTransport.symm {c : BallChart 3 (𝓡 3) M} {c' : BallChart 3 (𝓡 3) M'}
    (h : BallChartTransport c c') : BallChartTransport c' c := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ.symm, fun x hx => by rw [← hΦ x hx, Diffeomorph.symm_apply_apply]⟩

theorem BallChartTransport.trans {c : BallChart 3 (𝓡 3) M} {c' : BallChart 3 (𝓡 3) M'}
    {c'' : BallChart 3 (𝓡 3) M''} (h : BallChartTransport c c') (h' : BallChartTransport c' c'') :
    BallChartTransport c c'' := by
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨Ψ, hΨ⟩ := h'
  exact ⟨Φ.trans Ψ, fun x hx => by
    simp only [Diffeomorph.coe_trans, Function.comp_apply, hΦ x hx, hΨ x hx]⟩

def BallChartIsotopic (c c' : BallChart 3 (𝓡 3) M) : Prop :=
  ∃ J : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M M ∞,
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧
      ∀ x ∈ Metric.closedBall (0 : ballChartModel) 2, J 1 (c.chart x) = c'.chart x

theorem BallChartIsotopic.toTransport {c c' : BallChart 3 (𝓡 3) M}
    (h : BallChartIsotopic c c') : BallChartTransport c c' := by
  obtain ⟨J, -, -, -, hJ⟩ := h
  exact ⟨J 1, hJ⟩

theorem BallChartIsotopic.refl (c : BallChart 3 (𝓡 3) M) : BallChartIsotopic c c := by
  exact ⟨fun _ => Diffeomorph.refl (𝓡 3) M ∞, contMDiff_snd, contMDiff_snd, rfl,
    fun _ _ => rfl⟩

theorem BallChartIsotopic.trans {c c' c'' : BallChart 3 (𝓡 3) M} (h : BallChartIsotopic c c')
    (h' : BallChartIsotopic c' c'') : BallChartIsotopic c c'' := by
  obtain ⟨J, hJ, hJi, hJ0, hJ1⟩ := h
  obtain ⟨K, hK, hKi, hK0, hK1⟩ := h'
  refine ⟨fun t => (J t).trans (K t), ?_, ?_, ?_, ?_⟩
  · exact hK.comp (contMDiff_fst.prodMk hJ)
  · exact hJi.comp (contMDiff_fst.prodMk hKi)
  · change (J 0).trans (K 0) = Diffeomorph.refl (𝓡 3) M ∞
    rw [hJ0, hK0, Diffeomorph.refl_trans]
  · intro x hx
    simp only [Diffeomorph.coe_trans, Function.comp_apply, hJ1 x hx, hK1 x hx]

theorem BallChartIsotopic.symm {c c' : BallChart 3 (𝓡 3) M} (h : BallChartIsotopic c c') :
    BallChartIsotopic c' c := by
  obtain ⟨J, hJ, hJi, hJ0, hJ1⟩ := h
  refine ⟨fun t => (J t).symm, hJi, ?_, ?_, ?_⟩
  · exact hJ
  · change (J 0).symm = Diffeomorph.refl (𝓡 3) M ∞
    rw [hJ0, Diffeomorph.symm_refl]
  · intro x hx
    rw [← hJ1 x hx]
    exact (J 1).symm_apply_apply (c.chart x)


omit [FiniteDimensional ℝ E] in
private theorem extendChartById_chartSymm
    (φ : PartialDiffeomorph 𝓘(ℝ, ballChartModel) (𝓡 3) ballChartModel M ∞)
    (f : ballChartModel → ballChartModel) {y : M} (hy : y ∈ φ.target) :
    extendChartById φ.symm.toOpenPartialHomeomorph f y = φ (f (φ.symm y)) := by
  rw [extendChartById]
  have hsrc : y ∈ φ.symm.toOpenPartialHomeomorph.source := hy
  rw [ite_eq_left hsrc]
  rfl

variable [T2Space M]

theorem ballChartTransport_of_modelDiffeomorph (c c' : BallChart 3 (𝓡 3) M)
    (D : Diffeomorph 𝓘(ℝ, ballChartModel) 𝓘(ℝ, ballChartModel) ballChartModel
      ballChartModel ∞)
    {K : Set ballChartModel} (hK : IsCompact K) (hKt : K ⊆ c'.chart.source)
    (hfix : ∀ z, z ∉ K → D z = z ∧ D.symm z = z)
    (hover : ∀ x ∈ Metric.closedBall (0 : ballChartModel) 2, c.chart x ∈ c'.chart.target)
    (hact : ∀ x ∈ Metric.closedBall (0 : ballChartModel) 2, D (c'.chart.symm (c.chart x)) = x) :
    BallChartTransport c c' := by
  obtain ⟨J, -, -, hJe, -, -, -⟩ :=
    exists_diffeomorph_extension_of_partial_chart_family
      (P := Unit) c'.chart.symm.toOpenPartialHomeomorph
      c'.chart.contMDiffOn_invFun c'.chart.contMDiffOn_toFun
      (fun _ : Unit => D)
      (D.contDiff.comp contDiff_snd) ((D.symm).contDiff.comp contDiff_snd)
      hK hKt (fun _ z hz => hfix z hz)
  refine ⟨J (), fun x hx => ?_⟩
  rw [(hJe () (c.chart x)).1, extendChartById_chartSymm c'.chart D (hover x hx), hact x hx]

end DifferentialGeometry.Topology.Manifold
namespace DifferentialGeometry.Topology

universe u v u' v'

theorem nonempty_connectedSumQuotient_diffeomorph_of_ballChartTransport
    {M : ConnectedClosedOrientedManifold.{u} 3} {M' : ConnectedClosedOrientedManifold.{u'} 3}
    {N : ConnectedClosedOrientedManifold.{v} 3} {N' : ConnectedClosedOrientedManifold.{v'} 3}
    (c : OrientedBallChart M.toClosedOrientedManifold)
    (c' : OrientedBallChart M'.toClosedOrientedManifold)
    (d : OrientedBallChart N.toClosedOrientedManifold)
    (d' : OrientedBallChart N'.toClosedOrientedManifold)
    (a : BoundaryAttachment)
    (hΦ : Manifold.BallChartTransport c.toBallChart c'.toBallChart)
    (hΨ : Manifold.BallChartTransport d.toBallChart d'.toBallChart) :
    letI := ConnectedSumQuotient.csChartedSpace c.toBallChart d.toBallChart a.1.toHomeomorph
    letI := ConnectedSumQuotient.csIsManifold c.toBallChart d.toBallChart a.1.toHomeomorph
      (ConnectedSumQuotient.contDiffOn_reflectMap a.1)
      (ConnectedSumQuotient.contDiffOn_reflectMapInv a.1)
    letI := ConnectedSumQuotient.csChartedSpace c'.toBallChart d'.toBallChart a.1.toHomeomorph
    letI := ConnectedSumQuotient.csIsManifold c'.toBallChart d'.toBallChart a.1.toHomeomorph
      (ConnectedSumQuotient.contDiffOn_reflectMap a.1)
      (ConnectedSumQuotient.contDiffOn_reflectMapInv a.1)
    Nonempty (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph ≃ₘ⟮𝓡 3, 𝓡 3⟯
      ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) := by
  obtain ⟨Φd, hΦd⟩ := hΦ
  obtain ⟨Ψd, hΨd⟩ := hΨ
  exact csTransportDiffeomorph c c' d d' a Φd Ψd
    (fun x hx => by simpa only [Diffeomorph.coe_toHomeomorph] using hΦd x hx)
    (fun x hx => by simpa only [Diffeomorph.coe_toHomeomorph] using hΨd x hx)

end DifferentialGeometry.Topology


namespace DifferentialGeometry.Topology

universe u v w

def OrientedBallChartTransport {M : ConnectedClosedOrientedManifold.{u} 3}
    {M' : ConnectedClosedOrientedManifold.{v} 3}
    (c : OrientedBallChart M.toClosedOrientedManifold)
    (c' : OrientedBallChart M'.toClosedOrientedManifold) : Prop :=
  ∃ Φ : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.Carrier,
    Φ.preservesOrientation M.orientation M'.orientation ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2,
        Φ (c.toBallChart.chart x) = c'.toBallChart.chart x

theorem OrientedBallChartTransport.refl
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (c : OrientedBallChart M.toClosedOrientedManifold) :
    OrientedBallChartTransport c c :=
  ⟨Diffeomorph.refl (𝓡 3) M.Carrier ∞, Diffeomorph.preservesOrientation_refl M.orientation,
    fun _ _ => rfl⟩

theorem OrientedBallChartTransport.symm
    {M : ConnectedClosedOrientedManifold.{u} 3} {M' : ConnectedClosedOrientedManifold.{v} 3}
    {c : OrientedBallChart M.toClosedOrientedManifold}
    {c' : OrientedBallChart M'.toClosedOrientedManifold}
    (h : OrientedBallChartTransport c c') : OrientedBallChartTransport c' c := by
  obtain ⟨Φ, hΦo, hΦ⟩ := h
  exact ⟨Φ.symm, Diffeomorph.preservesOrientation_symm hΦo, fun x hx => by
    rw [← hΦ x hx, Diffeomorph.symm_apply_apply]⟩

theorem OrientedBallChartTransport.trans
    {M : ConnectedClosedOrientedManifold.{u} 3} {M' : ConnectedClosedOrientedManifold.{v} 3}
    {M'' : ConnectedClosedOrientedManifold.{w} 3}
    {c : OrientedBallChart M.toClosedOrientedManifold}
    {c' : OrientedBallChart M'.toClosedOrientedManifold}
    {c'' : OrientedBallChart M''.toClosedOrientedManifold}
    (h : OrientedBallChartTransport c c') (h' : OrientedBallChartTransport c' c'') :
    OrientedBallChartTransport c c'' := by
  obtain ⟨Φ, hΦo, hΦ⟩ := h
  obtain ⟨Ψ, hΨo, hΨ⟩ := h'
  exact ⟨Φ.trans Ψ, Diffeomorph.preservesOrientation_trans hΦo hΨo, fun x hx => by
    simp only [Diffeomorph.coe_trans, Function.comp_apply, hΦ x hx, hΨ x hx]⟩

theorem OrientedBallChartTransport.toBallChartTransport
    {M : ConnectedClosedOrientedManifold.{u} 3} {M' : ConnectedClosedOrientedManifold.{v} 3}
    {c : OrientedBallChart M.toClosedOrientedManifold}
    {c' : OrientedBallChart M'.toClosedOrientedManifold}
    (h : OrientedBallChartTransport c c') :
    Manifold.BallChartTransport c.toBallChart c'.toBallChart := by
  obtain ⟨Φ, -, hΦ⟩ := h
  exact ⟨Φ, hΦ⟩

theorem nonempty_connectedSumQuotient_diffeomorph_of_orientedBallChartTransport
    {M : ConnectedClosedOrientedManifold.{u} 3} {M' : ConnectedClosedOrientedManifold.{v} 3}
    {N : ConnectedClosedOrientedManifold.{u} 3} {N' : ConnectedClosedOrientedManifold.{v} 3}
    (c : OrientedBallChart M.toClosedOrientedManifold)
    (c' : OrientedBallChart M'.toClosedOrientedManifold)
    (d : OrientedBallChart N.toClosedOrientedManifold)
    (d' : OrientedBallChart N'.toClosedOrientedManifold)
    (a : BoundaryAttachment)
    (hΦ : OrientedBallChartTransport c c') (hΨ : OrientedBallChartTransport d d') :
    letI := ConnectedSumQuotient.csChartedSpace c.toBallChart d.toBallChart a.1.toHomeomorph
    letI := ConnectedSumQuotient.csIsManifold c.toBallChart d.toBallChart a.1.toHomeomorph
      (ConnectedSumQuotient.contDiffOn_reflectMap a.1)
      (ConnectedSumQuotient.contDiffOn_reflectMapInv a.1)
    letI := ConnectedSumQuotient.csChartedSpace c'.toBallChart d'.toBallChart a.1.toHomeomorph
    letI := ConnectedSumQuotient.csIsManifold c'.toBallChart d'.toBallChart a.1.toHomeomorph
      (ConnectedSumQuotient.contDiffOn_reflectMap a.1)
      (ConnectedSumQuotient.contDiffOn_reflectMapInv a.1)
    Nonempty (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph ≃ₘ⟮𝓡 3, 𝓡 3⟯
      ConnectedSumQuotient c'.toBallChart d'.toBallChart a.1.toHomeomorph) :=
  nonempty_connectedSumQuotient_diffeomorph_of_ballChartTransport c c' d d' a
    hΦ.toBallChartTransport hΨ.toBallChartTransport

end DifferentialGeometry.Topology
namespace DifferentialGeometry.Topology

universe u v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']

def BallChart.pullback (c' : BallChart 3 (𝓡 3) M')
    (Φ : Diffeomorph (𝓡 3) (𝓡 3) M M' ∞) : BallChart 3 (𝓡 3) M where
  chart := c'.chart.trans (Diffeomorph.toPartialDiffeomorph Φ.symm)
  closedBall_subset_source := by
    intro x hx
    change x ∈ (c'.chart.toOpenPartialHomeomorph.trans
      (Diffeomorph.toPartialDiffeomorph Φ.symm).toOpenPartialHomeomorph).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c'.closedBall_subset_source hx, Set.mem_univ _⟩

theorem BallChart.pullback_apply (c' : BallChart 3 (𝓡 3) M')
    (Φ : Diffeomorph (𝓡 3) (𝓡 3) M M' ∞) (x : EuclideanSpace ℝ (Fin 3)) :
    (BallChart.pullback c' Φ).chart x = Φ.symm (c'.chart x) := by
  change (c'.chart.toOpenPartialHomeomorph.trans
    (Diffeomorph.toPartialDiffeomorph Φ.symm).toOpenPartialHomeomorph) x = _
  rw [OpenPartialHomeomorph.trans_apply]
  rfl

theorem BallChart.map_pullback (c' : BallChart 3 (𝓡 3) M')
    (Φ : Diffeomorph (𝓡 3) (𝓡 3) M M' ∞) (x : EuclideanSpace ℝ (Fin 3)) :
    Φ ((BallChart.pullback c' Φ).chart x) = c'.chart x := by
  rw [BallChart.pullback_apply, Diffeomorph.apply_symm_apply]

theorem exists_ballChart_pullback (c' : BallChart 3 (𝓡 3) M')
    (Φ : Diffeomorph (𝓡 3) (𝓡 3) M M' ∞) :
    ∃ c : BallChart 3 (𝓡 3) M,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2,
        Φ (c.chart x) = c'.chart x :=
  ⟨BallChart.pullback c' Φ, fun x _ => BallChart.map_pullback c' Φ x⟩

theorem exists_orientedBallChart_pullback {M : ConnectedClosedOrientedManifold.{u} 3}
    {M' : ConnectedClosedOrientedManifold.{v} 3}
    (c' : OrientedBallChart M'.toClosedOrientedManifold)
    (Φ : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'.Carrier) :
    ∃ c : BallChart 3 (𝓡 3) M.Carrier,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2,
        Φ (c.chart x) = c'.toBallChart.chart x :=
  exists_ballChart_pullback c'.toBallChart Φ

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallChartTransport.lean ======
