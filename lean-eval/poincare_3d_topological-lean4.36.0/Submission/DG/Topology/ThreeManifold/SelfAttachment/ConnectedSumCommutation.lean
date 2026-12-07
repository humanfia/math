-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/TriplePuncturedCollar.lean, DifferentialGeometry/Topology/Attachment/Commutation.lean, DifferentialGeometry/Topology/Attachment/Restriction.lean, DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/PuncturedBall.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/PuncturedPair.lean, DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/ConnectedSumCommutation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.ConnectedSum.TriplePunctured
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.Manifold.Attachment.AdjunctionSeparation
import Submission.DG.Topology.ThreeManifold.ConnectedSum.FactorBallPair

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/TriplePuncturedCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.BallChart

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] (e c d : BallChart 3 (𝓡 3) M)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))

def tripleRadialFirst (z : S2) (r : ℝ) (hr : r ∈ Icc 1 2) : e.TriplePunctured c d := by
  have hmem : e.chart (r • z.val) ∈ e.chart '' Metric.closedBall 0 2 :=
    ⟨r • z.val, by rw [Metric.mem_closedBall, dist_zero_right, norm_radial z (by linarith [hr.1])]; exact hr.2, rfl⟩
  exact ⟨e.chart (r • z.val), (e.radialMap z r hr).property,
    fun h => Set.disjoint_left.mp hec hmem (Set.image_mono
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))) h),
    fun h => Set.disjoint_left.mp hed hmem (Set.image_mono
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))) h)⟩

theorem tripleRadialFirst_val (z : S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    (tripleRadialFirst e c d hec hed z r hr).val = e.chart (r • z.val) := rfl

theorem tripleToFirst_tripleRadialFirst (z : S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    tripleToFirst e c d (tripleRadialFirst e c d hec hed z r hr) = e.radialMap z r hr := rfl

end DifferentialGeometry.Topology.BallChart
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/TriplePuncturedCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/Attachment/Commutation.lean ======
section


set_option autoImplicit false
noncomputable section
open Function

namespace DifferentialGeometry.Topology

universe uA uB uC uD uX uY

variable {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD} {X : Type uX}

private def adjunctionDesc {Y : Type uY} (i : A → B) (φ : A → X)
    (f : B → Y) (g : X → Y) (h : ∀ a, f (i a) = g (φ a)) :
    AdjunctionSpace i φ → Y :=
  Quot.lift (Sum.elim f g) (by
    rintro _ _ ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h a
    · exact (h a).symm)

private theorem continuous_adjunctionDesc {Y : Type uY}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (i : A → B) (φ : A → X) (f : B → Y) (g : X → Y)
    (h : ∀ a, f (i a) = g (φ a)) (hf : Continuous f) (hg : Continuous g) :
    Continuous (adjunctionDesc i φ f g h) :=
  continuous_adjunction_lift i φ _ (Continuous.sumElim hf hg)

private def adjunctionInnerSwap (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) :
    AdjunctionSpace i φ → AdjunctionSpace i (adjunctionLower (i := j) ψ ∘ φ) :=
  adjunctionDesc i φ
    (adjunctionCell i (adjunctionLower (i := j) ψ ∘ φ))
    (adjunctionLower (i := i) (adjunctionLower (i := j) ψ ∘ φ) ∘
      adjunctionLower (i := j) ψ)
    (fun a => adjunction_coherence i (adjunctionLower (i := j) ψ ∘ φ) a)

private def adjunctionSwap (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) :
    AdjunctionSpace j (adjunctionLower (i := i) φ ∘ ψ) →
      AdjunctionSpace i (adjunctionLower (i := j) ψ ∘ φ) :=
  adjunctionDesc j (adjunctionLower (i := i) φ ∘ ψ)
    (adjunctionLower (i := i) (adjunctionLower (i := j) ψ ∘ φ) ∘ adjunctionCell j ψ)
    (adjunctionInnerSwap i φ j ψ)
    (fun a => congrArg (adjunctionLower (i := i) (adjunctionLower (i := j) ψ ∘ φ))
      (adjunction_coherence j ψ a))

private theorem adjunctionSwap_leftInverse
    (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) :
    LeftInverse (adjunctionSwap j ψ i φ) (adjunctionSwap i φ j ψ) := by
  intro q
  induction q using Quot.inductionOn with
  | h p =>
    cases p with
    | inl d => rfl
    | inr z =>
      induction z using Quot.inductionOn with
      | h p => cases p <;> rfl

variable [TopologicalSpace B] [TopologicalSpace D] [TopologicalSpace X]

private theorem continuous_adjunctionInnerSwap
    (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) :
    Continuous (adjunctionInnerSwap i φ j ψ) :=
  continuous_adjunctionDesc _ _ _ _ _ (continuous_adjunctionCell _ _)
    ((continuous_adjunctionLower _ _).comp (continuous_adjunctionLower _ _))

private theorem continuous_adjunctionSwap
    (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) :
    Continuous (adjunctionSwap i φ j ψ) :=
  continuous_adjunctionDesc _ _ _ _ _
    ((continuous_adjunctionLower _ _).comp (continuous_adjunctionCell _ _))
    (continuous_adjunctionInnerSwap i φ j ψ)

def adjunctionAttachmentsHomeomorphComm
    (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) :
    AdjunctionSpace j (adjunctionLower (i := i) φ ∘ ψ) ≃ₜ
      AdjunctionSpace i (adjunctionLower (i := j) ψ ∘ φ) where
  toFun := adjunctionSwap i φ j ψ
  invFun := adjunctionSwap j ψ i φ
  left_inv := adjunctionSwap_leftInverse i φ j ψ
  right_inv := adjunctionSwap_leftInverse j ψ i φ
  continuous_toFun := continuous_adjunctionSwap i φ j ψ
  continuous_invFun := continuous_adjunctionSwap j ψ i φ

@[simp] theorem adjunctionAttachmentsHomeomorphComm_cell
    (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) (d : D) :
    adjunctionAttachmentsHomeomorphComm i φ j ψ
        (adjunctionCell j (adjunctionLower (i := i) φ ∘ ψ) d) =
      adjunctionLower (i := i) (adjunctionLower (i := j) ψ ∘ φ) (adjunctionCell j ψ d) := rfl

@[simp] theorem adjunctionAttachmentsHomeomorphComm_lower_cell
    (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) (b : B) :
    adjunctionAttachmentsHomeomorphComm i φ j ψ
        (adjunctionLower (i := j) (adjunctionLower (i := i) φ ∘ ψ) (adjunctionCell i φ b)) =
      adjunctionCell i (adjunctionLower (i := j) ψ ∘ φ) b := rfl

@[simp] theorem adjunctionAttachmentsHomeomorphComm_lower_lower
    (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) (x : X) :
    adjunctionAttachmentsHomeomorphComm i φ j ψ
        (adjunctionLower (i := j) (adjunctionLower (i := i) φ ∘ ψ)
          (adjunctionLower (i := i) φ x)) =
      adjunctionLower (i := i) (adjunctionLower (i := j) ψ ∘ φ)
        (adjunctionLower (i := j) ψ x) := rfl

@[simp] theorem adjunctionAttachmentsHomeomorphComm_symm
    (i : A → B) (φ : A → X) (j : C → D) (ψ : C → X) :
    (adjunctionAttachmentsHomeomorphComm i φ j ψ).symm =
      adjunctionAttachmentsHomeomorphComm j ψ i φ := rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Attachment/Commutation.lean ======

-- ====== begin DifferentialGeometry/Topology/Attachment/Restriction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function

namespace DifferentialGeometry.Topology

universe uA uB uX

variable {A : Type uA} {B : Type uB} {X : Type uX}

private def adjunctionRestrictionMap (i : A → B) (φ : A → X)
    (T : Set X) (hφT : ∀ a, φ a ∈ T) :
    AdjunctionSpace i (fun a => (⟨φ a, hφT a⟩ : T)) → AdjunctionSpace i φ :=
  Quot.lift (Sum.elim (adjunctionCell i φ) (fun x : T => adjunctionLower (i := i) φ x.val)) (by
    rintro _ _ ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adjunction_coherence i φ a
    · exact (adjunction_coherence i φ a).symm)

private theorem adjunctionRestrictionMap_not_mem
    (i : A → B) (φ : A → X) (hi : Injective i)
    (T : Set X) (hφT : ∀ a, φ a ∈ T)
    (q : AdjunctionSpace i (fun a => (⟨φ a, hφT a⟩ : T))) :
    adjunctionRestrictionMap i φ T hφT q ∉ adjunctionLower (i := i) φ '' Tᶜ := by
  induction q using Quot.inductionOn with
  | h p =>
    cases p with
    | inl b =>
      rintro ⟨x, hx, he⟩
      obtain ⟨a, _, ha⟩ :=
        (Manifold.Attachment.adjunctionCell_eq_lower_iff i φ hi b x).mp he.symm
      exact hx (ha ▸ hφT a)
    | inr x =>
      rintro ⟨y, hy, he⟩
      have hyx := Manifold.Attachment.adjunctionLower_injective i φ hi he
      exact hy (hyx.symm ▸ x.property)

private theorem adjunctionRestrictionMap_injective
    (i : A → B) (φ : A → X) (hi : Injective i) (hφ : Injective φ)
    (T : Set X) (hφT : ∀ a, φ a ∈ T) :
    Injective (adjunctionRestrictionMap i φ T hφT) := by
  intro q r
  induction q using Quot.inductionOn with
  | h p =>
    induction r using Quot.inductionOn with
    | h s =>
      cases p with
      | inl b =>
        cases s with
        | inl b' =>
          intro h
          exact congrArg (adjunctionCell i (fun a => (⟨φ a, hφT a⟩ : T)))
            (Manifold.Attachment.adjunctionCell_injective i φ hφ h)
        | inr x =>
          intro h
          obtain ⟨a, ha, hx⟩ :=
            (Manifold.Attachment.adjunctionCell_eq_lower_iff i φ hi b x.val).mp h
          have he : (⟨φ a, hφT a⟩ : T) = x := Subtype.ext hx
          rw [← ha, ← he]
          exact adjunction_coherence i (fun a => (⟨φ a, hφT a⟩ : T)) a
      | inr x =>
        cases s with
        | inl b =>
          intro h
          obtain ⟨a, ha, hx⟩ :=
            (Manifold.Attachment.adjunctionCell_eq_lower_iff i φ hi b x.val).mp h.symm
          have he : (⟨φ a, hφT a⟩ : T) = x := Subtype.ext hx
          rw [← ha, ← he]
          exact (adjunction_coherence i (fun a => (⟨φ a, hφT a⟩ : T)) a).symm
        | inr y =>
          intro h
          exact congrArg (adjunctionLower (i := i) (fun a => (⟨φ a, hφT a⟩ : T)))
            (Subtype.ext (Manifold.Attachment.adjunctionLower_injective i φ hi h))

private def adjunctionRestrictionToSubtype
    (i : A → B) (φ : A → X) (hi : Injective i)
    (T : Set X) (hφT : ∀ a, φ a ∈ T) :
    AdjunctionSpace i (fun a => (⟨φ a, hφT a⟩ : T)) →
      {q : AdjunctionSpace i φ // q ∉ adjunctionLower (i := i) φ '' Tᶜ} :=
  fun q => ⟨adjunctionRestrictionMap i φ T hφT q,
    adjunctionRestrictionMap_not_mem i φ hi T hφT q⟩

private theorem adjunctionRestrictionToSubtype_surjective
    (i : A → B) (φ : A → X) (hi : Injective i)
    (T : Set X) (hφT : ∀ a, φ a ∈ T) :
    Surjective (adjunctionRestrictionToSubtype i φ hi T hφT) := by
  intro q
  obtain ⟨p, hp⟩ := Quot.exists_rep q.val
  cases p with
  | inl b =>
    refine ⟨adjunctionCell i (fun a => (⟨φ a, hφT a⟩ : T)) b, ?_⟩
    exact Subtype.ext hp
  | inr x =>
    have hx : x ∈ T := by
      by_contra h
      exact q.property ⟨x, h, hp⟩
    refine ⟨adjunctionLower (i := i) (fun a => (⟨φ a, hφT a⟩ : T)) ⟨x, hx⟩, ?_⟩
    exact Subtype.ext hp

variable [TopologicalSpace B] [TopologicalSpace X]

private theorem continuous_adjunctionRestrictionToSubtype
    (i : A → B) (φ : A → X) (hi : Injective i)
    (T : Set X) (hφT : ∀ a, φ a ∈ T) :
    Continuous (adjunctionRestrictionToSubtype i φ hi T hφT) := by
  apply Continuous.subtype_mk
  exact continuous_adjunction_lift i (fun a => (⟨φ a, hφT a⟩ : T)) _
    (Continuous.sumElim (continuous_adjunctionCell i φ)
      ((continuous_adjunctionLower i φ).comp continuous_subtype_val))

variable [TopologicalSpace A] [CompactSpace A] [CompactSpace B] [CompactSpace X]
  [T2Space B] [T2Space X]

def adjunctionClosedRestrictionHomeomorph
    (i : A → B) (φ : A → X) (hi : Injective i) (hφ : Injective φ)
    (hci : Continuous i) (hcφ : Continuous φ)
    (T : Set X) (hT : IsClosed T) (hφT : ∀ a, φ a ∈ T) :
    AdjunctionSpace i (fun a => (⟨φ a, hφT a⟩ : T)) ≃ₜ
      {q : AdjunctionSpace i φ // q ∉ adjunctionLower (i := i) φ '' Tᶜ} := by
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  let _ : T2Space (AdjunctionSpace i φ) :=
    Manifold.Attachment.adjunction_t2Space i φ hi hφ hci hcφ
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (adjunctionRestrictionToSubtype i φ hi T hφT)
      ⟨fun q r h => adjunctionRestrictionMap_injective i φ hi hφ T hφT
        (congrArg Subtype.val h), adjunctionRestrictionToSubtype_surjective i φ hi T hφT⟩)
    (continuous_adjunctionRestrictionToSubtype i φ hi T hφT)

@[simp] theorem adjunctionClosedRestrictionHomeomorph_cell
    (i : A → B) (φ : A → X) (hi : Injective i) (hφ : Injective φ)
    (hci : Continuous i) (hcφ : Continuous φ)
    (T : Set X) (hT : IsClosed T) (hφT : ∀ a, φ a ∈ T) (b : B) :
    (adjunctionClosedRestrictionHomeomorph i φ hi hφ hci hcφ T hT hφT
      (adjunctionCell i (fun a => (⟨φ a, hφT a⟩ : T)) b)).val = adjunctionCell i φ b := rfl

@[simp] theorem adjunctionClosedRestrictionHomeomorph_lower
    (i : A → B) (φ : A → X) (hi : Injective i) (hφ : Injective φ)
    (hci : Continuous i) (hcφ : Continuous φ)
    (T : Set X) (hT : IsClosed T) (hφT : ∀ a, φ a ∈ T) (x : T) :
    (adjunctionClosedRestrictionHomeomorph i φ hi hφ hci hcφ T hT hφT
      (adjunctionLower (i := i) (fun a => (⟨φ a, hφT a⟩ : T)) x)).val =
      adjunctionLower (i := i) φ x.val := rfl

@[simp] theorem adjunctionClosedRestrictionHomeomorph_symm_cell
    (i : A → B) (φ : A → X) (hi : Injective i) (hφ : Injective φ)
    (hci : Continuous i) (hcφ : Continuous φ)
    (T : Set X) (hT : IsClosed T) (hφT : ∀ a, φ a ∈ T) (b : B)
    (hb : adjunctionCell i φ b ∉ adjunctionLower (i := i) φ '' Tᶜ) :
    (adjunctionClosedRestrictionHomeomorph i φ hi hφ hci hcφ T hT hφT).symm
        ⟨adjunctionCell i φ b, hb⟩ =
      adjunctionCell i (fun a => (⟨φ a, hφT a⟩ : T)) b := by
  apply (adjunctionClosedRestrictionHomeomorph i φ hi hφ hci hcφ T hT hφT).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext rfl

@[simp] theorem adjunctionClosedRestrictionHomeomorph_symm_lower
    (i : A → B) (φ : A → X) (hi : Injective i) (hφ : Injective φ)
    (hci : Continuous i) (hcφ : Continuous φ)
    (T : Set X) (hT : IsClosed T) (hφT : ∀ a, φ a ∈ T) (x : T)
    (hx : adjunctionLower (i := i) φ x.val ∉ adjunctionLower (i := i) φ '' Tᶜ) :
    (adjunctionClosedRestrictionHomeomorph i φ hi hφ hci hcφ T hT hφT).symm
        ⟨adjunctionLower (i := i) φ x.val, hx⟩ =
      adjunctionLower (i := i) (fun a => (⟨φ a, hφT a⟩ : T)) x := by
  apply (adjunctionClosedRestrictionHomeomorph i φ hi hφ hci hcφ T hT hφT).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Attachment/Restriction.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/PuncturedBall.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SelfAttachment

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M] [CompactSpace M]
  (e c d : BallChart 3 (𝓡 3) M)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (a : S2 ≃ₜ S2)

def tripleAttachingMap : Bool × S2 → e.TriplePunctured c d
  | (false, z) => e.tripleBoundarySecond c d hec hcd z
  | (true, z) => e.tripleBoundaryThird c d hed hcd (a z)

omit [T2Space M] [CompactSpace M] in
include hec hed in
private theorem attaching_mem_pairRestriction (q : Bool × S2) :
    attachingMap c d hcd a q ∈ e.pairRestriction c d := by
  rcases q with ⟨b, z⟩
  cases b
  · exact c.chart_sphere_not_mem_other_ball e hec.symm z
  · exact d.chart_sphere_not_mem_other_ball e hed.symm (a z)

variable [ChartedSpace E3 (Quotient c d hcd a)]
  (e' : BallChart 3 (𝓡 3) (Quotient c d hcd a))
  (he' : ∀ x ∈ Metric.closedBall (0 : E3) 2,
    ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
      e'.chart x = coreInclusion c d hcd a ⟨e.chart x, hx⟩)

omit [T2Space M] [CompactSpace M] in
include he' in
private theorem retained_ball_hole :
    adjunctionLower (i := boundaryInclusion) (attachingMap c d hcd a) '' (e.pairRestriction c d)ᶜ =
      e'.chart '' Metric.ball 0 1 := by
  rw [retained_ball_eq_coreInclusion_image c d hcd a e e' he']
  congr 1
  ext x
  simp only [BallChart.pairRestriction, mem_compl_iff, mem_ofPred_eq, not_not]

def puncturedBallHomeomorph :
    AdjunctionSpace boundaryInclusion (tripleAttachingMap e c d hec hed hcd a) ≃ₜ e'.Punctured := by
  let T := e.pairRestriction c d
  let φ := attachingMap c d hcd a
  let hT : IsClosed T := e.isClosed_pairRestriction c d
  let hφT : ∀ q, φ q ∈ T := attaching_mem_pairRestriction e c d hec hed hcd a
  let H := adjunctionClosedRestrictionHomeomorph boundaryInclusion φ boundaryInclusion_injective
    (attachingMap_injective c d hcd a) continuous_boundaryInclusion (continuous_attachingMap c d hcd a)
    T hT hφT
  let E := adjunctionSpaceHomeomorphOfHomeomorph boundaryInclusion (fun q => (⟨φ q, hφT q⟩ : T))
    boundaryInclusion (tripleAttachingMap e c d hec hed hcd a)
    (Homeomorph.refl _) (Homeomorph.refl _) (e.pairRestrictionHomeomorph c d)
    (fun _ => rfl) (by rintro ⟨b, z⟩; cases b <;> rfl)
  let C : {q : Quotient c d hcd a // q ∉ adjunctionLower (i := boundaryInclusion) φ '' Tᶜ} ≃ₜ e'.Punctured :=
    Homeomorph.setCongr
      (s := {q : Quotient c d hcd a | q ∉ adjunctionLower (i := boundaryInclusion) φ '' Tᶜ})
      (t := {x : Quotient c d hcd a | x ∉ e'.chart '' Metric.ball 0 1})
      (by rw [retained_ball_hole e c d hcd a e' he'])
  exact (E.symm.trans H).trans C

theorem puncturedBallHomeomorph_cell (p : Band (n := 3)) :
    (puncturedBallHomeomorph e c d hec hed hcd a e' he'
      (adjunctionCell boundaryInclusion (tripleAttachingMap e c d hec hed hcd a) p)).val =
        bandInclusion c d hcd a p := rfl

theorem puncturedBallHomeomorph_lower (x : e.TriplePunctured c d) :
    (puncturedBallHomeomorph e c d hec hed hcd a e' he'
      (adjunctionLower (i := boundaryInclusion) (tripleAttachingMap e c d hec hed hcd a) x)).val =
        coreInclusion c d hcd a (e.tripleToPair c d x) := rfl

end DifferentialGeometry.Topology.SelfAttachment
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/PuncturedBall.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/PuncturedPair.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u v
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {M : ConnectedClosedOrientedManifold.{u} 3} {N : ConnectedClosedOrientedManifold.{v} 3}
  (m : OrientedBallChart M.toClosedOrientedManifold) (e c d : OrientedBallChart N.toClosedOrientedManifold)
  (a : BoundaryAttachment)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (c' d' : OrientedBallChart (smoothConnectedSum M N m e a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (hc' : ∀ x ∈ Metric.closedBall (0 : E3) 2, ∃ hx,
    c'.chart x = inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨c.chart x, hx⟩)
  (hd' : ∀ x ∈ Metric.closedBall (0 : E3) 2, ∃ hx,
    d'.chart x = inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨d.chart x, hx⟩)

include hec hed in
private theorem boundary_mem_firstRestriction (z : S2) :
    e.boundaryMap (a.val z) ∈ e.toBallChart.firstRestriction c.toBallChart d.toBallChart := by
  rintro (h | h)
  · exact e.toBallChart.chart_sphere_not_mem_other_ball c.toBallChart hec (a.val z) h
  · exact e.toBallChart.chart_sphere_not_mem_other_ball d.toBallChart hed (a.val z) h

include hc' hd' in
private theorem retained_pair_holes :
    adjunctionLower (i := m.toBallChart.boundaryMap) (e.toBallChart.boundaryMap ∘ a.val.toHomeomorph) ''
      (e.toBallChart.firstRestriction c.toBallChart d.toBallChart)ᶜ =
        c'.chart '' Metric.ball 0 1 ∪ d'.chart '' Metric.ball 0 1 := by
  rw [chart_image_ball_eq_inr_image m e a c c' hc', chart_image_ball_eq_inr_image m e a d d' hd']
  erw [← Set.image_union]
  congr 1
  ext x
  simp only [BallChart.firstRestriction, mem_compl_iff, mem_ofPred_eq, not_not, mem_union]

def puncturedPairHomeomorph :
    AdjunctionSpace m.toBallChart.boundaryMap
      (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) ≃ₜ
        c'.toBallChart.DoublePunctured d'.toBallChart := by
  let T := e.toBallChart.firstRestriction c.toBallChart d.toBallChart
  let φ := e.toBallChart.boundaryMap ∘ a.val.toHomeomorph
  let hT : IsClosed T := e.toBallChart.isClosed_firstRestriction c.toBallChart d.toBallChart
  let hφT : ∀ z, φ z ∈ T := boundary_mem_firstRestriction e c d a hec hed
  let H := adjunctionClosedRestrictionHomeomorph m.toBallChart.boundaryMap φ
    m.toBallChart.boundaryMap_injective (e.toBallChart.boundaryMap_injective.comp a.val.injective)
    m.toBallChart.continuous_boundaryMap (e.toBallChart.continuous_boundaryMap.comp a.val.continuous) T hT hφT
  let E := adjunctionSpaceHomeomorphOfHomeomorph
    m.toBallChart.boundaryMap (fun z => (⟨φ z, hφT z⟩ : T))
    m.toBallChart.boundaryMap
    (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
    (Homeomorph.refl _) (Homeomorph.refl _)
    (e.toBallChart.firstRestrictionHomeomorph c.toBallChart d.toBallChart)
    (fun _ => rfl) (fun _ => rfl)
  let C : {q : ConnectedSumQuotient m.toBallChart e.toBallChart a.val.toHomeomorph //
      q ∉ adjunctionLower (i := m.toBallChart.boundaryMap) φ '' Tᶜ} ≃ₜ
      c'.toBallChart.DoublePunctured d'.toBallChart := Homeomorph.setCongr
      (s := {q : ConnectedSumQuotient m.toBallChart e.toBallChart a.val.toHomeomorph |
        q ∉ adjunctionLower (i := m.toBallChart.boundaryMap) φ '' Tᶜ}) (by
    rw [retained_pair_holes m e c d a c' d' hc' hd']
    rfl)
  exact (E.symm.trans H).trans C

theorem puncturedPairHomeomorph_cell (x : m.Punctured) :
    (puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionCell m.toBallChart.boundaryMap
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) x)).val =
      inl m.toBallChart e.toBallChart a.val.toHomeomorph x := rfl

theorem puncturedPairHomeomorph_lower (x : e.toBallChart.TriplePunctured c.toBallChart d.toBallChart) :
    (puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) x)).val =
      inr m.toBallChart e.toBallChart a.val.toHomeomorph (e.toBallChart.tripleToFirst c.toBallChart d.toBallChart x) := rfl

end DifferentialGeometry.Topology.ConnectedSumQuotient
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/PuncturedPair.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/ConnectedSumCommutation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {M : ConnectedClosedOrientedManifold.{u} 3} {N : ConnectedClosedOrientedManifold.{v} 3}
  (m : OrientedBallChart M.toClosedOrientedManifold) (e c d : OrientedBallChart N.toClosedOrientedManifold)
  (a : BoundaryAttachment)
  (hec : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
  (hed : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (c' d' : OrientedBallChart (smoothConnectedSum M N m e a).toConnectedClosedOrientedManifold.toClosedOrientedManifold)
  (hc' : ∀ x ∈ Metric.closedBall (0 : E3) 2, ∃ hx,
    c'.chart x = ConnectedSumQuotient.inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨c.chart x, hx⟩)
  (hd' : ∀ x ∈ Metric.closedBall (0 : E3) 2, ∃ hx,
    d'.chart x = ConnectedSumQuotient.inr m.toBallChart e.toBallChart a.val.toHomeomorph ⟨d.chart x, hx⟩)
  (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2))
  (b : S2 ≃ₜ S2)
  [ChartedSpace E3 (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd b)]
  (e' : BallChart 3 (𝓡 3) (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd b))
  (he' : ∀ x ∈ Metric.closedBall (0 : E3) 2,
    ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
      e'.chart x = SelfAttachment.coreInclusion c.toBallChart d.toBallChart hcd b ⟨e.chart x, hx⟩)

private def selfAttachmentFlatSourceHomeomorph :
    AdjunctionSpace SelfAttachment.boundaryInclusion
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) ∘
          SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b) ≃ₜ
      SelfAttachment.Quotient c'.toBallChart d'.toBallChart hcd' b := by
  let H := ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
  apply adjunctionSpaceHomeomorphOfHomeomorph SelfAttachment.boundaryInclusion _
    SelfAttachment.boundaryInclusion (SelfAttachment.attachingMap c'.toBallChart d'.toBallChart hcd' b)
    (Homeomorph.refl _) (Homeomorph.refl _) H (fun _ => rfl)
  rintro ⟨q, z⟩
  apply Subtype.ext
  cases q
  · change (H (adjunctionLower _ (e.toBallChart.tripleBoundarySecond c.toBallChart d.toBallChart hec hcd z))).val = c'.chart z
    rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower]
    obtain ⟨hz, heq⟩ := hc' z (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp z.property]; norm_num)
    exact heq.symm
  · change (H (adjunctionLower _ (e.toBallChart.tripleBoundaryThird c.toBallChart d.toBallChart hed hcd (b z)))).val = d'.chart (b z)
    rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower]
    obtain ⟨hz, heq⟩ := hd' (b z) (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp (b z).property]; norm_num)
    exact heq.symm

private def selfAttachmentFlatTargetHomeomorph :
    AdjunctionSpace m.toBallChart.boundaryMap
      (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b) ∘
          (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)) ≃ₜ
      ConnectedSumQuotient m.toBallChart e' a.val.toHomeomorph := by
  let H := SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart
    hec hed hcd b e' he'
  apply adjunctionSpaceHomeomorphOfHomeomorph m.toBallChart.boundaryMap _ m.toBallChart.boundaryMap
    (e'.boundaryMap ∘ a.val.toHomeomorph) (Homeomorph.refl _) (Homeomorph.refl _) H (fun _ => rfl)
  intro z
  apply Subtype.ext
  rw [Homeomorph.refl_apply]
  change (H (adjunctionLower _ (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed (a.val z)))).val = e'.chart (a.val z)
  rw [SelfAttachment.puncturedBallHomeomorph_lower]
  obtain ⟨hz, heq⟩ := he' (a.val z) (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp (a.val z).property]; norm_num)
  exact heq.symm

def selfAttachmentConnectedSumHomeomorph :
    SelfAttachment.Quotient c'.toBallChart d'.toBallChart hcd' b ≃ₜ
      ConnectedSumQuotient m.toBallChart e' a.val.toHomeomorph :=
  (selfAttachmentFlatSourceHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b).symm.trans
    ((adjunctionAttachmentsHomeomorphComm m.toBallChart.boundaryMap
      (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
      SelfAttachment.boundaryInclusion
      (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)).trans
        (selfAttachmentFlatTargetHomeomorph m e c d a hec hed hcd b e' he'))


theorem selfAttachmentConnectedSumHomeomorph_band (p : SelfAttachment.Band (n := 3)) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.bandInclusion c'.toBallChart d'.toBallChart hcd' b p) =
      ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph
        (SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart
          hec hed hcd b e' he'
          (adjunctionCell SelfAttachment.boundaryInclusion
            (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b) p)) := rfl

theorem selfAttachmentConnectedSumHomeomorph_first (p : m.Punctured) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
        (ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
          (adjunctionCell m.toBallChart.boundaryMap
            (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) p))) =
      ConnectedSumQuotient.inl m.toBallChart e' a.val.toHomeomorph p := by
  let φ := e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph
  let ψ := SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b
  let H := selfAttachmentFlatSourceHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b
  have heq : SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
      (ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
        (adjunctionCell m.toBallChart.boundaryMap φ p)) =
      H (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (adjunctionLower (i := m.toBallChart.boundaryMap) φ ∘ ψ)
        (adjunctionCell m.toBallChart.boundaryMap φ p)) := rfl
  rw [heq]
  change (selfAttachmentFlatTargetHomeomorph m e c d a hec hed hcd b e' he')
    ((adjunctionAttachmentsHomeomorphComm m.toBallChart.boundaryMap φ SelfAttachment.boundaryInclusion ψ)
      (H.symm (H _))) = _
  rw [Homeomorph.symm_apply_apply, adjunctionAttachmentsHomeomorphComm_lower_cell]
  rfl

theorem selfAttachmentConnectedSumHomeomorph_commonCore
    (x : e.toBallChart.TriplePunctured c.toBallChart d.toBallChart) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
        (ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
          (adjunctionLower (i := m.toBallChart.boundaryMap)
            (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph) x))) =
      ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph
        (SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart
          hec hed hcd b e' he'
          (adjunctionLower (i := SelfAttachment.boundaryInclusion)
            (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b) x)) := by
  let φ := e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph
  let ψ := SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b
  let H := selfAttachmentFlatSourceHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b
  have heq : SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
      (ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
        (adjunctionLower (i := m.toBallChart.boundaryMap) φ x)) =
      H (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (adjunctionLower (i := m.toBallChart.boundaryMap) φ ∘ ψ)
        (adjunctionLower (i := m.toBallChart.boundaryMap) φ x)) := rfl
  rw [heq]
  change (selfAttachmentFlatTargetHomeomorph m e c d a hec hed hcd b e' he')
    ((adjunctionAttachmentsHomeomorphComm m.toBallChart.boundaryMap φ SelfAttachment.boundaryInclusion ψ)
      (H.symm (H _))) = _
  rw [Homeomorph.symm_apply_apply, adjunctionAttachmentsHomeomorphComm_lower_lower]
  rfl


def connectedSumCoreCollar (p : ConnectedSumQuotient.CollarDomain) : c'.toBallChart.DoublePunctured d'.toBallChart :=
  if ht : 0 ≤ p.2.val then
    ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionCell m.toBallChart.boundaryMap
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
        (m.toBallChart.radialMap p.1 (1 + p.2.val) (by constructor <;> linarith [p.2.property.2])))
  else
    ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
        (e.toBallChart.tripleRadialFirst c.toBallChart d.toBallChart hec hed (a.val p.1)
          (1 - p.2.val) (by constructor <;> linarith [p.2.property.1])))

theorem connectedSumCoreCollar_val (p : ConnectedSumQuotient.CollarDomain) :
    (connectedSumCoreCollar m e c d a hec hed c' d' hc' hd' p).val =
      ConnectedSumQuotient.collarMap m.toBallChart e.toBallChart a.val p := by
  unfold connectedSumCoreCollar
  split_ifs with ht
  · rw [ConnectedSumQuotient.puncturedPairHomeomorph_cell,
      ConnectedSumQuotient.collarMap_of_nonneg m.toBallChart e.toBallChart a.val p ht]
  · rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower,
      ConnectedSumQuotient.collarMap_of_neg m.toBallChart e.toBallChart a.val p (not_le.mp ht)]
    rfl

theorem selfAttachmentConnectedSumHomeomorph_outerCollar (p : ConnectedSumQuotient.CollarDomain) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.coreInclusion c'.toBallChart d'.toBallChart hcd' b
        (connectedSumCoreCollar m e c d a hec hed c' d' hc' hd' p)) =
      ConnectedSumQuotient.collarMap m.toBallChart e' a.val p := by
  unfold connectedSumCoreCollar
  split_ifs with ht
  · rw [selfAttachmentConnectedSumHomeomorph_first,
      ConnectedSumQuotient.collarMap_of_nonneg m.toBallChart e' a.val p ht]
  · rw [selfAttachmentConnectedSumHomeomorph_commonCore,
      ConnectedSumQuotient.collarMap_of_neg m.toBallChart e' a.val p (not_le.mp ht)]
    apply congrArg (ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph)
    apply Subtype.ext
    rw [SelfAttachment.puncturedBallHomeomorph_lower]
    obtain ⟨hx, hmap⟩ := he' ((1 - p.2.val) • (a.val p.1).val) (by
      rw [Metric.mem_closedBall, dist_zero_right,
        BallChart.norm_radial (a.val p.1) (by linarith)]
      linarith [p.2.property.1])
    exact hmap.symm


private def tripleRadialSecond (z : S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    e.toBallChart.TriplePunctured c.toBallChart d.toBallChart :=
  ⟨(c.toBallChart.firstRadialMap d.toBallChart hcd z r hr).val,
    fun h => (c.toBallChart.firstRadialMap e.toBallChart hec.symm z r hr).property (Or.inr h),
    (c.toBallChart.radialMap z r hr).property,
    fun h => (c.toBallChart.firstRadialMap d.toBallChart hcd z r hr).property (Or.inr h)⟩

private def tripleRadialThird (z : S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    e.toBallChart.TriplePunctured c.toBallChart d.toBallChart :=
  ⟨(c.toBallChart.secondRadialMap d.toBallChart hcd z r hr).val,
    fun h => (d.toBallChart.firstRadialMap e.toBallChart hed.symm z r hr).property (Or.inr h),
    fun h => (d.toBallChart.firstRadialMap c.toBallChart hcd.symm z r hr).property (Or.inr h),
    (d.toBallChart.radialMap z r hr).property⟩

private theorem puncturedPairHomeomorph_radialSecond (z : S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
        (tripleRadialSecond e c d hec hcd z r hr)) =
      c'.toBallChart.firstRadialMap d'.toBallChart hcd' z r hr := by
  apply Subtype.ext
  rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower]
  obtain ⟨hz, hmap⟩ := hc' (r • z.val) (by
    rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2)
  exact hmap.symm

private theorem puncturedPairHomeomorph_radialThird (z : S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    ConnectedSumQuotient.puncturedPairHomeomorph m e c d a hec hed c' d' hc' hd'
      (adjunctionLower (i := m.toBallChart.boundaryMap)
        (e.toBallChart.tripleBoundaryFirst c.toBallChart d.toBallChart hec hed ∘ a.val.toHomeomorph)
        (tripleRadialThird e c d hed hcd z r hr)) =
      c'.toBallChart.secondRadialMap d'.toBallChart hcd' z r hr := by
  apply Subtype.ext
  rw [ConnectedSumQuotient.puncturedPairHomeomorph_lower]
  obtain ⟨hz, hmap⟩ := hd' (r • z.val) (by
    rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2)
  exact hmap.symm

def innerLowerCollarPunctured (p : SelfAttachment.CollarDomain) : e'.Punctured :=
  if ht : p.2.val ≤ 0 then
    SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart hec hed hcd b e' he'
      (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)
        (tripleRadialSecond e c d hec hcd p.1 (1 - p.2.val) (by constructor <;> linarith [p.2.property.1])))
  else
    SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart hec hed hcd b e' he'
      (adjunctionCell SelfAttachment.boundaryInclusion
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)
        (p.1, ⟨p.2.val, (not_le.mp ht).le, by linarith [p.2.property.2]⟩))

theorem innerLowerCollarPunctured_val (p : SelfAttachment.CollarDomain) :
    (innerLowerCollarPunctured e c d hec hed hcd b e' he' p).val =
      SelfAttachment.lowerCollar c.toBallChart d.toBallChart hcd b p := by
  unfold innerLowerCollarPunctured
  split_ifs with ht
  · rw [SelfAttachment.puncturedBallHomeomorph_lower,
      SelfAttachment.lowerCollar_of_nonpos c.toBallChart d.toBallChart hcd b p ht]
    rfl
  · rw [SelfAttachment.puncturedBallHomeomorph_cell,
      SelfAttachment.lowerCollar_of_pos c.toBallChart d.toBallChart hcd b p (not_le.mp ht)]

theorem selfAttachmentConnectedSumHomeomorph_lowerCollar (p : SelfAttachment.CollarDomain) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.lowerCollar c'.toBallChart d'.toBallChart hcd' b p) =
      ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph
        (innerLowerCollarPunctured e c d hec hed hcd b e' he' p) := by
  by_cases ht : p.2.val ≤ 0
  · rw [SelfAttachment.lowerCollar_of_nonpos c'.toBallChart d'.toBallChart hcd' b p ht]
    erw [← puncturedPairHomeomorph_radialSecond m e c d a hec hed hcd c' d' hc' hd' hcd']
    rw [selfAttachmentConnectedSumHomeomorph_commonCore]
    rw [innerLowerCollarPunctured, dite_eq_left ht]
  · rw [SelfAttachment.lowerCollar_of_pos c'.toBallChart d'.toBallChart hcd' b p (not_le.mp ht),
      selfAttachmentConnectedSumHomeomorph_band, innerLowerCollarPunctured, dite_eq_right ht]


def innerUpperCollarPunctured (p : SelfAttachment.CollarDomain) : e'.Punctured :=
  if ht : 0 ≤ p.2.val then
    SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart hec hed hcd b e' he'
      (adjunctionLower (i := SelfAttachment.boundaryInclusion)
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)
        (tripleRadialThird e c d hed hcd (b p.1) (1 + p.2.val) (by constructor <;> linarith [p.2.property.2])))
  else
    SelfAttachment.puncturedBallHomeomorph e.toBallChart c.toBallChart d.toBallChart hec hed hcd b e' he'
      (adjunctionCell SelfAttachment.boundaryInclusion
        (SelfAttachment.tripleAttachingMap e.toBallChart c.toBallChart d.toBallChart hec hed hcd b)
        (p.1, ⟨1 + p.2.val, by constructor <;> linarith [p.2.property.1]⟩))

theorem innerUpperCollarPunctured_val (p : SelfAttachment.CollarDomain) :
    (innerUpperCollarPunctured e c d hec hed hcd b e' he' p).val =
      SelfAttachment.upperCollar c.toBallChart d.toBallChart hcd b p := by
  unfold innerUpperCollarPunctured
  split_ifs with ht
  · rw [SelfAttachment.puncturedBallHomeomorph_lower,
      SelfAttachment.upperCollar_of_nonneg c.toBallChart d.toBallChart hcd b p ht]
    rfl
  · rw [SelfAttachment.puncturedBallHomeomorph_cell,
      SelfAttachment.upperCollar_of_neg c.toBallChart d.toBallChart hcd b p (not_le.mp ht)]

theorem selfAttachmentConnectedSumHomeomorph_upperCollar (p : SelfAttachment.CollarDomain) :
    selfAttachmentConnectedSumHomeomorph m e c d a hec hed hcd c' d' hc' hd' hcd' b e' he'
      (SelfAttachment.upperCollar c'.toBallChart d'.toBallChart hcd' b p) =
      ConnectedSumQuotient.inr m.toBallChart e' a.val.toHomeomorph
        (innerUpperCollarPunctured e c d hec hed hcd b e' he' p) := by
  by_cases ht : 0 ≤ p.2.val
  · rw [SelfAttachment.upperCollar_of_nonneg c'.toBallChart d'.toBallChart hcd' b p ht]
    erw [← puncturedPairHomeomorph_radialThird m e c d a hec hed hcd c' d' hc' hd' hcd']
    rw [selfAttachmentConnectedSumHomeomorph_commonCore]
    rw [innerUpperCollarPunctured, dite_eq_left ht]
  · rw [SelfAttachment.upperCollar_of_neg c'.toBallChart d'.toBallChart hcd' b p (not_le.mp ht),
      selfAttachmentConnectedSumHomeomorph_band, innerUpperCollarPunctured, dite_eq_right ht]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/ConnectedSumCommutation.lean ======
