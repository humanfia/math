-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/PuncturedQuotient.lean, DifferentialGeometry/Topology/ThreeManifold/PairedBallGluing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.ContinuousMap.Basic
import Submission.DG.Topology.ThreeManifold.ConnectedSum.FactorBallImage
import Submission.DG.Topology.Attachment.AdjunctionHomeomorph
import Submission.DG.Topology.Manifold.BallChartTransport
import Submission.DG.Topology.Homeomorph.Sigma

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/PuncturedQuotient.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ConnectedSumQuotient

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {N : ConnectedClosedOrientedManifold.{v} 3}
  (c : OrientedBallChart M.toClosedOrientedManifold)
  (d : OrientedBallChart N.toClosedOrientedManifold) (a : BoundaryAttachment)

private theorem exists_restricted_sum_quotientMap
    (A : Set M.Carrier) (B : Set N.Carrier)
    (hA : IsOpen A) (hB : IsOpen B)
    (U : Set (ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph))
    (hL : (inl c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹' U =
      {x : c.Punctured | x.val ∈ A})
    (hR : (inr c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹' U =
      {x : d.Punctured | x.val ∈ B}) :
    ∃ F : C(({x : c.Punctured | x.val ∉ A} ⊕ {x : d.Punctured | x.val ∉ B}), ↥(Uᶜ)),
      (∀ x, (F (Sum.inl x)).val = inl c.toBallChart d.toBallChart a.1.toHomeomorph x.val) ∧
      (∀ y, (F (Sum.inr y)).val = inr c.toBallChart d.toBallChart a.1.toHomeomorph y.val) ∧
      _root_.Topology.IsQuotientMap F := by
  let L := {x : c.Punctured | x.val ∉ A}
  let R := {x : d.Punctured | x.val ∉ B}
  have hlc : IsClosed L := (hA.preimage continuous_subtype_val).isClosed_compl
  have hrc : IsClosed R := (hB.preimage continuous_subtype_val).isClosed_compl
  let : CompactSpace L := isCompact_iff_compactSpace.mp hlc.isCompact
  let : CompactSpace R := isCompact_iff_compactSpace.mp hrc.isCompact
  have hl (x : L) : inl c.toBallChart d.toBallChart a.1.toHomeomorph x.val ∈ Uᶜ := by
    intro hx
    exact x.property ((Set.ext_iff.mp hL x.val).mp hx)
  have hr (y : R) : inr c.toBallChart d.toBallChart a.1.toHomeomorph y.val ∈ Uᶜ := by
    intro hy
    exact y.property ((Set.ext_iff.mp hR y.val).mp hy)
  let F : C(L ⊕ R, ↥(Uᶜ)) :=
    { toFun := Sum.elim
        (fun x => ⟨inl c.toBallChart d.toBallChart a.1.toHomeomorph x.val, hl x⟩)
        (fun y => ⟨inr c.toBallChart d.toBallChart a.1.toHomeomorph y.val, hr y⟩)
      continuous_toFun := Continuous.sumElim
        (((continuous_inl c.toBallChart d.toBallChart a.1.toHomeomorph).comp
          continuous_subtype_val).subtype_mk hl)
        (((continuous_inr c.toBallChart d.toBallChart a.1.toHomeomorph).comp
          continuous_subtype_val).subtype_mk hr) }
  have hsurj : Function.Surjective F := by
    intro z
    rcases jointly_surjective c.toBallChart d.toBallChart a.1.toHomeomorph z.val with
      ⟨x, hx⟩ | ⟨y, hy⟩
    · have hxA : x.val ∉ A := by
        intro hm
        exact z.property (hx ▸ (Set.ext_iff.mp hL x).mpr hm)
      exact ⟨Sum.inl ⟨x, hxA⟩, Subtype.ext hx⟩
    · have hyB : y.val ∉ B := by
        intro hm
        exact z.property (hy ▸ (Set.ext_iff.mp hR y).mpr hm)
      exact ⟨Sum.inr ⟨y, hyB⟩, Subtype.ext hy⟩
  exact ⟨F, fun _ => rfl, fun _ => rfl, F.continuous.isClosedMap.isQuotientMap F.continuous hsurj⟩

private theorem exists_orientedBallChart_sum_family_with_complement_quotient {ι κ : Type*}
    (e : ι → OrientedBallChart M.toClosedOrientedManifold)
    (f : κ → OrientedBallChart N.toClosedOrientedManifold)
    (hec : ∀ i x, x ∈ closedBall (0 : E3) 2 →
      (e i).chart x ∉ c.chart '' closedBall (0 : E3) 1)
    (hfd : ∀ i x, x ∈ closedBall (0 : E3) 2 →
      (f i).chart x ∉ d.chart '' closedBall (0 : E3) 1)
    (he : Pairwise fun i j => Disjoint ((e i).chart '' closedBall (0 : E3) 2)
      ((e j).chart '' closedBall (0 : E3) 2))
    (hf : Pairwise fun i j => Disjoint ((f i).chart '' closedBall (0 : E3) 2)
      ((f j).chart '' closedBall (0 : E3) 2)) :
    ∃ b : ι ⊕ κ → OrientedBallChart
        (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : E3) 2 →
        ∃ hx : (e i).chart x ∉ c.chart '' ball (0 : E3) 1,
          (b (Sum.inl i)).chart x = inl c.toBallChart d.toBallChart a.1.toHomeomorph
            ⟨(e i).chart x, hx⟩) ∧
      (∀ i x, x ∈ closedBall (0 : E3) 2 →
        ∃ hx : (f i).chart x ∉ d.chart '' ball (0 : E3) 1,
          (b (Sum.inr i)).chart x = inr c.toBallChart d.toBallChart a.1.toHomeomorph
            ⟨(f i).chart x, hx⟩) ∧
      (Pairwise fun i j => Disjoint ((b i).chart '' closedBall (0 : E3) 2)
        ((b j).chart '' closedBall (0 : E3) 2)) ∧
      (∀ (S : Set E3), S ⊆ closedBall (0 : E3) 2 →
        (inl c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹'
            (⋃ i, (b i).chart '' S) =
          {x : c.Punctured | x.val ∈ ⋃ i, (e i).chart '' S}) ∧
      (∀ (S : Set E3), S ⊆ closedBall (0 : E3) 2 →
        (inr c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹'
            (⋃ i, (b i).chart '' S) =
          {x : d.Punctured | x.val ∈ ⋃ i, (f i).chart '' S}) ∧
      ∃ F : C(({x : c.Punctured | x.val ∉ ⋃ i, (e i).chart '' ball (0 : E3) 1} ⊕
          {x : d.Punctured | x.val ∉ ⋃ i, (f i).chart '' ball (0 : E3) 1}),
          {x : ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph |
            x ∉ ⋃ i, (b i).chart '' ball (0 : E3) 1}),
        (∀ x, (F (Sum.inl x)).val = inl c.toBallChart d.toBallChart a.1.toHomeomorph x.val) ∧
        (∀ y, (F (Sum.inr y)).val = inr c.toBallChart d.toBallChart a.1.toHomeomorph y.val) ∧
        (∀ x y, F (Sum.inl x) = F (Sum.inl y) ↔ x = y) ∧
        (∀ x y, F (Sum.inr x) = F (Sum.inr y) ↔ x = y) ∧
        (∀ x y, F (Sum.inl x) = F (Sum.inr y) ↔
          ∃ z, c.boundaryMap z = x.val ∧ d.boundaryMap (a.1 z) = y.val) ∧
        _root_.Topology.IsQuotientMap F := by
  obtain ⟨b, hbL, hbR, hbdisj, hL, hR⟩ :=
    exists_orientedBallChart_sum_family_preimage c d a e f hec hfd he hf
  have hball : ball (0 : E3) 1 ⊆ closedBall (0 : E3) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  obtain ⟨F, hFL, hFR, hquot⟩ := exists_restricted_sum_quotientMap c d a
    (⋃ i, (e i).chart '' ball (0 : E3) 1) (⋃ i, (f i).chart '' ball (0 : E3) 1)
    (isOpen_iUnion fun i => (e i).toBallChart.isOpen_chart_image_ball)
    (isOpen_iUnion fun i => (f i).toBallChart.isOpen_chart_image_ball)
    (⋃ i, (b i).chart '' ball (0 : E3) 1) (hL _ hball) (hR _ hball)
  refine ⟨b, hbL, hbR, hbdisj, hL, hR, F, hFL, hFR, ?_, ?_, ?_, hquot⟩
  · intro x y
    constructor
    · intro h
      apply Subtype.ext
      apply inl_injective c.toBallChart d.toBallChart a.1.toHomeomorph
      exact (hFL x).symm.trans ((congrArg Subtype.val h).trans (hFL y))
    · rintro rfl
      rfl
  · intro x y
    constructor
    · intro h
      apply Subtype.ext
      apply inr_injective c.toBallChart d.toBallChart a.1.toHomeomorph
      exact (hFR x).symm.trans ((congrArg Subtype.val h).trans (hFR y))
    · rintro rfl
      rfl
  · intro x y
    constructor
    · intro h
      apply (inl_eq_inr_iff c.toBallChart d.toBallChart a.1.toHomeomorph x.val y.val).mp
      exact (hFL x).symm.trans ((congrArg Subtype.val h).trans (hFR y))
    · intro h
      apply Subtype.ext
      exact (hFL x).trans
        (((inl_eq_inr_iff c.toBallChart d.toBallChart a.1.toHomeomorph x.val y.val).mpr h).trans
          (hFR y).symm)

theorem exists_orientedBallChart_sum_family_complement_homeomorph {ι κ : Type*}
    (e : ι → OrientedBallChart M.toClosedOrientedManifold)
    (f : κ → OrientedBallChart N.toClosedOrientedManifold)
    (hec : ∀ i x, x ∈ closedBall (0 : E3) 2 →
      (e i).chart x ∉ c.chart '' closedBall (0 : E3) 1)
    (hfd : ∀ i x, x ∈ closedBall (0 : E3) 2 →
      (f i).chart x ∉ d.chart '' closedBall (0 : E3) 1)
    (he : Pairwise fun i j => Disjoint ((e i).chart '' closedBall (0 : E3) 2)
      ((e j).chart '' closedBall (0 : E3) 2))
    (hf : Pairwise fun i j => Disjoint ((f i).chart '' closedBall (0 : E3) 2)
      ((f j).chart '' closedBall (0 : E3) 2)) :
    ∃ b : ι ⊕ κ → OrientedBallChart
        (smoothConnectedSum M N c d a).toConnectedClosedOrientedManifold.toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : E3) 2 →
        ∃ hx : (e i).chart x ∉ c.chart '' ball (0 : E3) 1,
          (b (Sum.inl i)).chart x = inl c.toBallChart d.toBallChart a.1.toHomeomorph
            ⟨(e i).chart x, hx⟩) ∧
      (∀ i x, x ∈ closedBall (0 : E3) 2 →
        ∃ hx : (f i).chart x ∉ d.chart '' ball (0 : E3) 1,
          (b (Sum.inr i)).chart x = inr c.toBallChart d.toBallChart a.1.toHomeomorph
            ⟨(f i).chart x, hx⟩) ∧
      (Pairwise fun i j => Disjoint ((b i).chart '' closedBall (0 : E3) 2)
        ((b j).chart '' closedBall (0 : E3) 2)) ∧
      (∀ (S : Set E3), S ⊆ closedBall (0 : E3) 2 →
        (inl c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹'
            (⋃ i, (b i).chart '' S) =
          {x : c.Punctured | x.val ∈ ⋃ i, (e i).chart '' S}) ∧
      (∀ (S : Set E3), S ⊆ closedBall (0 : E3) 2 →
        (inr c.toBallChart d.toBallChart a.1.toHomeomorph) ⁻¹'
            (⋃ i, (b i).chart '' S) =
          {x : d.Punctured | x.val ∈ ⋃ i, (f i).chart '' S}) ∧
      ∃ (l : C(sphere (0 : E3) 1,
          {x : c.Punctured | x.val ∉ ⋃ i, (e i).chart '' ball (0 : E3) 1}))
        (r : C(sphere (0 : E3) 1,
          {x : d.Punctured | x.val ∉ ⋃ i, (f i).chart '' ball (0 : E3) 1})),
        (∀ z, (l z).val = c.boundaryMap z) ∧
        (∀ z, (r z).val = d.boundaryMap z) ∧
        ∃ H : AdjunctionSpace l (r ∘ a.1) ≃ₜ
            {x : ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph |
              x ∉ ⋃ i, (b i).chart '' ball (0 : E3) 1},
          (∀ x, (H (adjunctionCell l (r ∘ a.1) x)).val =
            inl c.toBallChart d.toBallChart a.1.toHomeomorph x.val) ∧
          (∀ y, (H (adjunctionLower (i := l) (r ∘ a.1) y)).val =
            inr c.toBallChart d.toBallChart a.1.toHomeomorph y.val) := by
  obtain ⟨b, hbL, hbR, hbdisj, hL, hR, F, hFL, hFR, hLL, hRR, hLR, hquot⟩ :=
    exists_orientedBallChart_sum_family_with_complement_quotient c d a e f hec hfd he hf
  let L := {x : c.Punctured | x.val ∉ ⋃ i, (e i).chart '' ball (0 : E3) 1}
  let R := {x : d.Punctured | x.val ∉ ⋃ i, (f i).chart '' ball (0 : E3) 1}
  have hball : ball (0 : E3) 1 ⊆ closedBall (0 : E3) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hl (z : sphere (0 : E3) 1) : c.boundaryMap z ∈ L := by
    intro hz
    obtain ⟨i, x, hx, hxeq⟩ := mem_iUnion.mp hz
    exact hec i x (hball hx) ⟨z, sphere_subset_closedBall z.property, hxeq.symm⟩
  have hr (z : sphere (0 : E3) 1) : d.boundaryMap z ∈ R := by
    intro hz
    obtain ⟨i, x, hx, hxeq⟩ := mem_iUnion.mp hz
    exact hfd i x (hball hx) ⟨z, sphere_subset_closedBall z.property, hxeq.symm⟩
  let l : C(sphere (0 : E3) 1, L) :=
    ⟨fun z => ⟨c.boundaryMap z, hl z⟩, c.continuous_boundaryMap.subtype_mk hl⟩
  let r : C(sphere (0 : E3) 1, R) :=
    ⟨fun z => ⟨d.boundaryMap z, hr z⟩, d.continuous_boundaryMap.subtype_mk hr⟩
  have hcross (x : L) (y : R) : F (Sum.inl x) = F (Sum.inr y) ↔
      ∃ z, l z = x ∧ (r ∘ a.1) z = y := by
    constructor
    · intro h
      obtain ⟨z, hz, hz'⟩ := (hLR x y).mp h
      exact ⟨z, Subtype.ext hz, Subtype.ext hz'⟩
    · rintro ⟨z, hz, hz'⟩
      exact (hLR x y).mpr ⟨z, congrArg Subtype.val hz, congrArg Subtype.val hz'⟩
  let H := adjunctionHomeomorphOfFibers l (r ∘ a.1) F hquot
    (fun x y h => (hLL x y).mp h) (fun x y h => (hRR x y).mp h) hcross
  exact ⟨b, hbL, hbR, hbdisj, hL, hR, l, r, fun _ => rfl, fun _ => rfl,
    H, hFL, hFR⟩

end DifferentialGeometry.Topology.ConnectedSumQuotient
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/PuncturedQuotient.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PairedBallGluing.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.PairedBallGluing

universe u v w

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)

def flagMap (p : E × Bool) (x : E3) : Σ v, (N v).Carrier :=
  ⟨endpoint p.1 p.2, (chart p.1 p.2).chart x⟩

abbrev PuncturedFactor (v : V) :=
  {x : (N v).Carrier // Sigma.mk v x ∉ ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1}

def incidenceChart (v : V) (p : {p : E × Bool // endpoint p.1 p.2 = v}) :
    OrientedBallChart (N v).toClosedOrientedManifold :=
  p.property ▸ chart p.val.1 p.val.2

@[simp] theorem incidenceChart_sigma_apply (v : V)
    (p : {p : E × Bool // endpoint p.1 p.2 = v}) (x : E3) :
    Sigma.mk v ((incidenceChart N endpoint chart v p).chart x) =
      flagMap N endpoint chart p.val x := by
  obtain ⟨p, hp⟩ := p
  subst v
  rfl

theorem pairwise_disjoint_incidenceChart_image (v : V)
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2)) :
    Pairwise fun p q : {p : E × Bool // endpoint p.1 p.2 = v} =>
      Disjoint ((incidenceChart N endpoint chart v p).chart '' closedBall (0 : E3) 2)
        ((incidenceChart N endpoint chart v q).chart '' closedBall (0 : E3) 2) := by
  intro p q hpq
  rw [disjoint_left]
  rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
  apply disjoint_left.mp (hdisj (fun h => hpq (Subtype.ext h)))
    (⟨y, hy, rfl⟩ : flagMap N endpoint chart p.val y ∈
      flagMap N endpoint chart p.val '' closedBall (0 : E3) 2)
  refine ⟨z, hz, ?_⟩
  rw [← incidenceChart_sigma_apply N endpoint chart v p,
    ← incidenceChart_sigma_apply N endpoint chart v q, hyx, hzx]

def remainingIncidenceChart (s : E) (v : V)
    (p : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = v}) :
    OrientedBallChart (N v).toClosedOrientedManifold :=
  incidenceChart N endpoint chart v ⟨p.val, p.property.2⟩

@[simp] theorem remainingIncidenceChart_sigma_apply (s : E) (v : V)
    (p : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = v}) (x : E3) :
    Sigma.mk v ((remainingIncidenceChart N endpoint chart s v p).chart x) =
      flagMap N endpoint chart p.val x :=
  incidenceChart_sigma_apply N endpoint chart v ⟨p.val, p.property.2⟩ x

theorem pairwise_disjoint_remainingIncidenceChart_image (s : E) (v : V)
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2)) :
    Pairwise fun p q : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = v} =>
      Disjoint ((remainingIncidenceChart N endpoint chart s v p).chart '' closedBall (0 : E3) 2)
        ((remainingIncidenceChart N endpoint chart s v q).chart '' closedBall (0 : E3) 2) := by
  intro p q hpq
  exact pairwise_disjoint_incidenceChart_image N endpoint chart v hdisj
    (fun h => hpq (Subtype.ext (congrArg
      (fun z : {p : E × Bool // endpoint p.1 p.2 = v} => z.val) h)))

theorem remainingIncidenceChart_avoids_selected (s : E) (b : Bool)
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (p : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s b})
    (x : E3) (hx : x ∈ closedBall (0 : E3) 2) :
    (remainingIncidenceChart N endpoint chart s (endpoint s b) p).chart x ∉
      (chart s b).chart '' closedBall (0 : E3) 1 := by
  rintro ⟨y, hy, hyx⟩
  have hpne : p.val ≠ (s, b) := fun h => p.property.1 (congrArg Prod.fst h)
  apply disjoint_left.mp (hdisj hpne)
    (⟨x, hx, rfl⟩ : flagMap N endpoint chart p.val x ∈
      flagMap N endpoint chart p.val '' closedBall (0 : E3) 2)
  refine ⟨y, closedBall_subset_closedBall (by norm_num) hy, ?_⟩
  rw [← remainingIncidenceChart_sigma_apply N endpoint chart s (endpoint s b) p]
  exact congrArg (Sigma.mk (endpoint s b)) hyx

theorem selected_holes_iff (s : E) (b : Bool)
    (hends : endpoint s false ≠ endpoint s true) (x : (N (endpoint s b)).Carrier) :
    Sigma.mk (endpoint s b) x ∈ ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1 ↔
      x ∈ (chart s b).chart '' ball (0 : E3) 1 ∨
        x ∈ ⋃ p, (remainingIncidenceChart N endpoint chart s (endpoint s b) p).chart ''
          ball (0 : E3) 1 := by
  have hinj : Function.Injective (fun x : (N (endpoint s b)).Carrier =>
      (⟨endpoint s b, x⟩ : Σ v, (N v).Carrier)) := by
    intro x y h
    cases h
    rfl
  constructor
  · intro hx
    obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
    have hpv : endpoint p.1 p.2 = endpoint s b := congrArg Sigma.fst hyx
    by_cases hps : p.1 = s
    · have hpb : p.2 = b := by
        obtain ⟨t, t'⟩ := p
        dsimp at hps hpv ⊢
        subst t
        cases t' <;> cases b <;> simp_all
      have hp : p = (s, b) := Prod.ext hps hpb
      subst p
      exact Or.inl ⟨y, hy, hinj hyx⟩
    · refine Or.inr (mem_iUnion.mpr ⟨⟨p, hps, hpv⟩, y, hy, ?_⟩)
      apply hinj
      exact (remainingIncidenceChart_sigma_apply N endpoint chart s (endpoint s b)
        ⟨p, hps, hpv⟩ y).trans hyx
  · rintro (⟨y, hy, rfl⟩ | hx)
    · exact mem_iUnion.mpr ⟨(s, b), y, hy, rfl⟩
    · obtain ⟨p, y, hy, hyx⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨p.val, y, hy, ?_⟩
      exact (remainingIncidenceChart_sigma_apply N endpoint chart s (endpoint s b) p y).symm.trans
        (congrArg (Sigma.mk (endpoint s b)) hyx)

def selectedPuncturedFactorHomeomorph (s : E) (b : Bool)
    (hends : endpoint s false ≠ endpoint s true) :
    PuncturedFactor N endpoint chart (endpoint s b) ≃ₜ
      {x : (chart s b).Punctured // x.val ∉
        ⋃ p, (remainingIncidenceChart N endpoint chart s (endpoint s b) p).chart ''
          ball (0 : E3) 1} where
  toFun x := ⟨⟨x.val, fun h => x.property
      ((selected_holes_iff N endpoint chart s b hends x.val).mpr (Or.inl h))⟩,
    fun h => x.property
      ((selected_holes_iff N endpoint chart s b hends x.val).mpr (Or.inr h))⟩
  invFun x := ⟨x.val.val, fun h =>
    ((selected_holes_iff N endpoint chart s b hends x.val.val).mp h).elim
      x.val.property x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp] theorem selectedPuncturedFactorHomeomorph_apply_val (s : E) (b : Bool)
    (hends : endpoint s false ≠ endpoint s true)
    (x : PuncturedFactor N endpoint chart (endpoint s b)) :
    (selectedPuncturedFactorHomeomorph N endpoint chart s b hends x).val.val = x.val := rfl

@[simp] theorem selectedPuncturedFactorHomeomorph_symm_apply_val (s : E) (b : Bool)
    (hends : endpoint s false ≠ endpoint s true)
    (x : {x : (chart s b).Punctured // x.val ∉
      ⋃ p, (remainingIncidenceChart N endpoint chart s (endpoint s b) p).chart ''
        ball (0 : E3) 1}) :
    ((selectedPuncturedFactorHomeomorph N endpoint chart s b hends).symm x).val = x.val.val := rfl

theorem boundary_not_mem_holes
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (e : E) (b : Bool) (z : sphere (0 : E3) 1) :
    flagMap N endpoint chart (e, b) z ∉
      ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1 := by
  intro hz
  obtain ⟨p, y, hy, hyz⟩ := mem_iUnion.mp hz
  by_cases hp : p = (e, b)
  · subst p
    have hinj : Function.Injective (fun x : (N (endpoint e b)).Carrier =>
        (⟨endpoint e b, x⟩ : Σ v, (N v).Carrier)) := by
      intro x y h
      cases h
      rfl
    exact (chart e b).boundaryMap z |>.property ⟨y, hy, hinj hyz⟩
  · exact disjoint_left.mp (hdisj hp)
      ⟨y, ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hy, hyz⟩
      ⟨z, sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) z.property,
        rfl⟩

def boundaryPoint
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (e : E) (b : Bool) (z : sphere (0 : E3) 1) :
    PuncturedFactor N endpoint chart (endpoint e b) :=
  ⟨(chart e b).chart z, boundary_not_mem_holes N endpoint chart hdisj e b z⟩

@[simp] theorem boundaryPoint_val
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (e : E) (b : Bool) (z : sphere (0 : E3) 1) :
    (boundaryPoint N endpoint chart hdisj e b z).val = (chart e b).chart z := rfl

theorem continuous_boundaryPoint
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (e : E) (b : Bool) : Continuous (boundaryPoint N endpoint chart hdisj e b) :=
  ((chart e b).continuous_boundaryMap.subtype_val).subtype_mk _

def seamRel
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (s : E) (a : BoundaryAttachment)
    (x y : Σ v, PuncturedFactor N endpoint chart v) : Prop :=
  ∃ z : sphere (0 : E3) 1,
    (x = ⟨endpoint s false, boundaryPoint N endpoint chart hdisj s false z⟩ ∧
      y = ⟨endpoint s true, boundaryPoint N endpoint chart hdisj s true (a.1 z)⟩) ∨
    (y = ⟨endpoint s false, boundaryPoint N endpoint chart hdisj s false z⟩ ∧
      x = ⟨endpoint s true, boundaryPoint N endpoint chart hdisj s true (a.1 z)⟩)

private theorem boundaryPoint_cast_sigma
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (v : V) (p : E × Bool) (hp : endpoint p.1 p.2 = v) (z : sphere (0 : E3) 1) :
    (⟨v, hp ▸ boundaryPoint N endpoint chart hdisj p.1 p.2 z⟩ :
      Σ v, PuncturedFactor N endpoint chart v) =
        ⟨endpoint p.1 p.2, boundaryPoint N endpoint chart hdisj p.1 p.2 z⟩ := by
  subst v
  rfl

private theorem boundaryPoint_cast_val
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (v : V) (p : E × Bool) (hp : endpoint p.1 p.2 = v) (z : sphere (0 : E3) 1) :
    (hp ▸ boundaryPoint N endpoint chart hdisj p.1 p.2 z).val =
      (incidenceChart N endpoint chart v ⟨p, hp⟩).chart z := by
  subst v
  rfl

theorem exists_seam_quotient_homeomorph
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (s : E) (a : BoundaryAttachment) (hends : endpoint s false ≠ endpoint s true) :
    let L := {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false}
    let R := {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s true}
    let CS := smoothConnectedSum (N (endpoint s false)) (N (endpoint s true))
      (chart s false) (chart s true) a
    ∃ b : L ⊕ R → OrientedBallChart CS.toConnectedClosedOrientedManifold.toClosedOrientedManifold,
      (∀ p x, x ∈ closedBall (0 : E3) 2 →
        ∃ hx : (remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x ∉
            (chart s false).chart '' ball (0 : E3) 1,
          (b (Sum.inl p)).chart x = ConnectedSumQuotient.inl
            (chart s false).toBallChart (chart s true).toBallChart a.1.toHomeomorph
            ⟨(remainingIncidenceChart N endpoint chart s (endpoint s false) p).chart x, hx⟩) ∧
      (∀ p x, x ∈ closedBall (0 : E3) 2 →
        ∃ hx : (remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x ∉
            (chart s true).chart '' ball (0 : E3) 1,
          (b (Sum.inr p)).chart x = ConnectedSumQuotient.inr
            (chart s false).toBallChart (chart s true).toBallChart a.1.toHomeomorph
            ⟨(remainingIncidenceChart N endpoint chart s (endpoint s true) p).chart x, hx⟩) ∧
      (Pairwise fun p q => Disjoint ((b p).chart '' closedBall (0 : E3) 2)
        ((b q).chart '' closedBall (0 : E3) 2)) ∧
      ∃ H : Quot (seamRel N endpoint chart hdisj s a) ≃ₜ
          {q : CS.toConnectedClosedOrientedManifold.Carrier //
            q ∉ ⋃ p, (b p).chart '' ball (0 : E3) 1} ⊕
          (Σ v : {v // v ≠ endpoint s false ∧ v ≠ endpoint s true},
            PuncturedFactor N endpoint chart v.val),
        (∀ x : PuncturedFactor N endpoint chart (endpoint s false),
          ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
            y.val = ConnectedSumQuotient.inl (chart s false).toBallChart
              (chart s true).toBallChart a.1.toHomeomorph
              (selectedPuncturedFactorHomeomorph N endpoint chart s false hends x).val) ∧
        (∀ x : PuncturedFactor N endpoint chart (endpoint s true),
          ∃ y, H (Quot.mk _ ⟨endpoint s true, x⟩) = Sum.inl y ∧
            y.val = ConnectedSumQuotient.inr (chart s false).toBallChart
              (chart s true).toBallChart a.1.toHomeomorph
              (selectedPuncturedFactorHomeomorph N endpoint chart s true hends x).val) ∧
        (∀ (v : {v // v ≠ endpoint s false ∧ v ≠ endpoint s true})
          (x : PuncturedFactor N endpoint chart v.val),
          H (Quot.mk _ ⟨v.val, x⟩) = Sum.inr ⟨v, x⟩) ∧
        (∀ (p : L) (z : sphere (0 : E3) 1),
          ∃ y, H (Quot.mk _ ⟨endpoint p.val.1 p.val.2,
            boundaryPoint N endpoint chart hdisj p.val.1 p.val.2 z⟩) = Sum.inl y ∧
              y.val = (b (Sum.inl p)).chart z) ∧
        (∀ (p : R) (z : sphere (0 : E3) 1),
          ∃ y, H (Quot.mk _ ⟨endpoint p.val.1 p.val.2,
            boundaryPoint N endpoint chart hdisj p.val.1 p.val.2 z⟩) = Sum.inl y ∧
              y.val = (b (Sum.inr p)).chart z) := by
  dsimp only
  let c := chart s false
  let d := chart s true
  let eL := remainingIncidenceChart N endpoint chart s (endpoint s false)
  let eR := remainingIncidenceChart N endpoint chart s (endpoint s true)
  obtain ⟨b, hbL, hbR, hbdisj, _, _, l, r, hl, hr, H, hHL, hHR⟩ :=
    ConnectedSumQuotient.exists_orientedBallChart_sum_family_complement_homeomorph c d a eL eR
      (remainingIncidenceChart_avoids_selected N endpoint chart s false hdisj)
      (remainingIncidenceChart_avoids_selected N endpoint chart s true hdisj)
      (pairwise_disjoint_remainingIncidenceChart_image N endpoint chart s (endpoint s false) hdisj)
      (pairwise_disjoint_remainingIncidenceChart_image N endpoint chart s (endpoint s true) hdisj)
  let B := boundaryPoint N endpoint chart hdisj s false
  let D := boundaryPoint N endpoint chart hdisj s true ∘ a.1
  let EL := selectedPuncturedFactorHomeomorph N endpoint chart s false hends
  let ER := selectedPuncturedFactorHomeomorph N endpoint chart s true hends
  have hEL (z : sphere (0 : E3) 1) : EL (B z) = l z := by
    apply Subtype.ext
    exact (hl z).symm
  have hER (z : sphere (0 : E3) 1) : ER (D z) = (r ∘ a.1) z := by
    apply Subtype.ext
    exact (hr (a.1 z)).symm
  let J := adjunctionSpaceHomeomorphOfHomeomorph B D l (r ∘ a.1)
    (Homeomorph.refl _) EL ER hEL hER
  let K := (Homeomorph.sigmaAdjunction (PuncturedFactor N endpoint chart)
      (endpoint s false) (endpoint s true) hends B D).trans
    (Homeomorph.sumCongr (J.trans H) (Homeomorph.refl _))
  have hKL (x : PuncturedFactor N endpoint chart (endpoint s false)) :
      ∃ y, K (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
        y.val = ConnectedSumQuotient.inl c.toBallChart d.toBallChart a.1.toHomeomorph
          (EL x).val := by
    refine ⟨H (adjunctionCell l (r ∘ a.1) (EL x)), ?_, hHL (EL x)⟩
    change (Homeomorph.sumCongr (J.trans H) (Homeomorph.refl _))
      (Homeomorph.sigmaAdjunction (PuncturedFactor N endpoint chart)
        (endpoint s false) (endpoint s true) hends B D (Quot.mk _ ⟨endpoint s false, x⟩)) = _
    rw [Homeomorph.sigmaAdjunction_mk_left]
    rfl
  have hKR (x : PuncturedFactor N endpoint chart (endpoint s true)) :
      ∃ y, K (Quot.mk _ ⟨endpoint s true, x⟩) = Sum.inl y ∧
        y.val = ConnectedSumQuotient.inr c.toBallChart d.toBallChart a.1.toHomeomorph
          (ER x).val := by
    refine ⟨H (adjunctionLower (i := l) (r ∘ a.1) (ER x)), ?_, hHR (ER x)⟩
    change (Homeomorph.sumCongr (J.trans H) (Homeomorph.refl _))
      (Homeomorph.sigmaAdjunction (PuncturedFactor N endpoint chart)
        (endpoint s false) (endpoint s true) hends B D (Quot.mk _ ⟨endpoint s true, x⟩)) = _
    rw [Homeomorph.sigmaAdjunction_mk_right]
    rfl
  have hKU (v : {v // v ≠ endpoint s false ∧ v ≠ endpoint s true})
      (x : PuncturedFactor N endpoint chart v.val) :
      K (Quot.mk _ ⟨v.val, x⟩) = Sum.inr ⟨v, x⟩ := by
    change (Homeomorph.sumCongr (J.trans H) (Homeomorph.refl _))
      (Homeomorph.sigmaAdjunction (PuncturedFactor N endpoint chart)
        (endpoint s false) (endpoint s true) hends B D (Quot.mk _ ⟨v.val, x⟩)) = _
    rw [Homeomorph.sigmaAdjunction_mk_remaining]
    rfl
  refine ⟨b, hbL, hbR, hbdisj, K, hKL, hKR, hKU, ?_, ?_⟩
  · intro p z
    let x : PuncturedFactor N endpoint chart (endpoint s false) :=
      p.property.2 ▸ boundaryPoint N endpoint chart hdisj p.val.1 p.val.2 z
    have hxSigma : (⟨endpoint s false, x⟩ : Σ v, PuncturedFactor N endpoint chart v) =
        ⟨endpoint p.val.1 p.val.2, boundaryPoint N endpoint chart hdisj p.val.1 p.val.2 z⟩ := by
      exact boundaryPoint_cast_sigma N endpoint chart hdisj (endpoint s false)
        p.val p.property.2 z
    have hxVal : x.val = (eL p).chart z := by
      exact boundaryPoint_cast_val N endpoint chart hdisj (endpoint s false)
        p.val p.property.2 z
    obtain ⟨y, hy, hyVal⟩ := hKL x
    refine ⟨y, ?_, ?_⟩
    · exact (congrArg (fun q => K (Quot.mk _ q)) hxSigma).symm.trans hy
    · obtain ⟨hx, hb⟩ := hbL p z
        (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) z.property)
      refine hyVal.trans ((congrArg (ConnectedSumQuotient.inl c.toBallChart d.toBallChart
        a.1.toHomeomorph) (Subtype.ext hxVal)).trans hb.symm)
  · intro p z
    let x : PuncturedFactor N endpoint chart (endpoint s true) :=
      p.property.2 ▸ boundaryPoint N endpoint chart hdisj p.val.1 p.val.2 z
    have hxSigma : (⟨endpoint s true, x⟩ : Σ v, PuncturedFactor N endpoint chart v) =
        ⟨endpoint p.val.1 p.val.2, boundaryPoint N endpoint chart hdisj p.val.1 p.val.2 z⟩ := by
      exact boundaryPoint_cast_sigma N endpoint chart hdisj (endpoint s true)
        p.val p.property.2 z
    have hxVal : x.val = (eR p).chart z := by
      exact boundaryPoint_cast_val N endpoint chart hdisj (endpoint s true)
        p.val p.property.2 z
    obtain ⟨y, hy, hyVal⟩ := hKR x
    refine ⟨y, ?_, ?_⟩
    · exact (congrArg (fun q => K (Quot.mk _ q)) hxSigma).symm.trans hy
    · obtain ⟨hx, hb⟩ := hbR p z
        (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) z.property)
      refine hyVal.trans ((congrArg (ConnectedSumQuotient.inr c.toBallChart d.toBallChart
        a.1.toHomeomorph) (Subtype.ext hxVal)).trans hb.symm)

end DifferentialGeometry.Topology.PairedBallGluing
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PairedBallGluing.lean ======
