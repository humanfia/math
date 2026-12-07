-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/NormalOrientation.lean, DifferentialGeometry/Topology/Manifold/CodimensionOneImmersion.lean, DifferentialGeometry/Topology/Manifold/NormalOrientationCover.lean, DifferentialGeometry/Topology/Manifold/SmoothNormalAtlas.lean, DifferentialGeometry/Topology/Manifold/SmoothNormalReorientation.lean, DifferentialGeometry/Topology/Manifold/SmoothTransverseSection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Submission.DG.Topology.Covering.BoolCocycle
import Submission.DG.Topology.FundamentalGroup.Sphere
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/NormalOrientation.lean ======
section


set_option autoImplicit false

open Filter Set Topology

noncomputable section

universe u v

namespace DifferentialGeometry.Topology

def realNormalSide (t : ℝ) : Bool :=
  decide (t < 0)

@[simp]
theorem realNormalSide_eq_true_iff {t : ℝ} : realNormalSide t = true ↔ t < 0 := by
  simp [realNormalSide]

@[simp]
theorem realNormalSide_eq_false_iff {t : ℝ} : realNormalSide t = false ↔ 0 ≤ t := by
  simp [realNormalSide]

theorem realNormalSide_eq_false_of_pos {t : ℝ} (ht : 0 < t) :
    realNormalSide t = false := by
  simp [ht.le]

theorem realNormalSide_eq_true_of_neg {t : ℝ} (ht : t < 0) :
    realNormalSide t = true := by
  simp [ht]

def HasNormalSideFlipAt
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph (X × ℝ) (Y × ℝ)) (x : X) (flip : Bool) : Prop :=
  ∀ᶠ q in 𝓝 (x, 0), q.2 ≠ 0 →
    q ∈ e.source ∧ realNormalSide (e q).2 = Bool.xor (realNormalSide q.2) flip

namespace OpenPartialHomeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))

theorem existsUnique_hasNormalSideFlipAt
    {x : X} (hx : (x, 0) ∈ e.source)
    (hzero : ∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0) :
    ∃! flip : Bool, HasNormalSideFlipAt e x flip := by
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    mem_nhds_prod_iff.mp (e.open_source.mem_nhds hx)
  obtain ⟨l, r, hzeroIoo, hIooV⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hV
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hrectangle : U ×ˢ Ioo l r ⊆ e.source := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact hUV ⟨hy, hIooV ht⟩
  let tP : ℝ := r / 2
  let tN : ℝ := l / 2
  have htP : tP ∈ Ioo (0 : ℝ) r := by
    dsimp [tP]
    constructor <;> linarith [hzeroIoo.2]
  have htPIoo : tP ∈ Ioo l r := ⟨hzeroIoo.1.trans htP.1, htP.2⟩
  have htN : tN ∈ Ioo l (0 : ℝ) := by
    dsimp [tN]
    constructor <;> linarith [hzeroIoo.1]
  have htNIoo : tN ∈ Ioo l r := ⟨htN.1, htN.2.trans hzeroIoo.2⟩
  have hxtP : (x, tP) ∈ e.source := hrectangle ⟨hxU, htPIoo⟩
  have hxtN : (x, tN) ∈ e.source := hrectangle ⟨hxU, htNIoo⟩
  have hePne : (e (x, tP)).2 ≠ 0 := by
    intro h
    exact htP.1.ne' ((hzero (x, tP) hxtP).mp h)
  have heNne : (e (x, tN)).2 ≠ 0 := by
    intro h
    exact htN.2.ne ((hzero (x, tN) hxtN).mp h)
  have hePcont : ContinuousAt (fun y : X ↦ (e (y, tP)).2) x := by
    have hpair : ContinuousAt (fun y : X ↦ e (y, tP)) x :=
      (e.continuousAt hxtP).comp₂ continuousAt_id continuousAt_const
    exact hpair.snd
  have heNcont : ContinuousAt (fun y : X ↦ (e (y, tN)).2) x := by
    have hpair : ContinuousAt (fun y : X ↦ e (y, tN)) x :=
      (e.continuousAt hxtN).comp₂ continuousAt_id continuousAt_const
    exact hpair.snd
  have positive_fiber_pos
      {y : X} (hy : y ∈ U) (hsample : 0 < (e (y, tP)).2)
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) r) : 0 < (e (y, t)).2 := by
    have hmaps : MapsTo (fun s : ℝ ↦ (y, s)) (Ioo (0 : ℝ) r) e.source := by
      intro s hs
      exact hrectangle ⟨hy, ⟨hzeroIoo.1.trans hs.1, hs.2⟩⟩
    have hcont : ContinuousOn (fun s : ℝ ↦ (e (y, s)).2) (Ioo (0 : ℝ) r) := by
      exact (e.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmaps).snd
    have hne : ∀ s ∈ Ioo (0 : ℝ) r, (e (y, s)).2 ≠ 0 := by
      intro s hs h
      exact hs.1.ne' ((hzero (y, s) (hmaps hs)).mp h)
    exact isPreconnected_Ioo.lt_of_ne hcont hne ⟨tP, htP, hsample⟩ ht
  have positive_fiber_neg
      {y : X} (hy : y ∈ U) (hsample : (e (y, tP)).2 < 0)
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) r) : (e (y, t)).2 < 0 := by
    have hmaps : MapsTo (fun s : ℝ ↦ (y, s)) (Ioo (0 : ℝ) r) e.source := by
      intro s hs
      exact hrectangle ⟨hy, ⟨hzeroIoo.1.trans hs.1, hs.2⟩⟩
    have hcont : ContinuousOn (fun s : ℝ ↦ (e (y, s)).2) (Ioo (0 : ℝ) r) := by
      exact (e.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmaps).snd
    have hne : ∀ s ∈ Ioo (0 : ℝ) r, (e (y, s)).2 ≠ 0 := by
      intro s hs h
      exact hs.1.ne' ((hzero (y, s) (hmaps hs)).mp h)
    exact isPreconnected_Ioo.gt_of_ne hcont hne ⟨tP, htP, hsample⟩ ht
  have negative_fiber_pos
      {y : X} (hy : y ∈ U) (hsample : 0 < (e (y, tN)).2)
      {t : ℝ} (ht : t ∈ Ioo l (0 : ℝ)) : 0 < (e (y, t)).2 := by
    have hmaps : MapsTo (fun s : ℝ ↦ (y, s)) (Ioo l (0 : ℝ)) e.source := by
      intro s hs
      exact hrectangle ⟨hy, ⟨hs.1, hs.2.trans hzeroIoo.2⟩⟩
    have hcont : ContinuousOn (fun s : ℝ ↦ (e (y, s)).2) (Ioo l (0 : ℝ)) := by
      exact (e.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmaps).snd
    have hne : ∀ s ∈ Ioo l (0 : ℝ), (e (y, s)).2 ≠ 0 := by
      intro s hs h
      exact hs.2.ne ((hzero (y, s) (hmaps hs)).mp h)
    exact isPreconnected_Ioo.lt_of_ne hcont hne ⟨tN, htN, hsample⟩ ht
  have negative_fiber_neg
      {y : X} (hy : y ∈ U) (hsample : (e (y, tN)).2 < 0)
      {t : ℝ} (ht : t ∈ Ioo l (0 : ℝ)) : (e (y, t)).2 < 0 := by
    have hmaps : MapsTo (fun s : ℝ ↦ (y, s)) (Ioo l (0 : ℝ)) e.source := by
      intro s hs
      exact hrectangle ⟨hy, ⟨hs.1, hs.2.trans hzeroIoo.2⟩⟩
    have hcont : ContinuousOn (fun s : ℝ ↦ (e (y, s)).2) (Ioo l (0 : ℝ)) := by
      exact (e.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmaps).snd
    have hne : ∀ s ∈ Ioo l (0 : ℝ), (e (y, s)).2 ≠ 0 := by
      intro s hs h
      exact hs.2.ne ((hzero (y, s) (hmaps hs)).mp h)
    exact isPreconnected_Ioo.gt_of_ne hcont hne ⟨tN, htN, hsample⟩ ht
  have himageZero : (e (x, 0)).2 = 0 := (hzero (x, 0) hx).mpr rfl
  have target_preimages (A : Set X) (hA : A ∈ 𝓝 x) :
      ∃ a b : ℝ, 0 ∈ Ioo a b ∧
        ∀ {s : ℝ}, s ∈ Ioo a b →
          ((e (x, 0)).1, s) ∈ e.target ∧
            e.symm ((e (x, 0)).1, s) ∈ A ×ˢ Ioo l r ∧
            e (e.symm ((e (x, 0)).1, s)) = ((e (x, 0)).1, s) := by
    have hrectangle_mem : A ×ˢ Ioo l r ∈ 𝓝 (x, 0) :=
      prod_mem_nhds hA (Ioo_mem_nhds hzeroIoo.1 hzeroIoo.2)
    have hinverse_rectangle : e.symm ⁻¹' (A ×ˢ Ioo l r) ∈ 𝓝 (e (x, 0)) :=
      e.tendsto_symm hx hrectangle_mem
    have htarget_inverse :
        e.target ∩ e.symm ⁻¹' (A ×ˢ Ioo l r) ∈ 𝓝 (e (x, 0)) :=
      inter_mem (e.open_target.mem_nhds (e.map_source hx)) hinverse_rectangle
    obtain ⟨W, hW, Z, hZ, hWZ⟩ := mem_nhds_prod_iff.mp htarget_inverse
    change Z ∈ 𝓝 (e (x, 0)).2 at hZ
    rw [himageZero] at hZ
    obtain ⟨a, b, hzeroTarget, hIooZ⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp hZ
    have hbaseW : (e (x, 0)).1 ∈ W := mem_of_mem_nhds hW
    refine ⟨a, b, hzeroTarget, ?_⟩
    intro s hs
    have hsZ : s ∈ Z := hIooZ hs
    have hsWZ : ((e (x, 0)).1, s) ∈ W ×ˢ Z := ⟨hbaseW, hsZ⟩
    have hmem := hWZ hsWZ
    exact ⟨hmem.1, hmem.2, e.right_inv hmem.1⟩
  have hexists : ∃ flip : Bool, HasNormalSideFlipAt e x flip := by
    rcases lt_or_gt_of_ne hePne with hePneg | hePpos
    · have hePevent : ∀ᶠ y in 𝓝 x, (e (y, tP)).2 < 0 :=
        hePcont.eventually_lt_const hePneg
      rcases lt_or_gt_of_ne heNne with heNneg | heNpos
      · exfalso
        have heNevent : ∀ᶠ y in 𝓝 x, (e (y, tN)).2 < 0 :=
          heNcont.eventually_lt_const heNneg
        let A : Set X :=
          {y | y ∈ U ∧ (e (y, tP)).2 < 0 ∧ (e (y, tN)).2 < 0}
        have hA : A ∈ 𝓝 x := by
          filter_upwards [hU, hePevent, heNevent] with y hy hpy hny
          exact ⟨hy, hpy, hny⟩
        obtain ⟨a, b, hzeroTarget, target_preimage⟩ := target_preimages A hA
        let s : ℝ := b / 2
        have hs : s ∈ Ioo a b := by
          dsimp [s]
          constructor <;> linarith [hzeroTarget.1, hzeroTarget.2]
        have hspos : 0 < s := by
          dsimp [s]
          linarith [hzeroTarget.2]
        obtain ⟨hzTarget, hqRect, hright⟩ := target_preimage hs
        let q := e.symm ((e (x, 0)).1, s)
        have hqSource : q ∈ e.source := e.map_target hzTarget
        have hqne : q.2 ≠ 0 := by
          intro hqzero
          have houtzero := (hzero q hqSource).mpr hqzero
          rw [hright] at houtzero
          exact hspos.ne' (by simpa only [Prod.snd] using houtzero)
        rcases lt_or_gt_of_ne hqne with hqneg | hqpos
        · have houtneg :=
            negative_fiber_neg hqRect.1.1 hqRect.1.2.2 ⟨hqRect.2.1, hqneg⟩
          rw [hright] at houtneg
          exact (not_lt_of_ge hspos.le) (by simpa only [Prod.snd] using houtneg)
        · have houtneg :=
            positive_fiber_neg hqRect.1.1 hqRect.1.2.1 ⟨hqpos, hqRect.2.2⟩
          rw [hright] at houtneg
          exact (not_lt_of_ge hspos.le) (by simpa only [Prod.snd] using houtneg)
      · have heNevent : ∀ᶠ y in 𝓝 x, 0 < (e (y, tN)).2 :=
          heNcont.eventually_const_lt heNpos
        refine ⟨true, ?_⟩
        have hbase : ∀ᶠ y in 𝓝 x,
            y ∈ U ∧ (e (y, tP)).2 < 0 ∧ 0 < (e (y, tN)).2 := by
          filter_upwards [hU, hePevent, heNevent] with y hy hpy hny
          exact ⟨hy, hpy, hny⟩
        filter_upwards [hbase.prod_nhds (Ioo_mem_nhds hzeroIoo.1 hzeroIoo.2)]
          with q hq hqne
        refine ⟨hrectangle ⟨hq.1.1, hq.2⟩, ?_⟩
        rcases lt_or_gt_of_ne hqne with hqneg | hqpos
        · have hout := negative_fiber_pos hq.1.1 hq.1.2.2 ⟨hq.2.1, hqneg⟩
          rw [realNormalSide_eq_true_of_neg hqneg,
            realNormalSide_eq_false_of_pos hout]
          decide
        · have hout := positive_fiber_neg hq.1.1 hq.1.2.1 ⟨hqpos, hq.2.2⟩
          rw [realNormalSide_eq_false_of_pos hqpos,
            realNormalSide_eq_true_of_neg hout]
          decide
    · have hePevent : ∀ᶠ y in 𝓝 x, 0 < (e (y, tP)).2 :=
        hePcont.eventually_const_lt hePpos
      rcases lt_or_gt_of_ne heNne with heNneg | heNpos
      · have heNevent : ∀ᶠ y in 𝓝 x, (e (y, tN)).2 < 0 :=
          heNcont.eventually_lt_const heNneg
        refine ⟨false, ?_⟩
        have hbase : ∀ᶠ y in 𝓝 x,
            y ∈ U ∧ 0 < (e (y, tP)).2 ∧ (e (y, tN)).2 < 0 := by
          filter_upwards [hU, hePevent, heNevent] with y hy hpy hny
          exact ⟨hy, hpy, hny⟩
        filter_upwards [hbase.prod_nhds (Ioo_mem_nhds hzeroIoo.1 hzeroIoo.2)]
          with q hq hqne
        refine ⟨hrectangle ⟨hq.1.1, hq.2⟩, ?_⟩
        rcases lt_or_gt_of_ne hqne with hqneg | hqpos
        · have hout := negative_fiber_neg hq.1.1 hq.1.2.2 ⟨hq.2.1, hqneg⟩
          rw [realNormalSide_eq_true_of_neg hqneg,
            realNormalSide_eq_true_of_neg hout]
          decide
        · have hout := positive_fiber_pos hq.1.1 hq.1.2.1 ⟨hqpos, hq.2.2⟩
          rw [realNormalSide_eq_false_of_pos hqpos,
            realNormalSide_eq_false_of_pos hout]
          decide
      · exfalso
        have heNevent : ∀ᶠ y in 𝓝 x, 0 < (e (y, tN)).2 :=
          heNcont.eventually_const_lt heNpos
        let A : Set X :=
          {y | y ∈ U ∧ 0 < (e (y, tP)).2 ∧ 0 < (e (y, tN)).2}
        have hA : A ∈ 𝓝 x := by
          filter_upwards [hU, hePevent, heNevent] with y hy hpy hny
          exact ⟨hy, hpy, hny⟩
        obtain ⟨a, b, hzeroTarget, target_preimage⟩ := target_preimages A hA
        let s : ℝ := a / 2
        have hs : s ∈ Ioo a b := by
          dsimp [s]
          constructor <;> linarith [hzeroTarget.1, hzeroTarget.2]
        have hsneg : s < 0 := by
          dsimp [s]
          linarith [hzeroTarget.1]
        obtain ⟨hzTarget, hqRect, hright⟩ := target_preimage hs
        let q := e.symm ((e (x, 0)).1, s)
        have hqSource : q ∈ e.source := e.map_target hzTarget
        have hqne : q.2 ≠ 0 := by
          intro hqzero
          have houtzero := (hzero q hqSource).mpr hqzero
          rw [hright] at houtzero
          exact hsneg.ne (by simpa only [Prod.snd] using houtzero)
        rcases lt_or_gt_of_ne hqne with hqneg | hqpos
        · have houtpos :=
            negative_fiber_pos hqRect.1.1 hqRect.1.2.2 ⟨hqRect.2.1, hqneg⟩
          rw [hright] at houtpos
          exact (not_lt_of_ge hsneg.le) (by simpa only [Prod.snd] using houtpos)
        · have houtpos :=
            positive_fiber_pos hqRect.1.1 hqRect.1.2.1 ⟨hqpos, hqRect.2.2⟩
          rw [hright] at houtpos
          exact (not_lt_of_ge hsneg.le) (by simpa only [Prod.snd] using houtpos)
  obtain ⟨flip, hflip⟩ := hexists
  refine ⟨flip, hflip, ?_⟩
  intro other hother
  have hboth := hflip.and hother
  have htime : ∀ᶠ t in 𝓝 (0 : ℝ),
      (t ≠ 0 →
        (x, t) ∈ e.source ∧
          realNormalSide (e (x, t)).2 = Bool.xor (realNormalSide t) flip) ∧
      (t ≠ 0 →
        (x, t) ∈ e.source ∧
          realNormalSide (e (x, t)).2 = Bool.xor (realNormalSide t) other) :=
    hboth.curry_nhds.self_of_nhds
  obtain ⟨c, d, hzeroCD, hCD⟩ := htime.exists_Ioo_subset
  let t : ℝ := d / 2
  have ht : t ∈ Ioo c d := by
    dsimp [t]
    constructor <;> linarith [hzeroCD.1, hzeroCD.2]
  have htne : t ≠ 0 := by
    dsimp [t]
    linarith [hzeroCD.2]
  obtain ⟨hflipAt, hotherAt⟩ := hCD ht
  obtain ⟨_, hflipEq⟩ := hflipAt htne
  obtain ⟨_, hotherEq⟩ := hotherAt htne
  have heq : Bool.xor (realNormalSide t) flip =
      Bool.xor (realNormalSide t) other := hflipEq.symm.trans hotherEq
  cases realNormalSide t <;> simpa using heq.symm

theorem hasNormalSideFlipAt_of_eqOn
    (f : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    {x : X} {flip : Bool}
    (hfx : (x, 0) ∈ f.source)
    (heq : ∀ q, q ∈ e.source → q ∈ f.source → e q = f q)
    (he : HasNormalSideFlipAt e x flip) :
    HasNormalSideFlipAt f x flip := by
  filter_upwards [he, f.open_source.mem_nhds hfx] with q heqSide hqf hqne
  obtain ⟨hqe, hside⟩ := heqSide hqne
  refine ⟨hqf, ?_⟩
  rw [← heq q hqe hqf]
  exact hside

theorem zeroLocus_iff_zero_trans
    {Z : Type*} [TopologicalSpace Z]
    (f : OpenPartialHomeomorph (Y × ℝ) (Z × ℝ))
    (he : ∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0)
    (hf : ∀ q ∈ f.source, (f q).2 = 0 ↔ q.2 = 0) :
    ∀ q ∈ (e.trans f).source, ((e.trans f) q).2 = 0 ↔ q.2 = 0 := by
  intro q hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  exact (hf (e q) hq.2).trans (he q hq.1)

theorem hasNormalSideFlipAt_trans
    {Z : Type*} [TopologicalSpace Z]
    (f : OpenPartialHomeomorph (Y × ℝ) (Z × ℝ))
    {x : X} {flipE flipF : Bool}
    (hx : (x, 0) ∈ e.source)
    (heZero : ∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0)
    (he : HasNormalSideFlipAt e x flipE)
    (hf : HasNormalSideFlipAt f (e (x, 0)).1 flipF) :
    HasNormalSideFlipAt (e.trans f) x (Bool.xor flipE flipF) := by
  have himageZero : (e (x, 0)).2 = 0 := (heZero (x, 0) hx).mpr rfl
  have hcenter : ((e (x, 0)).1, 0) = e (x, 0) := by
    exact Prod.ext rfl himageZero.symm
  unfold HasNormalSideFlipAt at hf
  rw [hcenter] at hf
  have hfpull : ∀ᶠ q in 𝓝 (x, 0),
      (e q).2 ≠ 0 →
        e q ∈ f.source ∧
          realNormalSide (f (e q)).2 = Bool.xor (realNormalSide (e q).2) flipF :=
    (e.continuousAt hx).eventually hf
  filter_upwards [he, hfpull] with q heq hfq hqne
  obtain ⟨hqSource, hqSide⟩ := heq hqne
  have heqne : (e q).2 ≠ 0 := by
    intro h
    exact hqne ((heZero q hqSource).mp h)
  obtain ⟨heqSource, heqSide⟩ := hfq heqne
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hqSource, heqSource⟩
  · change realNormalSide (f (e q)).2 =
      Bool.xor (realNormalSide q.2) (Bool.xor flipE flipF)
    rw [heqSide, hqSide, Bool.xor_assoc]

def zeroSectionSource : Set X :=
  {x | (x, 0) ∈ e.source}

theorem isOpen_zeroSectionSource : IsOpen (zeroSectionSource e) := by
  exact (e.open_source).preimage (continuous_id.prodMk continuous_const)

noncomputable def normalSideFlipAt
    (hzero : ∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0)
    (x : zeroSectionSource e) : Bool :=
  Classical.choose (existsUnique_hasNormalSideFlipAt e x.2 hzero)

theorem hasNormalSideFlipAt_normalSideFlipAt
    (hzero : ∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0)
    (x : zeroSectionSource e) :
    HasNormalSideFlipAt e x.1 (normalSideFlipAt e hzero x) :=
  (Classical.choose_spec (existsUnique_hasNormalSideFlipAt e x.2 hzero)).1

theorem isLocallyConstant_normalSideFlipAt
    (hzero : ∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0) :
    IsLocallyConstant (normalSideFlipAt e hzero) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have hxflip := hasNormalSideFlipAt_normalSideFlipAt e hzero x
  obtain ⟨U, V, hUopen, hxU, hVopen, hzeroV, hUV⟩ :=
    mem_nhds_prod_iff'.mp hxflip
  let USub : Set (zeroSectionSource e) := Subtype.val ⁻¹' U
  have hUSubOpen : IsOpen USub := hUopen.preimage continuous_subtype_val
  have hxUSub : x ∈ USub := hxU
  refine ⟨USub, hUSubOpen, hxUSub, ?_⟩
  intro y hy
  have hcandidate : HasNormalSideFlipAt e y.1 (normalSideFlipAt e hzero x) := by
    apply mem_of_superset
      (prod_mem_nhds (hUopen.mem_nhds hy) (hVopen.mem_nhds hzeroV))
    intro q hq
    exact hUV hq
  have hcanonical := hasNormalSideFlipAt_normalSideFlipAt e hzero y
  exact (existsUnique_hasNormalSideFlipAt e y.2 hzero).unique hcanonical hcandidate

end OpenPartialHomeomorph

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/NormalOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CodimensionOneImmersion.lean ======
section


set_option autoImplicit false

open Manifold Metric Topology
open scoped Manifold ContDiff

noncomputable section

universe u v w x y z

namespace DifferentialGeometry.Topology

theorem nonempty_continuousLinearEquiv_complement_real_of_finrank_succ
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E + 1)
    (e : (E × F) ≃L[ℝ] E') : Nonempty (F ≃L[ℝ] ℝ) := by
  let i : F →ₗ[ℝ] E' := e.toLinearMap.comp (LinearMap.inr ℝ E F)
  have hi : Function.Injective i := e.injective.comp LinearMap.inr_injective
  let _ : FiniteDimensional ℝ F := FiniteDimensional.of_injective i hi
  have hprod : Module.finrank ℝ (E × F) = Module.finrank ℝ E' :=
    e.toLinearEquiv.finrank_eq
  have hF : Module.finrank ℝ F = 1 := by
    rw [Module.finrank_prod, hdim] at hprod
    omega
  exact ⟨ContinuousLinearEquiv.ofFinrankEq (by simpa using hF)⟩

theorem isImmersionOfComplement_real_of_finrank_succ
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type w} [TopologicalSpace H] {G : Type x} [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
    {M : Type y} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
    {N : Type z} [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} {f : M → N}
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E + 1)
    (hf : IsImmersion I J n f) : IsImmersionOfComplement ℝ I J n f := by
  let x₀ : M := Classical.choice inferInstance
  let hlocal := hf.isImmersionOfComplement_complement x₀
  let normalEquiv : hf.complement ≃L[ℝ] ℝ := Classical.choice
    (nonempty_continuousLinearEquiv_complement_real_of_finrank_succ hdim hlocal.equiv)
  exact hf.isImmersionOfComplement_complement.trans_F normalEquiv

theorem isImmersionOfComplement_real_of_isSmoothEmbedding_finrank_succ
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type w} [TopologicalSpace H] {G : Type x} [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
    {M : Type y} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
    {N : Type z} [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsSmoothEmbedding I J n f)
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E + 1) :
    IsImmersionOfComplement ℝ I J n f :=
  DifferentialGeometry.Topology.isImmersionOfComplement_real_of_finrank_succ hdim hf.isImmersion

theorem isImmersionOfComplement_real_of_isSmoothEmbedding_sphereTwo
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ∞ω}
    {e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e) :
    IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e := by
  let _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact isImmersionOfComplement_real_of_isSmoothEmbedding_finrank_succ he (by simp)

noncomputable def realNormalFormPartialHomeomorph
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N} {x₀ : M}
    (h : IsImmersionAtOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f x₀) :
    OpenPartialHomeomorph (M × ℝ) N :=
  (h.domChart.prod (OpenPartialHomeomorph.refl ℝ)).trans
    (h.equiv.toHomeomorph.toOpenPartialHomeomorph.trans h.codChart.symm)

theorem codChart_apply_eq_equiv_domChart_zero
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N} {x₀ : M}
    (h : IsImmersionAtOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f x₀)
    {y : M} (hy : y ∈ h.domChart.source) :
    h.codChart (f y) = h.equiv (h.domChart y, 0) := by
  have hycoord : h.domChart y ∈
      (h.domChart.extend (modelWithCornersSelf ℝ E)).target := by
    simpa [OpenPartialHomeomorph.extend_target] using
      h.domChart.map_source hy
  have hnormal := h.writtenInCharts hycoord
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq] at hnormal
  rw [h.domChart.left_inv hy] at hnormal
  exact hnormal

theorem realNormalFormPartialHomeomorph_zero_mem_source
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N} {x₀ : M}
    (h : IsImmersionAtOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f x₀)
    {y : M} (hy : y ∈ h.domChart.source) :
    (y, 0) ∈ (realNormalFormPartialHomeomorph h).source := by
  rw [realNormalFormPartialHomeomorph, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_source]
  refine ⟨⟨hy, trivial⟩, ?_⟩
  refine ⟨by simp, ?_⟩
  change h.equiv (h.domChart y, 0) ∈ h.codChart.target
  rw [← codChart_apply_eq_equiv_domChart_zero h hy]
  exact h.codChart.map_source (h.source_subset_preimage_source hy)

theorem realNormalFormPartialHomeomorph_apply_zero
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N} {x₀ : M}
    (h : IsImmersionAtOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f x₀)
    {y : M} (hy : y ∈ h.domChart.source) :
    realNormalFormPartialHomeomorph h (y, 0) = f y := by
  change h.codChart.symm (h.equiv (h.domChart y, 0)) = f y
  rw [← codChart_apply_eq_equiv_domChart_zero h hy]
  exact h.codChart.left_inv (h.source_subset_preimage_source hy)

theorem fst_mem_domChart_source_of_mem_realNormalFormPartialHomeomorph_source
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N} {x₀ : M}
    (h : IsImmersionAtOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f x₀)
    {q : M × ℝ} (hq : q ∈ (realNormalFormPartialHomeomorph h).source) :
    q.1 ∈ h.domChart.source := by
  rw [realNormalFormPartialHomeomorph, OpenPartialHomeomorph.trans_source] at hq
  exact hq.1.1

theorem contMDiffOn_realNormalFormPartialHomeomorph
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N} {x₀ : M}
    (h : IsImmersionAtOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f x₀) :
    ContMDiffOn
      ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ E') n
      (realNormalFormPartialHomeomorph h)
      (realNormalFormPartialHomeomorph h).source := by
  intro q hq
  have hqdom : q.1 ∈ h.domChart.source :=
    fst_mem_domChart_source_of_mem_realNormalFormPartialHomeomorph_source h hq
  have hdom : ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) n
      h.domChart q.1 :=
    contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hqdom
  have hprod : ContMDiffAt
      ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ (E × ℝ)) n
      (fun q : M × ℝ ↦ (h.domChart q.1, q.2)) q := by
    rw [contMDiffAt_prod_module_iff]
    constructor
    · exact hdom.comp q
        (contMDiff_fst (I := modelWithCornersSelf ℝ E)
          (J := modelWithCornersSelf ℝ ℝ) (n := n)).contMDiffAt
    · exact (contMDiff_snd (I := modelWithCornersSelf ℝ E)
        (J := modelWithCornersSelf ℝ ℝ) (n := n)).contMDiffAt
  have hequiv : ContMDiffAt
      (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ E') n
      h.equiv (h.domChart q.1, q.2) :=
    h.equiv.contDiff.contMDiff.contMDiffAt
  have hcodmem : h.equiv (h.domChart q.1, q.2) ∈ h.codChart.target := by
    rw [realNormalFormPartialHomeomorph, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source] at hq
    exact hq.2.2
  have hcod : ContMDiffAt (modelWithCornersSelf ℝ E') (modelWithCornersSelf ℝ E') n
      h.codChart.symm (h.equiv (h.domChart q.1, q.2)) :=
    contMDiffAt_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hcodmem
  change ContMDiffWithinAt
    ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ))
    (modelWithCornersSelf ℝ E') n
    (fun q : M × ℝ ↦ h.codChart.symm (h.equiv (h.domChart q.1, q.2)))
    (realNormalFormPartialHomeomorph h).source q
  exact (hcod.comp q (hequiv.comp q hprod)).contMDiffWithinAt

theorem contMDiffOn_symm_realNormalFormPartialHomeomorph
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N} {x₀ : M}
    (h : IsImmersionAtOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f x₀) :
    ContMDiffOn
      (modelWithCornersSelf ℝ E')
      ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ)) n
      (realNormalFormPartialHomeomorph h).symm
      (realNormalFormPartialHomeomorph h).target := by
  intro q hq
  have hqcod : q ∈ h.codChart.source := by
    rw [realNormalFormPartialHomeomorph, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.trans_target] at hq
    exact hq.1.1
  have hcoord : h.equiv.symm (h.codChart q) ∈
      (h.domChart.prod (OpenPartialHomeomorph.refl ℝ)).target := by
    rw [realNormalFormPartialHomeomorph, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.trans_target] at hq
    exact hq.2
  have hfstmem : (h.equiv.symm (h.codChart q)).1 ∈ h.domChart.target := by
    simpa using hcoord.1
  have hcod : ContMDiffAt (modelWithCornersSelf ℝ E') (modelWithCornersSelf ℝ E') n
      h.codChart q :=
    contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hqcod
  have hequiv : ContMDiffAt
      (modelWithCornersSelf ℝ E') (modelWithCornersSelf ℝ (E × ℝ)) n
      h.equiv.symm (h.codChart q) :=
    h.equiv.symm.contDiff.contMDiff.contMDiffAt
  have hpre : ContMDiffAt
      (modelWithCornersSelf ℝ E') (modelWithCornersSelf ℝ (E × ℝ)) n
      (fun z : N ↦ h.equiv.symm (h.codChart z)) q :=
    hequiv.comp q hcod
  have hcomponents :
      ContMDiffAt (modelWithCornersSelf ℝ E') (modelWithCornersSelf ℝ E) n
          (fun z : N ↦ (h.equiv.symm (h.codChart z)).1) q ∧
        ContMDiffAt (modelWithCornersSelf ℝ E') (modelWithCornersSelf ℝ ℝ) n
          (fun z : N ↦ (h.equiv.symm (h.codChart z)).2) q := by
    exact (contMDiffAt_prod_module_iff _).mp hpre
  have hdom : ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) n
      h.domChart.symm (h.equiv.symm (h.codChart q)).1 :=
    contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hfstmem
  change ContMDiffWithinAt
    (modelWithCornersSelf ℝ E')
    ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ)) n
    (fun z : N ↦
      (h.domChart.symm (h.equiv.symm (h.codChart z)).1,
        (h.equiv.symm (h.codChart z)).2))
    (realNormalFormPartialHomeomorph h).target q
  exact ((hdom.comp q hcomponents.1).prodMk hcomponents.2).contMDiffWithinAt

theorem exists_embeddingAdapted_realNormalFormPartialHomeomorph
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N} {x₀ : M}
    (hf : IsEmbedding f)
    (h : IsImmersionAtOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f x₀) :
    ∃ phi : OpenPartialHomeomorph (M × ℝ) N,
      ((∀ {y : M}, y ∈ h.domChart.source →
          (y, 0) ∈ phi.source ∧ phi (y, 0) = f y) ∧
        ∀ q ∈ phi.source, phi q ∈ Set.range f ↔ q.2 = 0) ∧
      ContMDiffOn
        ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ))
        (modelWithCornersSelf ℝ E') n phi phi.source ∧
      ContMDiffOn
        (modelWithCornersSelf ℝ E')
        ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ)) n
        phi.symm phi.target := by
  obtain ⟨W, hWopen, hWpreimage⟩ :=
    hf.isInducing.isOpen_iff.mp h.domChart.open_source
  let normal := realNormalFormPartialHomeomorph h
  let phi := normal.trans (OpenPartialHomeomorph.ofSet W hWopen)
  refine ⟨phi, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    have hyNormal : (y, 0) ∈ normal.source :=
      realNormalFormPartialHomeomorph_zero_mem_source h hy
    have hfyW : f y ∈ W := by
      change y ∈ f ⁻¹' W
      rw [hWpreimage]
      exact hy
    constructor
    · change (y, 0) ∈
        (normal.trans (OpenPartialHomeomorph.ofSet W hWopen)).source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hyNormal, by simpa [normal,
        realNormalFormPartialHomeomorph_apply_zero h hy]⟩
    · change normal (y, 0) = f y
      exact realNormalFormPartialHomeomorph_apply_zero h hy
  · intro q hq
    have hq' : q ∈ normal.source ∧ normal q ∈ W := by
      simpa only [phi, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.ofSet_source, Set.mem_inter_iff, Set.mem_preimage] using hq
    constructor
    · rintro ⟨z, hz⟩
      have hfzW : f z ∈ W := by
        rw [hz]
        exact hq'.2
      have hzdom : z ∈ h.domChart.source := by
        rw [← hWpreimage]
        exact hfzW
      have hzNormal : (z, 0) ∈ normal.source :=
        realNormalFormPartialHomeomorph_zero_mem_source h hzdom
      have hqeq : q = (z, 0) := normal.injOn hq'.1 hzNormal <| by
        rw [show normal (z, 0) = f z by
          exact realNormalFormPartialHomeomorph_apply_zero h hzdom]
        exact hz.symm
      exact congrArg Prod.snd hqeq
    · intro hqzero
      have hqdom : q.1 ∈ h.domChart.source :=
        fst_mem_domChart_source_of_mem_realNormalFormPartialHomeomorph_source h hq'.1
      refine ⟨q.1, ?_⟩
      change f q.1 = normal q
      rw [← realNormalFormPartialHomeomorph_apply_zero h hqdom]
      exact congrArg normal (Prod.ext rfl hqzero.symm)
  · change ContMDiffOn
      ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ E') n normal phi.source
    exact (contMDiffOn_realNormalFormPartialHomeomorph h).mono <| by
      intro q hq
      change q ∈ normal.source ∩ normal ⁻¹' W at hq
      exact hq.1
  · change ContMDiffOn
      (modelWithCornersSelf ℝ E')
      ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ)) n
      normal.symm phi.target
    exact (contMDiffOn_symm_realNormalFormPartialHomeomorph h).mono <| by
      intro q hq
      change q ∈ W ∩ normal.target at hq
      exact hq.2

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CodimensionOneImmersion.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/NormalOrientationCover.lean ======
section


set_option autoImplicit false

open Filter Manifold Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u v w x

namespace DifferentialGeometry.Topology

structure EmbeddingRealNormalAtlas
    {B : Type u} {A : Type v} [TopologicalSpace B] [TopologicalSpace A] (f : B → A) where
  baseSet : B → Set B
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  mem_baseSet_self : ∀ i, i ∈ baseSet i
  chart : B → OpenPartialHomeomorph (B × ℝ) A
  zero_mem_source : ∀ i, ∀ {y}, y ∈ baseSet i → (y, 0) ∈ (chart i).source
  apply_zero : ∀ i, ∀ {y}, y ∈ baseSet i → chart i (y, 0) = f y
  range_iff_zero : ∀ i, ∀ q ∈ (chart i).source, chart i q ∈ Set.range f ↔ q.2 = 0

namespace EmbeddingRealNormalAtlas

variable {B : Type u} {A : Type v} [TopologicalSpace B] [TopologicalSpace A]
  {f : B → A} (C : EmbeddingRealNormalAtlas f)

def transition (i j : B) : OpenPartialHomeomorph (B × ℝ) (B × ℝ) :=
  (C.chart i).trans (C.chart j).symm

theorem zero_mem_transition_source
    {i j y : B} (hyi : y ∈ C.baseSet i) (hyj : y ∈ C.baseSet j) :
    (y, 0) ∈ (C.transition i j).source := by
  rw [transition, OpenPartialHomeomorph.trans_source]
  refine ⟨C.zero_mem_source i hyi, ?_⟩
  change C.chart i (y, 0) ∈ (C.chart j).target
  rw [C.apply_zero i hyi, ← C.apply_zero j hyj]
  exact (C.chart j).map_source (C.zero_mem_source j hyj)

theorem transition_apply_zero
    {i j y : B} (hyi : y ∈ C.baseSet i) (hyj : y ∈ C.baseSet j) :
    C.transition i j (y, 0) = (y, 0) := by
  change (C.chart j).symm (C.chart i (y, 0)) = (y, 0)
  rw [C.apply_zero i hyi, ← C.apply_zero j hyj]
  exact (C.chart j).left_inv (C.zero_mem_source j hyj)

theorem transition_zeroLocus_iff_zero (i j : B) :
    ∀ q ∈ (C.transition i j).source, (C.transition i j q).2 = 0 ↔ q.2 = 0 := by
  intro q hq
  rw [transition, OpenPartialHomeomorph.trans_source] at hq
  have hrSource : (C.chart j).symm (C.chart i q) ∈ (C.chart j).source :=
    (C.chart j).map_target hq.2
  have hright : C.chart j ((C.chart j).symm (C.chart i q)) = C.chart i q :=
    (C.chart j).right_inv hq.2
  calc
    (C.transition i j q).2 = 0 ↔
        C.chart j ((C.chart j).symm (C.chart i q)) ∈ Set.range f := by
          change ((C.chart j).symm (C.chart i q)).2 = 0 ↔ _
          exact (C.range_iff_zero j _ hrSource).symm
    _ ↔ C.chart i q ∈ Set.range f := by rw [hright]
    _ ↔ q.2 = 0 := C.range_iff_zero i q hq.1

def transitionZeroPoint (i j : B)
    (y : {y : B // y ∈ C.baseSet i ∩ C.baseSet j}) :
    OpenPartialHomeomorph.zeroSectionSource (C.transition i j) :=
  ⟨y.1, C.zero_mem_transition_source y.2.1 y.2.2⟩

noncomputable def transitionParity (i j y : B) : Bool := by
  classical
  exact if hy : y ∈ C.baseSet i ∩ C.baseSet j then
      OpenPartialHomeomorph.normalSideFlipAt (C.transition i j)
        (C.transition_zeroLocus_iff_zero i j) (C.transitionZeroPoint i j ⟨y, hy⟩)
    else false

theorem transitionParity_eq_normalSideFlipAt
    {i j y : B} (hy : y ∈ C.baseSet i ∩ C.baseSet j) :
    C.transitionParity i j y =
      OpenPartialHomeomorph.normalSideFlipAt (C.transition i j)
        (C.transition_zeroLocus_iff_zero i j) (C.transitionZeroPoint i j ⟨y, hy⟩) := by
  simp only [transitionParity, dite_eq_left hy]

theorem continuousOn_transitionParity (i j : B) :
    ContinuousOn (C.transitionParity i j) (C.baseSet i ∩ C.baseSet j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let z : {y : B // y ∈ C.baseSet i ∩ C.baseSet j} →
      OpenPartialHomeomorph.zeroSectionSource (C.transition i j) :=
    fun y ↦ C.transitionZeroPoint i j y
  have hz : Continuous z := by
    exact Continuous.subtype_mk continuous_subtype_val _
  have hnormal : Continuous
      (OpenPartialHomeomorph.normalSideFlipAt (C.transition i j)
        (C.transition_zeroLocus_iff_zero i j)) :=
    (OpenPartialHomeomorph.isLocallyConstant_normalSideFlipAt (C.transition i j)
      (C.transition_zeroLocus_iff_zero i j)).continuous
  apply (hnormal.comp hz).congr
  intro y
  simp only [Function.comp_apply, Set.domRestrict_apply, z]
  rw [transitionParity, dite_eq_left y.2]

theorem hasNormalSideFlipAt_transition_self
    {i y : B} (hy : y ∈ C.baseSet i) :
    HasNormalSideFlipAt (C.transition i i) y false := by
  have hySource : (y, 0) ∈ (C.transition i i).source :=
    C.zero_mem_transition_source hy hy
  apply mem_of_superset ((C.transition i i).open_source.mem_nhds hySource)
  intro q hq _
  refine ⟨hq, ?_⟩
  have hq' := hq
  rw [transition, OpenPartialHomeomorph.trans_source] at hq'
  have hfix : C.transition i i q = q := by
    change (C.chart i).symm (C.chart i q) = q
    exact (C.chart i).left_inv hq'.1
  rw [hfix]
  simp

theorem transitionParity_self
    (i : B) {y : B} (hy : y ∈ C.baseSet i) :
    C.transitionParity i i y = false := by
  rw [C.transitionParity_eq_normalSideFlipAt ⟨hy, hy⟩]
  let p := C.transitionZeroPoint i i ⟨y, ⟨hy, hy⟩⟩
  have hcanonical :=
    OpenPartialHomeomorph.hasNormalSideFlipAt_normalSideFlipAt (C.transition i i)
      (C.transition_zeroLocus_iff_zero i i) p
  have hfalse := C.hasNormalSideFlipAt_transition_self hy
  exact (OpenPartialHomeomorph.existsUnique_hasNormalSideFlipAt (C.transition i i)
    p.2 (C.transition_zeroLocus_iff_zero i i)).unique hcanonical hfalse

theorem transition_trans_transition_apply
    {i j k : B} {q : B × ℝ}
    (hq : q ∈ ((C.transition i j).trans (C.transition j k)).source) :
    ((C.transition i j).trans (C.transition j k)) q = C.transition i k q := by
  have hqij : q ∈ (C.transition i j).source := by
    rw [OpenPartialHomeomorph.trans_source] at hq
    exact hq.1
  rw [transition, OpenPartialHomeomorph.trans_source] at hqij
  change (C.chart k).symm
      (C.chart j ((C.chart j).symm (C.chart i q))) =
    (C.chart k).symm (C.chart i q)
  rw [(C.chart j).right_inv hqij.2]

theorem transitionParity_comp
    (i j k : B) {y : B}
    (hy : y ∈ C.baseSet i ∩ C.baseSet j ∩ C.baseSet k) :
    Bool.xor (C.transitionParity i j y) (C.transitionParity j k y) =
      C.transitionParity i k y := by
  rcases hy with ⟨⟨hyi, hyj⟩, hyk⟩
  have hyij : y ∈ C.baseSet i ∩ C.baseSet j := ⟨hyi, hyj⟩
  have hyjk : y ∈ C.baseSet j ∩ C.baseSet k := ⟨hyj, hyk⟩
  have hyik : y ∈ C.baseSet i ∩ C.baseSet k := ⟨hyi, hyk⟩
  rw [C.transitionParity_eq_normalSideFlipAt hyij,
    C.transitionParity_eq_normalSideFlipAt hyjk,
    C.transitionParity_eq_normalSideFlipAt hyik]
  let pij := OpenPartialHomeomorph.normalSideFlipAt (C.transition i j)
    (C.transition_zeroLocus_iff_zero i j) (C.transitionZeroPoint i j ⟨y, hyij⟩)
  let pjk := OpenPartialHomeomorph.normalSideFlipAt (C.transition j k)
    (C.transition_zeroLocus_iff_zero j k) (C.transitionZeroPoint j k ⟨y, hyjk⟩)
  have hij := OpenPartialHomeomorph.hasNormalSideFlipAt_normalSideFlipAt
    (C.transition i j) (C.transition_zeroLocus_iff_zero i j)
    (C.transitionZeroPoint i j ⟨y, hyij⟩)
  have hjk := OpenPartialHomeomorph.hasNormalSideFlipAt_normalSideFlipAt
    (C.transition j k) (C.transition_zeroLocus_iff_zero j k)
    (C.transitionZeroPoint j k ⟨y, hyjk⟩)
  have hjk' : HasNormalSideFlipAt (C.transition j k)
      ((C.transition i j (y, 0)).1) pjk := by
    rw [C.transition_apply_zero hyi hyj]
    exact hjk
  have hcomp : HasNormalSideFlipAt
      ((C.transition i j).trans (C.transition j k)) y (Bool.xor pij pjk) :=
    OpenPartialHomeomorph.hasNormalSideFlipAt_trans (C.transition i j)
      (C.transition j k) (C.zero_mem_transition_source hyi hyj)
      (C.transition_zeroLocus_iff_zero i j) hij hjk'
  have hikCandidate : HasNormalSideFlipAt (C.transition i k) y (Bool.xor pij pjk) :=
    OpenPartialHomeomorph.hasNormalSideFlipAt_of_eqOn
      ((C.transition i j).trans (C.transition j k)) (C.transition i k)
      (C.zero_mem_transition_source hyi hyk)
      (fun q hq _ ↦ C.transition_trans_transition_apply hq) hcomp
  have hik := OpenPartialHomeomorph.hasNormalSideFlipAt_normalSideFlipAt
    (C.transition i k) (C.transition_zeroLocus_iff_zero i k)
    (C.transitionZeroPoint i k ⟨y, hyik⟩)
  exact (OpenPartialHomeomorph.existsUnique_hasNormalSideFlipAt (C.transition i k)
    (C.zero_mem_transition_source hyi hyk) (C.transition_zeroLocus_iff_zero i k)).unique
      hikCandidate hik

def toBoolCocycle : BoolCocycle B B where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := id
  mem_baseSet_at := C.mem_baseSet_self
  parity := C.transitionParity
  parity_self := C.transitionParity_self
  continuousOn_parity := C.continuousOn_transitionParity
  parity_comp := C.transitionParity_comp

end EmbeddingRealNormalAtlas

noncomputable def embeddingAdaptedRealNormalChart
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f)
    (i : M) : OpenPartialHomeomorph (M × ℝ) N :=
  Classical.choose (exists_embeddingAdapted_realNormalFormPartialHomeomorph hf (h i))

theorem embeddingAdaptedRealNormalChart_spec
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f)
    (i : M) :
    (∀ {y : M}, y ∈ (h i).domChart.source →
      (y, 0) ∈ (embeddingAdaptedRealNormalChart hf h i).source ∧
        embeddingAdaptedRealNormalChart hf h i (y, 0) = f y) ∧
    ∀ q ∈ (embeddingAdaptedRealNormalChart hf h i).source,
      embeddingAdaptedRealNormalChart hf h i q ∈ Set.range f ↔ q.2 = 0 :=
  (Classical.choose_spec (exists_embeddingAdapted_realNormalFormPartialHomeomorph hf (h i))).1

theorem contMDiffOn_embeddingAdaptedRealNormalChart
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f)
    (i : M) :
    ContMDiffOn
      ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ E') n
      (embeddingAdaptedRealNormalChart hf h i)
      (embeddingAdaptedRealNormalChart hf h i).source :=
  (Classical.choose_spec (exists_embeddingAdapted_realNormalFormPartialHomeomorph hf (h i))).2.1

theorem contMDiffOn_symm_embeddingAdaptedRealNormalChart
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f)
    (i : M) :
    ContMDiffOn
      (modelWithCornersSelf ℝ E')
      ((modelWithCornersSelf ℝ E).prod (modelWithCornersSelf ℝ ℝ)) n
      (embeddingAdaptedRealNormalChart hf h i).symm
      (embeddingAdaptedRealNormalChart hf h i).target :=
  (Classical.choose_spec (exists_embeddingAdapted_realNormalFormPartialHomeomorph hf (h i))).2.2

noncomputable def embeddingRealNormalAtlasOfIsImmersionOfComplement
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f) :
    EmbeddingRealNormalAtlas f where
  baseSet i := (h i).domChart.source
  isOpen_baseSet i := (h i).domChart.open_source
  mem_baseSet_self i := (h i).mem_domChart_source
  chart i := embeddingAdaptedRealNormalChart hf h i
  zero_mem_source i _y hy := (embeddingAdaptedRealNormalChart_spec hf h i).1 hy |>.1
  apply_zero i _y hy := (embeddingAdaptedRealNormalChart_spec hf h i).1 hy |>.2
  range_iff_zero i q hq := (embeddingAdaptedRealNormalChart_spec hf h i).2 q hq

noncomputable def normalOrientationBoolCocycle
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f) :
    BoolCocycle M M :=
  (embeddingRealNormalAtlasOfIsImmersionOfComplement hf h).toBoolCocycle

theorem isCoveringMap_normalOrientation
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f) :
    IsCoveringMap (normalOrientationBoolCocycle hf h).toFiberBundleCore.proj :=
  (normalOrientationBoolCocycle hf h).isCoveringMap_proj

theorem exists_continuous_section_normalOrientation
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f)
    (x₀ : M) (side₀ : Bool) :
    ∃ s : C(M, (normalOrientationBoolCocycle hf h).toFiberBundleCore.TotalSpace),
      Function.RightInverse s (normalOrientationBoolCocycle hf h).toFiberBundleCore.proj :=
  (normalOrientationBoolCocycle hf h).exists_continuous_section x₀ side₀

noncomputable def smoothSphereNormalOrientationBoolCocycle
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {n : ℕ∞ω} {e : SphereTwo → N}
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e) :
    BoolCocycle SphereTwo SphereTwo :=
  normalOrientationBoolCocycle he.isEmbedding
    (isImmersionOfComplement_real_of_isSmoothEmbedding_sphereTwo he)

theorem isCoveringMap_smoothSphereNormalOrientation
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {n : ℕ∞ω} {e : SphereTwo → N}
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e) :
    IsCoveringMap (smoothSphereNormalOrientationBoolCocycle he).toFiberBundleCore.proj :=
  (smoothSphereNormalOrientationBoolCocycle he).isCoveringMap_proj

theorem exists_continuous_section_smoothSphereNormalOrientation
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {n : ℕ∞ω} {e : SphereTwo → N}
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e)
    (x₀ : SphereTwo) (side₀ : Bool) :
    ∃ s : C(SphereTwo,
        (smoothSphereNormalOrientationBoolCocycle he).toFiberBundleCore.TotalSpace),
      Function.RightInverse s
        (smoothSphereNormalOrientationBoolCocycle he).toFiberBundleCore.proj := by
  let _ : LocallyPathConnectedSpace SphereTwo :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) SphereTwo
  exact (smoothSphereNormalOrientationBoolCocycle he).exists_continuous_section x₀ side₀

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/NormalOrientationCover.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothNormalAtlas.lean ======
section


set_option autoImplicit false

open Filter Manifold Set SignType Topology
open scoped Manifold ContDiff

noncomputable section

universe u v w x y z

namespace DifferentialGeometry.Topology

theorem deriv_pos_of_eventually_realNormalSide_eq_of_ne_zero
    {g : ℝ → ℝ}
    (hroot : g 0 = 0)
    (hside : ∀ᶠ t in nhds (0 : ℝ),
      t ≠ 0 → realNormalSide (g t) = realNormalSide t)
    (hderiv : deriv g 0 ≠ 0) :
    0 < deriv g 0 := by
  rcases lt_or_gt_of_ne hderiv with hneg | hpos
  · have hsign : ∀ᶠ t in nhds (0 : ℝ),
        sign (g t) = sign (0 - t) :=
      eventually_nhdsWithin_sign_eq_of_deriv_neg hneg hroot
    have hall := hside.and hsign
    obtain ⟨a, b, hzero, hab⟩ := hall.exists_Ioo_subset
    let t : ℝ := b / 2
    have ht : t ∈ Ioo a b := by
      dsimp [t]
      constructor <;> linarith [hzero.1, hzero.2]
    have htpos : 0 < t := by
      dsimp [t]
      linarith [hzero.2]
    have htne : t ≠ 0 := htpos.ne'
    have hsideAt := (hab ht).1 htne
    have hnonneg : 0 ≤ g t :=
      realNormalSide_eq_false_iff.mp
        (hsideAt.trans (realNormalSide_eq_false_of_pos htpos))
    have hsignAt := (hab ht).2
    have hnegOut : g t < 0 := by
      rw [← sign_eq_neg_one_iff, hsignAt]
      exact sign_eq_neg_one_iff.mpr (by linarith)
    exact ((not_lt_of_ge hnonneg) hnegOut).elim
  · exact hpos

namespace OpenPartialHomeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def normalDeriv
    (e : OpenPartialHomeomorph (X × ℝ) (Y × ℝ)) (x : X) : ℝ :=
  deriv (fun t : ℝ ↦ (e (x, t)).2) 0

theorem normalDeriv_pos_of_hasNormalSideFlipAt_of_ne_zero
    (e : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    {x : X}
    (hroot : (e (x, 0)).2 = 0)
    (hflip : HasNormalSideFlipAt e x false)
    (hne : normalDeriv e x ≠ 0) :
    0 < normalDeriv e x := by
  apply deriv_pos_of_eventually_realNormalSide_eq_of_ne_zero hroot
  · have htime := hflip.curry_nhds.self_of_nhds
    filter_upwards [htime] with t ht htne
    simpa using (ht htne).2
  · exact hne

set_option backward.isDefEq.respectTransparency false in
theorem normalDeriv_ne_zero_of_isLocalDiffeomorphAt_of_eventuallyEq_zeroSection
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {B : Type w} [TopologicalSpace B] [ChartedSpace H B]
    {I : ModelWithCorners ℝ E H}
    (e : OpenPartialHomeomorph (B × ℝ) (B × ℝ))
    {x : B}
    (hloc : IsLocalDiffeomorphAt
      (I.prod (modelWithCornersSelf ℝ ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) 1 e (x, 0))
    (hfix : (fun y : B ↦ e (y, 0)) =ᶠ[nhds x] fun y ↦ (y, 0)) :
    normalDeriv e x ≠ 0 := by
  let IB := I
  let IP := IB.prod (modelWithCornersSelf ℝ ℝ)
  have heDiff : MDifferentiableAt IP IP e (x, 0) :=
    hloc.mdifferentiableAt one_ne_zero
  have hzeroDiff : MDifferentiableAt IB IP (fun y : B ↦ (y, (0 : ℝ))) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hfixDeriv :
      mfderiv IB IP (fun y : B ↦ e (y, 0)) x =
        mfderiv IB IP (fun y : B ↦ (y, (0 : ℝ))) x :=
    hfix.mfderiv_eq
  have hchain :
      mfderiv IB IP (fun y : B ↦ e (y, 0)) x =
        (mfderiv IP IP e (x, 0)).comp
          (mfderiv IB IP (fun y : B ↦ (y, (0 : ℝ))) x) := by
    exact mfderiv_comp x heDiff hzeroDiff
  have hzeroDeriv :
      mfderiv IB IP (fun y : B ↦ (y, (0 : ℝ))) x =
        ContinuousLinearMap.inl ℝ E ℝ := by
    exact mfderiv_prod_left
  have hfix_apply (v : TangentSpace IB x) :
      mfderiv IP IP e (x, 0)
          (mfderiv IB IP (fun y : B ↦ (y, (0 : ℝ))) x v) =
        mfderiv IB IP (fun y : B ↦ (y, (0 : ℝ))) x v := by
    calc
      _ = mfderiv IB IP (fun y : B ↦ e (y, 0)) x v :=
        (DFunLike.congr_fun hchain v).symm
      _ = _ := DFunLike.congr_fun hfixDeriv v
  let oneT : TangentSpace (modelWithCornersSelf ℝ ℝ) (0 : ℝ) := by
    change ℝ
    exact 1
  let normalT : TangentSpace IP (x, (0 : ℝ)) := by
    change E × ℝ
    exact (0, 1)
  have hnormalDeriv :
      normalDeriv e x = (mfderiv IP IP e (x, 0) normalT).2 := by
    let c : ℝ → B × ℝ := fun t ↦ (x, t)
    have hcDiff : MDifferentiableAt (modelWithCornersSelf ℝ ℝ) IP c 0 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hecDiff : MDifferentiableAt (modelWithCornersSelf ℝ ℝ) IP
        (fun t : ℝ ↦ e (x, t)) 0 :=
      heDiff.comp 0 hcDiff
    have hsndDiff : MDifferentiableAt (modelWithCornersSelf ℝ ℝ)
        (modelWithCornersSelf ℝ ℝ)
        (fun t : ℝ ↦ (e (x, t)).2) 0 :=
      mdifferentiableAt_snd.comp 0 hecDiff
    have hcurveDeriv :
        mfderiv (modelWithCornersSelf ℝ ℝ) IP c 0 =
          ContinuousLinearMap.inr ℝ E ℝ := by
      exact mfderiv_prod_right
    have hcurveDerivOne :
        mfderiv (modelWithCornersSelf ℝ ℝ) IP c 0 oneT = normalT := by
      rw [hcurveDeriv]
      rfl
    change deriv (fun t : ℝ ↦ (e (x, t)).2) 0 = _
    calc
      deriv (fun t : ℝ ↦ (e (x, t)).2) 0 =
          NormedSpace.fromTangentSpace ((e (x, 0)).2)
            (mfderiv (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ)
              (fun t : ℝ ↦ (e (x, t)).2) 0 oneT) := by
                rw [mfderiv_eq_fderiv]
                rfl
      _ = (mfderiv (modelWithCornersSelf ℝ ℝ) IP
            (fun t : ℝ ↦ e (x, t)) 0 oneT).2 := by
              have hcomp :=
                mfderiv_comp_apply 0 mdifferentiableAt_snd hecDiff oneT
              rw [mfderiv_snd] at hcomp
              exact congrArg (NormedSpace.fromTangentSpace ((e (x, 0)).2)) hcomp
      _ = (mfderiv IP IP e (x, 0)
          (mfderiv (modelWithCornersSelf ℝ ℝ) IP c 0 oneT)).2 := by
              congr 1
              simpa [c, Function.comp_def] using
                (mfderiv_comp_apply 0 heDiff hcDiff oneT)
      _ = (mfderiv IP IP e (x, 0) normalT).2 := by rw [hcurveDerivOne]
  intro hnormalZero
  let L : (E × ℝ) ≃L[ℝ] (E × ℝ) := by
    exact hloc.mfderivToContinuousLinearEquiv one_ne_zero
  have hLnormal_eq : L (0, 1) = mfderiv IP IP e (x, 0) normalT := rfl
  have hLsnd : (L (0, 1)).2 = 0 := by
    rw [hLnormal_eq, ← hnormalDeriv]
    exact hnormalZero
  let vT : TangentSpace IB x := by
    change E
    exact (L (0, 1)).1
  let v : E := (L (0, 1)).1
  have hzero_v :
      mfderiv IB IP (fun y : B ↦ (y, (0 : ℝ))) x vT =
        (show TangentSpace IP (x, (0 : ℝ)) from by
          change E × ℝ
          exact (v, 0)) := by
    rw [hzeroDeriv]
    rfl
  have hLv : L (v, 0) = (v, 0) := by
    change mfderiv IP IP e (x, 0) (v, 0) = (v, 0)
    calc
      _ = mfderiv IP IP e (x, 0)
          (mfderiv IB IP (fun y : B ↦ (y, (0 : ℝ))) x vT) := by
            congr 1
            exact hzero_v.symm
      _ = mfderiv IB IP (fun y : B ↦ (y, (0 : ℝ))) x vT := hfix_apply vT
      _ = _ := hzero_v
  have hLnormal : L (0, 1) = (v, 0) := by
    apply Prod.ext
    · rfl
    · exact hLsnd
  have heq : (v, (0 : ℝ)) = (0, 1) :=
    L.injective (hLv.trans hLnormal.symm)
  exact zero_ne_one (congrArg Prod.snd heq)

end OpenPartialHomeomorph

structure SmoothEmbeddingRealNormalAtlas
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type x} [TopologicalSpace G]
    {B : Type y} [TopologicalSpace B] [ChartedSpace H B]
    {A : Type z} [TopologicalSpace A] [ChartedSpace G A]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (n : ℕ∞ω) (f : B → A) extends EmbeddingRealNormalAtlas f where
  contMDiffOn_chart : ∀ i,
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) J n (chart i) (chart i).source
  contMDiffOn_chart_symm : ∀ i,
    ContMDiffOn J (I.prod (modelWithCornersSelf ℝ ℝ)) n
      (chart i).symm (chart i).target

namespace SmoothEmbeddingRealNormalAtlas

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type x} [TopologicalSpace G]
    {B : Type y} [TopologicalSpace B] [ChartedSpace H B]
    {A : Type z} [TopologicalSpace A] [ChartedSpace G A]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {n : ℕ∞ω} {f : B → A}
    (C : SmoothEmbeddingRealNormalAtlas I J n f)

theorem contMDiffOn_transition (i j : B) :
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) n
      (C.toEmbeddingRealNormalAtlas.transition i j)
      (C.toEmbeddingRealNormalAtlas.transition i j).source := by
  rw [EmbeddingRealNormalAtlas.transition, OpenPartialHomeomorph.trans_source]
  exact (C.contMDiffOn_chart_symm j).comp
    ((C.contMDiffOn_chart i).mono inter_subset_left) inter_subset_right

theorem contMDiffOn_transition_symm (i j : B) :
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) n
      (C.toEmbeddingRealNormalAtlas.transition i j).symm
      (C.toEmbeddingRealNormalAtlas.transition i j).target := by
  simpa [EmbeddingRealNormalAtlas.transition] using C.contMDiffOn_transition j i

theorem isLocalDiffeomorphAt_transition
    {m : ℕ∞ω} (hmn : m ≤ n)
    {i j : B} {q : B × ℝ}
    (hq : q ∈ (C.toEmbeddingRealNormalAtlas.transition i j).source) :
    IsLocalDiffeomorphAt
      (I.prod (modelWithCornersSelf ℝ ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) m
      (C.toEmbeddingRealNormalAtlas.transition i j) q := by
  let Φ : PartialDiffeomorph
      (I.prod (modelWithCornersSelf ℝ ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) (B × ℝ) (B × ℝ) m := {
    toPartialEquiv := (C.toEmbeddingRealNormalAtlas.transition i j).toPartialEquiv
    open_source := (C.toEmbeddingRealNormalAtlas.transition i j).open_source
    open_target := (C.toEmbeddingRealNormalAtlas.transition i j).open_target
    contMDiffOn_toFun := (C.contMDiffOn_transition i j).of_le hmn
    contMDiffOn_invFun := (C.contMDiffOn_transition_symm i j).of_le hmn }
  exact Φ.isLocalDiffeomorphAt _ _ _ hq

theorem transition_zeroSection_eventuallyEq
    {i j x : B} (hxi : x ∈ C.baseSet i) (hxj : x ∈ C.baseSet j) :
    (fun y : B ↦ C.toEmbeddingRealNormalAtlas.transition i j (y, 0)) =ᶠ[nhds x]
      fun y ↦ (y, 0) := by
  have hbase : C.baseSet i ∩ C.baseSet j ∈ nhds x :=
    (C.isOpen_baseSet i).inter (C.isOpen_baseSet j) |>.mem_nhds ⟨hxi, hxj⟩
  filter_upwards [hbase] with y hy
  exact C.toEmbeddingRealNormalAtlas.transition_apply_zero hy.1 hy.2

theorem normalDeriv_transition_ne_zero
    (hn : (1 : ℕ∞ω) ≤ n)
    {i j x : B} (hxi : x ∈ C.baseSet i) (hxj : x ∈ C.baseSet j) :
    OpenPartialHomeomorph.normalDeriv
      (C.toEmbeddingRealNormalAtlas.transition i j) x ≠ 0 := by
  apply OpenPartialHomeomorph.normalDeriv_ne_zero_of_isLocalDiffeomorphAt_of_eventuallyEq_zeroSection
    (I := I)
  · exact C.isLocalDiffeomorphAt_transition hn
      (C.toEmbeddingRealNormalAtlas.zero_mem_transition_source hxi hxj)
  · exact C.transition_zeroSection_eventuallyEq hxi hxj

theorem normalDeriv_transition_pos_of_hasNormalSideFlipAt_of_ne_zero
    {i j x : B}
    (hxi : x ∈ C.baseSet i) (hxj : x ∈ C.baseSet j)
    (hflip : HasNormalSideFlipAt
      (C.toEmbeddingRealNormalAtlas.transition i j) x false)
    (hne : OpenPartialHomeomorph.normalDeriv
      (C.toEmbeddingRealNormalAtlas.transition i j) x ≠ 0) :
    0 < OpenPartialHomeomorph.normalDeriv
      (C.toEmbeddingRealNormalAtlas.transition i j) x := by
  apply OpenPartialHomeomorph.normalDeriv_pos_of_hasNormalSideFlipAt_of_ne_zero _
  · simpa using congrArg Prod.snd
      (C.toEmbeddingRealNormalAtlas.transition_apply_zero hxi hxj)
  · exact hflip
  · exact hne

theorem normalDeriv_transition_pos_of_hasNormalSideFlipAt
    (hn : (1 : ℕ∞ω) ≤ n)
    {i j x : B}
    (hxi : x ∈ C.baseSet i) (hxj : x ∈ C.baseSet j)
    (hflip : HasNormalSideFlipAt
      (C.toEmbeddingRealNormalAtlas.transition i j) x false) :
    0 < OpenPartialHomeomorph.normalDeriv
      (C.toEmbeddingRealNormalAtlas.transition i j) x :=
  C.normalDeriv_transition_pos_of_hasNormalSideFlipAt_of_ne_zero hxi hxj hflip
    (C.normalDeriv_transition_ne_zero hn hxi hxj)

theorem normalDeriv_transition_pos_of_transitionParity_eq_false
    (hn : (1 : ℕ∞ω) ≤ n)
    {i j x : B}
    (hxi : x ∈ C.baseSet i) (hxj : x ∈ C.baseSet j)
    (hparity : C.toEmbeddingRealNormalAtlas.transitionParity i j x = false) :
    0 < OpenPartialHomeomorph.normalDeriv
      (C.toEmbeddingRealNormalAtlas.transition i j) x := by
  have hoverlap : x ∈ C.baseSet i ∩ C.baseSet j := ⟨hxi, hxj⟩
  rw [C.toEmbeddingRealNormalAtlas.transitionParity_eq_normalSideFlipAt hoverlap] at hparity
  have hflip := OpenPartialHomeomorph.hasNormalSideFlipAt_normalSideFlipAt
    (C.toEmbeddingRealNormalAtlas.transition i j)
    (C.toEmbeddingRealNormalAtlas.transition_zeroLocus_iff_zero i j)
    (C.toEmbeddingRealNormalAtlas.transitionZeroPoint i j ⟨x, hoverlap⟩)
  rw [hparity] at hflip
  exact C.normalDeriv_transition_pos_of_hasNormalSideFlipAt hn hxi hxj hflip

end SmoothEmbeddingRealNormalAtlas

noncomputable def smoothEmbeddingRealNormalAtlasOfIsImmersionOfComplement
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type x} [TopologicalSpace N] [ChartedSpace E' N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsEmbedding f)
    (h : IsImmersionOfComplement ℝ
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f) :
    SmoothEmbeddingRealNormalAtlas
      (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E') n f where
  toEmbeddingRealNormalAtlas := embeddingRealNormalAtlasOfIsImmersionOfComplement hf h
  contMDiffOn_chart := contMDiffOn_embeddingAdaptedRealNormalChart hf h
  contMDiffOn_chart_symm := contMDiffOn_symm_embeddingAdaptedRealNormalChart hf h

noncomputable def smoothSphereEmbeddingRealNormalAtlas
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {n : ℕ∞ω} {e : SphereTwo → N}
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e) :
    SmoothEmbeddingRealNormalAtlas
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e :=
  smoothEmbeddingRealNormalAtlasOfIsImmersionOfComplement he.isEmbedding
    (isImmersionOfComplement_real_of_isSmoothEmbedding_sphereTwo he)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothNormalAtlas.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothNormalReorientation.lean ======
section


set_option autoImplicit false

open Filter Manifold Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u v w x y z

namespace DifferentialGeometry.Topology

theorem realNormalSide_neg {t : ℝ} (ht : t ≠ 0) :
    realNormalSide (-t) = Bool.xor (realNormalSide t) true := by
  rcases lt_or_gt_of_ne ht with htneg | htpos
  · rw [realNormalSide_eq_true_of_neg htneg,
      realNormalSide_eq_false_of_pos (neg_pos.mpr htneg)]
    decide
  · rw [realNormalSide_eq_false_of_pos htpos,
      realNormalSide_eq_true_of_neg (neg_neg_of_pos htpos)]
    decide

namespace OpenPartialHomeomorph

def normalFlip (X : Type*) [TopologicalSpace X] :
    Bool → OpenPartialHomeomorph (X × ℝ) (X × ℝ)
  | false => OpenPartialHomeomorph.refl _
  | true => ((Homeomorph.refl X).prodCongr (Homeomorph.neg ℝ)).toOpenPartialHomeomorph

@[simp]
theorem normalFlip_apply
    {X : Type*} [TopologicalSpace X] (side : Bool) (q : X × ℝ) :
    normalFlip X side q = (q.1, if side then -q.2 else q.2) := by
  cases side <;> rfl

@[simp]
theorem normalFlip_symm_apply
    {X : Type*} [TopologicalSpace X] (side : Bool) (q : X × ℝ) :
    (normalFlip X side).symm q = normalFlip X side q := by
  cases side <;> rfl

@[simp]
theorem normalFlip_source
    {X : Type*} [TopologicalSpace X] (side : Bool) :
    (normalFlip X side).source = Set.univ := by
  cases side <;> rfl

@[simp]
theorem normalFlip_target
    {X : Type*} [TopologicalSpace X] (side : Bool) :
    (normalFlip X side).target = Set.univ := by
  cases side <;> rfl

theorem normalFlip_apply_zero
    {X : Type*} [TopologicalSpace X] (side : Bool) (x : X) :
    normalFlip X side (x, 0) = (x, 0) := by
  cases side <;> simp

theorem normalFlip_zeroLocus_iff_zero
    {X : Type*} [TopologicalSpace X] (side : Bool) :
    ∀ q ∈ (normalFlip X side).source,
      (normalFlip X side q).2 = 0 ↔ q.2 = 0 := by
  intro q _
  cases side <;> simp

theorem hasNormalSideFlipAt_normalFlip
    {X : Type*} [TopologicalSpace X] (side : Bool) (x : X) :
    HasNormalSideFlipAt (normalFlip X side) x side := by
  filter_upwards [] with q hqne
  refine ⟨by simp, ?_⟩
  cases side with
  | false => simp
  | true => simpa using realNormalSide_neg hqne

theorem hasNormalSideFlipAt_normalFlip_symm
    {X : Type*} [TopologicalSpace X] (side : Bool) (x : X) :
    HasNormalSideFlipAt (normalFlip X side).symm x side := by
  apply hasNormalSideFlipAt_of_eqOn (normalFlip X side) (normalFlip X side).symm
  · change (x, 0) ∈ (normalFlip X side).target
    rw [normalFlip_target]
    exact mem_univ _
  · intro q _ _
    exact (normalFlip_symm_apply side q).symm
  · exact hasNormalSideFlipAt_normalFlip side x

theorem contMDiff_normalFlip
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {B : Type w} [TopologicalSpace B] [ChartedSpace H B]
    (I : ModelWithCorners ℝ E H) (n : ℕ∞ω) (side : Bool) :
    ContMDiff (I.prod (modelWithCornersSelf ℝ ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) n
      (normalFlip B side) := by
  cases side with
  | false =>
      change ContMDiff (I.prod (modelWithCornersSelf ℝ ℝ))
        (I.prod (modelWithCornersSelf ℝ ℝ)) n (fun q : B × ℝ ↦ q)
      exact contMDiff_id
  | true =>
      change ContMDiff (I.prod (modelWithCornersSelf ℝ ℝ))
        (I.prod (modelWithCornersSelf ℝ ℝ)) n
        (fun q : B × ℝ ↦ (q.1, -q.2))
      exact (contMDiff_fst (I := I) (J := modelWithCornersSelf ℝ ℝ)).prodMk
        (contMDiff_snd (I := I) (J := modelWithCornersSelf ℝ ℝ)).neg

end OpenPartialHomeomorph

namespace EmbeddingRealNormalAtlas

variable {B : Type u} {A : Type v} [TopologicalSpace B] [TopologicalSpace A]
  {f : B → A}

abbrev Coorientation (C : EmbeddingRealNormalAtlas f) := C.toBoolCocycle.Coorientation

namespace Coorientation

variable {C : EmbeddingRealNormalAtlas f} (O : C.Coorientation)

def centerSide (i : B) : Bool :=
  O.coord i ⟨i, C.mem_baseSet_self i⟩

def baseSet (i : B) : Set B :=
  Subtype.val '' {y : C.baseSet i | O.coord i y = O.centerSide i}

theorem isOpen_baseSet (i : B) : IsOpen (O.baseSet i) := by
  apply (C.isOpen_baseSet i).isOpenMap_subtype_val
  exact ((IsLocallyConstant.iff_continuous _).2 (O.coord i).continuous).isOpen_fiber _

theorem mem_baseSet_self (i : B) : i ∈ O.baseSet i := by
  exact ⟨⟨i, C.mem_baseSet_self i⟩, rfl, rfl⟩

theorem mem_original_baseSet {i x : B} (hx : x ∈ O.baseSet i) :
    x ∈ C.baseSet i := by
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

theorem coord_eq_centerSide {i x : B} (hx : x ∈ O.baseSet i) :
    O.coord i ⟨x, O.mem_original_baseSet hx⟩ = O.centerSide i := by
  obtain ⟨y, hy, hxy⟩ := hx
  subst x
  exact hy

def reorientedAtlas : EmbeddingRealNormalAtlas f where
  baseSet := O.baseSet
  isOpen_baseSet := O.isOpen_baseSet
  mem_baseSet_self := O.mem_baseSet_self
  chart i := (OpenPartialHomeomorph.normalFlip B (O.centerSide i)).trans (C.chart i)
  zero_mem_source i _y hy := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    simpa using C.zero_mem_source i (O.mem_original_baseSet hy)
  apply_zero i _y hy := by
    change C.chart i
      (OpenPartialHomeomorph.normalFlip B (O.centerSide i) (_y, 0)) = f _y
    rw [OpenPartialHomeomorph.normalFlip_apply_zero]
    exact C.apply_zero i (O.mem_original_baseSet hy)
  range_iff_zero i q hq := by
    rw [OpenPartialHomeomorph.trans_source] at hq
    change C.chart i (OpenPartialHomeomorph.normalFlip B (O.centerSide i) q) ∈
        Set.range f ↔ q.2 = 0
    rw [C.range_iff_zero i _ hq.2]
    cases O.centerSide i <;> simp

theorem reorientedAtlas_transitionParity_eq_false
    {i j x : B} (hxi : x ∈ O.baseSet i) (hxj : x ∈ O.baseSet j) :
    O.reorientedAtlas.transitionParity i j x = false := by
  let si := O.centerSide i
  let sj := O.centerSide j
  let Ri := OpenPartialHomeomorph.normalFlip B si
  let Rj := OpenPartialHomeomorph.normalFlip B sj
  let e := C.transition i j
  let composite := (Ri.trans e).trans Rj.symm
  have hxiOld : x ∈ C.baseSet i := O.mem_original_baseSet hxi
  have hxjOld : x ∈ C.baseSet j := O.mem_original_baseSet hxj
  have hoverlap : x ∈ C.baseSet i ∩ C.baseSet j := ⟨hxiOld, hxjOld⟩
  have heFlip : HasNormalSideFlipAt e x (C.transitionParity i j x) := by
    rw [C.transitionParity_eq_normalSideFlipAt hoverlap]
    exact OpenPartialHomeomorph.hasNormalSideFlipAt_normalSideFlipAt e
      (C.transition_zeroLocus_iff_zero i j) (C.transitionZeroPoint i j ⟨x, hoverlap⟩)
  have hRiFlip : HasNormalSideFlipAt Ri x si := by
    exact OpenPartialHomeomorph.hasNormalSideFlipAt_normalFlip si x
  have hfirstFlip : HasNormalSideFlipAt (Ri.trans e) x
      (Bool.xor si (C.transitionParity i j x)) := by
    apply OpenPartialHomeomorph.hasNormalSideFlipAt_trans Ri e
    · simp [Ri]
    · exact OpenPartialHomeomorph.normalFlip_zeroLocus_iff_zero si
    · exact hRiFlip
    · simpa [Ri, e] using heFlip
  have hxfirst : (x, 0) ∈ (Ri.trans e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp [Ri], ?_⟩
    simpa [Ri, e] using C.zero_mem_transition_source hxiOld hxjOld
  have hfirstZero : ∀ q ∈ (Ri.trans e).source,
      ((Ri.trans e) q).2 = 0 ↔ q.2 = 0 :=
    OpenPartialHomeomorph.zeroLocus_iff_zero_trans Ri e
      (OpenPartialHomeomorph.normalFlip_zeroLocus_iff_zero si)
      (C.transition_zeroLocus_iff_zero i j)
  have hRjFlip : HasNormalSideFlipAt Rj.symm ((Ri.trans e (x, 0)).1) sj := by
    have h := OpenPartialHomeomorph.hasNormalSideFlipAt_normalFlip_symm sj x
    simpa [Ri, e, Rj, OpenPartialHomeomorph.trans_apply,
      C.transition_apply_zero hxiOld hxjOld] using h
  have hcompositeFlip : HasNormalSideFlipAt composite x
      (Bool.xor (Bool.xor si (C.transitionParity i j x)) sj) := by
    exact OpenPartialHomeomorph.hasNormalSideFlipAt_trans (Ri.trans e) Rj.symm
      hxfirst hfirstZero hfirstFlip hRjFlip
  have hbool : Bool.xor (Bool.xor si (C.transitionParity i j x)) sj = false := by
    dsimp [si, sj]
    rw [← O.coord_eq_centerSide hxi, ← O.coord_eq_centerSide hxj]
    rw [O.coord_change i j x hxiOld hxjOld]
    exact Bool.xor_self _
  have hcompositeFalse : HasNormalSideFlipAt composite x false := by
    rw [← hbool]
    exact hcompositeFlip
  have hnewSource : (x, 0) ∈ (O.reorientedAtlas.transition i j).source :=
    O.reorientedAtlas.zero_mem_transition_source hxi hxj
  have hnewFlip : HasNormalSideFlipAt (O.reorientedAtlas.transition i j) x false := by
    apply OpenPartialHomeomorph.hasNormalSideFlipAt_of_eqOn composite
      (O.reorientedAtlas.transition i j) hnewSource
    · intro q _ _
      change Rj.symm (C.chart j |>.symm (C.chart i (Ri q))) =
        Rj.symm (C.chart j |>.symm (C.chart i (Ri q)))
      rfl
    · exact hcompositeFalse
  rw [O.reorientedAtlas.transitionParity_eq_normalSideFlipAt ⟨hxi, hxj⟩]
  have hcanonical := OpenPartialHomeomorph.hasNormalSideFlipAt_normalSideFlipAt
    (O.reorientedAtlas.transition i j)
    (O.reorientedAtlas.transition_zeroLocus_iff_zero i j)
    (O.reorientedAtlas.transitionZeroPoint i j ⟨x, ⟨hxi, hxj⟩⟩)
  exact (OpenPartialHomeomorph.existsUnique_hasNormalSideFlipAt
    (O.reorientedAtlas.transition i j) hnewSource
    (O.reorientedAtlas.transition_zeroLocus_iff_zero i j)).unique hcanonical hnewFlip

end Coorientation
end EmbeddingRealNormalAtlas

structure CoorientedSmoothEmbeddingRealNormalAtlas
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type x} [TopologicalSpace G]
    {B : Type y} [TopologicalSpace B] [ChartedSpace H B]
    {A : Type z} [TopologicalSpace A] [ChartedSpace G A]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (n : ℕ∞ω) (f : B → A) extends SmoothEmbeddingRealNormalAtlas I J n f where
  transitionParity_eq_false : ∀ i j x,
    x ∈ toEmbeddingRealNormalAtlas.baseSet i →
    x ∈ toEmbeddingRealNormalAtlas.baseSet j →
    toEmbeddingRealNormalAtlas.transitionParity i j x = false

namespace SmoothEmbeddingRealNormalAtlas

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type x} [TopologicalSpace G]
    {B : Type y} [TopologicalSpace B] [ChartedSpace H B]
    {A : Type z} [TopologicalSpace A] [ChartedSpace G A]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {n : ℕ∞ω} {f : B → A}
    (C : SmoothEmbeddingRealNormalAtlas I J n f)

def reorientedAtlas
    (O : C.toEmbeddingRealNormalAtlas.Coorientation) :
    SmoothEmbeddingRealNormalAtlas I J n f where
  toEmbeddingRealNormalAtlas := O.reorientedAtlas
  contMDiffOn_chart i := by
    rw [EmbeddingRealNormalAtlas.Coorientation.reorientedAtlas,
      OpenPartialHomeomorph.trans_source]
    exact (C.contMDiffOn_chart i).comp
      (OpenPartialHomeomorph.contMDiff_normalFlip I n (O.centerSide i)).contMDiffOn
      inter_subset_right
  contMDiffOn_chart_symm i := by
    have hflip : ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ))
        (I.prod (modelWithCornersSelf ℝ ℝ)) n
        (OpenPartialHomeomorph.normalFlip B (O.centerSide i)).symm
        (OpenPartialHomeomorph.normalFlip B (O.centerSide i)).target := by
      rw [OpenPartialHomeomorph.normalFlip_target]
      intro q _
      exact ((OpenPartialHomeomorph.contMDiff_normalFlip (B := B) I n
        (O.centerSide i)).contMDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦
            OpenPartialHomeomorph.normalFlip_symm_apply (O.centerSide i) y)).contMDiffWithinAt
    change ContMDiffOn J (I.prod (modelWithCornersSelf ℝ ℝ)) n
      ((C.toEmbeddingRealNormalAtlas.chart i).symm.trans
        (OpenPartialHomeomorph.normalFlip B (O.centerSide i)).symm)
      ((C.toEmbeddingRealNormalAtlas.chart i).target ∩
        (C.toEmbeddingRealNormalAtlas.chart i).symm ⁻¹'
          (OpenPartialHomeomorph.normalFlip B (O.centerSide i)).target)
    exact hflip.comp ((C.contMDiffOn_chart_symm i).mono inter_subset_left) inter_subset_right

def coorientedAtlas
    (O : C.toEmbeddingRealNormalAtlas.Coorientation) :
    CoorientedSmoothEmbeddingRealNormalAtlas I J n f where
  toSmoothEmbeddingRealNormalAtlas := C.reorientedAtlas O
  transitionParity_eq_false _i _j _x hxi hxj :=
    O.reorientedAtlas_transitionParity_eq_false hxi hxj

theorem nonempty_coorientedAtlas
    (C : SmoothEmbeddingRealNormalAtlas I J n f)
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (b₀ : B) (side₀ : Bool) :
    Nonempty (CoorientedSmoothEmbeddingRealNormalAtlas I J n f) := by
  obtain ⟨O⟩ := BoolCocycle.nonempty_coorientation
    (C.toEmbeddingRealNormalAtlas).toBoolCocycle b₀ side₀
  exact ⟨coorientedAtlas C O⟩

end SmoothEmbeddingRealNormalAtlas

namespace CoorientedSmoothEmbeddingRealNormalAtlas

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type x} [TopologicalSpace G]
    {B : Type y} [TopologicalSpace B] [ChartedSpace H B]
    {A : Type z} [TopologicalSpace A] [ChartedSpace G A]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {n : ℕ∞ω} {f : B → A}
    (C : CoorientedSmoothEmbeddingRealNormalAtlas I J n f)

theorem normalDeriv_transition_pos
    (hn : (1 : ℕ∞ω) ≤ n)
    {i j x : B}
    (hxi : x ∈ C.toEmbeddingRealNormalAtlas.baseSet i)
    (hxj : x ∈ C.toEmbeddingRealNormalAtlas.baseSet j) :
    0 < OpenPartialHomeomorph.normalDeriv
      (C.toEmbeddingRealNormalAtlas.transition i j) x :=
  C.toSmoothEmbeddingRealNormalAtlas.normalDeriv_transition_pos_of_transitionParity_eq_false
    hn hxi hxj (C.transitionParity_eq_false i j x hxi hxj)

end CoorientedSmoothEmbeddingRealNormalAtlas

theorem nonempty_coorientedSmoothSphereEmbeddingRealNormalAtlas
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {n : ℕ∞ω} {e : SphereTwo → N}
    (he : IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e) :
    Nonempty (CoorientedSmoothEmbeddingRealNormalAtlas
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) n e) := by
  let _ : LocallyPathConnectedSpace SphereTwo :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) SphereTwo
  exact SmoothEmbeddingRealNormalAtlas.nonempty_coorientedAtlas
    (C := smoothSphereEmbeddingRealNormalAtlas he)
    (b₀ := Classical.arbitrary SphereTwo) (side₀ := false)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothNormalReorientation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothTransverseSection.lean ======
section


set_option autoImplicit false

open Bundle Filter Manifold Set Topology
open scoped Bundle Manifold ContDiff

noncomputable section

universe u v w x y z

namespace DifferentialGeometry.Topology

namespace OpenPartialHomeomorph

set_option backward.isDefEq.respectTransparency false in
theorem normalDeriv_eq_snd_mfderiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {B : Type w} [TopologicalSpace B] [ChartedSpace H B]
    {I : ModelWithCorners ℝ E H}
    (e : OpenPartialHomeomorph (B × ℝ) (B × ℝ)) {x : B}
    (he : MDifferentiableAt (I.prod (modelWithCornersSelf ℝ ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) e (x, 0)) :
    normalDeriv e x =
      (mfderiv (I.prod (modelWithCornersSelf ℝ ℝ))
        (I.prod (modelWithCornersSelf ℝ ℝ)) e (x, 0) (0, 1)).2 := by
  let oneT : TangentSpace (modelWithCornersSelf ℝ ℝ) (0 : ℝ) := by
    change ℝ
    exact 1
  let normalT : TangentSpace (I.prod (modelWithCornersSelf ℝ ℝ)) (x, (0 : ℝ)) := by
    change E × ℝ
    exact (0, 1)
  let c : ℝ → B × ℝ := fun t ↦ (x, t)
  have hcDiff : MDifferentiableAt (modelWithCornersSelf ℝ ℝ)
      (I.prod (modelWithCornersSelf ℝ ℝ)) c 0 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hecDiff : MDifferentiableAt (modelWithCornersSelf ℝ ℝ)
      (I.prod (modelWithCornersSelf ℝ ℝ)) (fun t : ℝ ↦ e (x, t)) 0 :=
    he.comp 0 hcDiff
  have hsndDiff : MDifferentiableAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) (fun t : ℝ ↦ (e (x, t)).2) 0 :=
    mdifferentiableAt_snd.comp 0 hecDiff
  have hcurveDeriv :
      mfderiv (modelWithCornersSelf ℝ ℝ) (I.prod (modelWithCornersSelf ℝ ℝ)) c 0 =
        ContinuousLinearMap.inr ℝ E ℝ := by
    exact mfderiv_prod_right
  have hcurveDerivOne :
      mfderiv (modelWithCornersSelf ℝ ℝ) (I.prod (modelWithCornersSelf ℝ ℝ)) c 0 oneT =
        normalT := by
    rw [hcurveDeriv]
    rfl
  change deriv (fun t : ℝ ↦ (e (x, t)).2) 0 = _
  calc
    deriv (fun t : ℝ ↦ (e (x, t)).2) 0 =
        NormedSpace.fromTangentSpace ((e (x, 0)).2)
          (mfderiv (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ)
            (fun t : ℝ ↦ (e (x, t)).2) 0 oneT) := by
              rw [mfderiv_eq_fderiv]
              rfl
    _ = (mfderiv (modelWithCornersSelf ℝ ℝ) (I.prod (modelWithCornersSelf ℝ ℝ))
          (fun t : ℝ ↦ e (x, t)) 0 oneT).2 := by
            have hcomp := mfderiv_comp_apply 0 mdifferentiableAt_snd hecDiff oneT
            rw [mfderiv_snd] at hcomp
            exact congrArg (NormedSpace.fromTangentSpace ((e (x, 0)).2)) hcomp
    _ = (mfderiv (I.prod (modelWithCornersSelf ℝ ℝ))
          (I.prod (modelWithCornersSelf ℝ ℝ)) e (x, 0)
            (mfderiv (modelWithCornersSelf ℝ ℝ)
              (I.prod (modelWithCornersSelf ℝ ℝ)) c 0 oneT)).2 := by
            congr 1
            simpa [c, Function.comp_def] using
              (mfderiv_comp_apply 0 he hcDiff oneT)
    _ = _ := by rw [hcurveDerivOne]; rfl

end OpenPartialHomeomorph

namespace SmoothEmbeddingRealNormalAtlas

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type x} [TopologicalSpace G]
    {B : Type y} [TopologicalSpace B] [ChartedSpace H B]
    {A : Type z} [TopologicalSpace A] [ChartedSpace G A]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {n : ℕ∞ω} {f : B → A}

theorem contMDiff (C : SmoothEmbeddingRealNormalAtlas I J n f) : ContMDiff I J n f := by
  intro x
  let R := SmoothEmbeddingRealNormalAtlas.toEmbeddingRealNormalAtlas C
  let z : B → B × ℝ := fun y ↦ (y, 0)
  have hz : ContMDiff I (I.prod (modelWithCornersSelf ℝ ℝ)) n z :=
    contMDiff_id.prodMk contMDiff_const
  have hlocal : ContMDiffOn I J n (fun y ↦ R.chart x (z y)) (R.baseSet x) :=
    (C.contMDiffOn_chart x).comp hz.contMDiffOn
      (fun y hy ↦ R.zero_mem_source x hy)
  have heq : (fun y ↦ R.chart x (z y)) =ᶠ[nhds x] f := by
    apply eventually_of_mem ((R.isOpen_baseSet x).mem_nhds (R.mem_baseSet_self x))
    intro y hy
    exact R.apply_zero x hy
  exact (hlocal.contMDiffAt
    ((R.isOpen_baseSet x).mem_nhds (R.mem_baseSet_self x))).congr_of_eventuallyEq heq.symm

noncomputable def continuousMap (C : SmoothEmbeddingRealNormalAtlas I J n f) : C(B, A) :=
  ⟨f, C.contMDiff.continuous⟩

end SmoothEmbeddingRealNormalAtlas

namespace CoorientedSmoothEmbeddingRealNormalAtlas

variable
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type x} [TopologicalSpace G]
    {B : Type y} [TopologicalSpace B] [ChartedSpace H B]
    {A : Type z} [TopologicalSpace A] [ChartedSpace G A]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {n : ℕ∞ω} {m : ℕ∞} {f : B → A}
    (C : CoorientedSmoothEmbeddingRealNormalAtlas I J n f)

abbrev normalAtlas : EmbeddingRealNormalAtlas f :=
  SmoothEmbeddingRealNormalAtlas.toEmbeddingRealNormalAtlas
    (CoorientedSmoothEmbeddingRealNormalAtlas.toSmoothEmbeddingRealNormalAtlas C)

noncomputable def continuousMap : C(B, A) :=
  SmoothEmbeddingRealNormalAtlas.continuousMap
    (CoorientedSmoothEmbeddingRealNormalAtlas.toSmoothEmbeddingRealNormalAtlas C)

noncomputable def localNormal (i y : B) : TangentSpace J (f y) :=
  mfderiv (I.prod (modelWithCornersSelf ℝ ℝ)) J (C.normalAtlas.chart i) (y, 0) (0, 1)

noncomputable def positiveNormalFunctional (x : B) : TangentSpace J (f x) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp
    (mfderiv J (I.prod (modelWithCornersSelf ℝ ℝ))
      (C.normalAtlas.chart x).symm (f x))

def positiveNormalHalfSpace (x : B) : Set (TangentSpace J (f x)) :=
  C.positiveNormalFunctional x ⁻¹' Ioi 0

theorem convex_positiveNormalHalfSpace (x : B) :
    Convex ℝ (C.positiveNormalHalfSpace x) :=
  (convex_Ioi 0).linear_preimage (C.positiveNormalFunctional x).toLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiff_normalInput [IsManifold I 1 B] :
    ContMDiff I (I.prod (modelWithCornersSelf ℝ ℝ)).tangent (m : ℕ∞ω)
      (fun y : B ↦
        (⟨(y, (0 : ℝ)), (0, 1)⟩ :
          TangentBundle (I.prod (modelWithCornersSelf ℝ ℝ)) (B × ℝ))) := by
  let oneT : TangentSpace (modelWithCornersSelf ℝ ℝ) (0 : ℝ) := by
    change ℝ
    exact 1
  let q : B → (TangentBundle I B) ×
      (TangentBundle (modelWithCornersSelf ℝ ℝ) ℝ) :=
    fun y ↦ (⟨y, 0⟩, ⟨0, oneT⟩)
  have hzero : ContMDiff I I.tangent (m : ℕ∞ω)
      (Bundle.zeroSection E (TangentSpace I : B → Type _)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I)
  have hq : ContMDiff I
      (I.tangent.prod (modelWithCornersSelf ℝ ℝ).tangent) (m : ℕ∞ω) q :=
    hzero.prodMk contMDiff_const
  have hequiv := contMDiff_equivTangentBundleProd_symm
    (I := I) (I' := modelWithCornersSelf ℝ ℝ) (M := B) (M' := ℝ) (n := (m : ℕ∞ω))
  exact (hequiv.comp hq).congr fun y ↦ rfl

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffOn_localNormal
    [IsManifold I ∞ B] [IsManifold J ∞ A]
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (i : B) :
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ F)) (m : ℕ∞ω)
      (fun y ↦ (⟨y, C.localNormal i y⟩ :
        TotalSpace F (C.continuousMap *ᵖ (TangentSpace J : A → Type _))))
      (C.normalAtlas.baseSet i) := by
  let R := C.normalAtlas
  let S := CoorientedSmoothEmbeddingRealNormalAtlas.toSmoothEmbeddingRealNormalAtlas C
  let IP := I.prod (modelWithCornersSelf ℝ ℝ)
  let fMap : C^(m : ℕ∞ω)⟮I, B; J, A⟯ :=
    ⟨C.continuousMap, by
      simpa [continuousMap, SmoothEmbeddingRealNormalAtlas.continuousMap] using
        S.contMDiff.of_le (le_self_add.trans hmn)⟩
  let hTangent : ContMDiffVectorBundle (m : ℕ∞ω) F
      (TangentSpace J : A → Type _) J := inferInstance
  let : ContMDiffVectorBundle (m : ℕ∞ω) F
      (C.continuousMap *ᵖ (TangentSpace J : A → Type _)) I :=
    ContMDiffVectorBundle.pullback (F := F) (E := (TangentSpace J : A → Type _)) I fMap
  let q : B → TangentBundle IP (B × ℝ) :=
    fun y ↦ ⟨(y, 0), (0, 1)⟩
  let t : B → TangentBundle J A :=
    fun y ↦ tangentMapWithin IP J (R.chart i) (R.chart i).source (q y)
  have htangent : ContMDiffOn IP.tangent J.tangent (m : ℕ∞ω)
      (tangentMapWithin IP J (R.chart i) (R.chart i).source)
      (π (E × ℝ) (TangentSpace IP) ⁻¹' (R.chart i).source) :=
    (S.contMDiffOn_chart i).contMDiffOn_tangentMapWithin hmn
      (R.chart i).open_source.uniqueMDiffOn
  have hq : ContMDiff I IP.tangent (m : ℕ∞ω) q :=
    contMDiff_normalInput (I := I) (m := m)
  have ht : ContMDiffOn I J.tangent (m : ℕ∞ω) t (R.baseSet i) :=
    htangent.comp hq.contMDiffOn fun y hy ↦ R.zero_mem_source i hy
  intro y₀ hy₀
  let e := trivializationAt F (TangentSpace J) (f y₀)
  let ep := e.pullback C.continuousMap
  let : MemTrivializationAtlas ep := ⟨by
    exact ⟨e, inferInstance, rfl⟩⟩
  have hy₀e : y₀ ∈ ep.baseSet := by
    change f y₀ ∈ e.baseSet
    exact mem_baseSet_trivializationAt F (TangentSpace J) (f y₀)
  rw [ep.contMDiffWithinAt_section (R.baseSet i) hy₀e]
  have ht₀ : t y₀ = ⟨f y₀, C.localNormal i y₀⟩ := by
    refine TotalSpace.ext (R.apply_zero i hy₀) ?_
    apply heq_of_eq
    change mfderivWithin IP J (R.chart i) (R.chart i).source (y₀, 0) (0, 1) =
      mfderiv IP J (R.chart i) (y₀, 0) (0, 1)
    rw [mfderivWithin_of_mem_nhds]
    exact (R.chart i).open_source.mem_nhds (R.zero_mem_source i hy₀)
  have ht₀source : t y₀ ∈ e.source := by
    rw [ht₀]
    exact e.mem_source.mpr (mem_baseSet_trivializationAt F (TangentSpace J) (f y₀))
  have heAt : ContMDiffAt J.tangent J.tangent (m : ℕ∞ω) e (t y₀) :=
    (e.contMDiffOn (n := (m : ℕ∞ω))).contMDiffAt (e.open_source.mem_nhds ht₀source)
  have hcoord : ContMDiffWithinAt I (modelWithCornersSelf ℝ F) (m : ℕ∞ω)
      (fun y ↦ (e (t y)).2) (R.baseSet i) y₀ :=
    contMDiffAt_snd.comp_contMDiffWithinAt y₀
      (heAt.comp_contMDiffWithinAt y₀ (ht y₀ hy₀))
  apply hcoord.congr
  · intro y hy
    have hty : t y = ⟨f y, C.localNormal i y⟩ := by
      refine TotalSpace.ext (R.apply_zero i hy) ?_
      apply heq_of_eq
      change mfderivWithin IP J (R.chart i) (R.chart i).source (y, 0) (0, 1) =
        mfderiv IP J (R.chart i) (y, 0) (0, 1)
      rw [mfderivWithin_of_mem_nhds]
      exact (R.chart i).open_source.mem_nhds (R.zero_mem_source i hy)
    simp only [ep, Bundle.Trivialization.pullback_apply]
    rw [hty]
    rfl
  · simp only [ep, Bundle.Trivialization.pullback_apply]
    rw [ht₀]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem localNormal_mem_positiveNormalHalfSpace
    (hn : (1 : ℕ∞ω) ≤ n) {i y : B} (hy : y ∈ C.normalAtlas.baseSet i) :
    C.localNormal i y ∈ C.positiveNormalHalfSpace y := by
  let R := C.normalAtlas
  let S := CoorientedSmoothEmbeddingRealNormalAtlas.toSmoothEmbeddingRealNormalAtlas C
  let IP := I.prod (modelWithCornersSelf ℝ ℝ)
  let normalT : TangentSpace IP (y, (0 : ℝ)) := by
    change E × ℝ
    exact (0, 1)
  have hySelf : y ∈ R.baseSet y := R.mem_baseSet_self y
  have hsource : (y, 0) ∈ (R.transition i y).source :=
    R.zero_mem_transition_source hy hySelf
  have htransDiff : MDifferentiableAt IP IP (R.transition i y) (y, 0) :=
    (S.isLocalDiffeomorphAt_transition hn hsource).mdifferentiableAt one_ne_zero
  have hchartDiff : MDifferentiableAt IP J (R.chart i) (y, 0) :=
    ((S.contMDiffOn_chart i) (y, 0) (R.zero_mem_source i hy)).mdifferentiableWithinAt
        (lt_of_lt_of_le zero_lt_one hn).ne' |>.mdifferentiableAt
          ((R.chart i).open_source.mem_nhds (R.zero_mem_source i hy))
  have hinvDiff : MDifferentiableAt J IP (R.chart y).symm (f y) := by
    have hfy : f y ∈ (R.chart y).target := by
      rw [← R.apply_zero y hySelf]
      exact (R.chart y).map_source (R.zero_mem_source y hySelf)
    exact ((S.contMDiffOn_chart_symm y) (f y) hfy)
      |>.mdifferentiableWithinAt (lt_of_lt_of_le zero_lt_one hn).ne'
      |>.mdifferentiableAt ((R.chart y).open_target.mem_nhds hfy)
  have happly : R.chart i (y, 0) = f y := R.apply_zero i hy
  have hchain := mfderiv_comp_apply_of_eq (I := IP) (I' := J) (I'' := IP)
    (f := R.chart i) (g := (R.chart y).symm) (x := (y, 0))
      hinvDiff hchartDiff happly normalT
  have hchain' :
      mfderiv IP IP (R.transition i y) (y, 0) normalT =
        mfderiv J IP (R.chart y).symm (f y)
          (mfderiv IP J (R.chart i) (y, 0) normalT) := by
    simpa [EmbeddingRealNormalAtlas.transition, Function.comp_def] using hchain
  have hnormal := OpenPartialHomeomorph.normalDeriv_eq_snd_mfderiv
    (I := I) (R.transition i y) htransDiff
  have hnormal' : OpenPartialHomeomorph.normalDeriv (R.transition i y) y =
      (mfderiv IP IP (R.transition i y) (y, 0) normalT).2 := by
    simpa [normalT] using hnormal
  change 0 < C.positiveNormalFunctional y (C.localNormal i y)
  rw [show C.positiveNormalFunctional y (C.localNormal i y) =
      OpenPartialHomeomorph.normalDeriv (R.transition i y) y by
    rw [hnormal']
    change ((mfderiv J IP (R.chart y).symm (f y))
      ((mfderiv IP J (R.chart i) (y, 0)) normalT)).2 = _
    exact congrArg Prod.snd hchain'.symm]
  exact C.normalDeriv_transition_pos hn hy hySelf

set_option backward.isDefEq.respectTransparency false in
theorem positiveNormalFunctional_mfderiv_eq_zero
    (hn : (1 : ℕ∞ω) ≤ n) (x : B) (v : TangentSpace I x) :
    C.positiveNormalFunctional x (mfderiv I J f x v) = 0 := by
  let R := C.normalAtlas
  let S := CoorientedSmoothEmbeddingRealNormalAtlas.toSmoothEmbeddingRealNormalAtlas C
  let IP := I.prod (modelWithCornersSelf ℝ ℝ)
  let z : B → B × ℝ := fun y ↦ (y, 0)
  have hx : x ∈ R.baseSet x := R.mem_baseSet_self x
  have hlocal : (fun y ↦ (R.chart x).symm (f y)) =ᶠ[nhds x] z := by
    apply eventually_of_mem ((R.isOpen_baseSet x).mem_nhds hx)
    intro y hy
    change (R.chart x).symm (f y) = (y, 0)
    rw [← R.apply_zero x hy]
    exact (R.chart x).left_inv (R.zero_mem_source x hy)
  have hderivEq :
      mfderiv I IP (fun y ↦ (R.chart x).symm (f y)) x = mfderiv I IP z x :=
    hlocal.mfderiv_eq
  have hfDiff : MDifferentiableAt I J f x :=
    (S.contMDiff.contMDiffAt.mdifferentiableWithinAt
      (lt_of_lt_of_le zero_lt_one hn).ne').mdifferentiableAt univ_mem
  have hfx : f x ∈ (R.chart x).target := by
    rw [← R.apply_zero x hx]
    exact (R.chart x).map_source (R.zero_mem_source x hx)
  have hinvDiff : MDifferentiableAt J IP (R.chart x).symm (f x) :=
    ((S.contMDiffOn_chart_symm x) (f x) hfx)
      |>.mdifferentiableWithinAt (lt_of_lt_of_le zero_lt_one hn).ne'
      |>.mdifferentiableAt ((R.chart x).open_target.mem_nhds hfx)
  have hchain := mfderiv_comp_apply (I := I) (I' := J) (I'' := IP)
    (f := f) (g := (R.chart x).symm) (x := x) hinvDiff hfDiff v
  change (mfderiv J IP (R.chart x).symm (f x) (mfderiv I J f x v)).2 = 0
  rw [← hchain]
  change (mfderiv I IP (fun y ↦ (R.chart x).symm (f y)) x v).2 = 0
  rw [hderivEq, show mfderiv I IP z x = ContinuousLinearMap.inl ℝ E ℝ by
    exact mfderiv_prod_left]
  rfl

theorem not_mem_range_mfderiv_of_mem_positiveNormalHalfSpace
    (hn : (1 : ℕ∞ω) ≤ n) {x : B} {v : TangentSpace J (f x)}
    (hv : v ∈ C.positiveNormalHalfSpace x) :
    v ∉ Set.range (mfderiv I J f x) := by
  intro hvRange
  obtain ⟨w, rfl⟩ := hvRange
  have hpos : 0 < C.positiveNormalFunctional x (mfderiv I J f x w) := hv
  rw [C.positiveNormalFunctional_mfderiv_eq_zero hn x w] at hpos
  exact lt_irrefl 0 hpos

theorem exists_contMDiffSection_mem_positiveNormalHalfSpace
    [FiniteDimensional ℝ E] [IsManifold I ∞ B] [IsManifold J ∞ A]
    [SigmaCompactSpace B] [T2Space B]
    (hmn : (m : ℕ∞ω) + 1 ≤ n) :
    ∃ s : Cₛ^(m : ℕ∞ω)⟮I; F,
        C.continuousMap *ᵖ (TangentSpace J : A → Type _)⟯,
      ∀ x : B, s x ∈ C.positiveNormalHalfSpace x := by
  let R := C.normalAtlas
  have hn : (1 : ℕ∞ω) ≤ n := by
    exact (by simp : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1) |>.trans hmn
  let : ∀ x : B,
      AddCommGroup ((C.continuousMap *ᵖ (TangentSpace J : A → Type _)) x) :=
    fun x ↦ inferInstanceAs (AddCommGroup (TangentSpace J (f x)))
  apply exists_contMDiffSection_forall_mem_convex_of_local I
    (C.continuousMap *ᵖ (TangentSpace J : A → Type _))
    C.positiveNormalHalfSpace C.convex_positiveNormalHalfSpace
  intro x₀
  exact ⟨R.baseSet x₀, (R.isOpen_baseSet x₀).mem_nhds (R.mem_baseSet_self x₀),
    C.localNormal x₀, C.contMDiffOn_localNormal hmn x₀,
    fun y hy ↦ C.localNormal_mem_positiveNormalHalfSpace hn hy⟩

theorem exists_contMDiff_transverseSection
    [FiniteDimensional ℝ E] [IsManifold I ∞ B] [IsManifold J ∞ A]
    [SigmaCompactSpace B] [T2Space B]
    (hmn : (m : ℕ∞ω) + 1 ≤ n) :
    ∃ s : Cₛ^(m : ℕ∞ω)⟮I; F,
        C.continuousMap *ᵖ (TangentSpace J : A → Type _)⟯,
      (∀ x : B, s x ∈ C.positiveNormalHalfSpace x) ∧
      (∀ x : B, s x ∉ Set.range (mfderiv I J f x)) := by
  obtain ⟨s, hs⟩ := C.exists_contMDiffSection_mem_positiveNormalHalfSpace hmn
  have hn : (1 : ℕ∞ω) ≤ n :=
    (by simp : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1) |>.trans hmn
  exact ⟨s, hs, fun x ↦ C.not_mem_range_mfderiv_of_mem_positiveNormalHalfSpace hn (hs x)⟩

end CoorientedSmoothEmbeddingRealNormalAtlas

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothTransverseSection.lean ======
