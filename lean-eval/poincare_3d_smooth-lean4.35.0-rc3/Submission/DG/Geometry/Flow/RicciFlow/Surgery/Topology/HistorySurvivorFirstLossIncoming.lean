-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFirstLoss.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFirstLossIncoming.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
import Submission.DG.Topology.Embedding.Lift
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarTime
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceForwardScalar
import Submission.DG.Topology.Manifold.SmoothEmbeddingOpenTarget
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingReciprocal

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFirstLoss.lean ======
section


noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace

universe u
variable {H : ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {i : Fin H.eventCount} {hle : first ≤ i.castSucc}
  {p : (H.stage i.castSucc).Carrier}

def append (A : BackwardPointTrace H first i.castSucc hle p)
    (q : (H.stage i.succ).Carrier) (hcross : (H.event i).RegularCrossing p q) :
    BackwardPointTrace H first i.succ (hle.trans i.castSucc_lt_succ.le) q where
  point k hf hl := if hki : k = i.succ then hki ▸ q else
    A.point k hf (by
      apply Fin.le_iff_val_le_val.mpr
      have hlt : k < i.succ := lt_of_le_of_ne hl hki
      exact Nat.le_of_lt_succ hlt)
  endpoint_eq := by simp only [dite_true]
  crossing j hf hl := by
    by_cases hji : j = i
    · subst j
      have hne : i.castSucc ≠ i.succ := ne_of_lt i.castSucc_lt_succ
      simpa only [dite_eq_right hne, dite_eq_left True.intro, A.endpoint_eq] using hcross
    · have hcast : j.castSucc ≠ i.succ := by
        intro he
        have hlt := j.castSucc_lt_succ
        rw [he] at hlt
        exact (not_lt_of_ge hl) hlt
      have hsucc : j.succ ≠ i.succ := fun he => hji (Fin.succ_injective _ he)
      have hlast : j.succ ≤ i.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        have hlt : j.succ < i.succ := lt_of_le_of_ne hl hsucc
        exact Nat.le_of_lt_succ hlt
      simpa only [dite_eq_right hcast, dite_eq_right hsucc] using A.crossing j hf hlast

@[simp] theorem append_point_before
    (A : BackwardPointTrace H first i.castSucc hle p)
    (q : (H.stage i.succ).Carrier) (hcross : (H.event i).RegularCrossing p q)
    (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ i.castSucc) :
    (A.append q hcross).point j hf (hl.trans i.castSucc_lt_succ.le) = A.point j hf hl := by
  have hne : j ≠ i.succ := ne_of_lt (hl.trans_lt i.castSucc_lt_succ)
  simp only [append, dite_eq_right hne]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.BackwardPointTrace

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] {I : ModelWithCorners ℝ E Y}
  {X : Type v} [TopologicalSpace X] [ChartedSpace Y X]

theorem exists_backwardSurvivor_chart_of_point_traces
    (J : X → (H.stage first).Carrier) (hJ : ContMDiff I ThreeModel ∞ J)
    (f : X → (H.stage last).Carrier)
    (A : ∀ x, BackwardPointTrace H first last hle (f x))
    (hfirst : ∀ x, (A x).point first le_rfl hle = J x) :
    ∃ Ξ : X → H.backwardSurvivorDomain first last hle,
      ContMDiff I ThreeModel ∞ Ξ ∧
      (∀ x, (Ξ x).val = f x) ∧
      (∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ξ x) = J x) ∧
      ∀ (j : Fin (H.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) (x : X),
        H.backwardSurvivorMap first last hle j hf hl (Ξ x) = (A x).point j hf hl := by
  let F := H.backwardSurvivorMap first last hle first le_rfl hle
  have hF := H.backwardSurvivorMap_isSmoothEmbedding first last hle first le_rfl hle
  have hrange : range J ⊆ range F := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨f x, ⟨A x⟩⟩, ?_⟩
    exact (H.backwardSurvivorMap_eq_point first last hle first le_rfl hle
      ⟨f x, ⟨A x⟩⟩ (A x)).trans (hfirst x)
  let Ξ := hF.lift J hrange
  have heq (x : X) : Ξ x = ⟨f x, ⟨A x⟩⟩ := by
    apply hF.isEmbedding.injective
    exact (hF.comp_lift hrange x).trans
      ((hfirst x).symm.trans
        (H.backwardSurvivorMap_eq_point first last hle first le_rfl hle
          ⟨f x, ⟨A x⟩⟩ (A x)).symm)
  refine ⟨Ξ, hF.contMDiff_lift hJ hrange, ?_, hF.comp_lift hrange, ?_⟩
  · intro x
    rw [heq]
  · intro j hf hl x
    rw [heq]
    exact H.backwardSurvivorMap_eq_point first last hle j hf hl ⟨f x, ⟨A x⟩⟩ (A x)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory


namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {X : Type v}

theorem exists_first_event_of_not_subset_backwardSurvivorMap_range
    (J : X → (H.stage first).Carrier)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ¬ range J ⊆ range (H.backwardSurvivorMap first i.succ
        (hf.trans i.castSucc_lt_succ.le) first le_rfl (hf.trans i.castSucc_lt_succ.le)) := by
  classical
  let bad : Finset (Fin (H.eventCount + 1)) := Finset.univ.filter fun k =>
    ∃ hk : first ≤ k, k ≤ last ∧
      ¬ range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)
  have hbad : bad.Nonempty := ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, le_rfl, hnot⟩⟩
  obtain ⟨k, hkbad, hminimal⟩ := Finset.exists_min_image bad id hbad
  obtain ⟨hfk, hkl, hkn⟩ := (Finset.mem_filter.mp hkbad).2
  have hself : range J ⊆ range (H.backwardSurvivorMap first first le_rfl first le_rfl le_rfl) := by
    rintro _ ⟨x, rfl⟩
    let z : H.backwardSurvivorDomain first first le_rfl :=
      ⟨J x, ⟨BackwardPointTrace.singleton H first (J x)⟩⟩
    exact ⟨z, H.backwardSurvivorMap_last first first le_rfl z⟩
  have hne : first ≠ k := by
    intro he
    apply hkn
    subst k
    exact hself
  have hlt : first < k := lt_of_le_of_ne hfk hne
  obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt ((Fin.zero_le first).trans_lt hlt))
  subst k
  have hf : first ≤ i.castSucc := by
    apply Fin.le_iff_val_le_val.mpr
    exact Nat.le_of_lt_succ hlt
  refine ⟨i, hf, hkl, ?_, hkn⟩
  intro j hj hji
  by_contra hn
  have hjbad : j ∈ bad := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hj, hji.trans (i.castSucc_lt_succ.le.trans hkl), hn⟩
  have hmin := hminimal j hjbad
  have hjlt : j < i.succ := hji.trans_lt i.castSucc_lt_succ
  exact (not_le_of_gt hjlt) hmin

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] {I : ModelWithCorners ℝ E Y} [I.Boundaryless]
  {X : Type v} [TopologicalSpace X] [ChartedSpace Y X] [IsManifold I ∞ X]

theorem exists_first_event_without_regularCrossing
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorDomain first i.castSucc hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x) = J x) ∧
        ∃ x : X, ∀ q : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing (Ξ x).val q := by
  classical
  obtain ⟨i, hf, hl, hpast, hfail⟩ :=
    H.exists_first_event_of_not_subset_backwardSurvivorMap_range first last hle J hnot
  let F := H.backwardSurvivorMap first i.castSucc hf first le_rfl hf
  have hF := H.backwardSurvivorMap_isSmoothEmbedding first i.castSucc hf first le_rfl hf
  have hrange : range J ⊆ range F := hpast i.castSucc hf le_rfl
  let Ξ := hF.lift J hrange
  have hbirth (x : X) : F (Ξ x) = J x := hF.comp_lift hrange x
  refine ⟨i, hf, hl, hpast, Ξ, hF.isSmoothEmbedding_lift hJ (by simp) hrange, hbirth, ?_⟩
  by_contra hcross
  push Not at hcross
  choose q hq using hcross
  apply hfail
  rintro _ ⟨x, rfl⟩
  let A : BackwardPointTrace H first i.castSucc hf (Ξ x).val := Classical.choice (Ξ x).property
  let B := A.append (q x) (hq x)
  refine ⟨⟨q x, ⟨B⟩⟩, ?_⟩
  have hBx := H.backwardSurvivorMap_eq_point first i.succ
    (hf.trans i.castSucc_lt_succ.le) first le_rfl (hf.trans i.castSucc_lt_succ.le)
      ⟨q x, ⟨B⟩⟩ B
  have hAx := H.backwardSurvivorMap_eq_point first i.castSucc hf first le_rfl hf (Ξ x) A
  exact hBx.trans ((BackwardPointTrace.append_point_before A (q x) (hq x)
    first le_rfl hf).trans (hAx.symm.trans (hbirth x)))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory


noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {X : Type v}

theorem exists_regularCrossing_of_backwardSurvivor_initial_eq
    (J : X → (H.stage first).Carrier)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (Ξ : X → H.backwardSurvivorTerminalFace first i hf)
    (hbirth : ∀ x,
      H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x)
    (x : X) (endpoint : (H.stage last).Carrier)
    (A : BackwardPointTrace H first last hle endpoint)
    (hA : A.point first le_rfl hle = J x) :
    (H.event i).RegularCrossing (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val
      (A.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) := by
  let B := A.restrictLast hf (i.castSucc_lt_succ.le.trans hl)
  let C : BackwardPointTrace H first i.castSucc hf (Ξ x).val.val :=
    Classical.choice (Ξ x).val.property
  have hfirst : B.point first le_rfl hf = C.point first le_rfl hf := by
    exact hA.trans ((hbirth x).symm.trans
      (H.backwardSurvivorMap_eq_point first i.castSucc hf first le_rfl hf (Ξ x).val C))
  have he := B.endpoint_eq_of_point_first_eq C hfirst
  have hc := A.crossing i hf hl
  change (H.event i).RegularCrossing (Ξ x).val.val _
  rwa [he] at hc

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

set_option autoImplicit false
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u v
variable {H : ObservedHistory.{u}} {first : Fin (H.eventCount + 1)} {i : Fin H.eventCount}
  {hle : first ≤ i.castSucc}
  {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] {I : ModelWithCorners ℝ E Y} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace Y X] [IsManifold I ∞ X]

theorem exists_backwardSurvivor_chart_after_terminal_crossing
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    (Ξ : X → H.backwardSurvivorTerminalFace first i hle)
    (hbirth : ∀ x,
      H.backwardSurvivorMap first i.castSucc hle first le_rfl hle (Ξ x).val = J x)
    (ψ : X → (H.stage i.succ).Carrier)
    (hcross : ∀ x, (H.event i).RegularCrossing
      (H.backwardSurvivorTerminalFaceMap first i hle (Ξ x)).val (ψ x)) :
    ∃ Υ : X → H.backwardSurvivorDomain first i.succ (hle.trans i.castSucc_lt_succ.le),
      IsSmoothEmbedding I ThreeModel ∞ Υ ∧
      (∀ x, (Υ x).val = ψ x) ∧
      (∀ x, H.backwardSurvivorMap first i.succ (hle.trans i.castSucc_lt_succ.le)
        first le_rfl (hle.trans i.castSucc_lt_succ.le) (Υ x) = J x) ∧
      ∀ x, H.backwardSurvivorMap first i.succ (hle.trans i.castSucc_lt_succ.le)
        i.castSucc hle i.castSucc_lt_succ.le (Υ x) = (Ξ x).val.val := by
  classical
  have hcross' (x : X) : (H.event i).RegularCrossing (Ξ x).val.val (ψ x) := hcross x
  let A (x : X) : BackwardPointTrace H first i.castSucc hle (Ξ x).val.val :=
    Classical.choice (Ξ x).val.property
  let B (x : X) : BackwardPointTrace H first i.succ (hle.trans i.castSucc_lt_succ.le) (ψ x) :=
    (A x).append (ψ x) (hcross' x)
  have hBfirst (x : X) : (B x).point first le_rfl (hle.trans i.castSucc_lt_succ.le) = J x := by
    exact ((A x).append_point_before (ψ x) (hcross' x) first le_rfl hle).trans
      ((H.backwardSurvivorMap_eq_point first i.castSucc hle first le_rfl hle (Ξ x).val (A x)).symm.trans
        (hbirth x))
  let b := H.backwardSurvivorMap first i.succ (hle.trans i.castSucc_lt_succ.le)
    first le_rfl (hle.trans i.castSucc_lt_succ.le)
  have hb := H.backwardSurvivorMap_isSmoothEmbedding first i.succ (hle.trans i.castSucc_lt_succ.le)
    first le_rfl (hle.trans i.castSucc_lt_succ.le)
  have hrange : range J ⊆ range b := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨ψ x, ⟨B x⟩⟩, ?_⟩
    exact (H.backwardSurvivorMap_eq_point first i.succ (hle.trans i.castSucc_lt_succ.le)
      first le_rfl (hle.trans i.castSucc_lt_succ.le) ⟨ψ x, ⟨B x⟩⟩ (B x)).trans (hBfirst x)
  let Υ := hb.lift J hrange
  have hΥ : IsSmoothEmbedding I ThreeModel ∞ Υ := hb.isSmoothEmbedding_lift hJ (by simp) hrange
  have hΥeq (x : X) : Υ x = ⟨ψ x, ⟨B x⟩⟩ := by
    apply hb.isEmbedding.injective
    exact (hb.comp_lift hrange x).trans
      ((H.backwardSurvivorMap_eq_point first i.succ (hle.trans i.castSucc_lt_succ.le)
        first le_rfl (hle.trans i.castSucc_lt_succ.le) ⟨ψ x, ⟨B x⟩⟩ (B x)).trans (hBfirst x)).symm
  refine ⟨Υ, hΥ, fun x => congrArg Subtype.val (hΥeq x), hb.comp_lift hrange, ?_⟩
  intro x
  rw [hΥeq, H.backwardSurvivorMap_eq_point _ _ _ _ _ _ _ (B x)]
  change ((A x).append (ψ x) (hcross' x)).point i.castSucc hle _ = (Ξ x).val.val
  exact ((A x).append_point_before (ψ x) (hcross' x) i.castSucc hle le_rfl).trans (A x).endpoint_eq

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v

theorem exists_first_event_trace_without_regularCrossing
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {X : Type v} (J : X → (H.stage first).Carrier)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ (x : X) (p : (H.stage i.castSucc).Carrier)
        (A : BackwardPointTrace H first i.castSucc hf p),
        A.point first le_rfl hf = J x ∧
        ∀ q : (H.stage i.succ).Carrier, ¬ (H.event i).RegularCrossing p q := by
  classical
  obtain ⟨i, hf, hl, hpast, hfail⟩ :=
    H.exists_first_event_of_not_subset_backwardSurvivorMap_range first last hle J hnot
  obtain ⟨y, hy, hbad⟩ := Set.not_subset.mp hfail
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨z, hz⟩ := hpast i.castSucc hf le_rfl (mem_range_self x)
  let A : BackwardPointTrace H first i.castSucc hf z.val := Classical.choice z.property
  have hbirth : A.point first le_rfl hf = J x :=
    (H.backwardSurvivorMap_eq_point first i.castSucc hf first le_rfl hf z A).symm.trans hz
  refine ⟨i, hf, hl, hpast, x, z.val, A, hbirth, ?_⟩
  intro q hcross
  let B := A.append q hcross
  apply hbad
  refine ⟨⟨q, ⟨B⟩⟩, ?_⟩
  exact (H.backwardSurvivorMap_eq_point first i.succ (hf.trans i.castSucc_lt_succ.le)
    first le_rfl (hf.trans i.castSucc_lt_succ.le) ⟨q, ⟨B⟩⟩ B).trans
    ((A.append_point_before q hcross first le_rfl hf).trans hbirth)


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFirstLoss.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFirstLossIncoming.lean ======
section


noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u v
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] {I : ModelWithCorners ℝ E Y} [I.Boundaryless]
  {X : Type v} [TopologicalSpace X] [ChartedSpace Y X] [IsManifold I ∞ X]

theorem exists_first_event_incoming_chart_of_frequently_scalar_le_after_survival
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    (next : Fin (H.eventCount + 1)) (hnext : first ≤ next)
    (hsurvived : range J ⊆ range (H.backwardSurvivorMap first next hnext first le_rfl hnext))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hderiv : ∀ j : Fin H.eventCount, next ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hscalar : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc), next ≤ j.castSucc → j.succ ≤ last →
      ∀ (x : (H.stage j.castSucc).Carrier) (A : BackwardPointTrace H first j.castSucc hf x),
        A.point first le_rfl hf ∈ range J →
        ∃ B : ℝ, ∃ᶠ t in 𝓝[<] H.time j.succ, (H.event j).incoming.flow.scalar t x ≤ B)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), next ≤ i.castSucc ∧ i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val y := by
  obtain ⟨i, hf, hl, hpast, Φ, hΦ, hbirth, x, hx⟩ :=
    H.exists_first_event_without_regularCrossing first last hle J hJ hnot
  have hnexti : next ≤ i.castSucc := by
    by_contra hnotnext
    have hinext : i.succ ≤ next := by
      have hlt : i.castSucc < next := lt_of_not_ge hnotnext
      exact hlt
    obtain ⟨z, hz⟩ := hsurvived (mem_range_self x)
    let A : BackwardPointTrace H first next hnext z.val := Classical.choice z.property
    let B : BackwardPointTrace H first i.castSucc hf (Φ x).val := Classical.choice (Φ x).property
    have hA := H.backwardSurvivorMap_eq_point first next hnext first le_rfl hnext z A
    have hB := H.backwardSurvivorMap_eq_point first i.castSucc hf first le_rfl hf (Φ x) B
    have hpoint : A.point i.castSucc hf (i.castSucc_lt_succ.le.trans hinext) = (Φ x).val :=
      (A.restrictLast hf (i.castSucc_lt_succ.le.trans hinext)).endpoint_eq_of_point_first_eq B
        (hA.symm.trans (hz.trans ((hbirth x).symm.trans hB)))
    have hcross := A.crossing i hf hinext
    rw [hpoint] at hcross
    exact hx _ hcross
  have hterminal (z : X) : (Φ z).val ∈ (H.event i).incoming.terminalRegularRegion := by
    let A : BackwardPointTrace H first i.castSucc hf (Φ z).val := Classical.choice (Φ z).property
    have hA : A.point first le_rfl hf ∈ range J := by
      rw [← H.backwardSurvivorMap_eq_point first i.castSucc hf first le_rfl hf (Φ z) A,
        hbirth]
      exact mem_range_self z
    obtain ⟨B, hB⟩ := hscalar i hf hnexti hl (Φ z).val A hA
    exact (H.event i).incoming.mem_terminalRegularRegion_of_frequently_scalar_le
      hq (hderiv i hnexti hl) hB
  let Ξ : X → H.backwardSurvivorTerminalFace first i hf := fun z => ⟨Φ z, hterminal z⟩
  have hΞ : IsSmoothEmbedding I ThreeModel ∞ Ξ :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I ThreeModel
      (H.backwardSurvivorTerminalFace first i hf) Ξ hΦ
  exact ⟨i, hf, hnexti, hl, hpast, Ξ, hΞ, hbirth, x, hx⟩


theorem exists_first_event_incoming_chart_of_frequently_scalar_le
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hderiv : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hscalar : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc), j.succ ≤ last →
      ∀ (x : (H.stage j.castSucc).Carrier) (A : BackwardPointTrace H first j.castSucc hf x),
        A.point first le_rfl hf ∈ range J →
        ∃ B : ℝ, ∃ᶠ t in 𝓝[<] H.time j.succ, (H.event j).incoming.flow.scalar t x ≤ B)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val y := by
  have hself : range J ⊆ range (H.backwardSurvivorMap first first le_rfl first le_rfl le_rfl) := by
    rintro _ ⟨x, rfl⟩
    let z : H.backwardSurvivorDomain first first le_rfl :=
      ⟨J x, ⟨BackwardPointTrace.singleton H first (J x)⟩⟩
    exact ⟨z, H.backwardSurvivorMap_last first first le_rfl z⟩
  obtain ⟨i, hf, _, hl, hrest⟩ :=
    H.exists_first_event_incoming_chart_of_frequently_scalar_le_after_survival first last hle J hJ
      first le_rfl hself hq hderiv (fun j hf _ hl => hscalar j hf hl) hnot
  exact ⟨i, hf, hl, hrest⟩

theorem exists_first_event_incoming_chart_of_scalar_bound_at_later_time
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    (next : Fin H.eventCount) (hnext : first ≤ next.castSucc)
    (hsurvived : range J ⊆ range
      (H.backwardSurvivorMap first next.castSucc hnext first le_rfl hnext))
    {q Q τ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hτ : τ ∈ Ico (H.time next.castSucc) (H.time next.succ))
    (hscalar : ∀ (x : (H.stage next.castSucc).Carrier)
      (A : BackwardPointTrace H first next.castSucc hnext x),
      A.point first le_rfl hnext ∈ range J → (H.event next).incoming.flow.scalar τ x ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, next.castSucc ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (htime : 2 * C * (H.time last - τ) * Q ≤ 1)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), next.castSucc ≤ i.castSucc ∧ i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val y := by
  apply H.exists_first_event_incoming_chart_of_frequently_scalar_le_after_survival
    first last hle J hJ next.castSucc hnext hsurvived hq hderiv ?_ hnot
  intro j hf hnj hl x A hx
  have hj : next ≤ j := Fin.castSucc_le_castSucc_iff.mp hnj
  have htauj : τ < H.time j.succ := hτ.2.trans_le
    (H.time_strictMono.monotone (Fin.succ_le_succ_iff.mpr hj))
  have hAτ : (H.event next).incoming.flow.scalar τ (A.point next.castSucc hnext hnj) ≤ Q :=
    hscalar _ (A.restrictLast hnext hnj) hx
  refine ⟨2 * Q, Filter.Eventually.frequently ?_⟩
  filter_upwards [Ioo_mem_nhdsLT htauj, Ioo_mem_nhdsLT (H.event j).incoming.lt] with t htτ ht
  have hb := A.scalar_le_two_mul_of_earlier_scalar_le_at_time hq next j hnext hj le_rfl
    (fun k hk hkj => hderiv k hk
      ((Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mp hkj)).trans hl) _)
    hτ ⟨ht.1.le, ht.2⟩ htτ.1.le hqQ hAτ ?_
  · simpa only [A.endpoint_eq] using hb
  have hQ : 0 < Q := hq.trans_le hqQ
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (ht.2.le.trans (H.time_strictMono.monotone hl)) τ)
      (by positivity : 0 ≤ 2 * (C : ℝ))) hQ.le).trans htime

theorem exists_first_event_incoming_chart_of_scalar_bound_at_time
    (first : Fin H.eventCount) (last : Fin (H.eventCount + 1)) (hle : first.castSucc ≤ last)
    (J : X → (H.stage first.castSucc).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    {q Q τ : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hτ : τ ∈ Ico (H.time first.castSucc) (H.time first.succ))
    (hscalar : ∀ x, (H.event first).incoming.flow.scalar τ (J x) ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, first.castSucc ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (htime : 2 * C * (H.time last - τ) * Q ≤ 1)
    (hnot : ¬ range J ⊆ range
      (H.backwardSurvivorMap first.castSucc last hle first.castSucc le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first.castSucc ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first.castSucc ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first.castSucc k hk first.castSucc le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first.castSucc i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first.castSucc i.castSucc hf first.castSucc le_rfl hf
          (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first.castSucc i hf (Ξ x)).val y := by
  have hself : range J ⊆ range
      (H.backwardSurvivorMap first.castSucc first.castSucc le_rfl first.castSucc le_rfl le_rfl) := by
    rintro _ ⟨x, rfl⟩
    let z : H.backwardSurvivorDomain first.castSucc first.castSucc le_rfl :=
      ⟨J x, ⟨BackwardPointTrace.singleton H first.castSucc (J x)⟩⟩
    exact ⟨z, H.backwardSurvivorMap_last first.castSucc first.castSucc le_rfl z⟩
  obtain ⟨i, hf, _, hl, hrest⟩ :=
    H.exists_first_event_incoming_chart_of_scalar_bound_at_later_time first.castSucc last hle
      J hJ first le_rfl hself hq hqQ hτ (by
        intro x A hx
        rw [A.endpoint_eq] at hx
        obtain ⟨z, rfl⟩ := hx
        exact hscalar z) hderiv htime hnot
  exact ⟨i, hf, hl, hrest⟩


theorem exists_first_event_incoming_chart_of_initial_scalar_bound
    (J : X → (H.stage first).Carrier) (hJ : IsSmoothEmbedding I ThreeModel ∞ J)
    {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    (hscalar : ∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ Q)
    (hderiv : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (htime : 8 * C * (H.time last - H.time first) * Q ≤ 1)
    (hnot : ¬ range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle)) :
    ∃ (i : Fin H.eventCount) (hf : first ≤ i.castSucc), i.succ ≤ last ∧
      (∀ (k : Fin (H.eventCount + 1)) (hk : first ≤ k), k ≤ i.castSucc →
        range J ⊆ range (H.backwardSurvivorMap first k hk first le_rfl hk)) ∧
      ∃ Ξ : X → H.backwardSurvivorTerminalFace first i hf,
        IsSmoothEmbedding I ThreeModel ∞ Ξ ∧
        (∀ x, H.backwardSurvivorMap first i.castSucc hf first le_rfl hf (Ξ x).val = J x) ∧
        ∃ x : X, ∀ y : (H.stage i.succ).Carrier,
          ¬ (H.event i).RegularCrossing
            (H.backwardSurvivorTerminalFaceMap first i hf (Ξ x)).val y := by
  apply H.exists_first_event_incoming_chart_of_frequently_scalar_le
    first last hle J hJ hq hderiv ?_ hnot
  intro j hf hl x A hx
  obtain ⟨z, hz⟩ := hx
  refine ⟨2 * Q, ?_⟩
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT (H.event j).incoming.lt] with t ht
  apply A.scalar_incoming_le_two_mul_initial_of_time_sub_le
    (H.event j).incoming (H.event_initial j) x hq hqQ
    (fun k hk hkj => hderiv k hk (hkj.trans (j.castSucc_lt_succ.le.trans hl)) _)
    (hderiv j hf hl x) ?_ ⟨ht.1.le,ht.2⟩ ?_
  · rw [← hz]
    exact hscalar z
  · have hQ : 0 < Q := hq.trans_le hqQ
    have hdt : t - H.time first ≤ H.time last - H.time first :=
      sub_le_sub_right (ht.2.le.trans (H.time_strictMono.monotone hl)) _
    have hnonneg : 0 ≤ (C : ℝ) * Q := mul_nonneg C.coe_nonneg hQ.le
    have ht0 : 0 ≤ H.time last - H.time first := sub_nonneg.mpr (H.time_strictMono.monotone hle)
    nlinarith [mul_le_mul_of_nonneg_right hdt hnonneg, mul_nonneg hnonneg ht0]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorFirstLossIncoming.lean ======
