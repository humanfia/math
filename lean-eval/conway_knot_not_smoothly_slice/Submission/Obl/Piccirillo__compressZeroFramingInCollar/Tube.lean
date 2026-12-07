import Submission.Lib.MeridianModels
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar
import Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.Collar

namespace Submission.Obl.Piccirillo__compressZeroFramingInCollar

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MeridianModels
open Submission.Lib.MarkedHandles (tubeImage)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff Topology

noncomputable section

abbrev Params := Plane × Plane

def collar : Set Params := {p | 1 / 2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 2}

theorem collar_open : IsOpen collar := by
  change IsOpen ({p : Params | 1 / 2 < radius p.1} ∩
    ({p : Params | radius p.1 < 2} ∩ {p : Params | radius p.2 < 2}))
  exact (isOpen_lt continuous_const (radius_cont.comp continuous_fst)).inter
    ((isOpen_lt (radius_cont.comp continuous_fst) continuous_const).inter
      (isOpen_lt (radius_cont.comp continuous_snd) continuous_const))

def tubeDomain : Set Params := circle1 ×ˢ {v | radius v < 2}

theorem tubeDomain_subset : tubeDomain ⊆ collar := by
  intro p hp
  have eu := mem_circle.mp hp.1
  exact ⟨by rw [eu]; norm_num, by rw [eu]; norm_num, hp.2⟩

theorem attach_unit (t : Tube) {u : Plane} (hu : u ∈ circle1) (v : Plane) :
    attach t (u,v) = (t (u,v),0) := by
  simp [attach,mem_circle.mp hu]

theorem tube_continuousOn {K : Knot} {t : Tube} (ht : IsZeroFraming K t) :
    ContinuousOn t tubeDomain := by
  have h : ContinuousOn (Prod.fst ∘ attach t) tubeDomain :=
    continuous_fst.comp_continuousOn (ht.1.continuousOn.mono tubeDomain_subset)
  apply h.congr
  rintro ⟨u,v⟩ hp
  exact (congrArg Prod.fst (attach_unit t hp.1 v)).symm

theorem tubeImage_closed {K : Knot} {t : Tube} (ht : IsZeroFraming K t) :
    IsClosed (tubeImage t) := by
  have disk : IsCompact {v : Plane | radius v ≤ 3 / 2} := by
    apply (isCompact_closedBall (0 : Plane) (3/2)).of_isClosed_subset
      (isClosed_le radius_cont continuous_const)
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.norm_le_radius v).trans hv
  apply ((circle_compact.prod disk).image_of_continuousOn ((tube_continuousOn ht).mono ?_)).isClosed
  exact fun p hp => ⟨hp.1, lt_of_le_of_lt hp.2 (by norm_num : (3:ℝ)/2 < 2)⟩

theorem tubeImage_subset (t : Tube) : tubeImage t ⊆ t '' tubeDomain :=
  image_mono fun p hp => ⟨hp.1, lt_of_le_of_lt hp.2 (by norm_num : (3:ℝ)/2 < 2)⟩

/-- Slice the inverse of the attaching collar at height zero. This gives smooth
ambient coordinates on the spatial open tube even though its angular coordinate
takes values on the circle. -/
theorem tube_coordinates {K : Knot} {t : Tube} (ht : IsZeroFraming K t) :
    IsOpen (t '' tubeDomain) ∧ ∃ q : R3 → Params,
      (∀ x ∈ t '' tubeDomain, ContDiffAt ℝ ∞ q x) ∧ LeftInvOn q t tubeDomain := by
  let L : FourSpace ≃L[ℝ] Params := ContinuousLinearEquiv.ofFinrankEq
    (by norm_num [Params, FourSpace, Plane, R3, Module.finrank_prod, finrank_euclideanSpace_fin])
  let B := ⇑L ∘ attach t
  have bi : InjOn B collar := fun _ hp _ hz e => ht.2.1 hp hz (L.injective e)
  have br (p : Params) (hp : p ∈ collar) : RegularAt B p := by
    have hA : RegularAt (attach t) p :=
      ⟨ht.1.contDiffAt (collar_open.mem_nhds hp), ht.2.2.1 p hp⟩
    have hL : RegularAt L (attach t p) :=
      ⟨L.contDiff.contDiffAt, by rw [L.fderiv]; exact L.injective⟩
    exact hL.comp hA
  obtain ⟨ho,hi⟩ := inverse_chart collar_open bi br
  let S (x : R3) := L (x,0)
  have hs : ContDiff ℝ ∞ S := L.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have at_zero {p : Params} (hp : p ∈ tubeDomain) : B p = S (t p) :=
    congrArg L (attach_unit t hp.1 p.2)
  have slice : t '' tubeDomain = S ⁻¹' (B '' collar) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,tubeDomain_subset hp,at_zero hp⟩
    · rintro ⟨p,hp,he⟩
      have e : attach t p = (x,0) := L.injective he
      exact ⟨(direction p.1,p.2),
        ⟨direction_mem (lt_trans (by norm_num) hp.1),hp.2.2⟩,congrArg Prod.fst e⟩
  refine ⟨slice ▸ ho.preimage hs.continuous, invFunOn B collar ∘ S, ?_, ?_⟩
  · intro x hx
    rw [slice] at hx
    exact (hi _ hx).smooth.comp x hs.contDiffAt
  · intro p hp
    change invFunOn B collar (S (t p)) = p
    rw [← at_zero hp]
    exact bi.leftInvOn_invFunOn (tubeDomain_subset hp)

end
end Submission.Obl.Piccirillo__compressZeroFramingInCollar
