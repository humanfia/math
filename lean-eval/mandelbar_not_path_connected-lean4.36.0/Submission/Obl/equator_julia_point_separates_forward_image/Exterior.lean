import Submission.Port.RealIrreducible
import Submission.Obl.equator_julia_point_separates_forward_image.Basic
import Submission.Obl.jordan_biholomorph_uniform_continuity.Janiszewski

namespace Submission.Obl.equator_julia_point_separates_forward_image

open Set Function Filter Topology Metric
open Submission.Obl.parabolic_boundary_conjugacy_germs
open Submission.Obl.jordan_biholomorph_uniform_continuity

lemma exterior_component_unbounded {c p : ℂ} (hp : p ∉ filled c) :
    ¬ Bornology.IsBounded (connectedComponentIn (filled c)ᶜ p) := by
  intro hb
  have hfr : frontier (connectedComponentIn (filled c)ᶜ p) ⊆ filled c := by
    simpa only [compl_compl] using
      frontier_component_subset (isClosed_filled c).isOpen_compl p
  exact hp (subset_filled_of_frontier_subset hb hfr
    (subset_closure (mem_connectedComponentIn hp)))

lemma exterior_joined {c p q : ℂ} (hp : p ∉ filled c) (hq : q ∉ filled c) :
    JoinedIn (filled c)ᶜ p q := by
  let r : ℝ := ‖c‖ + 2
  have houter : (closedBall (0 : ℂ) r)ᶜ ⊆ (filled c)ᶜ := by
    intro w hw hwK
    apply hw
    simpa only [mem_closedBall, dist_zero_right] using norm_le_of_mem_filled hwK
  have hreach : ∀ v ∉ filled c, ∃ u ∉ closedBall (0 : ℂ) r,
      JoinedIn (filled c)ᶜ v u := by
    intro v hv
    have hex : ∃ u ∈ connectedComponentIn (filled c)ᶜ v,
        u ∉ closedBall (0 : ℂ) r := by
      by_contra! hn
      exact exterior_component_unbounded hv (isBounded_closedBall.subset hn)
    obtain ⟨u, hu, huout⟩ := hex
    have hQpc : IsPathConnected (connectedComponentIn (filled c)ᶜ v) :=
      ((isClosed_filled c).isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).mp
        (isConnected_connectedComponentIn_iff.mpr hv)
    exact ⟨u, huout,
      (hQpc.joinedIn v (mem_connectedComponentIn hv) u hu).mono (connectedComponentIn_subset _ _)⟩
  obtain ⟨u, hu, hpu⟩ := hreach p hp
  obtain ⟨v, hv, hqv⟩ := hreach q hq
  exact (hpu.trans ((joinedIn_compl_closedBall hu hv).mono houter)).trans hqv.symm

/-- Fatou-freeness forces every connected open approach region to contain a point
outside the filled Julia set. -/
lemma exists_exterior_in_approach {c w : ℂ}
    (hw : ∀ v ∈ interior (filled c),
      w ∉ closure (connectedComponentIn (interior (filled c)) v))
    {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D) (hwD : w ∈ closure D) :
    ∃ p ∈ D, p ∉ filled c := by
  by_contra! hn
  obtain ⟨v, hv⟩ := (show (closure D).Nonempty from ⟨w, hwD⟩).of_closure
  have hDi : D ⊆ interior (filled c) := interior_maximal hn hDo
  exact hw v (hDi hv) (closure_mono (hDc.subset_connectedComponentIn hv hDi) hwD)

/-- The overlap form of planar separation eliminates a compact connected bypass
once a chart rectangle provides an upper approach and a lower approach. -/
lemma no_bypass_from_rectangle {c w : ℂ} {A B C D P Q : Set ℂ} {r : ℝ}
    (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C) (hCc : IsPreconnected C)
    (hAK : A ⊆ filled c) (hCK : C ⊆ filled c) (hAB : A ∩ B ⊆ C)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hfr : frontier D ⊆ A ∪ B)
    (hP : IsOpen P) (hPc : IsPreconnected P) (hwP : w ∈ closure P)
    (hQ : IsOpen Q) (hQc : IsPreconnected Q) (hwQ : w ∈ closure Q)
    (hPD : P ⊆ D) (hQD : Q ⊆ (closure D)ᶜ)
    (hPball : P ⊆ ball w r) (hQball : Q ⊆ ball w r)
    (hball : Disjoint (ball w r) (B ∪ C))
    (hw : ∀ v ∈ interior (filled c),
      w ∉ closure (connectedComponentIn (interior (filled c)) v)) : False := by
  obtain ⟨p, hp, hpK⟩ := exists_exterior_in_approach hw hP hPc hwP
  obtain ⟨q, hq, hqK⟩ := exists_exterior_in_approach hw hQ hQc hwQ
  have hST : (A ∪ C) ∩ (B ∪ C) = C := by
    ext v
    constructor
    · rintro ⟨ha | hc, hb | hc'⟩
      · exact hAB ⟨ha, hb⟩
      · exact hc'
      · exact hc
      · exact hc
    · intro hv
      exact ⟨Or.inr hv, Or.inr hv⟩
  apply no_separation_of_connected_overlap (hA.union hC) (hB.union hC)
    (by rw [hST]; exact hCc) (a := p) (b := q) ?_ ?_ hD hDb (hPD hp) (hQD hq) ?_
  · exact (exterior_joined hqK hpK).mono (compl_subset_compl.mpr (union_subset hAK hCK))
  · exact (((convex_ball w r).isPathConnected ⟨p, hPball hp⟩).joinedIn q (hQball hq)
      p (hPball hp)).mono (fun v hv => disjoint_left.mp hball hv)
  · intro v hv
    rcases hfr hv with hv | hv
    · exact Or.inl (Or.inl hv)
    · exact Or.inr (Or.inl hv)

end Submission.Obl.equator_julia_point_separates_forward_image
