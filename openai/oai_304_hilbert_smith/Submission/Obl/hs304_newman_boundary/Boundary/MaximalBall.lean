-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o009 `newman_boundary_setup` (accepted at 7765fbf302ed),
-- file Submission/Obl/newman_boundary_setup/MaximalBall.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
-- Dimension-generic adaptation of Submission.Seed.HSPort.newman_boundary_setup.MaximalBall
-- from Submission/Seed/HSPort/newman_boundary_setup/MaximalBall.lean.
import Mathlib

open Set Metric Topology

namespace Submission.Obl.hs304_newman_boundary.Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]


/-- A nontrivial fixed open patch has a maximal fixed ball whose boundary still
lies in the domain, and meets the closure of the moved points. -/
theorem maximal_fixed_ball (V : Set E) (hV : IsOpen V) (hVc : IsConnected V)
    (h : V ≃ₜ V)
    (hpatch : ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x)
    (hmoved : ∃ x : V, h x ≠ x) :
    ∃ (a : E) (r : ℝ) (b : V), 0 < r ∧ closedBall a r ⊆ V ∧
      (∀ x : V, dist (x : E) a ≤ r → h x = x) ∧
      dist (b : E) a = r ∧ b ∈ closure {x : V | h x ≠ x} := by
  classical
  let : ConnectedSpace V := Subtype.connectedSpace hVc
  let F : Set V := {x | h x = x}
  have hF : IsClosed F := isClosed_eq h.continuous continuous_id
  have hIne : (interior F).Nonempty := by
    obtain ⟨U, hU, ⟨u, hu⟩, hfix⟩ := hpatch
    exact ⟨u, (hU.subset_interior_iff.mpr hfix) hu⟩
  have hIproper : interior F ≠ univ := by
    obtain ⟨x, hx⟩ := hmoved
    intro heq
    have hxI : x ∈ interior F := heq.symm ▸ mem_univ x
    exact hx (show x ∈ F from interior_subset hxI)
  obtain ⟨c, hc⟩ := (nonempty_frontier_iff.mpr ⟨hIne, hIproper⟩)
  let S : Set E := Subtype.val '' interior F
  have hS : IsOpen S := hV.isOpenMap_subtype_val _ isOpen_interior
  have hccl : (c : E) ∈ closure S := by
    exact (image_closure_subset_closure_image continuous_subtype_val)
      ⟨c, frontier_subset_closure hc, rfl⟩
  have hcnot : (c : E) ∉ S := by
    rintro ⟨x, hx, heq⟩
    have : x = c := Subtype.ext heq
    subst x
    exact hc.2 (by simpa only [interior_interior] using hx)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV c c.property
  obtain ⟨a, haS, hac⟩ := Metric.mem_closure_iff.mp hccl (ε / 3) (by positivity)
  have hScne : Sᶜ.Nonempty := ⟨c, hcnot⟩
  let r := infDist a Sᶜ
  have hr : 0 < r := (hS.isClosed_compl.notMem_iff_infDist_pos hScne).mp
    (by simpa using haS)
  have hrle : r ≤ dist a (c : E) := infDist_le_dist_of_mem hcnot
  have hballV : closedBall a r ⊆ V := by
    intro x hx
    apply hεV
    have ht := dist_triangle x a (c : E)
    have hx' := mem_closedBall.mp hx
    have hac' : dist a (c : E) < ε / 3 := by simpa [dist_comm] using hac
    exact mem_ball.mpr (by linarith)
  have hballS : ball a r ⊆ S := ball_infDist_compl_subset
  have hclosedS : closedBall a r ⊆ closure S := by
    rw [← closure_ball a hr.ne']
    exact closure_mono hballS
  have hfix : ∀ x : V, dist (x : E) a ≤ r → h x = x := by
    intro x hx
    have hxcl : x ∈ closure (interior F) := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact hclosedS hx
    exact (closure_minimal interior_subset hF) hxcl
  obtain ⟨b, hbnot, hb⟩ := hS.isClosed_compl.exists_infDist_eq_dist hScne a
  have hbdist : dist b a = r := by simpa only [dist_comm] using hb.symm
  have hbV : b ∈ V := hballV (mem_closedBall.mpr hbdist.le)
  refine ⟨a, r, ⟨b, hbV⟩, hr, hballV, hfix, hbdist, ?_⟩
  change (⟨b, hbV⟩ : V) ∈ closure Fᶜ
  rw [closure_compl]
  intro hbI
  exact hbnot ⟨⟨b, hbV⟩, hbI, rfl⟩

end Submission.Obl.hs304_newman_boundary.Boundary
