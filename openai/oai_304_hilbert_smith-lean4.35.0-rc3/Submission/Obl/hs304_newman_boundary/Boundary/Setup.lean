-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o009 `newman_boundary_setup` (accepted at 7765fbf302ed),
-- file Submission/Obl/newman_boundary_setup/Setup.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
-- Dimension-generic adaptation of Submission.Seed.HSPort.newman_boundary_setup.Setup
-- from Submission/Seed/HSPort/newman_boundary_setup/Setup.lean.
import Submission.Obl.hs304_newman_boundary.Boundary.OrbitAverage
import Submission.Seed.HSPort.newman_boundary_setup.InvariantNeighborhood

open Set Metric Topology

namespace Submission.Obl.hs304_newman_boundary.Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The orbit average near the unit sphere supplies the singleton identity fiber
and a target with no fixed preimage, in the same connected target neighborhood. -/
theorem setup_of_normalized (A : Set E) (hA : IsOpen A) (g : A ≃ₜ A)
    (n : ℕ) (hn : 0 < n) (hperiod : (g : A → A)^[n] = id)
    (b : A) (hbnorm : ‖(b : E)‖ = 1)
    (houter : ∀ x : A, 1 ≤ ‖(x : E)‖ → g x = x)
    (hbcl : b ∈ closure {x : A | g x ≠ x}) :
    ∃ (f : A → E) (W : Set A) (D : Set E) (z : A) (y : E),
      Continuous f ∧ (∀ x, f (g x) = f x) ∧ IsOpen W ∧ IsConnected W ∧
      IsCompact (closure W) ∧ g '' W = W ∧ IsConnected D ∧
      Disjoint D (f '' frontier W) ∧ z ∈ W ∧ f z ∈ D ∧
      (∀ x ∈ W, f x = f z → x = z) ∧
      (∃ U : Set A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = (x : E)) ∧
      y ∈ D ∧ ¬ ∃ x ∈ W, g x = x ∧ f x = y := by
  classical
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : LocallyConnectedSpace A := hA.locallyConnectedSpace
  obtain ⟨f, hf, hfinv, hffix, hfsmall, hfsingle⟩ := orbit_average A g n hn hperiod houter
  have hbfix : g b = b := houter b hbnorm.ge
  have hfb : f b = (b : E) := hffix b hbfix
  obtain ⟨W, hW, hWc, hWcompact, hgW, hbW⟩ := Submission.Seed.HSPort.newman_boundary_setup.invariant_neighborhood g n hn hperiod b hbfix
  have hfrontier : IsCompact (f '' frontier W) :=
    (hWcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure).image hf
  have hbavoid : (b : E) ∉ f '' frontier W := by
    rintro ⟨x, hx, hfx⟩
    have hxb : x = b := hfsingle b hbnorm.ge x (hfx.trans hfb.symm)
    subst x
    exact hx.2 (hW.interior_eq.symm ▸ hbW)
  have hopen : IsOpen ((f '' frontier W)ᶜ ∩ (Subtype.val '' W)) :=
    hfrontier.isClosed.isOpen_compl.inter (hA.isOpenMap_subtype_val W hW)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hopen (b : E)
    ⟨hbavoid, ⟨b, hbW, rfl⟩⟩
  let D : Set E := ball (b : E) δ
  have hD : IsOpen D := isOpen_ball
  have hbD : (b : E) ∈ D := mem_ball_self hδ
  have hDavoid : Disjoint D (f '' frontier W) :=
    disjoint_left.mpr fun x hx hxF => (hδsub hx).1 hxF
  let v : E := (1 + δ / 2) • (b : E)
  have hvnorm : 1 < ‖v‖ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hbnorm, mul_one]
    linarith
  have hvdist : dist v (b : E) = δ / 2 := by
    calc
      dist v (b : E) = ‖(δ / 2) • (b : E)‖ := by
        rw [dist_eq_norm]
        congr 1
        dsimp only [v]
        rw [add_smul, one_smul]
        abel
      _ = δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hbnorm, mul_one]
  have hvD : v ∈ D := mem_ball.mpr (by rw [hvdist]; linarith)
  obtain ⟨z, hzW, hzv⟩ := (hδsub hvD).2
  have hznorm : 1 < ‖(z : E)‖ := hzv.symm ▸ hvnorm
  have hfz : f z = (z : E) := hffix z (houter z hznorm.le)
  have hfzD : f z ∈ D := by rw [hfz, hzv]; exact hvD
  obtain ⟨y, hyD, hymoved⟩ := mem_closure_iff.mp hbcl
    (Subtype.val ⁻¹' D) (hD.preimage continuous_subtype_val) hbD
  refine ⟨f, W, D, z, (y : E), hf, hfinv, hW, hWc, hWcompact, hgW,
    isConnected_ball hδ, hDavoid, hzW, hfzD, ?_, ?_, hyD, ?_⟩
  · exact fun x _ hx => hfsingle z hznorm.le x hx
  · refine ⟨W ∩ {x : A | 1 < ‖(x : E)‖},
      hW.inter (isOpen_lt continuous_const continuous_subtype_val.norm),
      ⟨hzW, hznorm⟩, inter_subset_left, ?_⟩
    exact fun x hx => hffix x (houter x hx.2.le)
  · rintro ⟨x, hxW, hxfix, hxy⟩
    have hxy' : x = y := Subtype.ext ((hffix x hxfix).symm.trans hxy)
    exact hymoved (hxy' ▸ hxfix)

end Submission.Obl.hs304_newman_boundary.Boundary
