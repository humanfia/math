-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/GenericVertices.lean.
-- Adapted from o150/x0392 at 715ed45, GenericVertices.lean.
import Mathlib
import ChallengeDeps

open Set Metric Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

private theorem avoid_vertex_spans (F : Finset R3) (p : R3 → R3) (x : R3) {ε : ℝ}
    (he : 0 < ε) :
    ∃ y ∈ ball x ε, ∀ t ⊆ F, t.card ≤ 3 → y ∉ affineSpan ℝ (p '' (t : Set R3)) := by
  classical
  let S := F.powerset.filter fun t => t.card ≤ 3
  let H (i : S) := affineSpan ℝ (p '' (i.val : Set R3))
  have proper (i : S) : H i ≠ ⊤ := by
    apply affineSpan_image_ne_top_of_encard_le_finrank
    have hc := (Finset.mem_filter.mp i.property).2
    simpa using hc
  have avoid (i : S) : Dense (H i : Set R3)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl]
    have hi : interior (H i : Set R3) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro hn
      apply proper i
      simpa using (H i).convex.interior_nonempty_iff_affineSpan_eq_top.mp hn
    simp [hi]
  have op (i : S) : IsOpen (H i : Set R3)ᶜ :=
    (H i).isClosed_of_finiteDimensional.isOpen_compl
  obtain ⟨y,ok,hy⟩ := (dense_iInter_of_isOpen op avoid).exists_mem_open isOpen_ball
    (nonempty_ball.mpr he : (ball x ε).Nonempty)
  exact ⟨y,hy,fun t ht hc => mem_iInter.mp ok ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,hc⟩⟩⟩

/-- Perturb any designated set of vertices within the prescribed tolerance.
Up to four vertices become affinely independent whenever their fixed part is. -/
theorem perturb_free_vertices (F V : Finset R3) (h : R3 → R3) {ε : ℝ} (he : 0 < ε) :
    ∃ p : R3 → R3, EqOn p h (V : Set R3)ᶜ ∧ (∀ x, dist (p x) (h x) < ε) ∧
      ∀ s ⊆ F, s.card ≤ 4 → AffineIndepOn ℝ h ((s : Set R3) \ (V : Set R3)) →
        AffineIndepOn ℝ p (s : Set R3) := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    exact ⟨h,fun _ _ => rfl,fun _ => by simpa using he,fun s _ _ hs => by simpa using hs⟩
  | @insert a V ha ih =>
    obtain ⟨p,eq,near,generic⟩ := ih
    obtain ⟨y,hy,avoid⟩ := avoid_vertex_spans F p (h a) he
    let q := Function.update p a y
    have rest {x : R3} (hx : x ≠ a) : q x = p x := Function.update_of_ne hx ..
    have atA : q a = y := Function.update_self ..
    refine ⟨q, fun x hx => ?_,fun x => ?_,fun s hs hc fixed => ?_⟩
    · have out : x ≠ a ∧ x ∉ V := by simpa using hx
      exact (rest out.1).trans (eq out.2)
    · by_cases e : x = a
      · subst x
        rw [atA]
        exact mem_ball.mp hy
      · rw [rest e]
        exact near _
    · by_cases hsa : a ∈ s
      · let t := s.erase a
        have sub : t ⊆ s := Finset.erase_subset ..
        have htc : t.card ≤ 3 := by
          change (s.erase a).card ≤ 3
          rw [Finset.card_erase_of_mem hsa]
          omega
        have free : (t : Set R3) \ (V : Set R3) =
            (s : Set R3) \ (↑(insert a V) : Set R3) := by
          ext x
          simp [t]
          tauto
        have agree : EqOn p q (t : Set R3) := fun x hx =>
          (rest (Finset.mem_erase.mp hx).1).symm
        have ht := (generic t (sub.trans hs) (by omega) (free ▸ fixed)).congr agree
        have enlarged := ht.insert (x := a) (by
          rw [atA, ← image_congr agree]
          exact avoid t (sub.trans hs) htc)
        simpa [t, ← Finset.coe_insert, Finset.insert_eq_of_mem hsa] using enlarged
      · have free : (s : Set R3) \ (V : Set R3) =
            (s : Set R3) \ (↑(insert a V) : Set R3) := by
          ext x
          simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, not_or]
          grind
        exact (generic s hs hc (free ▸ fixed)).congr fun x hx =>
          (rest (fun e => hsa (e ▸ hx))).symm

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
