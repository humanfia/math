import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.ProperPlacement

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian

open Set Topology LeanEval.KnotTheory Lib.PolyhedralPairs Lib.PolyhedralTorus

/-- Unrestricted wall contacts are allowed in the disk recovered inside the
closed tetrahedron. The containing neighborhood is chosen before recovery. -/
abbrev ClosedMeridianDisks := ∀ (t : Fin 4 → R3) (D : Set R3) (h : R3 ≃ₜ R3), AffineIndependent ℝ t →
    D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) →
    (∀ x ∈ D ∩ frontier (solid t), AffineGerm h x) → ∀ W : Set R3, IsOpen W → h '' D ⊆ W →
    ∃ (P : Set R3) (f : D ≃ₜ P), HasAffineFormulas f D ∧ P ⊆ h '' solid t ∩ W ∧
      ∀ x : D, x.val ∈ frontier (solid t) → (f x).val = h x.val

/-- Placing the disk inside the closed tetrahedron and an arbitrarily small
neighborhood of the original disk suffices for the prescribed proper disk. -/
theorem meridians_of_closed_disks (recover : ClosedMeridianDisks) (t : Fin 4 → R3) (D : Set R3) (h : R3 ≃ₜ R3)
    (ind : AffineIndependent ℝ t) (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (reg : ∀ x ∈ D ∩ frontier (solid t), AffineGerm h x) :
    ∃ (P : Set R3) (f : D ≃ₜ P), HasAffineFormulas f D ∧
      (∀ x : D, x.val ∈ frontier (solid t) → (f x).val = h x.val) ∧
      ∀ x : D, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t) := by
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  let U := (frontier (solid t))ᶜ ∪ {x | AffineGerm h x}
  have op : IsOpen U := isClosed_frontier.isOpen_compl.union (affineGerm_open h)
  have sub : D ⊆ U := fun x hx => or_iff_not_imp_left.mpr (fun a => reg x ⟨hx,not_not.mp a⟩)
  obtain ⟨P,f,forms,into,rim⟩ := recover t D h ind mid reg (h '' U) (h.isOpenMap _ op) (image_mono sub)
  apply proper_disk_of_wall_contact b h mid f forms (into.trans inter_subset_left) rim
  intro y wy hy
  have near : y ∈ U := h.injective.mem_set_image.mp ((into hy).2)
  exact near.resolve_left (fun off => off wy)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.Meridian
