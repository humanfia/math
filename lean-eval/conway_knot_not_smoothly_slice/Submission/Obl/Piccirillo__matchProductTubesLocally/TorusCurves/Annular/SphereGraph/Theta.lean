-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/Theta.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.JordanDisk
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Schoenflies

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Metric Set Topology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.isArcBetween_image, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Theta.lean:29-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Theta.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Transport
theorem isArcBetween_image {A : Set E2} {p q : E2} (h : IsArcBetween A p q) (Φ : E2 ≃ₜ E2) :
    IsArcBetween (Φ '' A) (Φ p) (Φ q) := by
  obtain ⟨f, hfc, hfi, hfA, hf0, hf1⟩ := h
  refine ⟨Φ ∘ f, Φ.continuous.comp_continuousOn hfc, Φ.injective.comp_injOn hfi, ?_, ?_, ?_⟩
  · rw [image_comp, hfA]
  · simp [hf0]
  · simp [hf1]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.isJordanCurve_image, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Theta.lean:37-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Theta.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Transport
theorem isJordanCurve_image {C : Set E2} (h : IsJordanCurve C) (Φ : E2 ≃ₜ E2) :
    IsJordanCurve (Φ '' C) := by
  obtain ⟨f, hf, hfC⟩ := h
  refine ⟨Φ ∘ f, ⟨Φ.continuous.comp_continuousOn hf.continuousOn, ?_,
    Φ.injective.comp_injOn hf.injOn⟩, ?_⟩
  · simp [hf.closes]
  · rw [image_comp, hfC]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.isCutPair_image, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Theta.lean:45-50, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Theta.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Transport
theorem isCutPair_image {C A₁ A₂ : Set E2} {p q : E2} (h : IsCutPair C p q A₁ A₂)
    (Φ : E2 ≃ₜ E2) : IsCutPair (Φ '' C) (Φ p) (Φ q) (Φ '' A₁) (Φ '' A₂) where
  fst := isArcBetween_image h.fst Φ
  snd := isArcBetween_image h.snd Φ
  union_eq := by rw [← image_union, h.union_eq]
  inter_eq := by rw [← image_inter Φ.injective, h.inter_eq, image_pair]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.image_symm_image, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Theta.lean:52-53, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Theta.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Transport
theorem image_symm_image (Φ : E2 ≃ₜ E2) (s : Set E2) : Φ.symm '' (Φ '' s) = s := by
  simp [Set.image_image]

end
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Metric Set Topology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_homeomorph_two_arcs, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Theta.lean:61-184, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Theta.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section TwoArcs
/-- Two curves each made of two arcs glued at both ends are homeomorphic by a homeomorphism
carrying the first arc of one onto the first arc of the other, and the shared endpoints to the
shared endpoints. -/
theorem exists_homeomorph_two_arcs {A B A' B' : Set E2} {a b a' b' : E2}
    (hA : IsArcBetween A a b) (hB : IsArcBetween B b a)
    (hmeet : ∀ z ∈ A, z ∈ B → z = a ∨ z = b)
    (hA' : IsArcBetween A' a' b') (hB' : IsArcBetween B' b' a')
    (hmeet' : ∀ z ∈ A', z ∈ B' → z = a' ∨ z = b') :
    ∃ e : ↥(A ∪ B) ≃ₜ ↥(A' ∪ B'), (∀ z : ↥(A ∪ B), (z : E2) ∈ A ↔ (e z : E2) ∈ A') ∧
      ∀ (ha : a ∈ A ∪ B) (hb : b ∈ A ∪ B), (e ⟨a, ha⟩ : E2) = a' ∧ (e ⟨b, hb⟩ : E2) = b' := by
  obtain ⟨f, hfc, hfi, hfim, hf0, hf1⟩ := hA
  obtain ⟨g, hgc, hgi, hgim, hg0, hg1⟩ := hB
  obtain ⟨f', hfc', hfi', hfim', hf0', hf1'⟩ := hA'
  obtain ⟨g', hgc', hgi', hgim', hg0', hg1'⟩ := hB'
  have hmid : f 1 = g 0 := by rw [hf1, hg0]
  have hclose : g 1 = f 0 := by rw [hg1, hf0]
  have hmid' : f' 1 = g' 0 := by rw [hf1', hg0']
  have hclose' : g' 1 = f' 0 := by rw [hg1', hf0']
  have hm : ∀ z ∈ f '' unitInterval, z ∈ g '' unitInterval → z = f 0 ∨ z = f 1 := by
    intro z hz hz'
    rw [hfim] at hz
    rw [hgim] at hz'
    rw [hf0, hf1]
    exact hmeet z hz hz'
  have hm' : ∀ z ∈ f' '' unitInterval, z ∈ g' '' unitInterval → z = f' 0 ∨ z = f' 1 := by
    intro z hz hz'
    rw [hfim'] at hz
    rw [hgim'] at hz'
    rw [hf0', hf1']
    exact hmeet' z hz hz'
  have hL := IsLoop.concatenate hfc hfi hgc hgi hmid hclose hm
  have hL' := IsLoop.concatenate hfc' hfi' hgc' hgi' hmid' hclose' hm'
  obtain ⟨e, he⟩ := hL.exists_homeomorph hL'
  have himg : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g '' unitInterval = A ∪ B := by
    rw [image_concatenate hmid, hfim, hgim]
  have himg' : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f' g' '' unitInterval = A' ∪ B' := by
    rw [image_concatenate hmid', hfim', hgim']
  let E : ↥(A ∪ B) ≃ₜ ↥(A' ∪ B') :=
    (Homeomorph.setCongr himg.symm).trans (e.trans (Homeomorph.setCongr himg'))
  have hE : ∀ (t : ℝ) (ht : t ∈ unitInterval) (hm : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g t ∈ A ∪ B),
      (E ⟨_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g t, hm⟩ : E2) = _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f' g' t := by
    intro t ht hm
    exact he t ht
  -- every point of the curve is a parameter value
  have hparam : ∀ z : ↥(A ∪ B), ∃ t ∈ unitInterval,
      _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g t = (z : E2) ∧ (E z : E2) = _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f' g' t := by
    intro z
    obtain ⟨t, ht, hzt⟩ : (z : E2) ∈ _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g '' unitInterval := by
      rw [himg]
      exact z.2
    refine ⟨t, ht, hzt, ?_⟩
    have hz : z = ⟨_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g t, hzt ▸ z.2⟩ := Subtype.ext hzt.symm
    rw [hz]
    exact hE t ht _
  -- membership in the first arc, read off the parameter
  have hmemA : ∀ t ∈ unitInterval, (_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g t ∈ A ↔ t ≤ 1 / 2 ∨ t = 1) := by
    intro t ht
    constructor
    · intro hA
      by_contra hcon
      push Not at hcon
      have hlt : ¬ t ≤ 1 / 2 := not_le.2 hcon.1
      have hval : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g t = g (2 * t - 1) :=
        concatenate_of_not_le (f := f) (g := g) hlt
      have hB : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g t ∈ B := by
        rw [hval, ← hgim]
        exact mem_image_of_mem _ ⟨by linarith, by linarith [ht.2]⟩
      have hI : 2 * t - 1 ∈ unitInterval := ⟨by linarith, by linarith [ht.2]⟩
      rcases hmeet _ hA hB with h | h
      · rw [hval, ← hg1] at h
        have := hgi hI ⟨zero_le_one, le_rfl⟩ h
        exact hcon.2 (by linarith)
      · rw [hval, ← hg0] at h
        have := hgi hI ⟨le_rfl, zero_le_one⟩ h
        exact hlt (by linarith)
    · rintro (h | h)
      · rw [concatenate_of_le (f := f) (g := g) h, ← hfim]
        exact mem_image_of_mem _ ⟨by linarith [ht.1], by linarith⟩
      · subst h
        rw [concatenate_one, hg1, ← hf0, ← hfim]
        exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  have hmemA' : ∀ t ∈ unitInterval,
      (_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f' g' t ∈ A' ↔ t ≤ 1 / 2 ∨ t = 1) := by
    intro t ht
    constructor
    · intro hA
      by_contra hcon
      push Not at hcon
      have hlt : ¬ t ≤ 1 / 2 := not_le.2 hcon.1
      have hval : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f' g' t = g' (2 * t - 1) :=
        concatenate_of_not_le (f := f') (g := g') hlt
      have hB : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f' g' t ∈ B' := by
        rw [hval, ← hgim']
        exact mem_image_of_mem _ ⟨by linarith, by linarith [ht.2]⟩
      have hI : 2 * t - 1 ∈ unitInterval := ⟨by linarith, by linarith [ht.2]⟩
      rcases hmeet' _ hA hB with h | h
      · rw [hval, ← hg1'] at h
        have := hgi' hI ⟨zero_le_one, le_rfl⟩ h
        exact hcon.2 (by linarith)
      · rw [hval, ← hg0'] at h
        have := hgi' hI ⟨le_rfl, zero_le_one⟩ h
        exact hlt (by linarith)
    · rintro (h | h)
      · rw [concatenate_of_le (f := f') (g := g') h, ← hfim']
        exact mem_image_of_mem _ ⟨by linarith [ht.1], by linarith⟩
      · subst h
        rw [concatenate_one, hg1', ← hf0', ← hfim']
        exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  refine ⟨E, fun z => ?_, fun ha hb => ?_⟩
  · obtain ⟨t, ht, hzt, hEz⟩ := hparam z
    rw [hEz, ← hzt, hmemA t ht, hmemA' t ht]
  · have hhalf : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have hca : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g 0 = a := by rw [concatenate_zero, hf0]
    have hcb : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g (1 / 2) = b := by
      rw [concatenate_of_le (f := f) (g := g) le_rfl]
      norm_num [hf1]
    constructor
    · have h0 : (⟨a, ha⟩ : ↥(A ∪ B)) = ⟨_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g 0, hca ▸ ha⟩ :=
        Subtype.ext hca.symm
      rw [h0, hE 0 ⟨le_rfl, zero_le_one⟩, concatenate_zero, hf0']
    · have h0 : (⟨b, hb⟩ : ↥(A ∪ B)) = ⟨_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.concatenate f g (1 / 2), hcb ▸ hb⟩ :=
        Subtype.ext hcb.symm
      rw [h0, hE _ hhalf, concatenate_of_le (f := f') (g := g') le_rfl]
      norm_num [hf1']

end
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Metric Set Topology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.isPolygonal_upperSides, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Theta.lean:192-194, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Theta.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Crosscut
/-- The upper half of lean-pool's model square is polygonal. -/
theorem isPolygonal_upperSides : IsPolygonal (sideTop ∪ sideLeft) :=
  ⟨[cornerNE, cornerNW, cornerSW], by rw [poly_cons_cons, poly_pair]; rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.topological_crosscut, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Theta.lean:196-277, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Theta.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Crosscut
/-- **The crosscut theorem for an arbitrary (topological) crosscut.** An arc `P` from `p` to
`q`, both on the Jordan curve `C`, with all its other points inside `C`, splits the inside of
`C` into the insides of `A₁ ∪ P` and `A₂ ∪ P`, where `A₁, A₂` are the two arcs of `C` from `p`
to `q`; the closure of each side meets `C` in its own arc. -/
theorem topological_crosscut {C P A₁ A₂ : Set E2} {p q : E2}
    (hC : IsJordanCurve C) (hP : IsArcBetween P p q)
    (hPin : P \ {p, q} ⊆ inside C) (hcut : IsCutPair C p q A₁ A₂) :
    inside C \ P = inside (A₁ ∪ P) ∪ inside (A₂ ∪ P) ∧
      Disjoint (inside (A₁ ∪ P)) (inside (A₂ ∪ P)) ∧
      closure (inside (A₁ ∪ P)) ∩ C = A₁ ∧ closure (inside (A₂ ∪ P)) ∩ C = A₂ := by
  have hA1 := hcut.fst
  have hA1C : A₁ ⊆ C := hcut.fst_subset
  have hpC : p ∈ C := hA1C hA1.left_mem
  have hqC : q ∈ C := hA1C hA1.right_mem
  have hPC : ∀ z ∈ P, z ∈ C → z = p ∨ z = q := by
    intro z hzP hzC
    by_contra h
    push Not at h
    have hz : z ∈ inside C := hPin ⟨hzP, by simp [h.1, h.2]⟩
    exact inside_subset_compl hz hzC
  have hmeet : ∀ z ∈ P, z ∈ A₁ → z = p ∨ z = q := fun z hz hz' => hPC z hz (hA1C hz')
  obtain ⟨e, heA, heEnds⟩ := exists_homeomorph_two_arcs hP hA1.reverse hmeet
    isArcBetween_upperSides isArcBetween_lowerSides upperSides_meet_lowerSides
  have hJ : IsJordanCurve (P ∪ A₁) := IsJordanCurve.of_two_arcs hP hA1.reverse hmeet
  have hM : IsJordanCurve ((sideTop ∪ sideLeft) ∪ (sideBottom ∪ sideRight)) := by
    rw [← modelCurve_eq_sides]
    exact isJordanCurve_modelCurve
  obtain ⟨Φ, hΦ⟩ := jordan_schoenflies_of_homeomorph hJ hM e
  have hpJ : p ∈ P ∪ A₁ := Or.inl hP.left_mem
  have hqJ : q ∈ P ∪ A₁ := Or.inl hP.right_mem
  have hΦp : Φ p = cornerNE := by
    have := hΦ ⟨p, hpJ⟩
    simp only at this
    rw [this]
    exact (heEnds hpJ hqJ).1
  have hΦq : Φ q = cornerSW := by
    have := hΦ ⟨q, hqJ⟩
    simp only at this
    rw [this]
    exact (heEnds hpJ hqJ).2
  have hΦP : Φ '' P = sideTop ∪ sideLeft := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxJ : x ∈ P ∪ A₁ := Or.inl hx
      have := hΦ ⟨x, hxJ⟩
      simp only at this
      rw [this]
      exact (heA ⟨x, hxJ⟩).1 hx
    · intro hy
      have hyM : y ∈ (sideTop ∪ sideLeft) ∪ (sideBottom ∪ sideRight) := Or.inl hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hyM⟩
      refine ⟨x, ?_, ?_⟩
      · exact (heA x).2 (by rw [hx]; exact hy)
      · rw [hΦ x, hx]
  have hcross : IsCrosscut (Φ '' C) (sideTop ∪ sideLeft) cornerNE cornerSW :=
    { curve := isJordanCurve_image hC Φ
      arc := isArcBetween_upperSides
      polygonal := isPolygonal_upperSides
      left_mem := hΦp ▸ mem_image_of_mem Φ hpC
      right_mem := hΦq ▸ mem_image_of_mem Φ hqC
      sdiff_subset := by
        rw [← hΦP, ← hΦp, ← hΦq, ← image_inside, ← image_pair, ← Set.image_sdiff Φ.injective]
        exact image_mono hPin }
  have hcut' := isCutPair_image hcut Φ
  rw [hΦp, hΦq] at hcut'
  obtain ⟨h1, h2, h3, h4⟩ := polygonal_crosscut hcross hcut'
  have key : ∀ X : Set E2,
      Φ.symm '' inside (Φ '' X ∪ (sideTop ∪ sideLeft)) = inside (X ∪ P) := by
    intro X
    rw [image_inside, image_union, image_symm_image, ← hΦP, image_symm_image]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hL : inside C \ P = Φ.symm '' (inside (Φ '' C) \ (sideTop ∪ sideLeft)) := by
      rw [Set.image_sdiff Φ.symm.injective, image_inside, image_symm_image, ← hΦP,
        image_symm_image]
    rw [hL, h1, Set.image_union, key, key]
  · rw [← key A₁, ← key A₂]
    exact (Set.disjoint_image_iff Φ.symm.injective).2 h2
  · rw [← key A₁, ← Φ.symm.image_closure, ← image_symm_image Φ C,
      ← Set.image_inter Φ.symm.injective, h3, image_symm_image]
  · rw [← key A₂, ← Φ.symm.image_closure, ← image_symm_image Φ C,
      ← Set.image_inter Φ.symm.injective, h4, image_symm_image]

end
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

