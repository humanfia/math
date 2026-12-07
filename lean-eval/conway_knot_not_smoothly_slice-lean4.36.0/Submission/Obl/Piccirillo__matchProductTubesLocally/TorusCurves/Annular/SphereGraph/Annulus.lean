-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/Annulus.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.JordanDisk
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Schoenflies
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Theta

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Metric Set Topology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.closure_inside_eq, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:25-28, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Basics
theorem closure_inside_eq {C : Set E2} (hC : IsJordanCurve C) :
    closure (inside C) = C ∪ inside C := by
  have hS := jordan_curve_isSeparating hC
  rw [closure_eq_self_union_frontier, hS.frontier_inside, union_comm]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.image_scale_sphere, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:30-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Basics
theorem image_scale_sphere {R : ℝ} (hR : 0 < R) :
    (Homeomorph.smulOfNeZero R hR.ne' : E2 ≃ₜ E2) '' sphere 0 1 = sphere 0 R := by
  change (fun x : E2 => R • x) '' sphere 0 1 = sphere 0 R
  rw [Set.image_smul, smul_sphere' hR.ne', smul_zero, Real.norm_of_nonneg hR.le, mul_one]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.image_scale_ball, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:35-38, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Basics
theorem image_scale_ball {R : ℝ} (hR : 0 < R) :
    (Homeomorph.smulOfNeZero R hR.ne' : E2 ≃ₜ E2) '' ball 0 1 = ball 0 R := by
  change (fun x : E2 => R • x) '' ball 0 1 = ball 0 R
  rw [Set.image_smul, _root_.smul_ball hR.ne', smul_zero, Real.norm_of_nonneg hR.le, mul_one]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.isJordanCurve_sphere_radius, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:40-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Basics
theorem isJordanCurve_sphere_radius {R : ℝ} (hR : 0 < R) :
    IsJordanCurve (sphere (0 : E2) R) := by
  rw [← image_scale_sphere hR]
  exact isJordanCurve_image isJordanCurve_sphere _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.inside_sphere_radius, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:45-46, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Basics
theorem inside_sphere_radius {R : ℝ} (hR : 0 < R) : inside (sphere (0 : E2) R) = ball 0 R := by
  rw [← image_scale_sphere hR, ← image_inside, inside_sphere, image_scale_ball hR]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.isPreconnected_arc_sdiff, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:48-74, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Basics
/-- An arc minus its two ends is preconnected. -/
theorem isPreconnected_arc_sdiff {A : Set E2} {p q : E2} (h : IsArcBetween A p q) :
    IsPreconnected (A \ {p, q}) := by
  obtain ⟨f, hfc, hfi, hfA, hf0, hf1⟩ := h
  have : A \ {p, q} = f '' Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨hxA, hxpq⟩
      rw [← hfA] at hxA
      obtain ⟨t, ht, rfl⟩ := hxA
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · rintro rfl
        exact hxpq (by simp [hf0])
      · rintro rfl
        exact hxpq (by simp [hf1])
    · rintro ⟨t, ht, rfl⟩
      have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
      refine ⟨hfA ▸ mem_image_of_mem f htI, ?_⟩
      rintro (h | h)
      · rw [← hf0] at h
        have := hfi htI ⟨le_rfl, zero_le_one⟩ h
        linarith [ht.1]
      · rw [← hf1] at h
        have := hfi htI ⟨zero_le_one, le_rfl⟩ h
        linarith [ht.2]
  rw [this]
  exact isPreconnected_Ioo.image f (hfc.mono Ioo_subset_Icc_self)

end
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Metric Set Topology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
section
variable {R : ℝ} {J Ja Jb σ₁ σ₂ Ko Ks : Set E2} {p₁ p₂ w₁ w₂ : E2}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.mem_ball_of_mem_closedBall_of_notMem_sphere, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:84-88, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Decomposition | variable {R : ℝ} {J Ja Jb σ₁ σ₂ Ko Ks : Set E2} {p₁ p₂ w₁ w₂ : E2}
theorem mem_ball_of_mem_closedBall_of_notMem_sphere {z : E2} (h1 : z ∈ closedBall (0 : E2) R)
    (h2 : z ∉ sphere (0 : E2) R) : z ∈ ball (0 : E2) R := by
  rw [mem_closedBall] at h1
  rw [mem_sphere] at h2
  exact mem_ball.2 (lt_of_le_of_ne h1 h2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.annulus_decomposition_aux, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:90-310, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section Decomposition | variable {R : ℝ} {J Ja Jb σ₁ σ₂ Ko Ks : Set E2} {p₁ p₂ w₁ w₂ : E2}
/-- The decomposition, once the side of `σ₁ ∪ Ja ∪ σ₂` on which `Jb` lies is known. -/
theorem annulus_decomposition_aux (hR : 0 < R)
    (hJR : J ⊆ ball 0 R)
    (hcutJ : IsCutPair J p₁ p₂ Ja Jb)
    (hcutK : IsCutPair (sphere 0 R) w₁ w₂ Ko Ks)
    (hσ₁ : IsArcBetween σ₁ p₁ w₁) (hσ₂ : IsArcBetween σ₂ p₂ w₂)
    (hσ₁J : ∀ z ∈ σ₁, z ∈ J → z = p₁) (hσ₂J : ∀ z ∈ σ₂, z ∈ J → z = p₂)
    (hσ₁K : ∀ z ∈ σ₁, z ∈ sphere (0 : E2) R → z = w₁)
    (hσ₂K : ∀ z ∈ σ₂, z ∈ sphere (0 : E2) R → z = w₂)
    (hσ₁₂ : Disjoint σ₁ σ₂)
    (hσ₁B : σ₁ ⊆ closedBall 0 R) (hσ₂B : σ₂ ⊆ closedBall 0 R)
    (hσ₁I : Disjoint σ₁ (inside J)) (hσ₂I : Disjoint σ₂ (inside J))
    (hQ : IsArcBetween (σ₁ ∪ Ja ∪ σ₂) w₁ w₂)
    (hD : inside (sphere (0 : E2) R) \ (σ₁ ∪ Ja ∪ σ₂) =
      inside (Ko ∪ (σ₁ ∪ Ja ∪ σ₂)) ∪ inside (Ks ∪ (σ₁ ∪ Ja ∪ σ₂)))
    (hDdisj : Disjoint (inside (Ko ∪ (σ₁ ∪ Ja ∪ σ₂))) (inside (Ks ∪ (σ₁ ∪ Ja ∪ σ₂))))
    (hside : Jb \ {p₁, p₂} ⊆ inside (Ks ∪ (σ₁ ∪ Ja ∪ σ₂))) :
    IsJordanCurve (Ko ∪ (σ₁ ∪ Ja ∪ σ₂)) ∧ IsJordanCurve ((σ₁ ∪ Ks ∪ σ₂) ∪ Jb) ∧
      closedBall 0 R \ inside J =
        ((Ko ∪ (σ₁ ∪ Ja ∪ σ₂)) ∪ inside (Ko ∪ (σ₁ ∪ Ja ∪ σ₂))) ∪
          (((σ₁ ∪ Ks ∪ σ₂) ∪ Jb) ∪ inside ((σ₁ ∪ Ks ∪ σ₂) ∪ Jb)) ∧
      ((Ko ∪ (σ₁ ∪ Ja ∪ σ₂)) ∪ inside (Ko ∪ (σ₁ ∪ Ja ∪ σ₂))) ∩
          (((σ₁ ∪ Ks ∪ σ₂) ∪ Jb) ∪ inside ((σ₁ ∪ Ks ∪ σ₂) ∪ Jb)) = σ₁ ∪ σ₂ := by
  set K := sphere (0 : E2) R with hKdef
  set Q := σ₁ ∪ Ja ∪ σ₂ with hQdef
  have hinK : inside K = ball 0 R := inside_sphere_radius hR
  have hJa := hcutJ.fst
  have hJb := hcutJ.snd
  have hJaJ : Ja ⊆ J := hcutJ.fst_subset
  have hJbJ : Jb ⊆ J := hcutJ.snd_subset
  have hKo := hcutK.fst
  have hKs := hcutK.snd
  have hKoK : Ko ⊆ K := hcutK.fst_subset
  have hKsK : Ks ⊆ K := hcutK.snd_subset
  have hKoKs : Ko ∩ Ks = {w₁, w₂} := hcutK.inter_eq
  have hKcov : Ko ∪ Ks = K := hcutK.union_eq
  have hJcov : Ja ∪ Jb = J := hcutJ.union_eq
  have hJab : Ja ∩ Jb = {p₁, p₂} := hcutJ.inter_eq
  have hp₁σ : p₁ ∈ σ₁ := hσ₁.left_mem
  have hp₂σ : p₂ ∈ σ₂ := hσ₂.left_mem
  have hw₁σ : w₁ ∈ σ₁ := hσ₁.right_mem
  have hw₂σ : w₂ ∈ σ₂ := hσ₂.right_mem
  have hJK : ∀ z ∈ J, z ∉ K := fun z hz hzK => by
    have := hJR hz
    rw [mem_ball] at this
    rw [hKdef, mem_sphere] at hzK
    linarith
  have hJinJ : ∀ z ∈ J, z ∉ inside J := fun z hz hzI => inside_subset_compl hzI hz
  -- the first Jordan curve, `Ks ∪ Q`, and its cut pair at `p₁, p₂`
  have hmeetKsQ : ∀ z ∈ Ks, z ∈ Q → z = w₁ ∨ z = w₂ := by
    intro z hzKs hzQ
    rcases hzQ with (hz1 | hzJa) | hz2
    · exact Or.inl (hσ₁K z hz1 (hKsK hzKs))
    · exact absurd (hKsK hzKs) (hJK z (hJaJ hzJa))
    · exact Or.inr (hσ₂K z hz2 (hKsK hzKs))
  have hΓs : IsJordanCurve (Ks ∪ Q) := IsJordanCurve.of_two_arcs hKs hQ.reverse hmeetKsQ
  have hmeetKoQ : ∀ z ∈ Ko, z ∈ Q → z = w₁ ∨ z = w₂ := by
    intro z hzKo hzQ
    rcases hzQ with (hz1 | hzJa) | hz2
    · exact Or.inl (hσ₁K z hz1 (hKoK hzKo))
    · exact absurd (hKoK hzKo) (hJK z (hJaJ hzJa))
    · exact Or.inr (hσ₂K z hz2 (hKoK hzKo))
  have hΓo : IsJordanCurve (Ko ∪ Q) := IsJordanCurve.of_two_arcs hKo hQ.reverse hmeetKoQ
  have hB : IsArcBetween (σ₁ ∪ Ks ∪ σ₂) p₁ p₂ := by
    refine (hσ₁.concatenate hKs ?_).concatenate hσ₂.reverse ?_
    · intro z hz1 hzKs
      exact hσ₁K z hz1 (hKsK hzKs)
    · rintro z (hz1 | hzKs) hz2
      · exact absurd hz2 (Set.disjoint_left.1 hσ₁₂ hz1)
      · exact hσ₂K z hz2 (hKsK hzKs)
  have hcutΓ : IsCutPair (Ks ∪ Q) p₁ p₂ Ja (σ₁ ∪ Ks ∪ σ₂) := by
    refine ⟨hJa, hB, ?_, ?_⟩
    · ext z
      simp only [hQdef, mem_union]
      tauto
    · ext z
      simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hzJa, (hz1 | hzKs) | hz2⟩
        · exact Or.inl (hσ₁J z hz1 (hJaJ hzJa))
        · exact absurd (hKsK hzKs) (hJK z (hJaJ hzJa))
        · exact Or.inr (hσ₂J z hz2 (hJaJ hzJa))
      · rintro (rfl | rfl)
        · exact ⟨hJa.left_mem, Or.inl (Or.inl hp₁σ)⟩
        · exact ⟨hJa.right_mem, Or.inr hp₂σ⟩
  obtain ⟨hU, hUdisj, -, -⟩ := topological_crosscut hΓs hJb hside hcutΓ
  rw [hJcov] at hU hUdisj
  have hΓ2 : IsJordanCurve ((σ₁ ∪ Ks ∪ σ₂) ∪ Jb) := by
    refine IsJordanCurve.of_two_arcs hB hJb.reverse ?_
    intro z hzB hzJb
    have : z ∈ Ja ∩ Jb ∨ z ∈ (σ₁ ∪ Ks ∪ σ₂) \ Ja := by
      by_cases hzJa : z ∈ Ja
      · exact Or.inl ⟨hzJa, hzJb⟩
      · exact Or.inr ⟨hzB, hzJa⟩
    rcases hzB with (hz1 | hzKs) | hz2
    · exact Or.inl (hσ₁J z hz1 (hJbJ hzJb))
    · exact absurd (hKsK hzKs) (hJK z (hJbJ hzJb))
    · exact Or.inr (hσ₂J z hz2 (hJbJ hzJb))
  -- abbreviations for the pieces
  set Do := inside (Ko ∪ Q) with hDodef
  set Ds := inside (Ks ∪ Q) with hDsdef
  set U := inside ((σ₁ ∪ Ks ∪ σ₂) ∪ Jb) with hUdef
  have hDsub : ∀ z, z ∈ Do ∨ z ∈ Ds → z ∈ ball (0 : E2) R ∧ z ∉ Q := by
    intro z hz
    have : z ∈ inside K \ Q := by rw [hD]; exact hz
    rw [hinK] at this
    exact this
  have hUsub : ∀ z ∈ U, z ∈ Ds ∧ z ∉ J ∧ z ∉ inside J := by
    intro z hz
    have : z ∈ inside J ∪ U := Or.inr hz
    rw [← hU] at this
    refine ⟨this.1, ?_, fun h => Set.disjoint_left.1 hUdisj h hz⟩
    intro hzJ
    rw [← hJcov] at hzJ
    rcases hzJ with hzJa | hzJb
    · exact (hDsub z (Or.inr this.1)).2 (Or.inl (Or.inr hzJa))
    · exact this.2 hzJb
  have hIJsub : ∀ z ∈ inside J, z ∈ Ds := by
    intro z hz
    have : z ∈ inside J ∪ U := Or.inl hz
    rw [← hU] at this
    exact this.1
  have hσI : ∀ z, z ∈ σ₁ ∨ z ∈ σ₂ → z ∉ inside J := by
    rintro z (h | h) hI
    · exact Set.disjoint_left.1 hσ₁I h hI
    · exact Set.disjoint_left.1 hσ₂I h hI
  have hKI : ∀ z ∈ K, z ∉ inside J := by
    intro z hzK hzI
    have := (hDsub z (Or.inr (hIJsub z hzI))).1
    rw [mem_ball] at this
    rw [hKdef, mem_sphere] at hzK
    linarith
  refine ⟨hΓo, hΓ2, ?_, ?_⟩
  · -- the closed region is the union of the two closed pieces
    ext z
    constructor
    · rintro ⟨hzB, hzI⟩
      by_cases hzK : z ∈ K
      · rw [← hKcov] at hzK
        rcases hzK with hzKo | hzKs
        · exact Or.inl (Or.inl (Or.inl hzKo))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hzKs))))
      · have hzball : z ∈ ball (0 : E2) R := mem_ball_of_mem_closedBall_of_notMem_sphere hzB hzK
        by_cases hzQ : z ∈ Q
        · exact Or.inl (Or.inl (Or.inr hzQ))
        · have : z ∈ inside K \ Q := ⟨hinK ▸ hzball, hzQ⟩
          rw [hD] at this
          rcases this with hzo | hzs
          · exact Or.inl (Or.inr hzo)
          · by_cases hzJb : z ∈ Jb
            · exact Or.inr (Or.inl (Or.inr hzJb))
            · have : z ∈ inside J ∪ U := by rw [← hU]; exact ⟨hzs, hzJb⟩
              rcases this with h | h
              · exact absurd h hzI
              · exact Or.inr (Or.inr h)
    · intro hz
      have hJsub : ∀ w ∈ J, w ∈ closedBall (0 : E2) R ∧ w ∉ inside J :=
        fun w hw => ⟨ball_subset_closedBall (hJR hw), hJinJ w hw⟩
      have hKsub : ∀ w ∈ K, w ∈ closedBall (0 : E2) R ∧ w ∉ inside J :=
        fun w hw => ⟨sphere_subset_closedBall hw, hKI w hw⟩
      rcases hz with ((hzKo | (hz1 | hzJa) | hz2) | hzDo) | (((hz1 | hzKs) | hz2) | hzJb) | hzU
      · exact hKsub z (hKoK hzKo)
      · exact ⟨hσ₁B hz1, hσI z (Or.inl hz1)⟩
      · exact hJsub z (hJaJ hzJa)
      · exact ⟨hσ₂B hz2, hσI z (Or.inr hz2)⟩
      · refine ⟨ball_subset_closedBall (hDsub z (Or.inl hzDo)).1, fun hI => ?_⟩
        exact Set.disjoint_left.1 hDdisj hzDo (hIJsub z hI)
      · exact ⟨hσ₁B hz1, hσI z (Or.inl hz1)⟩
      · exact hKsub z (hKsK hzKs)
      · exact ⟨hσ₂B hz2, hσI z (Or.inr hz2)⟩
      · exact hJsub z (hJbJ hzJb)
      · refine ⟨ball_subset_closedBall (hDsub z (Or.inr (hUsub z hzU).1)).1, (hUsub z hzU).2.2⟩
  · -- the two closed pieces meet along the crosscuts
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hzKball : z ∈ K → z ∉ ball (0 : E2) R := fun hzK hzb => by
        rw [mem_ball] at hzb
        rw [hKdef, mem_sphere] at hzK
        linarith
      rcases h1 with (hzKo | (hz1 | hzJa) | hz2) | hzDo
      · -- on the circle
        rcases h2 with (((hz1 | hzKs) | hz2) | hzJb) | hzU
        · exact Or.inl hz1
        · have : z ∈ Ko ∩ Ks := ⟨hzKo, hzKs⟩
          rw [hKoKs] at this
          rcases this with rfl | rfl
          · exact Or.inl hw₁σ
          · exact Or.inr hw₂σ
        · exact Or.inr hz2
        · exact absurd (hKoK hzKo) (hJK z (hJbJ hzJb))
        · exact absurd (hDsub z (Or.inr (hUsub z hzU).1)).1 (hzKball (hKoK hzKo))
      · exact Or.inl hz1
      · rcases h2 with (((hz1 | hzKs) | hz2) | hzJb) | hzU
        · exact Or.inl hz1
        · exact absurd (hKsK hzKs) (hJK z (hJaJ hzJa))
        · exact Or.inr hz2
        · have : z ∈ Ja ∩ Jb := ⟨hzJa, hzJb⟩
          rw [hJab] at this
          rcases this with rfl | rfl
          · exact Or.inl hp₁σ
          · exact Or.inr hp₂σ
        · exact absurd (Or.inl (Or.inr hzJa)) (hDsub z (Or.inr (hUsub z hzU).1)).2
      · exact Or.inr hz2
      · exfalso
        have hzQ := (hDsub z (Or.inl hzDo)).2
        rcases h2 with (((hz1 | hzKs) | hz2) | hzJb) | hzU
        · exact hzQ (Or.inl (Or.inl hz1))
        · exact hzKball (hKsK hzKs) (hDsub z (Or.inl hzDo)).1
        · exact hzQ (Or.inr hz2)
        · by_cases hzp : z = p₁ ∨ z = p₂
          · rcases hzp with rfl | rfl
            · exact hzQ (Or.inl (Or.inl hp₁σ))
            · exact hzQ (Or.inr hp₂σ)
          · push Not at hzp
            have : z ∈ Ds := hside ⟨hzJb, by simp [hzp.1, hzp.2]⟩
            exact Set.disjoint_left.1 hDdisj hzDo this
        · exact Set.disjoint_left.1 hDdisj hzDo (hUsub z hzU).1
    · rintro (hz1 | hz2)
      · exact ⟨Or.inl (Or.inr (Or.inl (Or.inl hz1))), Or.inl (Or.inl (Or.inl (Or.inl hz1)))⟩
      · exact ⟨Or.inl (Or.inr (Or.inr hz2)), Or.inl (Or.inl (Or.inr hz2))⟩

end
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Metric Set Topology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
section
variable {R : ℝ} {J Ja Jb σ₁ σ₂ Kp Km : Set E2} {p₁ p₂ w₁ w₂ : E2}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.annulus_decomposition, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Annulus.lean:320-399, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Annulus.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Metric Set Schoenflies Topology | section DecompositionMain | variable {R : ℝ} {J Ja Jb σ₁ σ₂ Kp Km : Set E2} {p₁ p₂ w₁ w₂ : E2}
/-- **Annulus decomposition.** See the module docstring. -/
theorem annulus_decomposition (hR : 0 < R) (hJR : J ⊆ ball 0 R)
    (hcutJ : IsCutPair J p₁ p₂ Ja Jb)
    (hcutK : IsCutPair (sphere 0 R) w₁ w₂ Kp Km)
    (hσ₁ : IsArcBetween σ₁ p₁ w₁) (hσ₂ : IsArcBetween σ₂ p₂ w₂)
    (hσ₁J : ∀ z ∈ σ₁, z ∈ J → z = p₁) (hσ₂J : ∀ z ∈ σ₂, z ∈ J → z = p₂)
    (hσ₁K : ∀ z ∈ σ₁, z ∈ sphere (0 : E2) R → z = w₁)
    (hσ₂K : ∀ z ∈ σ₂, z ∈ sphere (0 : E2) R → z = w₂)
    (hσ₁₂ : Disjoint σ₁ σ₂)
    (hσ₁B : σ₁ ⊆ closedBall 0 R) (hσ₂B : σ₂ ⊆ closedBall 0 R)
    (hσ₁I : Disjoint σ₁ (inside J)) (hσ₂I : Disjoint σ₂ (inside J)) :
    ∃ K₁ K₂ : Set E2, ((K₁ = Kp ∧ K₂ = Km) ∨ (K₁ = Km ∧ K₂ = Kp)) ∧
      IsJordanCurve (K₁ ∪ (σ₁ ∪ Ja ∪ σ₂)) ∧ IsJordanCurve ((σ₁ ∪ K₂ ∪ σ₂) ∪ Jb) ∧
      closedBall 0 R \ inside J =
        ((K₁ ∪ (σ₁ ∪ Ja ∪ σ₂)) ∪ inside (K₁ ∪ (σ₁ ∪ Ja ∪ σ₂))) ∪
          (((σ₁ ∪ K₂ ∪ σ₂) ∪ Jb) ∪ inside ((σ₁ ∪ K₂ ∪ σ₂) ∪ Jb)) ∧
      ((K₁ ∪ (σ₁ ∪ Ja ∪ σ₂)) ∪ inside (K₁ ∪ (σ₁ ∪ Ja ∪ σ₂))) ∩
          (((σ₁ ∪ K₂ ∪ σ₂) ∪ Jb) ∪ inside ((σ₁ ∪ K₂ ∪ σ₂) ∪ Jb)) = σ₁ ∪ σ₂ := by
  set K := sphere (0 : E2) R with hKdef
  have hK : IsJordanCurve K := isJordanCurve_sphere_radius hR
  have hinK : inside K = ball 0 R := inside_sphere_radius hR
  have hJa := hcutJ.fst
  have hJb := hcutJ.snd
  have hJaJ : Ja ⊆ J := hcutJ.fst_subset
  have hJbJ : Jb ⊆ J := hcutJ.snd_subset
  have hJab : Ja ∩ Jb = {p₁, p₂} := hcutJ.inter_eq
  have hQ : IsArcBetween (σ₁ ∪ Ja ∪ σ₂) w₁ w₂ := by
    refine IsArcBetween.concatenate (IsArcBetween.concatenate hσ₁.reverse hJa ?_) hσ₂ ?_
    · intro z hz1 hzJa
      exact hσ₁J z hz1 (hJaJ hzJa)
    · rintro z (hz1 | hzJa) hz2
      · exact absurd hz2 (Set.disjoint_left.1 hσ₁₂ hz1)
      · exact hσ₂J z hz2 (hJaJ hzJa)
  have hJball : ∀ z ∈ J, z ∈ ball (0 : E2) R := fun z hz => hJR hz
  have hQin : (σ₁ ∪ Ja ∪ σ₂) \ {w₁, w₂} ⊆ inside K := by
    rw [hinK]
    rintro z ⟨(hz1 | hzJa) | hz2, hzw⟩
    · refine mem_ball_of_mem_closedBall_of_notMem_sphere (hσ₁B hz1) fun hzK => hzw ?_
      exact Or.inl (hσ₁K z hz1 hzK)
    · exact hJball z (hJaJ hzJa)
    · refine mem_ball_of_mem_closedBall_of_notMem_sphere (hσ₂B hz2) fun hzK => hzw ?_
      exact Or.inr (hσ₂K z hz2 hzK)
  obtain ⟨hD, hDdisj, -, -⟩ := topological_crosscut hK hQ hQin hcutK
  -- the open arc of `Jb` lies on one side of `σ₁ ∪ Ja ∪ σ₂`
  have hJbsub : Jb \ {p₁, p₂} ⊆ inside K \ (σ₁ ∪ Ja ∪ σ₂) := by
    rintro z ⟨hzJb, hzp⟩
    refine ⟨hinK ▸ hJball z (hJbJ hzJb), ?_⟩
    rintro ((hz1 | hzJa) | hz2)
    · exact hzp (Or.inl (hσ₁J z hz1 (hJbJ hzJb)))
    · have : z ∈ Ja ∩ Jb := ⟨hzJa, hzJb⟩
      rw [hJab] at this
      exact hzp this
    · exact hzp (Or.inr (hσ₂J z hz2 (hJbJ hzJb)))
  have hmeetQ : ∀ (K' : Set E2), K' ⊆ K → ∀ z ∈ K', z ∈ σ₁ ∪ Ja ∪ σ₂ → z = w₁ ∨ z = w₂ := by
    intro K' hK' z hzK' hzQ
    rcases hzQ with (hz1 | hzJa) | hz2
    · exact Or.inl (hσ₁K z hz1 (hK' hzK'))
    · exfalso
      have := hJball z (hJaJ hzJa)
      have hzK := hK' hzK'
      rw [mem_ball] at this
      rw [hKdef, mem_sphere] at hzK
      linarith
    · exact Or.inr (hσ₂K z hz2 (hK' hzK'))
  have hopen : ∀ (K' : Set E2), IsArcBetween K' w₁ w₂ → K' ⊆ K →
      IsOpen (inside (K' ∪ (σ₁ ∪ Ja ∪ σ₂))) := by
    intro K' hK'arc hK'K
    have hΓ : IsJordanCurve (K' ∪ (σ₁ ∪ Ja ∪ σ₂)) :=
      IsJordanCurve.of_two_arcs hK'arc hQ.reverse (hmeetQ K' hK'K)
    exact isOpen_inside hΓ.isClosed
  rcases (isPreconnected_arc_sdiff hJb).subset_or_subset
      (hopen Kp hcutK.fst hcutK.fst_subset) (hopen Km hcutK.snd hcutK.snd_subset) hDdisj
      (hJbsub.trans hD.le) with hs | hs
  · -- `Jb` is on the `Kp` side
    refine ⟨Km, Kp, Or.inr ⟨rfl, rfl⟩, ?_⟩
    exact annulus_decomposition_aux hR hJR hcutJ hcutK.symm hσ₁ hσ₂ hσ₁J hσ₂J hσ₁K hσ₂K hσ₁₂
      hσ₁B hσ₂B hσ₁I hσ₂I hQ (by rw [hD, union_comm]) hDdisj.symm hs
  · refine ⟨Kp, Km, Or.inl ⟨rfl, rfl⟩, ?_⟩
    exact annulus_decomposition_aux hR hJR hcutJ hcutK hσ₁ hσ₂ hσ₁J hσ₂J hσ₁K hσ₂K hσ₁₂
      hσ₁B hσ₂B hσ₁I hσ₂I hQ hD hDdisj hs

end
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

