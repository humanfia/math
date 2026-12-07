import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ApproximationAcrossFaces
import Submission.Lib.MarkedSuperlevels.Extension
import Submission.Lib.SmoothTetrahedra

open LeanEval.KnotTheory Set Function
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open scoped NNReal ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

private theorem approximate_chambers (cuts : Finset (R3 →ᵃ[ℝ] ℝ)) (B : Finset R3)
    (f : R3 → R3)
    (smooth : ∀ C ⊆ convexHull ℝ (B : Set R3), C.Nonempty → Convex ℝ C →
      (∀ L ∈ cuts, (∀ x ∈ C, 0 ≤ L x) ∨ (∀ x ∈ C, L x ≤ 0)) →
      ∃ u : R3 → R3, ContDiff ℝ ∞ u ∧ EqOn u f C) :
    CanApproximateOn f (convexHull ℝ (B : Set R3)) := by
  classical
  induction cuts using Finset.induction_on generalizing B with
  | empty =>
    by_cases hn : (convexHull ℝ (B : Set R3)).Nonempty
    · obtain ⟨u,su,eu⟩ := smooth _ (subset_refl _) hn (convex_convexHull ..) (by simp)
      intro δ hd
      obtain ⟨p,_,fp,bp,lp⟩ := approximate_smooth_with_small_error
        (B.finite_toSet.isCompact_convexHull ℝ) hn (convex_convexHull ..) su hd
      refine ⟨p,fp.mono (subset_univ _),fun x hx => (eu hx) ▸ (bp x hx).le,?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [eu hx,eu hy] using lp.dist_le_mul x hx y hy
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact fun _ _ => ⟨0,AffineFormulasOn.single (0 : R3 →ᵃ[ℝ] R3) _,by simp,by simp⟩
  | @insert L cuts _ ih =>
    let D := convexHull ℝ (B : Set R3)
    have cv : Convex ℝ D := convex_convexHull ..
    have hb := (B.finite_toSet.isCompact_convexHull ℝ).isBounded
    obtain ⟨V₁,h₁⟩ := cut_polytope hb cv (cuts_convexHull B) (-L)
    obtain ⟨V₂,h₂⟩ := cut_polytope hb cv (cuts_convexHull B) L
    change convexHull ℝ (V₁ : Set R3) = D ∩ {x | 0 ≤ -L x} at h₁
    have e₁ : convexHull ℝ (V₁ : Set R3) = D ∩ {x | L x ≤ 0} := by simpa only [neg_nonneg] using h₁
    obtain ⟨V₀,h₀⟩ := cut_polytope (V₁.finite_toSet.isCompact_convexHull ℝ).isBounded
      (convex_convexHull ..) (cuts_convexHull V₁) L
    rw [e₁] at h₀
    apply approximate_across_plane cv L _ _ V₀ h₀
    · rw [← e₁]
      apply ih
      intro C hC hne cvC sign
      rw [e₁] at hC
      apply smooth _ (hC.trans inter_subset_left) hne cvC
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hi
      · exact Or.inr fun _ hx => (hC hx).2
      · exact sign A hi
    · rw [← h₂]
      apply ih
      intro C hC hne cvC sign
      rw [h₂] at hC
      apply smooth _ (hC.trans inter_subset_left) hne cvC
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hi
      · exact Or.inl fun _ hx => (hC hx).2
      · exact sign A hi

/-- A continuous map given by smooth formulas on a finite polyhedral cover
admits piecewise affine approximations in Lipschitz norm on its convex domain.
The closed members of the cover may meet in arbitrary lower-dimensional sets. -/
theorem approximate_smooth_pieces {ι : Type*} [Finite ι] (R : ι → Set R3)
    (hcut : ∀ i, HasCutPlanes (R i)) (B : Finset R3)
    (cover : convexHull ℝ (B : Set R3) ⊆ ⋃ i, R i) (f : R3 → R3)
    (pieces : ∀ i, ∃ u : R3 → R3, ContDiff ℝ ∞ u ∧ EqOn u f (R i)) :
    CanApproximateOn f (convexHull ℝ (B : Set R3)) := by
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family R hcut
  let T := ofForms F
  apply approximate_chambers T.forms
  intro C hC hne cv sign
  obtain ⟨x,hx,base⟩ := common_sign_point T.forms cv hne sign
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (hC hx))
  obtain ⟨u,su,eu⟩ := pieces i
  refine ⟨u,su,eu.mono (fun y hy => ?_)⟩
  exact hF T (fun _ h => mem_ofForms h) i x hi (base y hy)

/-- In particular, regular smooth tetrahedral covers allow arbitrarily small
Lipschitz error by a single piecewise affine approximation. -/
theorem approximate_regular_cover (b : AffineBasis (Fin 4) ℝ R3) {g : R3 → R3}
    (hg : Submission.Lib.SmoothTetrahedra.RegularCoverOn g (Submission.Lib.PolyhedralPairs.solid b)) :
    CanApproximateOn g (Submission.Lib.PolyhedralPairs.solid b) := by
  classical
  open Submission.Lib.PolyhedralPairs in
    obtain ⟨T,hT,ht⟩ := hg
    let V (t : Fin 4 → R3) := (finite_range t).toFinset
    have hull (t : Fin 4 → R3) : convexHull ℝ (V t : Set R3) = solid t := by
      simp [V,solid]
    rw [← hull b]
    refine approximate_smooth_pieces (fun t : T => solid t.val)
      (fun t => hull t.val ▸ cuts_convexHull (V t.val)) (V b) ?_ g ?_
    · rw [hull,← hT]
      exact iUnion₂_subset fun t ht => subset_iUnion (fun z : T => solid z.val) ⟨t,ht⟩
    · intro t
      obtain ⟨_,u,W,ho,hw,he,su,_⟩ := ht t.val t.2
      obtain ⟨v,sv,_,_,ev⟩ := Submission.Lib.MarkedSuperlevels.compact_germ_extension
        ((finite_range t.val).isCompact_convexHull ℝ) ho hw su
      exact ⟨v,sv,fun x hx => (ev x hx).eq_of_nhds.trans (he hx).symm⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
