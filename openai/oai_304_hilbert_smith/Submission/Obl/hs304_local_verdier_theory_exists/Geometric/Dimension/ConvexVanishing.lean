-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ConvexVanishing.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.GlobalSections
import Mathlib.Analysis.Convex.Topology

/-!
The compact-convex specialization of session x0612's cohomology calculus
(o164/x0612, GlobalSections.lean and Vanishing.lean, commit 00caa7c).
The bisection proof is reused through `box_claim_of_cut`. In degree one,
surjectivity of restriction of H^0 onto the convex interface replaces the
higher-degree vanishing argument.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

/-- A closed-cover H^1 class is determined by its two restrictions when the
interface is preconnected. -/
theorem mv_H1_injective_preconnected {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : IsPreconnected (A ∩ B)) (v : (H 1 X).obj (L (A ∪ B)))
    (hvA : (H 1 X).map (res Set.subset_union_left) v = 0)
    (hvB : (H 1 X).map (res Set.subset_union_right) v = 0) : v = 0 := by
  have hS := mv_shortExact hA hB
  have hf : (H 1 X).map (mvF A B) v = 0 := by
    apply additive_biprod_ext (H 1 X)
    · rw [map_comp_apply', mvF, biprod.lift_fst]
      exact hvA
    · rw [map_comp_apply', mvF, biprod.lift_snd]
      exact hvB
  obtain ⟨x, hx⟩ := H_exact₁ hS 0 1 (by omega) v hf
  obtain ⟨a, ha⟩ := H0_res_surjective (Set.inter_subset_left : A ∩ B ⊆ A) hAB x
  have hy : (H 0 X).map (mvG A B) ((H 0 X).map biprod.inl a) = x := by
    rw [map_comp_apply', mvG, biprod.inl_desc]
    exact ha
  calc
    v = Hδ hS 0 1 (by omega) x := hx.symm
    _ = Hδ hS 0 1 (by omega) ((H 0 X).map (mvG A B) ((H 0 X).map biprod.inl a)) :=
      congrArg _ hy.symm
    _ = 0 := H_comp_δ hS 0 1 (by omega) ((H 0 X).map biprod.inl a)

variable {N : ℕ} {R : ℝ}

def CubeConvex (W : Set (Cube N R)) : Prop :=
  Convex ℝ ((Subtype.val : Cube N R → Fin N → ℝ) '' W)

theorem CubeConvex.isPreconnected {W : Set (Cube N R)} (hW : CubeConvex W) :
    _root_.IsPreconnected W :=
  IsInducing.subtypeVal.isPreconnected_image.mp (show Convex ℝ _ from hW).isPreconnected

theorem CubeConvex.inter_preimage {W : Set (Cube N R)} (hW : CubeConvex W)
    {S : Set (Fin N → ℝ)} (hS : Convex ℝ S) :
    CubeConvex (W ∩ (Subtype.val : Cube N R → Fin N → ℝ) ⁻¹' S) := by
  change Convex ℝ _
  rw [Set.image_inter_preimage]
  exact hW.inter hS

theorem CubeConvex.inter_box {W : Set (Cube N R)} (hW : CubeConvex W)
    (l u : Fin N → ℝ) : CubeConvex (W ∩ Bx l u) := by
  change CubeConvex (W ∩ (Subtype.val : Cube N R → Fin N → ℝ) ⁻¹'
    {x : Fin N → ℝ | ∀ j, l j ≤ x j ∧ x j ≤ u j})
  apply hW.inter_preimage
  have he : {x : Fin N → ℝ | ∀ j, l j ≤ x j ∧ x j ≤ u j} =
      Set.pi Set.univ (fun j : Fin N => Set.Icc (l j) (u j)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  rw [he]
  exact convex_pi (fun _ _ => convex_Icc _ _)

theorem CubeConvex.inter_trace {W : Set (Cube N R)} (hW : CubeConvex W)
    (i : Fin N) (t : ℝ) :
    CubeConvex (W ∩ {x | (x : Fin N → ℝ) i = t}) := by
  have he : {x : Cube N R | (x : Fin N → ℝ) i = t} =
      (Subtype.val : Cube N R → Fin N → ℝ) ⁻¹'
        (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) ⁻¹' {t} := by
    ext x
    rfl
  rw [he]
  exact hW.inter_preimage ((convex_singleton t).linear_preimage
    (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ))

theorem cut_vanish_preconnected {W : Set (Cube N R)} (hW : IsClosed W)
    (i : Fin N) (t : ℝ) (htrace : IsPreconnected (W ∩ {x | (x : Fin N → ℝ) i = t}))
    (v : (H 1 (Cube N R)).obj (L W))
    (h₁ : rst 1 (Set.inter_subset_left : W ∩ {x | (x : Fin N → ℝ) i ≤ t} ⊆ W) v = 0)
    (h₂ : rst 1 (Set.inter_subset_left : W ∩ {x | t ≤ (x : Fin N → ℝ) i} ⊆ W) v = 0) : v = 0 := by
  have hc₁ : IsClosed {x : Cube N R | (x : Fin N → ℝ) i ≤ t} :=
    isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hc₂ : IsClosed {x : Cube N R | t ≤ (x : Fin N → ℝ) i} :=
    isClosed_le continuous_const ((continuous_apply i).comp continuous_subtype_val)
  let A := W ∩ {x : Cube N R | (x : Fin N → ℝ) i ≤ t}
  let B := W ∩ {x : Cube N R | t ≤ (x : Fin N → ℝ) i}
  have hAB : A ∪ B ⊆ W := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hWAB : W ⊆ A ∪ B := fun x hx =>
    (le_total ((x : Fin N → ℝ) i) t).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hI : A ∩ B = W ∩ {x | (x : Fin N → ℝ) i = t} := by
    ext x
    simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, h1⟩, -, h2⟩
      exact ⟨hx, le_antisymm h1 h2⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, h.le⟩, hx, h.ge⟩
  have hc : rst 1 hAB v = 0 := by
    apply mv_H1_injective_preconnected (hW.inter hc₁) (hW.inter hc₂) (by rw [hI]; exact htrace)
    · exact (rst_rst 1 hAB Set.subset_union_left v).trans h₁
    · exact (rst_rst 1 hAB Set.subset_union_right v).trans h₂
  have hh := congrArg (rst 1 hWAB) hc
  rw [rst_rst] at hh
  exact (rst_self 1 (hWAB.trans hAB) v).symm.trans (hh.trans (map_zero _))

/-- Positive cohomology of a closed convex set vanishes in every dimension of
its coordinate subspace. -/
theorem convex_dim_vanish (k : ℕ) : ∀ (I : Finset (Fin N)), I.card ≤ k →
    ∀ (a : Fin N → ℝ) (W : Set (Cube N R)), IsClosed W → CubeConvex W → InSub I a W →
    ∀ q : ℤ, 0 < q → IsZero ((H q (Cube N R)).obj (L W)) := by
  induction k with
  | zero =>
    intro I hI a W hW hcW hsub q hq
    have hI0 : I = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hI0
    apply isZero_L_of_subsingleton _ q hq
    intro x hx y hy
    apply Subtype.ext
    funext j
    rw [hsub x hx j (Finset.notMem_empty j), hsub y hy j (Finset.notMem_empty j)]
  | succ k ih =>
    intro I hI a W hW hcW hsub q hq
    by_cases hI' : I.card ≤ k
    · exact ih I hI' a W hW hcW hsub q hq
    have hcard : I.card = k + 1 := by omega
    obtain ⟨i₀, hi₀⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    letI : Nonempty (Fin N) := ⟨i₀⟩
    have hcut : ∀ (l u : Fin N → ℝ) (i : Fin N), i ∈ I → ∀ (t : ℝ)
        (z : (H q (Cube N R)).obj (L (W ∩ Bx l u))),
        rst q (Set.inter_subset_left : (W ∩ Bx l u) ∩ {x | (x : Fin N → ℝ) i ≤ t} ⊆ W ∩ Bx l u) z = 0 →
        rst q (Set.inter_subset_left : (W ∩ Bx l u) ∩ {x | t ≤ (x : Fin N → ℝ) i} ⊆ W ∩ Bx l u) z = 0 → z = 0 := by
      intro l u i hi t z hz₁ hz₂
      have hclosed := hW.inter (isClosed_Bx l u)
      have hconv := hcW.inter_box l u
      by_cases hq₁ : q = 1
      · subst q
        exact cut_vanish_preconnected hclosed i t (hconv.inter_trace i t).isPreconnected z hz₁ hz₂
      · apply cut_vanish hclosed i t q _ z hz₁ hz₂
        apply ih (I.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
          (Function.update a i t)
        · exact hclosed.inter (isClosed_eq ((continuous_apply i).comp continuous_subtype_val)
            continuous_const)
        · exact hconv.inter_trace i t
        · intro x hx j hj
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self]
            exact hx.2
          · rw [Function.update_of_ne hji]
            exact hsub x hx.1.1 j (fun hjI => hj (Finset.mem_erase.2 ⟨hji, hjI⟩))
        · omega
    rw [ModuleCat.isZero_iff_subsingleton]
    constructor
    intro v w
    rw [box_claim_of_cut hW I a hsub q hq hcut v, box_claim_of_cut hW I a hsub q hq hcut w]

theorem cube_convex_vanish (W : Set (Cube N R)) (hW : IsClosed W) (hcW : CubeConvex W)
    (q : ℤ) (hq : 0 < q) : IsZero ((H q (Cube N R)).obj (L W)) :=
  convex_dim_vanish N Finset.univ (by simp) 0 W hW hcW
    (fun _ _ j hj => absurd (Finset.mem_univ j) hj) q hq

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
