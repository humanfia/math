-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/LocalCohomology/Supports.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/LocalCohomology/Supports.lean.
-- Adapted from this LOT tree, o181/session x0840, commit 6d4f582,
-- Submission/Lib/HS304LocalCohomology/Supports.lean.
-- Inherited support induction is by session x0663 (b52fa39);
-- accepted o167 section bookkeeping is imported rather than copied.
import Submission.Obl.hs304_compact_source_bounded.SectionDimension

/-!
# Sections with supports, for complexes of flasque sheaves

A section `s` over `V` *vanishes on* the open set `O` when its restriction to `V ⊓ O` is zero:
it is supported in the closed set `V \ O`. For flasque sheaves, such sections extend from smaller
open sets (`exists_extend`), and a section vanishing on `O₁ ⊓ O₂` is a difference of sections
vanishing on `O₁` and on `O₂` (`exists_mv_split`): the exactness behind the pair and
Mayer–Vietoris sequences of local cohomology.
-/

set_option autoImplicit false

open CategoryTheory TopologicalSpace Opposite

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology

open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

lemma isCocycle_res {q : ℤ} {W W' : Opens K} (h : W' ≤ W)
    {s : (I.X q).obj.obj (op W)} (hs : IsCocycle I s) :
    IsCocycle I ((I.X q).obj.map (homOfLE h).op s) := by
  intro r
  rw [d_res, hs r, map_zero]

lemma isCocycle_d {p q : ℤ} {W : Opens K} (t : (I.X p).obj.obj (op W)) :
    IsCocycle I ((I.d p q).hom.app (op W) t) := fun _ => d_d t

variable (I) in
/-- The section `s` over `V` restricts to zero on `V ⊓ O`. -/
def VanishesOn (O : Opens K) {q : ℤ} {V : Opens K} (s : (I.X q).obj.obj (op V)) : Prop :=
  (I.X q).obj.map (homOfLE (inf_le_left : V ⊓ O ≤ V)).op s = 0

section

variable {O : Opens K} {q : ℤ} {V : Opens K}

lemma vanishesOn_zero : VanishesOn I O (0 : (I.X q).obj.obj (op V)) := map_zero _

lemma VanishesOn.add {s t : (I.X q).obj.obj (op V)} (hs : VanishesOn I O s)
    (ht : VanishesOn I O t) : VanishesOn I O (s + t) := by
  unfold VanishesOn at *; rw [map_add, hs, ht, add_zero]

lemma VanishesOn.sub {s t : (I.X q).obj.obj (op V)} (hs : VanishesOn I O s)
    (ht : VanishesOn I O t) : VanishesOn I O (s - t) := by
  unfold VanishesOn at *; rw [map_sub, hs, ht, sub_zero]

lemma VanishesOn.neg {s : (I.X q).obj.obj (op V)} (hs : VanishesOn I O s) :
    VanishesOn I O (-s) := by
  unfold VanishesOn at *; rw [map_neg, hs, neg_zero]

lemma VanishesOn.smul {s : (I.X q).obj.obj (op V)} (hs : VanishesOn I O s) (r : ℝ) :
    VanishesOn I O (r • s) := by
  unfold VanishesOn at *; rw [map_smul, hs, smul_zero]

/-- Restriction to any open subset of `V ⊓ O` kills a section vanishing on `O`. -/
lemma VanishesOn.res_eq_zero {s : (I.X q).obj.obj (op V)} (hs : VanishesOn I O s)
    {W : Opens K} (h : W ≤ V) (hW : W ≤ O) : (I.X q).obj.map (homOfLE h).op s = 0 := by
  have hW' : W ≤ V ⊓ O := le_inf h hW
  have := congrArg ((I.X q).obj.map (homOfLE hW').op) hs
  rw [res_res, map_zero] at this
  exact this

lemma VanishesOn.d {p : ℤ} {s : (I.X p).obj.obj (op V)} (hs : VanishesOn I O s) :
    VanishesOn I O ((I.d p q).hom.app (op V) s) := by
  unfold VanishesOn at *
  rw [← d_res, hs, map_zero]

lemma VanishesOn.res {s : (I.X q).obj.obj (op V)} (hs : VanishesOn I O s) {V' : Opens K}
    (h : V' ≤ V) : VanishesOn I O ((I.X q).obj.map (homOfLE h).op s) := by
  unfold VanishesOn
  rw [res_res]
  exact hs.res_eq_zero _ inf_le_right

lemma VanishesOn.mono {s : (I.X q).obj.obj (op V)} (hs : VanishesOn I O s) {O' : Opens K}
    (h : O' ≤ O) : VanishesOn I O' s :=
  hs.res_eq_zero _ (inf_le_right.trans h)

lemma VanishesOn.sup {O₁ O₂ : Opens K} {s : (I.X q).obj.obj (op V)} (h₁ : VanishesOn I O₁ s)
    (h₂ : VanishesOn I O₂ s) : VanishesOn I (O₁ ⊔ O₂) s := by
  unfold VanishesOn
  have hc : V ⊓ (O₁ ⊔ O₂) ≤ (V ⊓ O₁) ⊔ (V ⊓ O₂) := by rw [inf_sup_left]
  apply TopCat.Sheaf.eq_of_locally_eq₂ (I.X q)
    (homOfLE (inf_le_inf_left V le_sup_left : V ⊓ O₁ ≤ V ⊓ (O₁ ⊔ O₂)))
    (homOfLE (inf_le_inf_left V le_sup_right : V ⊓ O₂ ≤ V ⊓ (O₁ ⊔ O₂))) hc
  · rw [res_res, map_zero]; exact h₁.res_eq_zero _ inf_le_right
  · rw [res_res, map_zero]; exact h₂.res_eq_zero _ inf_le_right

lemma vanishesOn_of_le {s : (I.X q).obj.obj (op V)} {O : Opens K} (h : V ⊓ O = ⊥) :
    VanishesOn I O s := by
  unfold VanishesOn
  have := bot_subsingleton (I.X q)
  have e : (I.X q).obj.obj (op (V ⊓ O)) = (I.X q).obj.obj (op ⊥) := by rw [h]
  have : Subsingleton ((I.X q).obj.obj (op (V ⊓ O))) := by
    rw [h]; exact bot_subsingleton (I.X q)
  exact Subsingleton.elim _ _

/-- A section vanishing on `O` whose restriction to `V'` is zero is zero, when `V'` and `O`
cover `V`. -/
lemma VanishesOn.eq_zero_of_res {s : (I.X q).obj.obj (op V)} (hs : VanishesOn I O s)
    {V' : Opens K} (h : V' ≤ V) (hcov : V ≤ V' ⊔ (V ⊓ O))
    (h0 : (I.X q).obj.map (homOfLE h).op s = 0) : s = 0 := by
  apply TopCat.Sheaf.eq_of_locally_eq₂ (I.X q) (homOfLE h) (homOfLE inf_le_left) hcov
  · rw [h0, map_zero]
  · rw [map_zero]; exact hs

end

/-- Two sections over `V` vanishing on `O` that agree on an open `V'` with `V ≤ V' ⊔ O`
coincide. -/
lemma eq_of_vanishesOn {O : Opens K} {q : ℤ} {V : Opens K} {s t : (I.X q).obj.obj (op V)}
    (hs : VanishesOn I O s) (ht : VanishesOn I O t) {V' : Opens K} (h : V' ≤ V)
    (hcov : V ≤ V' ⊔ (V ⊓ O))
    (heq : (I.X q).obj.map (homOfLE h).op s = (I.X q).obj.map (homOfLE h).op t) : s = t := by
  have := (hs.sub ht).eq_zero_of_res h hcov (by rw [map_sub, heq, sub_self])
  exact sub_eq_zero.mp this

/-- Flasque extension of a section vanishing on `O` from `V'` to `V ≥ V'`, still vanishing
on `O`. -/
lemma exists_extend (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {O : Opens K} {q : ℤ} {V V' : Opens K}
    (h : V' ≤ V) (s' : (I.X q).obj.obj (op V')) (hs' : VanishesOn I O s') :
    ∃ s : (I.X q).obj.obj (op V), VanishesOn I O s ∧ (I.X q).obj.map (homOfLE h).op s = s' := by
  have hcomp : (I.X q).obj.map (homOfLE (inf_le_left : V' ⊓ (V ⊓ O) ≤ V')).op s' =
      (I.X q).obj.map (homOfLE (inf_le_right : V' ⊓ (V ⊓ O) ≤ V ⊓ O)).op 0 := by
    rw [map_zero]
    exact hs'.res_eq_zero _ (inf_le_right.trans inf_le_right)
  obtain ⟨g, hg₁, hg₂⟩ := glue₂ (I.X q) s' 0 hcomp
  obtain ⟨s, hs⟩ : ∃ s : (I.X q).obj.obj (op V),
      (I.X q).obj.map (homOfLE (sup_le h inf_le_left : V' ⊔ (V ⊓ O) ≤ V)).op s = g :=
    (ModuleCat.epi_iff_surjective _).mp ((hfl q).epi _) _
  refine ⟨s, ?_, ?_⟩
  · unfold VanishesOn
    have := congrArg ((I.X q).obj.map (homOfLE (le_sup_right : V ⊓ O ≤ V' ⊔ (V ⊓ O))).op) hs
    rw [res_res, hg₂] at this
    exact this
  · have := congrArg ((I.X q).obj.map (homOfLE (le_sup_left : V' ≤ V' ⊔ (V ⊓ O))).op) hs
    rw [res_res, hg₁] at this
    exact this

/-- A section vanishing on `O₁ ⊓ O₂` is a difference of a section vanishing on `O₁` and one
vanishing on `O₂`. -/
lemma exists_mv_split (hfl : ∀ n : ℤ, (I.X n).IsFlasque) {O₁ O₂ : Opens K} {q : ℤ}
    {V : Opens K} (s : (I.X q).obj.obj (op V)) (hs : VanishesOn I (O₁ ⊓ O₂) s) :
    ∃ s₁ s₂ : (I.X q).obj.obj (op V), VanishesOn I O₁ s₁ ∧ VanishesOn I O₂ s₂ ∧ s = s₁ - s₂ := by
  have hcomp : (I.X q).obj.map (homOfLE (inf_le_left : (V ⊓ O₂) ⊓ (V ⊓ O₁) ≤ V ⊓ O₂)).op
        ((I.X q).obj.map (homOfLE (inf_le_left : V ⊓ O₂ ≤ V)).op s) =
      (I.X q).obj.map (homOfLE (inf_le_right : (V ⊓ O₂) ⊓ (V ⊓ O₁) ≤ V ⊓ O₁)).op 0 := by
    rw [map_zero, res_res]
    apply hs.res_eq_zero
    intro z hz
    exact ⟨hz.2.2, hz.1.2⟩
  obtain ⟨g, hg₁, hg₂⟩ := glue₂ (I.X q) _ 0 hcomp
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : (I.X q).obj.obj (op V),
      (I.X q).obj.map (homOfLE (sup_le inf_le_left inf_le_left :
        (V ⊓ O₂) ⊔ (V ⊓ O₁) ≤ V)).op s₁ = g :=
    (ModuleCat.epi_iff_surjective _).mp ((hfl q).epi _) _
  refine ⟨s₁, s₁ - s, ?_, ?_, by abel⟩
  · unfold VanishesOn
    have := congrArg ((I.X q).obj.map (homOfLE (le_sup_right :
      V ⊓ O₁ ≤ (V ⊓ O₂) ⊔ (V ⊓ O₁))).op) hs₁
    rw [res_res, hg₂] at this
    exact this
  · unfold VanishesOn
    have := congrArg ((I.X q).obj.map (homOfLE (le_sup_left :
      V ⊓ O₂ ≤ (V ⊓ O₂) ⊔ (V ⊓ O₁))).op) hs₁
    rw [res_res, hg₁] at this
    rw [map_sub, this, sub_self]

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology
