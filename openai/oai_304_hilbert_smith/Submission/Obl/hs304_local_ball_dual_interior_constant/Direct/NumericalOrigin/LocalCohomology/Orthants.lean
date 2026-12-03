-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/LocalCohomology/Orthants.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/LocalCohomology/Orthants.lean.
-- Adapted from this LOT tree, o181/session x0840, commit 6d4f582,
-- Submission/Lib/HS304LocalCohomology/Orthants.lean.
-- Inherited support induction is by session x0663 (b52fa39);
-- accepted o167 section bookkeeping is imported rather than copied.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology.SupportInduction
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology.SupportLine

/-!
# Convex open sets transverse to coordinate subspaces

The admissible opens at level `j` are convex opens meeting the subspace on
which the first `j` coordinates vanish. Cutting one of them by either side
of coordinate `j` yields an admissible open at level `j - 1`.
-/

set_option autoImplicit false

open CategoryTheory TopologicalSpace Opposite
open Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology

open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} {N : ℕ} (e : K ≃ₜ (Fin N → ℝ))

def positiveHalf (j : ℕ) : Opens K :=
  if hj : j < N then
    ⟨{z | 0 < e z ⟨j, hj⟩},
      isOpen_lt continuous_const ((continuous_apply _).comp e.continuous)⟩
  else ⊥

def negativeHalf (j : ℕ) : Opens K :=
  if hj : j < N then
    ⟨{z | e z ⟨j, hj⟩ < 0},
      isOpen_lt ((continuous_apply _).comp e.continuous) continuous_const⟩
  else ⊥

def coordinateAdmissible (j : ℕ) (V : Opens K) : Prop :=
  j ≤ N ∧ Convex ℝ (e '' (V : Set K)) ∧
    ∃ x ∈ V, ∀ i : Fin N, i.val < j → e x i = 0

lemma coordinateHalves_inf (j : ℕ) : positiveHalf e j ⊓ negativeHalf e j = ⊥ := by
  by_cases hj : j < N
  · apply bot_unique
    intro z hz
    change False
    have hp : 0 < e z ⟨j, hj⟩ := by simpa [positiveHalf, hj] using hz.1
    have hn : e z ⟨j, hj⟩ < 0 := by simpa [negativeHalf, hj] using hz.2
    exact (lt_irrefl (0 : ℝ)) (hp.trans hn)
  · simp [positiveHalf, negativeHalf, hj]

lemma positiveHalf_image {j : ℕ} (hj : j < N) :
    e '' (positiveHalf e j : Set K) = {y | 0 < y ⟨j, hj⟩} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [positiveHalf, hj] using hz
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    simpa [positiveHalf, hj] using hy

lemma negativeHalf_image {j : ℕ} (hj : j < N) :
    e '' (negativeHalf e j : Set K) = {y | y ⟨j, hj⟩ < 0} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [negativeHalf, hj] using hz
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    simpa [negativeHalf, hj] using hy

lemma coordinateAdmissible_down {j : ℕ} {V : Opens K}
    (hV : coordinateAdmissible e (j + 1) V) : coordinateAdmissible e j V := by
  obtain ⟨hN, hc, x, hx, hz⟩ := hV
  exact ⟨by omega, hc, x, hx, fun i hi => hz i (by omega)⟩

/-- Small positive and negative displacements in the next coordinate stay
inside the given open set and preserve the previous zero coordinates. -/
lemma coordinateAdmissible_cut {j : ℕ} {V : Opens K}
    (hV : coordinateAdmissible e (j + 1) V) :
    coordinateAdmissible e j (V ⊓ negativeHalf e j) ∧
      coordinateAdmissible e j (V ⊓ positiveHalf e j) := by
  obtain ⟨hN, hc, x, hx, hz⟩ := hV
  have hj : j < N := by omega
  let i : Fin N := ⟨j, hj⟩
  let line : ℝ → K := fun t => e.symm (e x + t • Pi.single i 1)
  have hline : Continuous line := by dsimp [line]; fun_prop
  have hopen : IsOpen (line ⁻¹' (V : Set K)) := V.isOpen.preimage hline
  have hzero : (0 : ℝ) ∈ line ⁻¹' (V : Set K) := by simpa [line] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have hplus : line (δ / 2) ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith)
  have hminus : line (-(δ / 2)) ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (half_pos hδ)]
    linarith)
  have hline_i (t : ℝ) : e (line t) i = t := by
    simp [line, hz i (by dsimp [i]; omega)]
  have hline_prev (t : ℝ) (k : Fin N) (hk : k.val < j) : e (line t) k = 0 := by
    have hki : k ≠ i := by intro h; subst h; exact (lt_irrefl j) hk
    simp [line, hz k (by omega), Pi.single_eq_of_ne hki]
  have hconv_neg : Convex ℝ (e '' ((V ⊓ negativeHalf e j : Opens K) : Set K)) := by
    change Convex ℝ (e '' ((V : Set K) ∩ (negativeHalf e j : Set K)))
    rw [Set.image_inter e.injective, negativeHalf_image e hj]
    exact hc.inter (convex_halfSpace_lt
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).isLinear 0)
  have hconv_pos : Convex ℝ (e '' ((V ⊓ positiveHalf e j : Opens K) : Set K)) := by
    change Convex ℝ (e '' ((V : Set K) ∩ (positiveHalf e j : Set K)))
    rw [Set.image_inter e.injective, positiveHalf_image e hj]
    exact hc.inter (convex_halfSpace_gt
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).isLinear 0)
  refine ⟨⟨by omega, hconv_neg, line (-(δ / 2)), ⟨hminus, ?_⟩,
      fun k hk => hline_prev _ k hk⟩,
    ⟨by omega, hconv_pos, line (δ / 2), ⟨hplus, ?_⟩,
      fun k hk => hline_prev _ k hk⟩⟩
  · change line (-(δ / 2)) ∈ negativeHalf e j
    simp only [negativeHalf, dite_eq_left hj, Opens.mem_mk, Set.mem_ofPred_eq]
    change e (line (-(δ / 2))) i < 0
    rw [hline_i]
    linarith
  · change line (δ / 2) ∈ positiveHalf e j
    simp only [positiveHalf, dite_eq_left hj, Opens.mem_mk, Set.mem_ofPred_eq]
    change 0 < e (line (δ / 2)) i
    rw [hline_i]
    exact half_pos hδ

lemma coordinateAdmissible_top : coordinateAdmissible e N ⊤ := by
  refine ⟨le_rfl, ?_, e.symm 0, trivial, ?_⟩
  · simpa only [Opens.coe_top, Set.image_univ, Set.range_eq_univ.mpr e.surjective] using
      (convex_univ : Convex ℝ (Set.univ : Set (Fin N → ℝ)))
  · intro i _
    simp

lemma mem_coordOpens_iff (j : ℕ) (x : K) :
    x ∈ coordOpens (positiveHalf e) (negativeHalf e) j ↔
      ∃ i : Fin N, i.val < j ∧ e x i ≠ 0 := by
  induction j with
  | zero => simp [coordOpens]
  | succ j ih =>
    change (x ∈ coordOpens (positiveHalf e) (negativeHalf e) j ∨
      x ∈ positiveHalf e j ∨ x ∈ negativeHalf e j) ↔ _
    rw [ih]
    by_cases hj : j < N
    · simp only [positiveHalf, negativeHalf, dite_eq_left hj, Opens.mem_mk, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨i, hi, hxi⟩ | hp | hn)
        · exact ⟨i, by omega, hxi⟩
        · exact ⟨⟨j, hj⟩, by simp, ne_of_gt hp⟩
        · exact ⟨⟨j, hj⟩, by simp, ne_of_lt hn⟩
      · rintro ⟨i, hi, hxi⟩
        by_cases hij : i.val < j
        · exact Or.inl ⟨i, hij, hxi⟩
        · have hival : i.val = j := by omega
          have heq : i = ⟨j, hj⟩ := Fin.ext hival
          subst heq
          rcases lt_or_gt_of_ne hxi with hn | hp
          · exact Or.inr (Or.inr hn)
          · exact Or.inr (Or.inl hp)
    · simp only [positiveHalf, negativeHalf, dite_eq_right hj, Opens.mem_bot, or_false]
      constructor
      · rintro ⟨i, hi, hxi⟩
        exact ⟨i, by omega, hxi⟩
      · rintro ⟨i, hi, hxi⟩
        exact ⟨i, by omega, hxi⟩

/-- At the final stage the vanishing open is the complement of the origin. -/
lemma coordOpens_top :
    (coordOpens (positiveHalf e) (negativeHalf e) N : Set K) = {e.symm 0}ᶜ := by
  ext x
  change (x ∈ coordOpens (positiveHalf e) (negativeHalf e) N) ↔ x ∈ {e.symm 0}ᶜ
  rw [mem_coordOpens_iff]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, _, hxi⟩ heq
    subst heq
    exact hxi (by simp)
  · intro hx
    have hne : e x ≠ 0 := by intro h; exact hx (e.injective (by simpa using h))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, i.isLt, hi⟩

variable {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

/-- The degree-zero and convex-acyclicity facts of a constant-sheaf resolution.
They are stated at the level of actual sections, so the calculation applies
equally to the full Euclidean space and its literal full-open subtype. -/
structure ConvexComplexData (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ)
    (e : K ≃ₜ (Fin N → ℝ)) where
  flasque : ∀ n : ℤ, (I.X n).IsFlasque
  negative : ∀ q : ℤ, q < 0 → ∀ (V : Opens K) (s : (I.X q).obj.obj (op V)), s = 0
  acyclic : ∀ V : Opens K, Convex ℝ (e '' (V : Set K)) →
    ∀ p q : ℤ, p + 1 = q → 1 ≤ q → ∀ s : (I.X q).obj.obj (op V),
      IsCocycle I s → ∃ t : (I.X p).obj.obj (op V), (I.d p q).hom.app (op V) t = s
  zero_injective : ∀ (V V' : Opens K) (h : V' ≤ V),
    Convex ℝ (e '' (V : Set K)) → (V : Set K).Nonempty →
      Convex ℝ (e '' (V' : Set K)) → (V' : Set K).Nonempty →
        ∀ s : (I.X 0).obj.obj (op V), IsCocycle I s →
          (I.X 0).obj.map (homOfLE h).op s = 0 → s = 0
  zero_surjective : ∀ (V V' : Opens K) (h : V' ≤ V),
    Convex ℝ (e '' (V : Set K)) → (V : Set K).Nonempty →
      Convex ℝ (e '' (V' : Set K)) → (V' : Set K).Nonempty →
        ∀ s' : (I.X 0).obj.obj (op V'), IsCocycle I s' →
          ∃ s : (I.X 0).obj.obj (op V), IsCocycle I s ∧
            (I.X 0).obj.map (homOfLE h).op s = s'
  zero_coordinate : ∀ V : Opens K, Convex ℝ (e '' (V : Set K)) → (V : Set K).Nonempty →
    Nonempty (SupportCoordinate I ⊥ V 0)

/-- Supported cohomology of the origin vanishes away from the ambient
dimension and has a scalar coordinate in the ambient dimension. -/
theorem coordinateSupportCalculation (D : ConvexComplexData I e) :
    VanishOff I (coordOpens (positiveHalf e) (negativeHalf e) N) N ⊤ ∧
      Nonempty (SupportCoordinate I (coordOpens (positiveHalf e) (negativeHalf e) N) ⊤ N) := by
  have hne : ∀ j V, coordinateAdmissible e j V → (V : Set K).Nonempty := by
    rintro j V ⟨_, _, x, hx, _⟩
    exact ⟨x, hx⟩
  have hc :=  supports_induction D.flasque (positiveHalf e) (negativeHalf e)
    (coordinateHalves_inf e) (coordinateAdmissible e)
    (fun j V hV => coordinateAdmissible_cut e hV)
    (fun j V hV => coordinateAdmissible_down e hV) D.negative
    (fun V hV => D.acyclic V hV.2.1)
    (fun V V' h hV hV' =>
      D.zero_injective V V' h hV.2.1 (hne 0 V hV) hV'.2.1 (hne 0 V' hV'))
    (fun V V' h hV hV' =>
      D.zero_surjective V V' h hV.2.1 (hne 0 V hV) hV'.2.1 (hne 0 V' hV'))
  have half : ∀ j V, coordinateAdmissible e (j + 1) V →
      AcyclicOff I (coordOpens (positiveHalf e) (negativeHalf e) j ⊔ negativeHalf e j) V ∧
        AcyclicOff I (coordOpens (positiveHalf e) (negativeHalf e) j ⊔ positiveHalf e j) V := by
    intro j V hV
    have hVj := coordinateAdmissible_down e hV
    have hVN := (coordinateAdmissible_cut e hV).1
    have hVP := (coordinateAdmissible_cut e hV).2
    exact ⟨half_vanishing D.flasque (hc j V hVj).1 (hc j _ hVN).1
        ((hc j V hVj).2 _ inf_le_left hVN).1 ((hc j V hVj).2 _ inf_le_left hVN).2,
      half_vanishing D.flasque (hc j V hVj).1 (hc j _ hVP).1
        ((hc j V hVj).2 _ inf_le_left hVP).1 ((hc j V hVj).2 _ inf_le_left hVP).2⟩
  exact ⟨(hc N ⊤ (coordinateAdmissible_top e)).1,
    supports_coordinate_induction D.flasque (positiveHalf e) (negativeHalf e)
      (coordinateHalves_inf e) (coordinateAdmissible e)
      (fun j V hV => coordinateAdmissible_down e hV) half
      (fun V hV => D.zero_coordinate V hV.2.1 (hne 0 V hV)) N ⊤
      (coordinateAdmissible_top e)⟩

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology
