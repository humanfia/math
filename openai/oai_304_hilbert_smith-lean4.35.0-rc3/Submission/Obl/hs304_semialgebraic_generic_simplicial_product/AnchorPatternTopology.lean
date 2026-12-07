import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.OrderedRootProducts
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootIncidence
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ClosedBandSupports

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

/-- On a preconnected base a continuous choice among finitely many distinct
continuous sheets has one fixed label. -/
theorem continuous_choice_eq_fixed_sheet {B Y I : Type}
    [TopologicalSpace B] [PreconnectedSpace B] [TopologicalSpace Y] [T2Space Y] [Finite I]
    (r : I → C(B, Y)) (hr : ∀ b, Function.Injective (fun i => r i b))
    (g : C(B, Y)) (hg : ∀ b, ∃ i, g b = r i b) (b₀ : B) :
    ∃ i, ∀ b, g b = r i b := by
  obtain ⟨i, hi⟩ := hg b₀
  refine ⟨i, fun b => ?_⟩
  exact Eq.mpr ((locally_constant_sheet_matching r hr g hg i).apply_eq_of_preconnectedSpace b b₀) hi

/-- Explicit increasing matching for all roots and signs, including tests
which vanish identically on the whole relative base. -/
theorem exists_increasing_sign_matching_of_zero_sections {B I : Type}
    [TopologicalSpace B] [PreconnectedSpace B]
    (n : ℕ) (r : Fin n → C(B, ℝ)) (hr : ∀ b, StrictMono (fun j => r j b))
    (g : I → B × ℝ → ℝ) (hg : ∀ i, Continuous (g i)) (J : I → Set (Fin n))
    (hzero : ∀ i, (∀ b t, g i (b, t) = 0) ∨
      (∀ b t, g i (b, t) = 0 ↔ ∃ j ∈ J i, t = r j b)) (b₀ : B) :
    ∃ F : IncreasingRealFamily B,
      (∀ b j, F.map b (r j b₀) = r j b) ∧ (∀ t, F.map b₀ t = t) ∧
      ∀ i b t, 0 < g i (b, F.map b t) ↔ 0 < g i (b₀, t) := by
  obtain ⟨F, hF, hbase⟩ := IncreasingRealFamily.exists_matching_basepoint n
    (fun j b => r j b) (fun j => (r j).continuous) hr b₀
  refine ⟨F, hF, hbase, ?_⟩
  apply sign_invariant_of_zero_matching F b₀ g hg ?_ hbase
  intro i b t
  rcases hzero i with hi | hi
  · simp only [hi]
  · rw [hi, hi]
    apply exists_congr
    intro j
    apply and_congr_right
    intro _
    rw [← hF b j]
    exact (F.map b).injective.eq_iff

/-- Increasing sign matching carries entire closed intervals to entire
closed intervals, so whole-band selection is preserved. -/
theorem fullBandSupport_iff_of_increasing_matching {B : Type} [TopologicalSpace B]
    (F : IncreasingRealFamily B) (b₀ : B) (l u : B → ℝ)
    (hl : ∀ b, F.map b (l b₀) = l b) (hu : ∀ b, F.map b (u b₀) = u b)
    (S : Set (B × ℝ))
    (hS : ∀ b t, (b, F.map b t) ∈ S ↔ (b₀, t) ∈ S) (b : B) :
    b ∈ fullBandSupport l u S ↔ b₀ ∈ fullBandSupport l u S := by
  constructor
  · intro hb t hlt htu
    apply (hS b t).mp
    apply hb (F.map b t)
    · rw [← hl b]
      exact (F.map b).monotone hlt
    · rw [← hu b]
      exact (F.map b).monotone htu
  · intro hb t hlt htu
    have hl' : l b₀ ≤ (F.map b).symm t := by
      have hh := (F.map b).symm.monotone (show F.map b (l b₀) ≤ t by rwa [hl b])
      simpa only [OrderIso.symm_apply_apply] using hh
    have hu' : (F.map b).symm t ≤ u b₀ := by
      have hh := (F.map b).symm.monotone (show t ≤ F.map b (u b₀) by rwa [hu b])
      simpa only [OrderIso.symm_apply_apply] using hh
    have hh := (hS b ((F.map b).symm t)).mpr (hb _ hl' hu')
    simpa only [OrderIso.apply_symm_apply] using hh

/-- Global continuous anchor choices in a finite delineated root family have
constant collisions and constant whole-band selection on a preconnected cell.
Every Boolean sign-determined set is handled simultaneously. -/
theorem anchor_collisions_and_band_support_constant_of_zero_sections
    {B I A K : Type} [TopologicalSpace B] [PreconnectedSpace B]
    (n : ℕ) (r : Fin n → C(B, ℝ)) (hr : ∀ b, StrictMono (fun j => r j b))
    (g : I → B × ℝ → ℝ) (hg : ∀ i, Continuous (g i)) (J : I → Set (Fin n))
    (hzero : ∀ i, (∀ b t, g i (b, t) = 0) ∨
      (∀ b t, g i (b, t) = 0 ↔ ∃ j ∈ J i, t = r j b))
    (a : A → C(B, ℝ)) (ha : ∀ i b, ∃ j, a i b = r j b)
    (S : K → Set (B × ℝ))
    (hS : ∀ k z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S k ↔ w ∈ S k))
    (b₀ : B) :
    (∀ i j b c, a i b = a j b ↔ a i c = a j c) ∧
      ∀ k i j b c,
        b ∈ fullBandSupport (a i) (a j) (S k) ↔
          c ∈ fullBandSupport (a i) (a j) (S k) := by
  obtain ⟨F, hF, _, hsign⟩ := exists_increasing_sign_matching_of_zero_sections
    n r hr g hg J hzero b₀
  have hanchor (i : A) (b : B) : F.map b (a i b₀) = a i b := by
    obtain ⟨j, hj⟩ := continuous_choice_eq_fixed_sheet r (fun b => (hr b).injective)
      (a i) (ha i) b₀
    rw [hj b₀, hj b, hF b j]
  have heq (i j : A) (b : B) : a i b = a j b ↔ a i b₀ = a j b₀ := by
    rw [← hanchor i b, ← hanchor j b]
    exact (F.map b).injective.eq_iff
  refine ⟨fun i j b c => (heq i j b).trans (heq i j c).symm, ?_⟩
  intro k i j b c
  have hmem (b : B) (t : ℝ) : (b, F.map b t) ∈ S k ↔ (b₀, t) ∈ S k :=
    hS k _ _ (fun i => hsign i b t)
  exact (fullBandSupport_iff_of_increasing_matching F b₀ (a i) (a j)
    (hanchor i) (hanchor j) (S k) hmem b).trans
      (fullBandSupport_iff_of_increasing_matching F b₀ (a i) (a j)
        (hanchor i) (hanchor j) (S k) hmem c).symm

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
