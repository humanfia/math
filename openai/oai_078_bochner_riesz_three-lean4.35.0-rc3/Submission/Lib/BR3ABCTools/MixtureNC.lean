/-
Adapted from: here:o088

Original weighted finite conditional nonconcentration tools, session x0331.
-/

import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

private theorem sum_cell_of_supported {X B : Type*} [DecidableEq B]
    (S : Finset X) (p : X → ℝ) (c : X → B) (t i : B)
    (hsupport : ∀ x ∈ S, p x ≠ 0 → c x = t) :
    (∑ x ∈ S.filter (fun x => c x = i), p x) =
      if t = i then ∑ x ∈ S, p x else 0 := by
  classical
  rw [Finset.sum_filter]
  by_cases ht : t = i
  · simp only [ht, ite_true]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : p x = 0
    · simp [hp]
    · simp [hsupport x hx hp, ht]
  · simp only [ht, ite_false]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hp : p x = 0
    · simp [hp]
    · simp [hsupport x hx hp, ht]

/-- Original weighted mixtures of whole cell-supported families inherit the
same conditional bound. No uniform-union multiplicity factor is needed. -/
theorem cell_supported_mixture_bound {I X B : Type*} [DecidableEq B]
    (J : Finset I) (T : Finset X) (a : I → ℝ) (p : I → X → ℝ)
    (c : X → B) (tag : I → B) (E : X → Prop) [DecidablePred E]
    {C : ℝ} (ha : ∀ j ∈ J, 0 ≤ a j)
    (hsupport : ∀ j ∈ J, ∀ x ∈ T, p j x ≠ 0 → c x = tag j)
    (hlocal : ∀ j ∈ J, (∑ x ∈ T.filter E, p j x) ≤ C * (∑ x ∈ T, p j x))
    (i : B) :
    (∑ x ∈ T.filter (fun x => c x = i ∧ E x), ∑ j ∈ J, a j * p j x) ≤
      C * (∑ x ∈ T.filter (fun x => c x = i), ∑ j ∈ J, a j * p j x) := by
  classical
  have hsum (S : Finset X) : (∑ x ∈ S, ∑ j ∈ J, a j * p j x) =
      ∑ j ∈ J, a j * (∑ x ∈ S, p j x) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hfamily (j : I) (hj : j ∈ J) :
      (∑ x ∈ T.filter (fun x => c x = i ∧ E x), p j x) ≤
        C * (∑ x ∈ T.filter (fun x => c x = i), p j x) := by
    have hfilter : T.filter (fun x => c x = i ∧ E x) =
        (T.filter E).filter (fun x => c x = i) := by
      ext x
      simp only [Finset.mem_filter]
      tauto
    rw [hfilter, sum_cell_of_supported (T.filter E) (p j) c (tag j) i
      (fun x hx => hsupport j hj x (Finset.mem_filter.mp hx).1),
      sum_cell_of_supported T (p j) c (tag j) i (hsupport j hj)]
    split_ifs
    · exact hlocal j hj
    · simp
  rw [hsum, hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hh := mul_le_mul_of_nonneg_left (hfamily j hj) (ha j hj)
  nlinarith only [hh]

/-- Transfer a conditional bound from an original reference law to a retained
population using upper domination and explicit retention in the FULL cell. -/
theorem cell_bound_of_dominated_retention {X B : Type*} [DecidableEq B]
    (T F : Finset X) (hFT : F ⊆ T) (p q : X → ℝ) (c : X → B)
    (E : X → Prop) [DecidablePred E]
    {A C θ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hq : ∀ x ∈ T, 0 ≤ q x) (hdom : ∀ x ∈ F, p x ≤ A * q x)
    (i : B)
    (hNC : (∑ x ∈ T.filter (fun x => c x = i ∧ E x), q x) ≤
      C * (∑ x ∈ T.filter (fun x => c x = i), q x))
    (hret : θ * (∑ x ∈ T.filter (fun x => c x = i), q x) ≤
      ∑ x ∈ F.filter (fun x => c x = i), p x) :
    (∑ x ∈ F.filter (fun x => c x = i ∧ E x), p x) ≤
      (A * C / θ) * (∑ x ∈ F.filter (fun x => c x = i), p x) := by
  classical
  have hnum : (∑ x ∈ F.filter (fun x => c x = i ∧ E x), p x) ≤
      A * C * (∑ x ∈ T.filter (fun x => c x = i), q x) := by
    calc
      _ ≤ ∑ x ∈ F.filter (fun x => c x = i ∧ E x), A * q x :=
        Finset.sum_le_sum (fun x hx => hdom x (Finset.mem_filter.mp hx).1)
      _ = A * ∑ x ∈ F.filter (fun x => c x = i ∧ E x), q x :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ A * ∑ x ∈ T.filter (fun x => c x = i ∧ E x), q x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ hFT)
          (fun x hx _ => hq x (Finset.mem_filter.mp hx).1)) hA
      _ ≤ A * (C * ∑ x ∈ T.filter (fun x => c x = i), q x) :=
        mul_le_mul_of_nonneg_left hNC hA
      _ = _ := by ring
  have hnumθ := mul_le_mul_of_nonneg_right hnum hθ.le
  have hretAC := mul_le_mul_of_nonneg_left hret (mul_nonneg hA hC)
  calc
    _ ≤ (A * C * (∑ x ∈ F.filter (fun x => c x = i), p x)) / θ := by
      apply (le_div_iff₀ hθ).mpr
      nlinarith only [hnumθ, hretAC]
    _ = _ := by ring

/-- Discarding every cell with insufficient ORIGINAL retained mass costs at
most the threshold times the total reference mass, without a cell-count loss. -/
theorem retain_cells_with_reference_mass {X B : Type*}
    [DecidableEq X] [DecidableEq B]
    (T F : Finset X) (hFT : F ⊆ T) (p q : X → ℝ) (c : X → B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hq : ∀ x ∈ T, 0 ≤ q x) :
    ∃ G ⊆ F,
      (∑ x ∈ F, p x) - θ * (∑ x ∈ T, q x) ≤ ∑ x ∈ G, p x ∧
      ∀ i : B, (G.filter (fun x => c x = i)).Nonempty →
        θ * (∑ x ∈ T.filter (fun x => c x = i), q x) ≤
          ∑ x ∈ G.filter (fun x => c x = i), p x := by
  classical
  let good : B → Prop := fun i =>
    θ * (∑ x ∈ T.filter (fun x => c x = i), q x) ≤
      ∑ x ∈ F.filter (fun x => c x = i), p x
  let G := F.filter (fun x => good (c x))
  let D := F.filter (fun x => ¬good (c x))
  have hGF : G ⊆ F := Finset.filter_subset _ _
  have hDF : D ⊆ F := Finset.filter_subset _ _
  have hpartition : (∑ x ∈ G, p x) + (∑ x ∈ D, p x) = ∑ x ∈ F, p x := by
    exact Finset.sum_filter_add_sum_filter_not F (fun x => good (c x)) p
  have hcell (i : B) :
      (∑ x ∈ D.filter (fun x => c x = i), p x) ≤
        θ * (∑ x ∈ T.filter (fun x => c x = i), q x) := by
    by_cases hi : good i
    · have hempty : D.filter (fun x => c x = i) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hxD, hxi⟩ := Finset.mem_filter.mp hx
        exact (Finset.mem_filter.mp hxD).2 (hxi ▸ hi)
      rw [hempty, Finset.sum_empty]
      exact mul_nonneg hθ (Finset.sum_nonneg (fun x hx =>
        hq x (Finset.mem_filter.mp hx).1))
    · have heq : D.filter (fun x => c x = i) = F.filter (fun x => c x = i) := by
        ext x
        simp only [D, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hxF, hxgood⟩, hxi⟩
          exact ⟨hxF, hxi⟩
        · rintro ⟨hxF, hxi⟩
          exact ⟨⟨hxF, hxi ▸ hi⟩, hxi⟩
      rw [heq]
      exact (lt_of_not_ge hi).le
  have hDsum : (∑ i ∈ T.image c, ∑ x ∈ D.filter (fun x => c x = i), p x) =
      ∑ x ∈ D, p x := Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem c (hFT (hDF hx))) p
  have hTsum : (∑ i ∈ T.image c, ∑ x ∈ T.filter (fun x => c x = i), q x) =
      ∑ x ∈ T, q x := Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem c hx) q
  have hcost := Finset.sum_le_sum (fun i (_hi : i ∈ T.image c) => hcell i)
  rw [hDsum, ← Finset.mul_sum, hTsum] at hcost
  refine ⟨G, hGF, by linarith, ?_⟩
  intro i hi
  obtain ⟨x, hx⟩ := hi
  obtain ⟨hxG, hxi⟩ := Finset.mem_filter.mp hx
  have hgood : good i := hxi ▸ (Finset.mem_filter.mp hxG).2
  have heq : G.filter (fun x => c x = i) = F.filter (fun x => c x = i) := by
    ext y
    simp only [G, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyF, hygood⟩, hyi⟩
      exact ⟨hyF, hyi⟩
    · rintro ⟨hyF, hyi⟩
      exact ⟨⟨hyF, hyi ▸ hgood⟩, hyi⟩
  rw [heq]
  exact hgood

/-- A single cell selection transfers every conditional interval estimate,
with the explicit likelihood/retention loss and original total-mass charge. -/
theorem exists_dominated_cell_interval_nc {X B : Type*}
    [DecidableEq X] [DecidableEq B]
    (T F : Finset X) (hFT : F ⊆ T) (p q v : X → ℝ) (c : X → B)
    {δ A L b θ : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hL : 0 ≤ L) (hθ : 0 < θ)
    (hq : ∀ x ∈ T, 0 ≤ q x) (hdom : ∀ x ∈ F, p x ≤ A * q x)
    (hNC : ∀ (i : B) (z R : ℝ), δ ≤ R → R ≤ 1 →
      (∑ x ∈ T.filter (fun x => c x = i ∧ |v x - z| ≤ R), q x) ≤
        L * R ^ b * (∑ x ∈ T.filter (fun x => c x = i), q x)) :
    ∃ G ⊆ F,
      (∑ x ∈ F, p x) - θ * (∑ x ∈ T, q x) ≤ ∑ x ∈ G, p x ∧
      ∀ (i : B) (z R : ℝ), δ ≤ R → R ≤ 1 →
        (∑ x ∈ G.filter (fun x => c x = i ∧ |v x - z| ≤ R), p x) ≤
          (A * L / θ) * R ^ b * (∑ x ∈ G.filter (fun x => c x = i), p x) := by
  classical
  obtain ⟨G, hGF, hmass, hret⟩ :=
    retain_cells_with_reference_mass T F hFT p q c hθ.le hq
  refine ⟨G, hGF, hmass, ?_⟩
  intro i z R hδR hR1
  obtain he | hn := (G.filter (fun x => c x = i)).eq_empty_or_nonempty
  · have he' : G.filter (fun x => c x = i ∧ |v x - z| ≤ R) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hx' : x ∈ G.filter (fun x => c x = i) := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
      simp only [he, Finset.notMem_empty] at hx'
    simp only [he', he, Finset.sum_empty, mul_zero, le_refl]
  · have hh := cell_bound_of_dominated_retention T G (hGF.trans hFT) p q c
      (fun x => |v x - z| ≤ R) hA
      (mul_nonneg hL (Real.rpow_nonneg (hδ.trans_le hδR).le b)) hθ hq
      (fun x hx => hdom x (hGF hx)) i (hNC i z R hδR hR1) (hret i hn)
    convert hh using 1 <;> ring

end Submission.Lib.BR3ABCTools
