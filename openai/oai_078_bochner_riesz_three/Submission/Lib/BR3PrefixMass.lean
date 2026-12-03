import Mathlib
import Submission.Lib.BR3TwoSided.Finite
import Submission.Lib.BR3ABCTools.MixtureNC

/-!
# Incidence-weighted prefix masses and conditional population bounds

Adapted from: here:o202
Own proofs by x0750; imports accepted finite population and retention APIs.

All populations are measured in the original pencils. Restricting the assigned
incidence graph does not replace their occupied-cell counts by the counts of the
restricted graph. This distinction retains a prefix excess in subsequent
conditioning arguments.
-/

namespace Submission.Lib.BR3PrefixMass

open Finset
open scoped BigOperators

variable {X L B : Type*} [DecidableEq B]

/-- Fine assigned mass in one line cell, with the original point weights. -/
noncomputable def mass (P : Finset X) (T : X → Finset L) (w : X → ℝ)
    (f : L → B) (b : B) : ℝ :=
  ∑ x ∈ P, w x * ((T x).filter (fun l => f l = b)).card

/-- The original points whose pencils meet the indicated line cell. -/
noncomputable def support (P : Finset X) (T : X → Finset L)
    (f : L → B) (b : B) : Finset X := by
  classical
  exact P.filter (fun x => b ∈ (T x).image f)

/-- Exact common nonempty-cell populations give one actual occupied count
for all original pencils. -/
theorem common_population (P : Finset X) (T : X → Finset L) (f : L → B)
    (m : ℕ) (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => f z = f l)).card =
        ((T y).filter (fun z => f z = f l')).card) :
    ∃ F M : ℕ, 0 < F ∧ 0 < M ∧ F * M = m ∧
      (∀ x ∈ P, ((T x).image f).card = F) ∧
      (∀ x ∈ P, ∀ b ∈ (T x).image f,
        ((T x).filter (fun l => f l = b)).card = M) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hP
  have hT₀ : (T x₀).Nonempty := card_pos.mp (by rw [hcard x₀ hx₀]; exact hm)
  obtain ⟨l₀, hl₀⟩ := hT₀
  let M := ((T x₀).filter (fun z => f z = f l₀)).card
  have hM : 0 < M := card_pos.mpr ⟨l₀, mem_filter.mpr ⟨hl₀, rfl⟩⟩
  have hmass : ∀ x ∈ P, ∀ b ∈ (T x).image f,
      ((T x).filter (fun l => f l = b)).card = M := by
    intro x hx b hb
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
    exact hreg x hx x₀ hx₀ l hl l₀ hl₀
  have hprod : ∀ x ∈ P, ((T x).image f).card * M = m := by
    intro x hx
    rw [← hcard x hx]
    exact (Submission.Lib.BR3TwoSided.Finite.image_card_mul (T x) f M
      (hmass x hx)).symm
  let F := ((T x₀).image f).card
  refine ⟨F, M, ?_, hM, hprod x₀ hx₀, ?_, hmass⟩
  · exact card_pos.mpr ⟨f l₀, mem_image_of_mem f hl₀⟩
  · intro x hx
    exact Nat.eq_of_mul_eq_mul_right hM ((hprod x hx).trans (hprod x₀ hx₀).symm)

/-- A cell has its common population or is empty. -/
theorem cell_card (P : Finset X) (T : X → Finset L) (f : L → B) (M : ℕ)
    (hM : ∀ x ∈ P, ∀ b ∈ (T x).image f,
      ((T x).filter (fun l => f l = b)).card = M)
    {x : X} (hx : x ∈ P) (b : B) :
    ((T x).filter (fun l => f l = b)).card =
      if b ∈ (T x).image f then M else 0 := by
  classical
  split_ifs with hb
  · exact hM x hx b hb
  · apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro l hl hfb
    exact hb (mem_image.mpr ⟨l, hl, hfb⟩)

/-- The weighted original cell mass retains the actual occupied count `F`.
No equality of occupied supports between the pencils is used. -/
theorem original_mass_identity (P : Finset X) (T : X → Finset L)
    (w : X → ℝ) (f : L → B) (F M m : ℕ) (hprod : F * M = m)
    (hM : ∀ x ∈ P, ∀ b ∈ (T x).image f,
      ((T x).filter (fun l => f l = b)).card = M) (b : B) :
    (F : ℝ) * mass P T w f b =
      (m : ℝ) * ∑ x ∈ support P T f b, w x := by
  classical
  have hprod' : (F : ℝ) * M = m := by exact_mod_cast hprod
  unfold mass support
  rw [mul_sum, sum_filter, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [cell_card P T f M hM hx b]
  split_ifs with hb
  · rw [show (F : ℝ) * (w x * M) = ((F : ℝ) * M) * w x by ring, hprod']
  · simp

/-- A retained assigned graph is dominated by the original cell mass,
with the original occupied-pencil count kept on the left. -/
theorem retained_mass_le (P : Finset X) (T G : X → Finset L)
    (w : X → ℝ) (f : L → B) (F M m : ℕ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hprod : F * M = m)
    (hM : ∀ x ∈ P, ∀ b ∈ (T x).image f,
      ((T x).filter (fun l => f l = b)).card = M) (b : B) :
    (F : ℝ) * mass P G w f b ≤
      (m : ℝ) * ∑ x ∈ support P T f b, w x := by
  classical
  rw [← original_mass_identity P T w f F M m hprod hM b]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hGT x hx)))) (hw x hx)

/-- A support bound gives a fine incidence-mass bound at its ACTUAL
occupied-pencil count, including after arbitrary graph restriction. -/
theorem retained_mass_bound (P : Finset X) (T G : X → Finset L)
    (w : X → ℝ) (f : L → B) (F M m : ℕ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hprod : F * M = m)
    (hM : ∀ x ∈ P, ∀ b ∈ (T x).image f,
      ((T x).filter (fun l => f l = b)).card = M)
    {A : ℝ} (b : B) (hA : (∑ x ∈ support P T f b, w x) ≤ A) :
    (F : ℝ) * mass P G w f b ≤ (m : ℝ) * A :=
  (retained_mass_le P T G w f F M m hw hGT hprod hM b).trans
    (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _))

/-- The mass bound directly in terms of an ORIGINAL occupied-pencil
count, with no auxiliary common-population witness in the inputs. -/
theorem actual_prefix_mass_bound (P : Finset X) (T G : X → Finset L)
    (w : X → ℝ) (f : L → B) (m : ℕ) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => f z = f l)).card =
        ((T y).filter (fun z => f z = f l')).card)
    (hw : ∀ x ∈ P, 0 ≤ w x) (hGT : ∀ x ∈ P, G x ⊆ T x)
    {x₀ : X} (hx₀ : x₀ ∈ P) {A : ℝ} (b : B)
    (hA : (∑ x ∈ support P T f b, w x) ≤ A) :
    (((T x₀).image f).card : ℝ) * mass P G w f b ≤ (m : ℝ) * A := by
  obtain ⟨F, M, _, _, hprod, hF, hM⟩ :=
    common_population P T f m ⟨x₀, hx₀⟩ hm hcard hreg
  rw [hF x₀ hx₀]
  exact retained_mass_bound P T G w f F M m hw hGT hprod hM b hA

/-- After conditioning on a sufficiently heavy mother cell, the actual
prefix-count ratio supplies the improved point exponent. The fine and mother
bounds use the same ORIGINAL incidence population `Z`. -/
theorem conditioned_mass {μj μa Z A C ha hj Fa Fj s t v : ℝ}
    (hha : 0 < ha) (hhj : 0 < hj) (hFj : 0 < Fj) (hC : 0 < C)
    (hA : 0 ≤ A) (hμa : 0 ≤ μa)
    (hchild : Fj * μj ≤ A * hj ^ t * Z)
    (hmother : C * ha ^ t * Z ≤ Fa * μa)
    (hprofile : Fa ≤ (hj / ha) ^ (s + v) * Fj) :
    μj ≤ (A / C) * (hj / ha) ^ (s + t + v) * μa := by
  have hZ : Z ≤ Fa * μa / (C * ha ^ t) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hmother)
  have hratio : Fa / Fj ≤ (hj / ha) ^ (s + v) :=
    (div_le_iff₀ hFj).mpr hprofile
  calc
    μj ≤ (A * hj ^ t * Z) / Fj :=
      (le_div_iff₀ hFj).mpr (by simpa only [mul_comm] using hchild)
    _ ≤ (A * hj ^ t * (Fa * μa / (C * ha ^ t))) / Fj := by
      gcongr
    _ = (A / C) * (hj / ha) ^ t * (Fa / Fj) * μa := by
      rw [Real.div_rpow hhj.le hha.le]
      ring
    _ ≤ (A / C) * (hj / ha) ^ t * ((hj / ha) ^ (s + v)) * μa := by
      gcongr
    _ = (A / C) * (hj / ha) ^ (s + t + v) * μa := by
      rw [mul_assoc (A / C), ← Real.rpow_add (div_pos hhj hha)]
      congr 2
      ring_nf

/-- A tight count of the actual mother cells lets us discard light mothers
at a controlled incidence-mass cost. The retained mass is not renormalized. -/
theorem exists_heavy_mothers (S : Finset B) (W : B → ℝ)
    {K τ Z : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (hZ : 0 ≤ Z)
    (hcard : (S.card : ℝ) ≤ K) :
    ∃ H ⊆ S, (∑ b ∈ S, W b) - τ * Z ≤ ∑ b ∈ H, W b ∧
      ∀ b ∈ H, τ * Z / K ≤ W b := by
  classical
  obtain ⟨H, hHS, hmass, hgood⟩ :=
    Submission.Lib.BR3ABCTools.retain_cells_with_reference_mass
      S S (Subset.refl _) W (fun _ => Z / K) id hτ (fun _ _ => by positivity)
  refine ⟨H, hHS, ?_, ?_⟩
  · have hsum : (∑ _b ∈ S, Z / K) ≤ Z := by
      simp only [sum_const, nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hcard (div_nonneg hZ hK.le)).trans
      exact le_of_eq (by field_simp)
    have := mul_le_mul_of_nonneg_left hsum hτ
    linarith
  · intro b hb
    have hne : (H.filter (fun x => id x = b)).Nonempty :=
      ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
    have h := hgood b hne
    have hbS := hHS hb
    have hSf : S.filter (fun x => id x = b) = {b} := by
      ext x
      simp only [mem_filter, id_eq, mem_singleton]
      constructor
      · exact fun hx => hx.2
      · rintro rfl
        exact ⟨hbS, rfl⟩
    have hHf : H.filter (fun x => id x = b) = {b} := by
      ext x
      simp only [mem_filter, id_eq, mem_singleton]
      constructor
      · exact fun hx => hx.2
      · rintro rfl
        exact ⟨hb, rfl⟩
    rw [hSf, hHf] at h
    simpa only [sum_singleton, mul_div_assoc] using h

/-- With the tight mother count written at its actual prefix population,
every retained mother has the precise lower mass used by `conditioned_mass`. -/
theorem exists_profile_heavy_mothers (S : Finset B) (W : B → ℝ)
    {A Fa ha t τ Z : ℝ} (hA : 0 < A) (hFa : 0 < Fa) (hha : 0 < ha)
    (hτ : 0 ≤ τ) (hZ : 0 ≤ Z)
    (hcard : (S.card : ℝ) ≤ A * Fa * ha ^ (-t)) :
    ∃ H ⊆ S, (∑ b ∈ S, W b) - τ * Z ≤ ∑ b ∈ H, W b ∧
      ∀ b ∈ H, (τ / A) * ha ^ t * Z ≤ Fa * W b := by
  obtain ⟨H, hHS, hmass, hgood⟩ := exists_heavy_mothers S W
    (by positivity : 0 < A * Fa * ha ^ (-t)) hτ hZ hcard
  refine ⟨H, hHS, hmass, ?_⟩
  intro b hb
  have h := mul_le_mul_of_nonneg_left (hgood b hb) hFa.le
  convert h using 1
  rw [Real.rpow_neg hha.le]
  field_simp

end Submission.Lib.BR3PrefixMass
