import Submission.Obl.br3_isotropic_uniform_rate_gap.Tables

/-!
# Two conditionally independent copies, and fiberwise counting bounds

`star2 P O` is the law of two copies of `ω` that are conditionally independent given
the observation `O`.  Both coordinates have law `P`, the observation agrees on the
support, and the conditional entropies of functions of the two copies add.

`condEnt_le_sum_log_card` bounds a conditional entropy by the average logarithm of
the fiber multiplicities.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

namespace Obs

open Finset Submission.Lib.BR3Transport

variable {Ω : Type*} [Fintype Ω]

/-- Entropy only depends on the values on the support. -/
theorem ent_congr_support {P : Ω → ℝ} {α : Type*} [DecidableEq α] (X Y : Ω → α)
    (h : ∀ ω, P ω ≠ 0 → X ω = Y ω) : ent P X = ent P Y := by
  unfold ent
  apply sum_congr rfl
  intro ω _
  by_cases hω : P ω = 0
  · simp [hω]
  · have hf : fiberMass P X (X ω) = fiberMass P Y (Y ω) := by
      unfold fiberMass
      apply sum_congr rfl
      intro ω' _
      by_cases hω' : P ω' = 0
      · simp [hω']
      · rw [h ω hω, h ω' hω']
    rw [hf]

/-- Two copies conditionally independent given `O`. -/
noncomputable def star2 {κ : Type*} [DecidableEq κ] (P : Ω → ℝ) (O : Ω → κ) : Ω × Ω → ℝ :=
  fun x => if O x.1 = O x.2 then P x.1 * P x.2 / fiberMass P O (O x.1) else 0

variable {P : Ω → ℝ}

theorem star2_nonneg (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] (O : Ω → κ)
    (x : Ω × Ω) : 0 ≤ star2 P O x := by
  unfold star2
  split_ifs
  · exact div_nonneg (mul_nonneg (hP _) (hP _)) (fiberMass_nonneg P O hP _)
  · exact le_rfl

/-- A mass divided by the mass of its own fiber, times that fiber mass. -/
theorem div_fiberMass_mul (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] (O : Ω → κ)
    (ω : Ω) : P ω / fiberMass P O (O ω) * fiberMass P O (O ω) = P ω := by
  rcases (fiberMass_nonneg P O hP (O ω)).eq_or_lt with h0 | hpos
  · have hPω : P ω = 0 := le_antisymm (h0 ▸ le_fiberMass P O hP ω) (hP ω)
    rw [hPω]
    simp
  · field_simp

/-- Summing `star2` over the second copy gives `P`. -/
theorem sum_star2_left (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] (O : Ω → κ)
    (a : Ω) : ∑ b, star2 P O (a, b) = P a := by
  have h : ∑ b, star2 P O (a, b) =
      P a / fiberMass P O (O a) * ∑ b, (if O b = O a then P b else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    unfold star2
    by_cases hb : O b = O a
    · rw [if_pos hb.symm, if_pos hb]
      ring
    · rw [if_neg (Ne.symm hb), if_neg hb, mul_zero]
  rw [h]
  exact div_fiberMass_mul hP O a

/-- Summing `star2` over the first copy gives `P`. -/
theorem sum_star2_right (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] (O : Ω → κ)
    (b : Ω) : ∑ a, star2 P O (a, b) = P b := by
  have h : ∑ a, star2 P O (a, b) =
      P b / fiberMass P O (O b) * ∑ a, (if O a = O b then P a else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    unfold star2
    by_cases ha : O a = O b
    · rw [if_pos ha, if_pos ha, ha]
      ring
    · rw [if_neg ha, if_neg ha, mul_zero]
  rw [h]
  exact div_fiberMass_mul hP O b

/-- The first coordinate of `star2` has law `P`. -/
theorem push_star2_fst (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] [DecidableEq Ω]
    (O : Ω → κ) : push (star2 P O) Prod.fst = P := by
  funext ω
  show (∑ x : Ω × Ω, if x.1 = ω then star2 P O x else 0) = P ω
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single ω]
  · simp only [ite_true]
    exact sum_star2_left hP O ω
  · intro a _ ha
    simp [ha]
  · simp

/-- The second coordinate of `star2` has law `P`. -/
theorem push_star2_snd (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] [DecidableEq Ω]
    (O : Ω → κ) : push (star2 P O) Prod.snd = P := by
  funext ω
  show (∑ x : Ω × Ω, if x.2 = ω then star2 P O x else 0) = P ω
  rw [Fintype.sum_prod_type]
  have h : ∀ a : Ω, (∑ b : Ω, if (a, b).2 = ω then star2 P O (a, b) else 0) =
      star2 P O (a, ω) := by
    intro a
    rw [sum_eq_single ω]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [sum_congr rfl fun a _ => h a]
  exact sum_star2_right hP O ω

theorem sum_star2 (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) {κ : Type*} [DecidableEq κ]
    (O : Ω → κ) : ∑ x, star2 P O x = 1 := by
  rw [Fintype.sum_prod_type]
  rw [sum_congr rfl fun a _ => sum_star2_left hP O a]
  exact hP1

/-- On the support of `star2`, both copies have the same observation. -/
theorem star2_obs_eq {κ : Type*} [DecidableEq κ] (O : Ω → κ) {x : Ω × Ω}
    (hx : star2 P O x ≠ 0) : O x.1 = O x.2 := by
  unfold star2 at hx
  by_contra h
  rw [if_neg h] at hx
  exact hx rfl

/-- On the support of `star2`, both copies have positive mass. -/
theorem star2_pos_fst (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] (O : Ω → κ)
    {x : Ω × Ω} (hx : star2 P O x ≠ 0) : 0 < P x.1 := by
  rcases (hP x.1).eq_or_lt with h0 | hpos
  · exfalso
    apply hx
    unfold star2
    rw [← h0]
    simp
  · exact hpos

theorem star2_pos_snd (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] (O : Ω → κ)
    {x : Ω × Ω} (hx : star2 P O x ≠ 0) : 0 < P x.2 := by
  rcases (hP x.2).eq_or_lt with h0 | hpos
  · exfalso
    apply hx
    unfold star2
    rw [← h0]
    simp
  · exact hpos

/-- Integrating a function of the first copy against `star2`. -/
theorem sum_star2_mul_fst (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] (O : Ω → κ)
    (g : Ω → ℝ) : ∑ x, star2 P O x * g x.1 = ∑ ω, P ω * g ω := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  show ∑ b, star2 P O (a, b) * g a = P a * g a
  rw [← sum_mul, sum_star2_left hP O a]

/-- Integrating a function of the second copy against `star2`. -/
theorem sum_star2_mul_snd (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ] (O : Ω → κ)
    (g : Ω → ℝ) : ∑ x, star2 P O x * g x.2 = ∑ ω, P ω * g ω := by
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro b _
  show ∑ a, star2 P O (a, b) * g b = P b * g b
  rw [← sum_mul, sum_star2_right hP O b]

/-- The joint fiber masses of `star2`: conditional independence given `O`. -/
theorem fiberMass_star2 {κ α β : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β]
    (O : Ω → κ) (X : Ω → α) (Y : Ω → β) (a : α) (b : β) (o : κ) :
    fiberMass (star2 P O) (fun x => (X x.1, Y x.2, O x.1)) (a, b, o) =
      fiberMass P (fun ω => (X ω, O ω)) (a, o) * fiberMass P (fun ω => (Y ω, O ω)) (b, o) /
        fiberMass P O o := by
  have hpt : ∀ x₁ x₂ : Ω,
      (if (X x₁, Y x₂, O x₁) = (a, b, o) then star2 P O (x₁, x₂) else 0) =
        (if (X x₁, O x₁) = (a, o) then P x₁ else 0) *
          (if (Y x₂, O x₂) = (b, o) then P x₂ else 0) / fiberMass P O o := by
    intro x₁ x₂
    unfold star2
    by_cases h1 : X x₁ = a <;> by_cases h2 : Y x₂ = b <;> by_cases h3 : O x₁ = o <;>
      by_cases h4 : O x₂ = o
    all_goals
      have h4' : (o = O x₂) ↔ (O x₂ = o) := eq_comm
      simp [h1, h2, h3, h4, h4']
  have h1 : fiberMass (star2 P O) (fun x => (X x.1, Y x.2, O x.1)) (a, b, o) =
      ∑ x₁, ∑ x₂, (if (X x₁, Y x₂, O x₁) = (a, b, o) then star2 P O (x₁, x₂) else 0) := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
  rw [h1]
  simp_rw [hpt]
  unfold fiberMass
  rw [sum_mul_sum, sum_div]
  apply sum_congr rfl
  intro x₁ _
  rw [sum_div]

/-- Conditional independence: `H(X₁, Y₂, O₁) = H(X, O) + H(Y, O) - H(O)`. -/
theorem ent_star2_indep (hP : ∀ ω, 0 ≤ P ω) {κ α β : Type*} [DecidableEq κ] [DecidableEq α]
    [DecidableEq β] (O : Ω → κ) (X : Ω → α) (Y : Ω → β) :
    ent (star2 P O) (fun x => (X x.1, Y x.2, O x.1)) =
      ent P (fun ω => (X ω, O ω)) + ent P (fun ω => (Y ω, O ω)) - ent P O := by
  set FX : Ω → ℝ := fun ω => fiberMass P (fun ω => (X ω, O ω)) (X ω, O ω) with hFX
  set FY : Ω → ℝ := fun ω => fiberMass P (fun ω => (Y ω, O ω)) (Y ω, O ω) with hFY
  set FO : Ω → ℝ := fun ω => fiberMass P O (O ω) with hFO
  have hpt : ∀ x : Ω × Ω,
      star2 P O x * -Real.log
          (fiberMass (star2 P O) (fun x => (X x.1, Y x.2, O x.1)) (X x.1, Y x.2, O x.1)) =
        star2 P O x * -Real.log (FX x.1) + star2 P O x * -Real.log (FY x.2) -
          star2 P O x * -Real.log (FO x.1) := by
    intro x
    by_cases hx : star2 P O x = 0
    · rw [hx]
      ring
    have hO := star2_obs_eq O hx
    have hp1 := star2_pos_fst hP O hx
    have hp2 := star2_pos_snd hP O hx
    have hfx : 0 < FX x.1 := hp1.trans_le (le_fiberMass P (fun ω => (X ω, O ω)) hP x.1)
    have hfy : 0 < FY x.2 := hp2.trans_le (le_fiberMass P (fun ω => (Y ω, O ω)) hP x.2)
    have hfo : 0 < FO x.1 := hp1.trans_le (le_fiberMass P O hP x.1)
    rw [fiberMass_star2]
    have e : fiberMass P (fun ω => (Y ω, O ω)) (Y x.2, O x.1) = FY x.2 := by
      rw [hFY]
      simp only
      rw [hO]
    rw [e]
    change star2 P O x * -Real.log (FX x.1 * FY x.2 / FO x.1) = _
    rw [Real.log_div (mul_pos hfx hfy).ne' hfo.ne', Real.log_mul hfx.ne' hfy.ne']
    ring
  unfold ent
  rw [sum_congr rfl fun x _ => hpt x]
  rw [sum_sub_distrib, sum_add_distrib]
  rw [sum_star2_mul_fst hP O (fun ω => -Real.log (FX ω)),
    sum_star2_mul_snd hP O (fun ω => -Real.log (FY ω)),
    sum_star2_mul_fst hP O (fun ω => -Real.log (FO ω))]

/-- A conditional entropy is at most the average logarithm of the number of values the
observation takes, on the support, in each fiber of the condition. -/
theorem condEnt_le_sum_log_card (hP : ∀ ω, 0 ≤ P ω) {α β : Type*} [DecidableEq α]
    [DecidableEq β] (X : Ω → α) (Y : Ω → β) (K : β → ℝ)
    (hK : ∀ ω, 0 < P ω →
      (((univ.filter fun ω' => 0 < P ω' ∧ Y ω' = Y ω)).image X).card ≤ K (Y ω)) :
    condEnt P X Y ≤ ∑ ω, P ω * Real.log (K (Y ω)) := by
  rw [condEnt_eq_sum_condLaw hP X Y]
  rw [← sum_fiberMass_mul P Y (fun y => Real.log (K y))]
  apply sum_le_sum
  intro y hy
  obtain ⟨ω₀, -, rfl⟩ := mem_image.mp hy
  rcases (fiberMass_nonneg P Y hP (Y ω₀)).eq_or_lt with h0 | hpos
  · simp [← h0]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  have hcl := condLaw_nonneg hP Y (Y ω₀)
  have hcl1 := sum_condLaw (P := P) Y hpos.ne'
  apply ent_le_log_of_card hcl hcl1
  obtain ⟨ω₁, -, hω₁'⟩ := exists_lt_of_sum_lt (s := univ)
    (f := fun _ => (0 : ℝ)) (g := fun ω => if Y ω = Y ω₀ then P ω else 0)
    (by simpa [fiberMass] using hpos)
  have hYω₁ : Y ω₁ = Y ω₀ := by
    by_contra hne
    simp [hne] at hω₁'
  have hω₁ : 0 < P ω₁ := by simpa [hYω₁] using hω₁'
  calc ((((univ.filter fun ω => 0 < condLaw P Y (Y ω₀) ω)).image X).card : ℝ)
      ≤ (((univ.filter fun ω' => 0 < P ω' ∧ Y ω' = Y ω₁).image X).card : ℝ) := by
        norm_cast
        apply card_le_card
        apply image_subset_image
        intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω ⊢
        unfold condLaw at hω
        split_ifs at hω with hY
        · exact ⟨(div_pos_iff_of_pos_right hpos).mp hω, hY.trans hYω₁.symm⟩
        · exact absurd hω (lt_irrefl 0)
    _ ≤ K (Y ω₁) := hK ω₁ hω₁
    _ = K (Y ω₀) := by rw [hYω₁]

end Obs

end Submission.Obl.br3_isotropic_uniform_rate_gap
