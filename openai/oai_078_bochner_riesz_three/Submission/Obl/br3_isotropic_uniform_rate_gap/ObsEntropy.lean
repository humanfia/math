import Mathlib
import Submission.Lib.BR3Transport
import Submission.Lib.BR3Packet.LogSum

-- Adapted from this tree's obligation o054 (`br3_unit_shape_cap_transport`), branch x0202,
-- file `Submission/Obl/br3_unit_shape_cap_transport/FiniteEntropy.lean` (session x0202, own work on
-- Mathlib and the accepted lib only); renamed into this obligation's namespace.


/-!
# Finite entropy calculus

The finite entropy estimates of Section 2 of the paper, for observations on a
finite weighted space.  The weights `P : Ω → ℝ` are nonnegative and, where
stated, sum to one; an observation is any function `X : Ω → α` with decidable
equality on `α`.  No bound on `card Ω` or on the alphabets enters any estimate.

Entropy is the mean surprise `∑ ω, P ω * -log P(X = X ω)`, with
`P(X = x) = fiberMass P X x` from the accepted `BR3Transport` library.
Conditional entropy, mutual information and conditional mutual information are
the usual differences of joint entropies.  The basic facts proved here are:

* entropy depends only on the partition of `Ω` cut out by an observation;
* refining an observation does not decrease entropy;
* conditional mutual information is nonnegative (`condMutInf_nonneg`);
* conditional entropy is at most the logarithm of the fiber multiplicity.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

namespace Obs

open Finset Submission.Lib.BR3Transport Submission.Lib.BR3Packet

variable {Ω : Type*} [Fintype Ω]

/-- Shannon entropy, natural logarithm, of the observation `X` under weights `P`. -/
noncomputable def ent {α : Type*} [DecidableEq α] (P : Ω → ℝ) (X : Ω → α) : ℝ :=
  ∑ ω, P ω * -Real.log (fiberMass P X (X ω))

/-- Conditional entropy `H(X | Y)`. -/
noncomputable def condEnt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ent P (fun ω => (X ω, Y ω)) - ent P Y

/-- Mutual information `I(X ; Y)`. -/
noncomputable def mutInf {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ent P X + ent P Y - ent P (fun ω => (X ω, Y ω))

/-- Conditional mutual information `I(X ; Y | Z)`. -/
noncomputable def condMutInf {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  ent P (fun ω => (X ω, Z ω)) + ent P (fun ω => (Y ω, Z ω)) -
    ent P (fun ω => (X ω, Y ω, Z ω)) - ent P Z

section Basic

variable {P : Ω → ℝ}

theorem fiberMass_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) (ω : Ω) :
    fiberMass P X (X ω) = fiberMass P Y (Y ω) := by
  unfold fiberMass
  exact sum_congr rfl fun ω' _ => if_congr (h ω ω') rfl rfl

/-- Entropy only depends on the partition cut out by the observation. -/
theorem ent_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) :
    ent P X = ent P Y := by
  unfold ent
  exact sum_congr rfl fun ω _ => by rw [fiberMass_congr P X Y h ω]

theorem ent_comp_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    ent P (fun ω => f (X ω)) = ent P X :=
  ent_congr P _ X fun _ _ => hf.eq_iff

theorem fiberMass_le_of_factor {α β : Type*} [DecidableEq α] [DecidableEq β]
    (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω → Y ω' = Y ω) (ω : Ω) :
    fiberMass P X (X ω) ≤ fiberMass P Y (Y ω) := by
  unfold fiberMass
  apply sum_le_sum
  intro ω' _
  by_cases hx : X ω' = X ω
  · simp [hx, h ω ω' hx]
  · simp only [hx, ↓reduceIte]
    split_ifs
    · exact hP ω'
    · exact le_rfl

theorem fiberMass_pos (hP : ∀ ω, 0 ≤ P ω) {α : Type*} [DecidableEq α]
    (X : Ω → α) {ω : Ω} (hω : 0 < P ω) : 0 < fiberMass P X (X ω) :=
  hω.trans_le (le_fiberMass P X hP ω)

theorem fiberMass_le_sum (hP : ∀ ω, 0 ≤ P ω) {α : Type*} [DecidableEq α]
    (X : Ω → α) (x : α) : fiberMass P X x ≤ ∑ ω, P ω := by
  unfold fiberMass
  apply sum_le_sum
  intro ω _
  split_ifs
  · exact le_rfl
  · exact hP ω

/-- A coarser observation has smaller entropy. -/
theorem ent_le_of_factor {α β : Type*} [DecidableEq α] [DecidableEq β]
    (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω → Y ω' = Y ω) :
    ent P Y ≤ ent P X := by
  unfold ent
  apply sum_le_sum
  intro ω _
  rcases (hP ω).eq_or_lt with h0 | hpos
  · simp [← h0]
  · apply mul_le_mul_of_nonneg_left _ (hP ω)
    have h1 := fiberMass_pos hP X hpos
    have h2 := fiberMass_le_of_factor hP X Y h ω
    have := Real.log_le_log h1 h2
    linarith

theorem ent_nonneg (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α : Type*} [DecidableEq α] (X : Ω → α) : 0 ≤ ent P X := by
  unfold ent
  apply sum_nonneg
  intro ω _
  apply mul_nonneg (hP ω)
  have := Real.log_nonpos (fiberMass_nonneg P X hP (X ω))
    ((fiberMass_le_sum hP X (X ω)).trans hP1.le)
  linarith

/-- The entropy of a constant observation vanishes. -/
theorem ent_const (hP1 : ∑ ω, P ω = 1) {α : Type*} [DecidableEq α] (a : α) :
    ent P (fun _ : Ω => a) = 0 := by
  unfold ent fiberMass
  simp [hP1]

/-- Summing against `P / (fiber mass)` counts every value of positive mass once. -/
theorem sum_div_fiberMass {α : Type*} [DecidableEq α] (P : Ω → ℝ) (X : Ω → α)
    (g : α → ℝ) :
    ∑ ω, P ω / fiberMass P X (X ω) * g (X ω) =
      ∑ x ∈ univ.image X, (if fiberMass P X x = 0 then 0 else g x) := by
  have h := sum_fiberMass_mul P X (fun x => g x / fiberMass P X x)
  have hl : ∑ ω, P ω / fiberMass P X (X ω) * g (X ω) =
      ∑ ω, P ω * (g (X ω) / fiberMass P X (X ω)) :=
    sum_congr rfl fun ω _ => by ring
  rw [hl, ← h]
  apply sum_congr rfl
  intro x _
  split_ifs with hx
  · simp [hx]
  · field_simp

/-- Marginalizing the first coordinate of a pair observation. -/
theorem sum_fiberMass_pair_left {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (z : γ) :
    ∑ x ∈ univ.image X, fiberMass P (fun ω => (X ω, Z ω)) (x, z) =
      fiberMass P Z z := by
  unfold fiberMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  have hmem : X ω ∈ univ.image X := mem_image_of_mem X (mem_univ ω)
  have hrw : ∀ x, (if (X ω, Z ω) = (x, z) then P ω else 0) =
      if X ω = x then (if Z ω = z then P ω else 0) else 0 := by
    intro x
    by_cases hx : X ω = x <;> by_cases hz : Z ω = z <;> simp [hx, hz]
  simp_rw [hrw]
  rw [sum_ite_eq]
  simp [hmem]

end Basic

section Gibbs

variable {P : Ω → ℝ}

/-- Nonnegativity of conditional mutual information. -/
theorem condMutInf_nonneg (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ condMutInf P X Y Z := by
  set XYZ : Ω → α × β × γ := fun ω => (X ω, Y ω, Z ω) with hXYZ
  set XZ : Ω → α × γ := fun ω => (X ω, Z ω) with hXZ
  set YZ : Ω → β × γ := fun ω => (Y ω, Z ω) with hYZ
  -- the comparison weights
  let g : α × β × γ → ℝ := fun v =>
    fiberMass P XZ (v.1, v.2.2) * fiberMass P YZ (v.2.1, v.2.2) / fiberMass P Z v.2.2
  let w : Ω → ℝ := fun ω => P ω / fiberMass P XYZ (XYZ ω) * g (XYZ ω)
  have hg : ∀ v, 0 ≤ g v := fun v =>
    div_nonneg (mul_nonneg (fiberMass_nonneg P XZ hP _) (fiberMass_nonneg P YZ hP _))
      (fiberMass_nonneg P Z hP _)
  have hw : ∀ ω, 0 ≤ w ω := fun ω =>
    mul_nonneg (div_nonneg (hP ω) (fiberMass_nonneg P XYZ hP _)) (hg _)
  -- total comparison mass is at most one
  have hwsum : ∑ ω, w ω ≤ 1 := by
    have h1 : ∑ ω, w ω = ∑ v ∈ univ.image XYZ,
        (if fiberMass P XYZ v = 0 then 0 else g v) := sum_div_fiberMass P XYZ g
    have h2 : ∑ v ∈ univ.image XYZ, (if fiberMass P XYZ v = 0 then 0 else g v) ≤
        ∑ v ∈ univ.image XYZ, g v := by
      apply sum_le_sum
      intro v _
      split_ifs
      · exact hg v
      · exact le_rfl
    have hsub : univ.image XYZ ⊆
        (univ.image X) ×ˢ ((univ.image Y) ×ˢ (univ.image Z)) := by
      intro v hv
      obtain ⟨ω, -, rfl⟩ := mem_image.mp hv
      simp only [hXYZ, mem_product, mem_image, mem_univ, true_and]
      exact ⟨⟨ω, rfl⟩, ⟨ω, rfl⟩, ⟨ω, rfl⟩⟩
    have h3 : ∑ v ∈ univ.image XYZ, g v ≤
        ∑ v ∈ (univ.image X) ×ˢ ((univ.image Y) ×ˢ (univ.image Z)), g v :=
      sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hg v
    have h4 : ∑ v ∈ (univ.image X) ×ˢ ((univ.image Y) ×ˢ (univ.image Z)), g v =
        ∑ z ∈ univ.image Z, fiberMass P Z z := by
      rw [sum_product]
      simp_rw [sum_product]
      have hswap : ∀ x, ∑ y ∈ univ.image Y, ∑ z ∈ univ.image Z, g (x, y, z) =
          ∑ z ∈ univ.image Z, ∑ y ∈ univ.image Y, g (x, y, z) := fun x => sum_comm
      simp_rw [hswap]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      have hx : ∑ x ∈ univ.image X, fiberMass P XZ (x, z) = fiberMass P Z z :=
        sum_fiberMass_pair_left P X Z z
      have hy : ∑ y ∈ univ.image Y, fiberMass P YZ (y, z) = fiberMass P Z z :=
        sum_fiberMass_pair_left P Y Z z
      calc ∑ x ∈ univ.image X, ∑ y ∈ univ.image Y, g (x, y, z)
          = (∑ x ∈ univ.image X, ∑ y ∈ univ.image Y,
              fiberMass P XZ (x, z) * fiberMass P YZ (y, z)) / fiberMass P Z z := by
            simp only [g, sum_div]
        _ = ((∑ x ∈ univ.image X, fiberMass P XZ (x, z)) *
              ∑ y ∈ univ.image Y, fiberMass P YZ (y, z)) / fiberMass P Z z := by
            rw [sum_mul_sum]
        _ = fiberMass P Z z * fiberMass P Z z / fiberMass P Z z := by rw [hx, hy]
        _ = fiberMass P Z z := mul_self_div_self _
    have h5 : ∑ z ∈ univ.image Z, fiberMass P Z z = 1 := by
      rw [sum_fiberMass, hP1]
    linarith
  -- the Gibbs inequality
  have hgibbs := finite_log_sum_le_log_bound univ P w (fun ω _ => hP ω) hP1
    (fun ω _ => hw ω) (by
      intro ω _ hω
      have hF := fiberMass_pos hP XYZ hω
      have hFXZ := fiberMass_pos hP XZ hω
      have hFYZ := fiberMass_pos hP YZ hω
      have hFZ := fiberMass_pos hP Z hω
      exact mul_pos (div_pos hω hF) (div_pos (mul_pos hFXZ hFYZ) hFZ)) hwsum
  rw [Real.log_one] at hgibbs
  -- identify the Gibbs sum with minus the conditional mutual information
  have hid : ∑ ω ∈ univ, P ω * (Real.log (w ω) - Real.log (P ω)) =
      -condMutInf P X Y Z := by
    unfold condMutInf ent
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro ω _
    rcases (hP ω).eq_or_lt with h0 | hω
    · simp [← h0]
    have hF := fiberMass_pos hP XYZ hω
    have hFXZ := fiberMass_pos hP XZ hω
    have hFYZ := fiberMass_pos hP YZ hω
    have hFZ := fiberMass_pos hP Z hω
    have hw' : w ω = P ω / fiberMass P XYZ (XYZ ω) *
        (fiberMass P XZ (XZ ω) * fiberMass P YZ (YZ ω) / fiberMass P Z (Z ω)) := rfl
    rw [hw', Real.log_mul (div_pos hω hF).ne' (div_pos (mul_pos hFXZ hFYZ) hFZ).ne',
      Real.log_div hω.ne' hF.ne', Real.log_div (mul_pos hFXZ hFYZ).ne' hFZ.ne',
      Real.log_mul hFXZ.ne' hFYZ.ne']
    ring
  linarith

end Gibbs

section Gibbs2

variable {P : Ω → ℝ}

/-- The Gibbs inequality against comparison masses that are functions of one
observation: `∑ P (log g(V) - log P(V)) ≤ log M` when the positive-mass values
of `g` sum to at most `M`. -/
theorem gibbs_fiber (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {δ : Type*} [DecidableEq δ] (V : Ω → δ) (g : δ → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hgpos : ∀ ω, 0 < P ω → 0 < g (V ω)) {M : ℝ}
    (hM : ∑ v ∈ univ.image V, (if fiberMass P V v = 0 then 0 else g v) ≤ M) :
    ∑ ω, P ω * (Real.log (g (V ω)) - Real.log (fiberMass P V (V ω))) ≤ Real.log M := by
  let w : Ω → ℝ := fun ω => P ω / fiberMass P V (V ω) * g (V ω)
  have hw : ∀ ω, 0 ≤ w ω := fun ω =>
    mul_nonneg (div_nonneg (hP ω) (fiberMass_nonneg P V hP _)) (hg _)
  have hwsum : ∑ ω, w ω ≤ M := by
    have := sum_div_fiberMass P V g
    simp only [w]
    linarith
  have hgibbs := finite_log_sum_le_log_bound univ P w (fun ω _ => hP ω) hP1
    (fun ω _ => hw ω) (fun ω _ hω =>
      mul_pos (div_pos hω (fiberMass_pos hP V hω)) (hgpos ω hω)) hwsum
  calc ∑ ω, P ω * (Real.log (g (V ω)) - Real.log (fiberMass P V (V ω)))
      = ∑ ω ∈ univ, P ω * (Real.log (w ω) - Real.log (P ω)) := by
        apply sum_congr rfl
        intro ω _
        rcases (hP ω).eq_or_lt with h0 | hω
        · simp [← h0]
        have hF := fiberMass_pos hP V hω
        simp only [w]
        rw [Real.log_mul (div_pos hω hF).ne' (hgpos ω hω).ne', Real.log_div hω.ne' hF.ne']
        ring
    _ ≤ Real.log M := hgibbs

/-- Entropy is at most the logarithm of the number of values. -/
theorem ent_le_log_card (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α : Type*} [DecidableEq α] (X : Ω → α) :
    ent P X ≤ Real.log ((univ.image X).card : ℝ) := by
  have h := conditional_label_entropy_le P X hP
  rw [hP1, one_mul] at h
  unfold ent
  simpa [div_one, ← sum_neg_distrib, mul_neg] using h

/-- Entropy is at most the logarithm of the number of values of positive mass. -/
theorem ent_le_log_of_card (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α : Type*} [DecidableEq α] (X : Ω → α) {N : ℝ}
    (hN : (((univ.filter fun ω => 0 < P ω)).image X).card ≤ N) :
    ent P X ≤ Real.log N := by
  have h := gibbs_fiber hP hP1 X (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ => one_pos) (M := N) (by
      calc ∑ v ∈ univ.image X, (if fiberMass P X v = 0 then (0 : ℝ) else 1)
          ≤ ∑ v ∈ ((univ.filter fun ω => 0 < P ω)).image X, (1 : ℝ) := by
            rw [← sum_filter_add_sum_filter_not (univ.image X)
              (fun v => v ∈ ((univ.filter fun ω => 0 < P ω)).image X)]
            have hz : ∑ v ∈ (univ.image X).filter
                (fun v => v ∉ ((univ.filter fun ω => 0 < P ω)).image X),
                (if fiberMass P X v = 0 then (0 : ℝ) else 1) = 0 := by
              apply sum_eq_zero
              intro v hv
              rw [mem_filter] at hv
              obtain ⟨hv1, hv2⟩ := hv
              have : fiberMass P X v = 0 := by
                unfold fiberMass
                apply sum_eq_zero
                intro ω _
                split_ifs with hω
                · rcases (hP ω).eq_or_lt with h0 | hpos
                  · exact h0.symm
                  · exact absurd (mem_image.mpr ⟨ω, by simp [hpos], hω⟩) hv2
                · rfl
              simp [this]
            rw [hz, add_zero]
            calc ∑ v ∈ (univ.image X).filter
                  (fun v => v ∈ ((univ.filter fun ω => 0 < P ω)).image X),
                  (if fiberMass P X v = 0 then (0 : ℝ) else 1)
                ≤ ∑ v ∈ (univ.image X).filter
                  (fun v => v ∈ ((univ.filter fun ω => 0 < P ω)).image X), (1 : ℝ) := by
                  apply sum_le_sum; intro v _; split_ifs <;> norm_num
              _ ≤ ∑ v ∈ ((univ.filter fun ω => 0 < P ω)).image X, (1 : ℝ) := by
                  apply sum_le_sum_of_subset_of_nonneg
                  · intro v hv; exact (mem_filter.mp hv).2
                  · intro _ _ _; norm_num
        _ ≤ N := by simpa using hN)
  simpa [ent, Real.log_one, sub_eq_add_neg, add_comm] using h

end Gibbs2

section Calculus

variable {P : Ω → ℝ}

theorem ent_pair_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    ent P (fun ω => (X ω, Y ω)) = ent P (fun ω => (Y ω, X ω)) :=
  ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto

theorem ent_pair_unit {α : Type*} [DecidableEq α] (P : Ω → ℝ) (X : Ω → α) :
    ent P (fun ω => (X ω, ())) = ent P X :=
  ent_congr P _ _ fun _ _ => by simp

/-- Mutual information is nonnegative. -/
theorem mutInf_nonneg (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α β : Type*} [DecidableEq α] [DecidableEq β] (X : Ω → α) (Y : Ω → β) :
    0 ≤ mutInf P X Y := by
  have h := condMutInf_nonneg hP hP1 X Y (fun _ => ())
  unfold condMutInf at h
  rw [ent_pair_unit, ent_pair_unit, ent_const hP1] at h
  have h3 : ent P (fun ω => (X ω, Y ω, ())) = ent P (fun ω => (X ω, Y ω)) :=
    ent_congr P _ _ fun _ _ => by simp
  rw [h3] at h
  unfold mutInf
  linarith

/-- Conditional entropy is nonnegative. -/
theorem condEnt_nonneg (hP : ∀ ω, 0 ≤ P ω) {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) : 0 ≤ condEnt P X Y := by
  unfold condEnt
  have := ent_le_of_factor hP (fun ω => (X ω, Y ω)) Y fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; exact h.2
  linarith

/-- Conditioning does not increase entropy: `H(X | Y) ≤ H(X)`. -/
theorem condEnt_le_ent (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α β : Type*} [DecidableEq α] [DecidableEq β] (X : Ω → α) (Y : Ω → β) :
    condEnt P X Y ≤ ent P X := by
  have := mutInf_nonneg hP hP1 X Y
  unfold mutInf at this
  unfold condEnt
  linarith

/-- Conditioning on more does not increase conditional entropy. -/
theorem condEnt_pair_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEnt P X (fun ω => (Y ω, Z ω)) ≤ condEnt P X Z := by
  have h := condMutInf_nonneg hP hP1 X Y Z
  unfold condMutInf at h
  unfold condEnt
  have h1 : ent P (fun ω => (X ω, Y ω, Z ω)) = ent P (fun ω => (X ω, (Y ω, Z ω))) := rfl
  linarith

/-- The entropy of a pair is at most the sum of the entropies. -/
theorem ent_pair_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α β : Type*} [DecidableEq α] [DecidableEq β] (X : Ω → α) (Y : Ω → β) :
    ent P (fun ω => (X ω, Y ω)) ≤ ent P X + ent P Y := by
  have := mutInf_nonneg hP hP1 X Y
  unfold mutInf at this
  linarith

/-- Chain rule for mutual information:
`I(T ; (A, B)) = I(T ; A) + I(T ; B | A)`. -/
theorem mutInf_pair {τ α β : Type*} [DecidableEq τ] [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (T : Ω → τ) (A : Ω → α) (B : Ω → β) :
    mutInf P T (fun ω => (A ω, B ω)) = mutInf P T A + condMutInf P T B A := by
  unfold mutInf condMutInf
  have h1 : ent P (fun ω => (A ω, B ω)) = ent P (fun ω => (B ω, A ω)) :=
    ent_pair_comm P A B
  have h2 : ent P (fun ω => (T ω, (A ω, B ω))) = ent P (fun ω => (T ω, B ω, A ω)) :=
    ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  rw [h1, h2]
  ring

/-- Data processing: a coarser observation carries less information. -/
theorem mutInf_le_of_factor (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ α β : Type*} [DecidableEq τ] [DecidableEq α] [DecidableEq β]
    (T : Ω → τ) (A : Ω → α) (B : Ω → β) (h : ∀ ω ω', A ω' = A ω → B ω' = B ω) :
    mutInf P T B ≤ mutInf P T A := by
  have hAB : mutInf P T A = mutInf P T (fun ω => (B ω, A ω)) := by
    unfold mutInf
    have e1 : ent P A = ent P (fun ω => (B ω, A ω)) :=
      ent_congr P _ _ fun ω ω' => by
        constructor
        · intro hA; simp [hA, h ω ω' hA]
        · intro hBA; simp only [Prod.mk.injEq] at hBA; exact hBA.2
    have e2 : ent P (fun ω => (T ω, A ω)) = ent P (fun ω => (T ω, (B ω, A ω))) :=
      ent_congr P _ _ fun ω ω' => by
        constructor
        · intro hTA
          simp only [Prod.mk.injEq] at hTA
          simp [hTA.1, hTA.2, h ω ω' hTA.2]
        · intro hTBA
          simp only [Prod.mk.injEq] at hTBA
          simp [hTBA.1, hTBA.2.2]
    rw [e1, e2]
  rw [hAB, mutInf_pair]
  have := condMutInf_nonneg hP hP1 T A B
  linarith

/-- Conditional mutual information is at most the conditional entropy. -/
theorem condMutInf_le_condEnt (hP : ∀ ω, 0 ≤ P ω)
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutInf P X Y Z ≤ condEnt P Y Z := by
  unfold condMutInf condEnt
  have := ent_le_of_factor hP (fun ω => (X ω, Y ω, Z ω)) (fun ω => (X ω, Z ω))
    fun ω ω' h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩
  linarith

/-- Lemma 2.1, (2.1): `I(T ; B) ≤ I(T ; A) + H(B | A)`. -/
theorem mutInf_le_add_condEnt (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ α β : Type*} [DecidableEq τ] [DecidableEq α] [DecidableEq β]
    (T : Ω → τ) (A : Ω → α) (B : Ω → β) :
    mutInf P T B ≤ mutInf P T A + condEnt P B A := by
  have h1 := mutInf_le_of_factor hP hP1 T (fun ω => (A ω, B ω)) B
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.2
  rw [mutInf_pair] at h1
  have h2 := condMutInf_le_condEnt hP T B A
  linarith

/-- One half of Lemma 2.1, (2.2): `H(B | T) - H(A | T) ≤ H(B | A)`. -/
theorem condEnt_sub_condEnt_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ α β : Type*} [DecidableEq τ] [DecidableEq α] [DecidableEq β]
    (T : Ω → τ) (A : Ω → α) (B : Ω → β) :
    condEnt P B T - condEnt P A T ≤ condEnt P B A := by
  -- `H(B, T) ≤ H(B, T, A) = H(A, T) + H(B | T, A) ≤ H(A, T) + H(B | A)`
  have hle := condEnt_pair_le hP hP1 B T A
  have e1 : ent P (fun ω => (B ω, T ω)) ≤ ent P (fun ω => (B ω, (T ω, A ω))) :=
    ent_le_of_factor hP _ _ fun ω ω' h => by
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e2 : ent P (fun ω => (T ω, A ω)) = ent P (fun ω => (A ω, T ω)) := ent_pair_comm P T A
  unfold condEnt at hle ⊢
  linarith

/-- Lemma 2.1, (2.2): conditional entropies of two observations given `T`
differ by at most their mutual conditional entropies. -/
theorem abs_condEnt_sub_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ α β : Type*} [DecidableEq τ] [DecidableEq α] [DecidableEq β]
    (T : Ω → τ) (A : Ω → α) (B : Ω → β) :
    |condEnt P B T - condEnt P A T| ≤ condEnt P B A + condEnt P A B := by
  have h1 := condEnt_sub_condEnt_le hP hP1 T A B
  have h2 := condEnt_sub_condEnt_le hP hP1 T B A
  have h3 := condEnt_nonneg hP B A
  have h4 := condEnt_nonneg hP A B
  rw [abs_le]
  constructor <;> linarith

end Calculus

section Conditioning

variable {P : Ω → ℝ}

/-- The conditional law on the fiber `Q = q`. -/
noncomputable def condLaw {κ : Type*} [DecidableEq κ] (P : Ω → ℝ) (Q : Ω → κ) (q : κ) :
    Ω → ℝ :=
  fun ω => if Q ω = q then P ω / fiberMass P Q q else 0

theorem condLaw_nonneg (hP : ∀ ω, 0 ≤ P ω) {κ : Type*} [DecidableEq κ]
    (Q : Ω → κ) (q : κ) (ω : Ω) : 0 ≤ condLaw P Q q ω := by
  unfold condLaw
  split_ifs
  · exact div_nonneg (hP ω) (fiberMass_nonneg P Q hP q)
  · exact le_rfl

theorem sum_condLaw {κ : Type*} [DecidableEq κ] (Q : Ω → κ) {q : κ}
    (hq : fiberMass P Q q ≠ 0) : ∑ ω, condLaw P Q q ω = 1 := by
  unfold condLaw
  have : ∑ ω, (if Q ω = q then P ω / fiberMass P Q q else 0) =
      (∑ ω, if Q ω = q then P ω else 0) / fiberMass P Q q := by
    rw [sum_div]
    apply sum_congr rfl
    intro ω _
    split_ifs <;> simp
  rw [this]
  exact div_self hq

theorem fiberMass_condLaw {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (P : Ω → ℝ) (X : Ω → α) (Q : Ω → κ) (q : κ) (x : α) :
    fiberMass (condLaw P Q q) X x =
      fiberMass P (fun ω => (X ω, Q ω)) (x, q) / fiberMass P Q q := by
  show (∑ ω, if X ω = x then condLaw P Q q ω else 0) =
    (∑ ω, if (X ω, Q ω) = (x, q) then P ω else 0) / fiberMass P Q q
  rw [sum_div]
  apply sum_congr rfl
  intro ω _
  simp only [condLaw]
  by_cases hx : X ω = x <;> by_cases hq : Q ω = q <;> simp [hx, hq]

/-- Entropy of a pair `(X, Q)` splits into the entropy of the tag and the average
entropy of `X` on the tag fibers. -/
theorem ent_pair_eq_add_sum_condLaw (hP : ∀ ω, 0 ≤ P ω)
    {α κ : Type*} [DecidableEq α] [DecidableEq κ] (X : Ω → α) (Q : Ω → κ) :
    ent P (fun ω => (X ω, Q ω)) =
      ent P Q + ∑ q ∈ univ.image Q, fiberMass P Q q * ent (condLaw P Q q) X := by
  -- write the right sum as one sum over `Ω`
  have hR : ∑ q ∈ univ.image Q, fiberMass P Q q * ent (condLaw P Q q) X =
      ∑ ω, P ω * -Real.log (fiberMass (condLaw P Q (Q ω)) X (X ω)) := by
    unfold ent
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    have hmem : Q ω ∈ univ.image Q := mem_image_of_mem Q (mem_univ ω)
    rw [← sum_filter_add_sum_filter_not (univ.image Q) (fun q => q = Q ω)]
    have hrest : ∑ q ∈ (univ.image Q).filter (fun q => ¬ q = Q ω),
        fiberMass P Q q * (condLaw P Q q ω * -Real.log (fiberMass (condLaw P Q q) X (X ω)))
          = 0 := by
      apply sum_eq_zero
      intro q hq
      have hne : Q ω ≠ q := fun h => (mem_filter.mp hq).2 h.symm
      simp [condLaw, hne]
    rw [hrest, add_zero]
    have hfilt : (univ.image Q).filter (fun q => q = Q ω) = {Q ω} := by
      ext q
      simp only [mem_filter, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hmem, rfl⟩
    rw [hfilt, sum_singleton]
    unfold condLaw
    simp only [↓reduceIte]
    rcases eq_or_ne (fiberMass P Q (Q ω)) 0 with h0 | h0
    · have hPω : P ω = 0 :=
        le_antisymm (h0 ▸ le_fiberMass P Q hP ω) (hP ω)
      simp [h0, hPω]
    · field_simp
  rw [hR]
  unfold ent
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro ω _
  rcases (hP ω).eq_or_lt with h0 | hω
  · simp [← h0]
  have hFQ := fiberMass_pos hP Q hω
  have hFXQ := fiberMass_pos hP (fun ω => (X ω, Q ω)) hω
  rw [fiberMass_condLaw, Real.log_div hFXQ.ne' hFQ.ne']
  ring

/-- Conditional entropy is the average entropy on the fibers of the condition. -/
theorem condEnt_eq_sum_condLaw (hP : ∀ ω, 0 ≤ P ω)
    {α κ : Type*} [DecidableEq α] [DecidableEq κ] (X : Ω → α) (Q : Ω → κ) :
    condEnt P X Q = ∑ q ∈ univ.image Q, fiberMass P Q q * ent (condLaw P Q q) X := by
  unfold condEnt
  rw [ent_pair_eq_add_sum_condLaw hP X Q]
  ring

/-- Conditional entropy given a pair `(Y, Q)` is the fiber average of the
conditional entropies given `Y`. -/
theorem condEnt_pair_eq_sum_condLaw (hP : ∀ ω, 0 ≤ P ω)
    {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    (X : Ω → α) (Y : Ω → β) (Q : Ω → κ) :
    condEnt P X (fun ω => (Y ω, Q ω)) =
      ∑ q ∈ univ.image Q, fiberMass P Q q * condEnt (condLaw P Q q) X Y := by
  unfold condEnt
  have e1 : ent P (fun ω => (X ω, (Y ω, Q ω))) = ent P (fun ω => ((X ω, Y ω), Q ω)) :=
    ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq, and_assoc]
  rw [e1, ent_pair_eq_add_sum_condLaw hP (fun ω => (X ω, Y ω)) Q,
    ent_pair_eq_add_sum_condLaw hP Y Q]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- Conditional entropy is at most the logarithm of the fiber multiplicity. -/
theorem condEnt_le_log_of_card (hP : ∀ ω, 0 ≤ P ω)
    {α β : Type*} [DecidableEq α] [DecidableEq β] (X : Ω → α) (Y : Ω → β) {N : ℝ}
    (hN : ∀ ω, 0 < P ω →
      ((univ.filter fun ω' => 0 < P ω' ∧ Y ω' = Y ω).image X).card ≤ N) :
    condEnt P X Y ≤ Real.log N * ∑ ω, P ω := by
  rw [condEnt_eq_sum_condLaw hP X Y, ← sum_fiberMass P Y, mul_sum]
  apply sum_le_sum
  intro y hy
  obtain ⟨ω₀, -, rfl⟩ := mem_image.mp hy
  rcases (fiberMass_nonneg P Y hP (Y ω₀)).eq_or_lt with h0 | hpos
  · simp [← h0]
  rw [mul_comm (Real.log N)]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  have hcl := condLaw_nonneg hP Y (Y ω₀)
  have hcl1 := sum_condLaw (P := P) Y hpos.ne'
  apply ent_le_log_of_card hcl hcl1
  -- the conditional support lies in a fiber of positive mass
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
    _ ≤ N := hN ω₁ hω₁

end Conditioning

section Restriction

variable {P : Ω → ℝ}

/-- Lemma 2.1, (2.4): `H(B) + E log m_B ≤ log ∑ m_b`. -/
theorem ent_add_sum_log_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {β : Type*} [DecidableEq β] (B : Ω → β) (m : β → ℝ) (hm : ∀ b, 0 ≤ m b)
    (hmpos : ∀ ω, 0 < P ω → 0 < m (B ω)) :
    ent P B + ∑ ω, P ω * Real.log (m (B ω)) ≤ Real.log (∑ b ∈ univ.image B, m b) := by
  have h := gibbs_fiber hP hP1 B m hm hmpos (M := ∑ b ∈ univ.image B, m b) (by
    apply sum_le_sum
    intro b _
    split_ifs
    · exact hm b
    · exact le_rfl)
  unfold ent
  rw [← sum_add_distrib]
  calc ∑ ω, (P ω * -Real.log (fiberMass P B (B ω)) + P ω * Real.log (m (B ω)))
      = ∑ ω, P ω * (Real.log (m (B ω)) - Real.log (fiberMass P B (B ω))) :=
        sum_congr rfl fun ω _ => by ring
    _ ≤ _ := h

/-- Domination of laws passes to fiber masses. -/
theorem fiberMass_le_mul_of_le {Q : Ω → ℝ} {K : ℝ} (hQP : ∀ ω, Q ω ≤ K * P ω)
    {α : Type*} [DecidableEq α] (X : Ω → α) (x : α) :
    fiberMass Q X x ≤ K * fiberMass P X x := by
  unfold fiberMass
  rw [mul_sum]
  apply sum_le_sum
  intro ω _
  split_ifs
  · exact hQP ω
  · simp

/-- Relative entropy of marginals is nonnegative: `∑ Q (log Q_B - log P_B) ≥ 0`. -/
theorem sum_log_fiberMass_sub_nonneg (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) (hQ1 : ∑ ω, Q ω = 1)
    (hQP : ∀ ω, 0 < Q ω → 0 < P ω)
    {β : Type*} [DecidableEq β] (B : Ω → β) :
    0 ≤ ∑ ω, Q ω * (Real.log (fiberMass Q B (B ω)) - Real.log (fiberMass P B (B ω))) := by
  have h := gibbs_fiber hQ hQ1 B (fun b => fiberMass P B b)
    (fun b => fiberMass_nonneg P B hP b)
    (fun ω hω => fiberMass_pos hP B (hQP ω hω)) (M := 1) (by
      calc ∑ v ∈ univ.image B, (if fiberMass Q B v = 0 then 0 else fiberMass P B v)
          ≤ ∑ v ∈ univ.image B, fiberMass P B v := by
            apply sum_le_sum
            intro v _
            split_ifs
            · exact fiberMass_nonneg P B hP v
            · exact le_rfl
        _ = 1 := by rw [sum_fiberMass, hP1])
  rw [Real.log_one] at h
  have : ∑ ω, Q ω * (Real.log (fiberMass Q B (B ω)) - Real.log (fiberMass P B (B ω))) =
      -∑ ω, Q ω * (Real.log (fiberMass P B (B ω)) - Real.log (fiberMass Q B (B ω))) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun ω _ => by ring
  linarith

/-- Lemma 2.1, (2.5)--(2.6): under a law `Q ≤ K P`, the conditional entropy of `D`
given `B` is at least the mean `P`-surprise minus `log K`. -/
theorem condEnt_ge_surprise_sub_log (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) (hQ1 : ∑ ω, Q ω = 1) {K : ℝ}
    (hQP : ∀ ω, Q ω ≤ K * P ω)
    {β δ : Type*} [DecidableEq β] [DecidableEq δ] (D : Ω → δ) (B : Ω → β) :
    ∑ ω, Q ω * (Real.log (fiberMass P B (B ω)) -
        Real.log (fiberMass P (fun ω => (D ω, B ω)) (D ω, B ω))) - Real.log K ≤
      condEnt Q D B := by
  have hpos : ∀ ω, 0 < Q ω → 0 < P ω := fun ω hω => by
    by_contra h
    have : P ω = 0 := le_antisymm (not_lt.mp h) (hP ω)
    have := hQP ω
    rw [‹P ω = 0›, mul_zero] at this
    linarith
  have hkl := sum_log_fiberMass_sub_nonneg hP hP1 hQ hQ1 hpos B
  -- the joint fiber comparison
  have hjoint : ∑ ω, Q ω * (Real.log (fiberMass Q (fun ω => (D ω, B ω)) (D ω, B ω)) -
      Real.log (fiberMass P (fun ω => (D ω, B ω)) (D ω, B ω))) ≤ Real.log K := by
    calc ∑ ω, Q ω * (Real.log (fiberMass Q (fun ω => (D ω, B ω)) (D ω, B ω)) -
          Real.log (fiberMass P (fun ω => (D ω, B ω)) (D ω, B ω)))
        ≤ ∑ ω, Q ω * Real.log K := by
          apply sum_le_sum
          intro ω _
          rcases (hQ ω).eq_or_lt with h0 | hω
          · simp [← h0]
          apply mul_le_mul_of_nonneg_left _ (hQ ω)
          have h1 := fiberMass_pos hQ (fun ω => (D ω, B ω)) hω
          have h2 := fiberMass_pos hP (fun ω => (D ω, B ω)) (hpos ω hω)
          have h3 := fiberMass_le_mul_of_le hQP (fun ω => (D ω, B ω)) (D ω, B ω)
          rw [← Real.log_div h1.ne' h2.ne']
          apply Real.log_le_log (div_pos h1 h2)
          rw [div_le_iff₀ h2]
          exact h3
      _ = Real.log K := by rw [← sum_mul, hQ1, one_mul]
  unfold condEnt ent
  have expand : ∑ ω, Q ω * (Real.log (fiberMass P B (B ω)) -
        Real.log (fiberMass P (fun ω => (D ω, B ω)) (D ω, B ω))) -
      (∑ ω, Q ω * -Real.log (fiberMass Q (fun ω => (D ω, B ω)) (D ω, B ω)) -
        ∑ ω, Q ω * -Real.log (fiberMass Q B (B ω))) =
      ∑ ω, Q ω * (Real.log (fiberMass Q (fun ω => (D ω, B ω)) (D ω, B ω)) -
        Real.log (fiberMass P (fun ω => (D ω, B ω)) (D ω, B ω))) -
      ∑ ω, Q ω * (Real.log (fiberMass Q B (B ω)) - Real.log (fiberMass P B (B ω))) := by
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  linarith

end Restriction

section Splitting

variable {P : Ω → ℝ}

/-- Chain rule for conditional mutual information:
`I(U ; (V, Q) | Z) = I(U ; V | Z) + I(U ; Q | (V, Z))`. -/
theorem condMutInf_pair {υ α κ γ : Type*} [DecidableEq υ] [DecidableEq α] [DecidableEq κ]
    [DecidableEq γ] (P : Ω → ℝ) (U : Ω → υ) (V : Ω → α) (Q : Ω → κ) (Z : Ω → γ) :
    condMutInf P U (fun ω => (V ω, Q ω)) Z =
      condMutInf P U V Z + condMutInf P U Q (fun ω => (V ω, Z ω)) := by
  unfold condMutInf
  have e1 : ent P (fun ω => ((V ω, Q ω), Z ω)) = ent P (fun ω => (Q ω, (V ω, Z ω))) :=
    ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have e2 : ent P (fun ω => (U ω, (V ω, Q ω), Z ω)) =
      ent P (fun ω => (U ω, Q ω, (V ω, Z ω))) :=
    ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have e3 : ent P (fun ω => (U ω, (V ω, Z ω))) = ent P (fun ω => (U ω, V ω, Z ω)) := rfl
  rw [e1, e2, e3]
  ring

theorem condMutInf_comm {υ α γ : Type*} [DecidableEq υ] [DecidableEq α] [DecidableEq γ]
    (P : Ω → ℝ) (U : Ω → υ) (V : Ω → α) (Z : Ω → γ) :
    condMutInf P U V Z = condMutInf P V U Z := by
  unfold condMutInf
  have : ent P (fun ω => (U ω, V ω, Z ω)) = ent P (fun ω => (V ω, U ω, Z ω)) :=
    ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  rw [this]
  ring

/-- Conditional entropy given `Z` is at most the entropy. -/
theorem condEnt_le_ent' (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α γ : Type*} [DecidableEq α] [DecidableEq γ] (Q : Ω → α) (Z : Ω → γ) :
    condEnt P Q Z ≤ ent P Q := condEnt_le_ent hP hP1 Q Z

/-- Lemma 2.3, first line: `0 ≤ H(D | B) - H(D | B, Q) ≤ H(Q)`. -/
theorem condEnt_sub_condEnt_pair_mem (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {δ β κ : Type*} [DecidableEq δ] [DecidableEq β] [DecidableEq κ]
    (D : Ω → δ) (B : Ω → β) (Q : Ω → κ) :
    0 ≤ condEnt P D B - condEnt P D (fun ω => (B ω, Q ω)) ∧
      condEnt P D B - condEnt P D (fun ω => (B ω, Q ω)) ≤ ent P Q := by
  constructor
  · have := condEnt_pair_le hP hP1 D Q B
    have e : condEnt P D (fun ω => (Q ω, B ω)) = condEnt P D (fun ω => (B ω, Q ω)) := by
      unfold condEnt
      rw [ent_pair_comm P Q B]
      congr 1
      exact ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  · -- `H(D | B) ≤ H((D, Q) | B) = H(Q | B) + H(D | (B, Q))`
    have h1 : ent P (fun ω => (D ω, B ω)) ≤ ent P (fun ω => ((D ω, Q ω), B ω)) :=
      ent_le_of_factor hP _ _ fun ω ω' h => by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
    have e1 : ent P (fun ω => ((D ω, Q ω), B ω)) = ent P (fun ω => (D ω, (B ω, Q ω))) :=
      ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have e2 : ent P (fun ω => (B ω, Q ω)) = ent P (fun ω => (Q ω, B ω)) :=
      ent_pair_comm P B Q
    have h2 := condEnt_le_ent hP hP1 Q B
    unfold condEnt at h2 ⊢
    linarith

/-- Lemma 2.3, second line: `|I(T ; D | Q) - I(T ; D)| ≤ H(Q)`. -/
theorem abs_condMutInf_sub_mutInf_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {τ δ κ : Type*} [DecidableEq τ] [DecidableEq δ] [DecidableEq κ]
    (T : Ω → τ) (D : Ω → δ) (Q : Ω → κ) :
    |condMutInf P T D Q - mutInf P T D| ≤ ent P Q := by
  -- `I(T; (D, Q)) = I(T; D) + I(T; Q | D) = I(T; Q) + I(T; D | Q)`
  have c1 := mutInf_pair P T D Q
  have c2 := mutInf_pair P T Q D
  have e : mutInf P T (fun ω => (D ω, Q ω)) = mutInf P T (fun ω => (Q ω, D ω)) := by
    unfold mutInf
    rw [ent_pair_comm P D Q]
    congr 1
    exact ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have h1 := condMutInf_nonneg hP hP1 T Q D
  have h2 := condMutInf_le_condEnt hP T Q D
  have h3 := condEnt_le_ent hP hP1 Q D
  have h4 := mutInf_nonneg hP hP1 T Q
  have h5 : mutInf P T Q ≤ ent P Q := by
    have := condEnt_nonneg hP Q T
    unfold mutInf
    unfold condEnt at this
    rw [ent_pair_comm P T Q]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Lemma 2.3, third line: `I(U ; V | Z, Q) ≤ I(U ; V | Z) + H(Q)`. -/
theorem condMutInf_pair_cond_le (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {υ α γ κ : Type*} [DecidableEq υ] [DecidableEq α] [DecidableEq γ] [DecidableEq κ]
    (U : Ω → υ) (V : Ω → α) (Z : Ω → γ) (Q : Ω → κ) :
    condMutInf P U V (fun ω => (Z ω, Q ω)) ≤ condMutInf P U V Z + ent P Q := by
  -- `I(U; (V, Q) | Z) = I(U; V | Z) + I(U; Q | V, Z) = I(U; Q | Z) + I(U; V | Q, Z)`
  have c1 := condMutInf_pair P U V Q Z
  have c2 := condMutInf_pair P U Q V Z
  have e : condMutInf P U (fun ω => (V ω, Q ω)) Z = condMutInf P U (fun ω => (Q ω, V ω)) Z := by
    unfold condMutInf
    have a1 : ent P (fun ω => ((V ω, Q ω), Z ω)) = ent P (fun ω => ((Q ω, V ω), Z ω)) :=
      ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have a2 : ent P (fun ω => (U ω, (V ω, Q ω), Z ω)) =
        ent P (fun ω => (U ω, (Q ω, V ω), Z ω)) :=
      ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    rw [a1, a2]
  have e2 : condMutInf P U V (fun ω => (Q ω, Z ω)) =
      condMutInf P U V (fun ω => (Z ω, Q ω)) := by
    unfold condMutInf
    have a1 : ent P (fun ω => (U ω, (Q ω, Z ω))) = ent P (fun ω => (U ω, (Z ω, Q ω))) :=
      ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have a2 : ent P (fun ω => (V ω, (Q ω, Z ω))) = ent P (fun ω => (V ω, (Z ω, Q ω))) :=
      ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have a3 : ent P (fun ω => (U ω, V ω, (Q ω, Z ω))) =
        ent P (fun ω => (U ω, V ω, (Z ω, Q ω))) :=
      ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have a4 : ent P (fun ω => (Q ω, Z ω)) = ent P (fun ω => (Z ω, Q ω)) :=
      ent_pair_comm P Q Z
    rw [a1, a2, a3, a4]
  have h1 := condMutInf_nonneg hP hP1 U Q Z
  have h2 := condMutInf_le_condEnt hP U Q (fun ω => (V ω, Z ω))
  have h3 := condEnt_le_ent hP hP1 Q (fun ω => (V ω, Z ω))
  rw [← e2]
  linarith

end Splitting

end Obs

end Submission.Obl.br3_isotropic_uniform_rate_gap
