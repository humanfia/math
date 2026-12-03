import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
  (D : GroupedBlockLaw r A s σ ρ κ)

noncomputable def coarseBins (q : ℕ) (k : Fin D.M) (a : Fin D.N) (i : Fin n) : Fin 4 → ℤ :=
  fun j => D.groupBins k a i j / q

theorem coarseBins_eq (q : ℕ) (k : Fin D.M) (a : Fin D.N) (i : Fin n) :
    D.coarseBins q k a i =
      fun j => if r j = i then ⌊D.o a k j / ((q : ℝ) * ρ)⌋ else 0 := by
  funext j
  by_cases h : r j = i
  · simp only [coarseBins, groupBins, if_pos h, ← Int.floor_div_natCast]
    congr 1
    rw [div_div, mul_comm ρ]
  · simp [coarseBins, groupBins, h]

theorem coarseBins_eq_iff (q : ℕ) (k : Fin D.M) (a : Fin D.N) (i : Fin n)
    (t : Fin 4 → ℤ) :
    D.coarseBins q k a i = (fun j => if r j = i then t j else 0) ↔
      ∀ j, r j = i → ⌊D.o a k j / ((q : ℝ) * ρ)⌋ = t j := by
  rw [D.coarseBins_eq]
  constructor
  · intro h j hj
    simpa only [if_pos hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : r j = i
    · simp only [if_pos hj, h j hj]
    · simp only [if_neg hj]

theorem all_coarseBins_eq_iff (q : ℕ) (k : Fin D.M) (a : Fin D.N) (t : Fin 4 → ℤ) :
    D.coarseBins q k a = (fun i j => if r j = i then t j else 0) ↔
      ∀ j, ⌊D.o a k j / ((q : ℝ) * ρ)⌋ = t j := by
  constructor
  · intro h j
    exact (D.coarseBins_eq_iff q k a (r j) t).mp (congrFun h (r j)) j rfl
  · intro h
    funext i
    exact (D.coarseBins_eq_iff q k a i t).mpr (fun j _ => h j)

/-- Integer coarsening keeps the grouped product exactly; no boundary
loss or independence assumption on the middle coordinates is needed. -/
theorem coarse_coordinate_product (hρ : 0 < ρ) (q : ℕ)
    (k : Fin D.M) (hk : 0 < D.ν k) (t : Fin 4 → ℤ) :
    (∑ a ∈ univ.filter (fun a => ∀ j, ⌊D.o a k j / ((q : ℝ) * ρ)⌋ = t j), D.π a k) *
        D.ν k ^ (n - 1) ≤ ρ ^ (-κ) *
      ∏ i, ∑ a ∈ univ.filter
        (fun a => ∀ j, r j = i → ⌊D.o a k j / ((q : ℝ) * ρ)⌋ = t j), D.π a k := by
  have h := tuple_product_comp (fun a => D.π a k) (fun a => D.nonneg a k)
    (D.groupBins k) (fun _ (b : Fin 4 → ℤ) j => b j / q)
    (pow_nonneg hk.le (n - 1)) (D.groupBins_product k hk hρ)
    (fun i j => if r j = i then t j else 0)
  change fiberIn (fun a => D.π a k) univ (D.coarseBins q k)
    (fun i j => if r j = i then t j else 0) * D.ν k ^ (n - 1) ≤
    ρ ^ (-κ) * ∏ i, fiberIn (fun a => D.π a k) univ
      (fun a => D.coarseBins q k a i) (fun j => if r j = i then t j else 0) at h
  simpa only [fiberIn, D.all_coarseBins_eq_iff, D.coarseBins_eq_iff] using h

/-- A block law can be shortened to any integer multiple of its finest
precision. Its all-scale bounds keep the same exponents. -/
noncomputable def coarsen (hρ : 0 < ρ) (q : ℕ) (hq : 1 ≤ q) {κ' : ℝ}
    (hloss : ρ ^ (-κ) ≤ ((q : ℝ) * ρ) ^ (-κ')) :
    GroupedBlockLaw r A s σ ((q : ℝ) * ρ) κ' := by
  have hρq : ρ ≤ (q : ℝ) * ρ := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hR : 0 < (q : ℝ) * ρ := hρ.trans_le hρq
  refine {
    N := D.N, M := D.M, π := D.π, y := D.y, g := D.g, e := D.e, ν := D.ν, o := D.o
    pair := ?_, total := D.total, marginal := D.marginal, data_bound := D.data_bound
    parameter_bound := D.parameter_bound, shear := D.shear
    coordinate := ?_, parameter_caps := ?_, joint_child := ?_ }
  · intro a k
    refine ⟨D.nonneg a k, (D.pair a k).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hloss (sum_nonneg (fun l _ => D.nonneg a l)))
      (D.label_nonneg k)
  · intro k hk
    constructor
    · intro t
      apply (D.coarse_coordinate_product hρ q k hk t).trans
      exact mul_le_mul_of_nonneg_right hloss
        (prod_nonneg (fun i _ => sum_nonneg (fun a _ => D.nonneg a k)))
    · intro i ℓ hℓ
      have h := (D.coordinate k hk).2 i ℓ (hρq.trans hℓ)
      constructor
      · intro t
        apply (h.1 t).trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (hR.le.trans hℓ) _)) hk.le
      · intro hℓ1
        exact (h.2 hℓ1).trans (mul_le_mul_of_nonneg_right hloss
          (Real.rpow_nonneg (hR.le.trans hℓ) _))
  · intro t ℓ hℓ
    have h := D.parameter_caps t ℓ (hρq.trans hℓ)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hloss
      (Real.rpow_nonneg (hR.le.trans hℓ) _)),
      h.2.trans (mul_le_mul_of_nonneg_right hloss
        (Real.rpow_nonneg (hR.le.trans hℓ) _))⟩
  · intro ht k b₀ b₁ hb hscale
    have hscale' : ρ * 2 ^ b₁ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hρq (by positivity)).trans hscale
    apply (D.joint_child ht k b₀ b₁ hb hscale').trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hloss (by positivity))
      (sum_nonneg (fun l _ => D.label_nonneg l))

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
