import Mathlib
import Submission.Lib.K4ContactTransfer.RowFit

/-!
# The narrow back end

`result_of_rowParents_narrow`: frequent row parents at a fixed depth give the
frozen `Result` under the contact principle, given a sheet producer for the
contact branch (row parents with subpolynomial inverse skew refined to row
parents carrying a parent affine hidden sheet). The skew dichotomy, the strip
exponents and the calibration are handled here.
-/

namespace Submission.Lib.K4ContactTransfer

open MeasureTheory Set Filter Topology MvPolynomial
open scoped ENNReal
open PreparedModel
open Submission.Lib.K4ContactNormalization (point affineBase)

noncomputable section

variable {α : Type} [MeasurableSpace α]

/-- **Narrow back end.** Frequent row parents at a fixed depth `0 < r < U` give the
frozen `Result`, provided row parents with subpolynomial inverse skew can be
refined to row parents carrying a parent affine hidden sheet (the contact branch;
e.g. from the accepted o241 palette). Power-small skew is a strip candidate. -/
theorem result_of_rowParents_narrow {p : Parameters} (hp : p.Valid) {a : PreparedModel α}
    (ha : a.Valid p) (hCMP : ContactModelPrinciple)
    (hcal₀ : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ CalibrationBound C₂) {r e₀ : ℝ} (hr : 0 < r) (hrU : r < p.U)
    (he₀ : 0 < e₀) (M : ℕ → ℝ) (hM1 : ∀ k, 1 ≤ M k) (hM : Subpower p.N M)
    (hfreq : ∃ᶠ k in atTop, Nonempty (RowParent p a k r (M k * p.N k ^ (-e₀)) (M k)))
    (hsheet : ∀ M' : ℕ → ℝ, (∀ k, 1 ≤ M' k) → Subpower p.N M' →
      (∃ᶠ k in atTop, ∃ RP : RowParent p a k r (M' k * p.N k ^ (-e₀)) (M' k),
        RP.lam ≠ 0 ∧ |RP.lam⁻¹| ≤ M' k) →
      ∃ (e₁ : ℝ) (M'' : ℕ → ℝ), 0 < e₁ ∧ (∀ k, 1 ≤ M'' k) ∧ Subpower p.N M'' ∧
        ∃ᶠ k in atTop, ∃ RP : RowParent p a k r (M'' k * p.N k ^ (-e₁)) (M'' k),
          ∃ L : Fin 4 → ℝ, RP.lam ≠ 0 ∧ |RP.lam⁻¹| ≤ M'' k ∧
            ∀ z ∈ RP.G, ∀ t ∈ a.block k r RP.Q,
              |eval (point (a.b k z.1) t) (affineBase L) - point (a.b k z.1) t 3| ≤
                M'' k * width p k r) :
    a.Result p := by
  rcases rowParents_dichotomy hp M hM1 hM hfreq with ⟨c, hc, hA⟩ | ⟨M', hM'1, hM'sub, _, hB⟩
  · -- strip branch
    have hκ : 0 < p.kappa := hp.2.2.2.2.2.1
    have hℓ : 0 < p.ell := hp.2.2.2.2.2.2.2.1
    set δ₀ := min (min c e₀) (p.U - r) with hδ₀
    have hδ₀pos : 0 < δ₀ := lt_min (lt_min hc he₀) (by linarith)
    have hδc : δ₀ ≤ c := (min_le_left _ _).trans (min_le_left _ _)
    have hδe : δ₀ ≤ e₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hδU : δ₀ ≤ p.U - r := min_le_right _ _
    set σ := δ₀ / (2 * p.ell + 2) with hσ
    have hσpos : 0 < σ := by positivity
    have hℓσ : p.ell * σ ≤ δ₀ / 2 := by
      rw [hσ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hσU : σ ≤ δ₀ / 2 := by
      rw [hσ, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    refine result_of_rowParents_gap hp ha (s := r + σ) (v := δ₀ / 2) (e₀ := e₀) (c := c) hr
      (by linarith) (by positivity) (by linarith) (by
        have : 0 ≤ p.kappa * (r + σ - r) := by nlinarith
        have e : r + σ - r = σ := by ring
        rw [e] at this ⊢
        linarith) (by
        have e : r + σ - r = σ := by ring
        rw [e]; linarith) M (fun k => lt_of_lt_of_le zero_lt_one (hM1 k)) hM hA
  · -- contact branch
    obtain ⟨e₁, M'', he₁, hM''1, hM''sub, hfreq''⟩ := hsheet M' hM'1 hM'sub hB
    exact result_of_rowParents_affine hp ha hCMP hcal₀ hr hrU he₁ M'' hM''1 hM''sub hfreq''

end

end Submission.Lib.K4ContactTransfer
