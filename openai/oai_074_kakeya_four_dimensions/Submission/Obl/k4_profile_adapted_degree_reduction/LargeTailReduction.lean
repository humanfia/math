import Submission.Obl.k4_profile_adapted_degree_reduction.SmallTailBranch
import Submission.Obl.k4_quadratic_atlas_normalization.MassSelection

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Mt Df q : ℕ} {α αmid αout e e' : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The large/small split uses the actual higher part in each original frame. -/
def AtlasData.SmallTail {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (Nk αmid αout fitExponent : ℝ) (degree : ℕ) (r : ℕ → ℝ)
    (b : Fin d.C₂) : Prop :=
  2 * d.tailError T j Nk αmid degree b ≤ Nk ^ αout * δ Nk (r d.i + fitExponent *
    (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))

/-- The entire finite reduction is complete except when genuinely large higher
parts retain half the original weighted mass. No source or prior is rebased. -/
theorem quadratic_atlas_or_heavy_large_tail
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (hα : α ≤ αmid) (hα' : αmid ≤ αout) (hmid : 0 ≤ αmid) (he : e' ≤ e) (hq : 2 ≤ q)
    (hgap : 2 ≤ Nk ^ (αmid - α)) (hgap' : 2 ≤ Nk ^ (αout - αmid))
    (hT : (2 : ℝ) ^ T d.i ≤ Nk ^ Mt) (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) :
    Δ Nk L W ω ν E B m s r T nw gain κ (quadraticFormat Mf Mt q) Df 2 αout e'
      C lev γ j R A F H ∨
    ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 32) ≤
      (d.mask (fun b => ¬ d.SmallTail T j Nk αmid αout e' q r b)).mass ω ν γ H := by
  let keep := d.SmallTail T j Nk αmid αout e' q r
  let a : ℝ := Nk ^ (-α) * κ⁻¹ / 16
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (inv_nonneg.mpr hκ))
      (by norm_num)
  have hfloor : ENNReal.ofReal a ≤ d.mass ω ν γ H :=
    hd.2.2.2.2.2.2.2.2.2.2
  have hhalf : ENNReal.ofReal (a / 2) = ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 32) := by
    congr 1
    dsimp only [a]
    ring
  by_cases hsmall : ENNReal.ofReal (a / 2) ≤ (d.mask keep).mass ω ν γ H
  · left
    apply quadratic_atlas_of_small_tail_half_mass hd hN hκ hB hα hα' hmid he hq hgap hgap' hT hj keep
    · simpa only [hhalf] using hsmall
    · intro b hb
      exact hb
  · right
    have hsplit := d.mass_mask_add_compl keep ω ν γ H
    have hcover : d.mass ω ν γ H ≤
        (d.mask (fun b => ¬ keep b)).mass ω ν γ H + (d.mask keep).mass ω ν γ H := by
      rw [add_comm]
      exact hsplit.symm.le
    have hlarge := Submission.Obl.k4_quadratic_atlas_normalization.retain_half_mass
      (d.mass ω ν γ H) ((d.mask (fun b => ¬ keep b)).mass ω ν γ H)
      ((d.mask keep).mass ω ν γ H) a ha hfloor hcover (lt_of_not_ge hsmall).le
    simpa only [hhalf] using hlarge

end
end Submission.Obl.k4_profile_adapted_degree_reduction
