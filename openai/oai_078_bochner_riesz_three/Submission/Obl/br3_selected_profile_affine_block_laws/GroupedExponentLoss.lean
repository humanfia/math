import Submission.Obl.br3_selected_profile_affine_block_laws.BlockInterface
import Submission.Obl.br3_selected_profile_affine_block_laws.ExponentLoss

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Filter
open scoped Topology
open scoped Classical

/-- The ratio of two allowed dyadic widths lies between the precision and one.
Consequently a change of child exponent costs the same precision power. -/
theorem dyadic_child_exponent_loss {ρ κ κ' η s s' : ℝ} {b₀ b₁ : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : b₀ ≤ b₁) (hsmall : ρ * 2 ^ b₁ ≤ 1)
    (hη : 0 ≤ η) (hκ : κ + η ≤ κ') (hs : s' ≤ s + η) :
    ρ ^ (-κ) * (2 : ℝ) ^ (s * (b₀ - b₁ : ℝ)) ≤
      ρ ^ (-κ') * (2 : ℝ) ^ (s' * (b₀ - b₁ : ℝ)) := by
  let ℓ : ℝ := (2 : ℝ) ^ (b₀ - b₁ : ℝ)
  have heq : ℓ = (2 : ℝ) ^ b₀ / (2 : ℝ) ^ b₁ := by
    dsimp only [ℓ]
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  have hρℓ : ρ ≤ ℓ := by
    rw [heq]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ b₁)).mpr
    exact hsmall.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hℓ1 : ℓ ≤ 1 := by
    dsimp only [ℓ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have h : (b₀ : ℝ) ≤ (b₁ : ℝ) := Nat.cast_le.mpr hb
          linarith only [h])
  have hpow (a : ℝ) : ℓ ^ a = (2 : ℝ) ^ (a * (b₀ - b₁ : ℝ)) := by
    dsimp only [ℓ]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  simpa only [hpow] using rpow_frostman_exponent_loss hρ hρ1 hρℓ hℓ1 hη hκ hs

/-- Exponent relaxation for arbitrary finite events, including joint coordinate groups. -/
theorem subset_frostman_exponent_loss {Ω T : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (events : T → ℝ → Finset Ω)
    {M ρ κ κ' η a b : ℝ} (hM : 0 ≤ M) (htotal : ∑ ω, p ω ≤ M)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 ≤ κ) (hη : 0 ≤ η)
    (hκ : κ + η ≤ κ') (hb : 0 ≤ b) (hab : b ≤ a + η)
    (hsource : ∀ t ℓ, ρ ≤ ℓ → (∑ ω ∈ events t ℓ, p ω) ≤ ρ ^ (-κ) * ℓ ^ a * M) :
    ∀ t ℓ, ρ ≤ ℓ → (∑ ω ∈ events t ℓ, p ω) ≤ ρ ^ (-κ') * ℓ ^ b * M := by
  intro t ℓ hρℓ
  by_cases hℓ : ℓ ≤ 1
  · exact (hsource t ℓ hρℓ).trans (mul_le_mul_of_nonneg_right
      (rpow_frostman_exponent_loss hρ hρ1.le hρℓ hℓ hη hκ hab) hM)
  · have hκ' : 0 ≤ κ' := (add_nonneg hκ0 hη).trans hκ
    have hfactor : 1 ≤ ρ ^ (-κ') * ℓ ^ b := by
      have hleft := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (neg_nonpos.mpr hκ')
      have hright := Real.one_le_rpow (le_of_lt (lt_of_not_ge hℓ)) hb
      exact one_mul (1 : ℝ) ▸ mul_le_mul hleft hright zero_le_one (by positivity)
    calc
      _ ≤ ∑ ω, p ω := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hp ω)
      _ ≤ M := htotal
      _ ≤ ρ ^ (-κ') * ℓ ^ b * M := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor hM

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- Approximate affine rates can be replaced by their limiting rates while
retaining the same finite law and all its actual marginals and support sets. -/
theorem FiniteAffineBlockLaw.relax_exponents {n : ℕ} {r : Fin 4 → Fin n}
    {A A' : Fin n → ℝ} {s σ s' σ' ρ κ κ' η : ℝ}
    (B : FiniteAffineBlockLaw n r A s σ ρ κ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 ≤ κ) (hη : 0 ≤ η) (hκ : κ + η ≤ κ')
    (hA0 : ∀ i, 0 ≤ A' i) (hs0 : 0 ≤ s') (hσ0 : 0 ≤ σ')
    (hAup : ∀ i, A' i ≤ A i + η) (hAdown : ∀ i, A i ≤ A' i + η)
    (hs : s' ≤ s + η) (hσ : σ' ≤ σ + η) :
    FiniteAffineBlockLaw n r A' s' σ' ρ κ' := by
  obtain ⟨N, M, π, y, g, e, ν, o, hpair, htotal, hν, hy, hge, ho, hgroup, hparam, hjoint⟩ := B
  have hp (a : Fin N) (k : Fin M) : 0 ≤ π a k := (hpair a k).1
  have hν0 (k : Fin M) : 0 ≤ ν k := by rw [hν k]; exact sum_nonneg fun a _ => hp a k
  have hν1 : ∑ k, ν k = 1 := by simp_rw [hν]; rw [sum_comm]; exact htotal
  have hscale : ρ ^ (-κ) ≤ ρ ^ (-κ') :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hκ, hη])
  refine ⟨N, M, π, y, g, e, ν, o, ?_, htotal, hν, hy, hge, ho, ?_, ?_, ?_⟩
  · intro a k
    refine ⟨hp a k, (hpair a k).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (sum_nonneg fun k' _ => hp a k')) (hν0 k)
  · intro k hk
    obtain ⟨hprod, hcaps⟩ := hgroup k hk
    refine ⟨?_, ?_⟩
    · intro t
      exact (hprod t).trans (mul_le_mul_of_nonneg_right hscale
        (prod_nonneg fun i _ => sum_nonneg fun a _ => hp a k))
    · intro i ℓ hρℓ
      refine ⟨?_, ?_⟩
      · intro t
        exact subset_frostman_exponent_loss (fun a : Fin N => π a k) (fun a => hp a k)
          (fun (t : Fin 4 → ℝ) (ℓ : ℝ) => univ.filter (fun a => ∀ j, r j = i → |o a k j - t j| ≤ ℓ))
          (a := A i) (b := A' i) (M := ν k)
          (hν0 k) (by rw [hν k]) hρ hρ1 hκ0 hη hκ (hA0 i) (hAup i)
          (fun t ℓ hℓ => (hcaps i ℓ hℓ).1 t) t ℓ hρℓ
      · intro hℓ1
        exact ((hcaps i ℓ hρℓ).2 hℓ1).trans
          (rpow_frostman_exponent_loss hρ hρ1.le hρℓ hℓ1 hη hκ
            (by linarith only [hAdown i] : -A' i ≤ -A i + η))
  · intro t ℓ hρℓ
    constructor
    · have H := interval_frostman_exponent_loss ν hν0 g zero_le_one hν1.le
        hρ hρ1 hκ0 hη hκ hs0 hs
        (fun t ℓ hℓ => by simpa only [mul_one] using (hparam t ℓ hℓ).1) t ℓ hρℓ
      simpa only [mul_one] using H
    · have H := interval_frostman_exponent_loss ν hν0 e zero_le_one hν1.le
        hρ hρ1 hκ0 hη hκ hσ0 hσ
        (fun t ℓ hℓ => by simpa only [mul_one] using (hparam t ℓ hℓ).2) t ℓ hρℓ
      simpa only [mul_one] using H
  · intro htied k b₀ b₁ hb hsmall
    exact (hjoint htied k b₀ b₁ hb hsmall).trans (mul_le_mul_of_nonneg_right
      (dyadic_child_exponent_loss hρ hρ1.le hb hsmall hη hκ hs)
      (sum_nonneg fun k' _ => hν0 k'))

/-- Affine rates can be obtained as limits of the rates of the finite laws.
Only lower limiting bounds are needed for the two parameter dimensions. -/
theorem affineBlockLaws_of_approximate_rates {n : ℕ} {r : Fin 4 → Fin n}
    {rate : ℕ → Fin n → ℝ} {A : Fin n → ℝ} {time normal : ℕ → ℝ} {s σ : ℝ}
    (hA : ∀ i, 0 ≤ A i) (hs : 0 ≤ s) (hσ : 0 ≤ σ)
    (hrate : ∀ i, Tendsto (fun l => rate l i) atTop (𝓝 (A i)))
    (htime : ∀ η : ℝ, 0 < η → ∀ᶠ l in atTop, s ≤ time l + η)
    (hnormal : ∀ η : ℝ, 0 < η → ∀ᶠ l in atTop, σ ≤ normal l + η)
    (H : ∀ κ : ℝ, 0 < κ → ∀ᶠ l in atTop,
      ∀ ρ₁ : ℝ, 0 < ρ₁ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧
        FiniteAffineBlockLaw n r (rate l) (time l) (normal l) ρ κ) :
    AffineBlockLaws n r A s σ := by
  intro κ hκ ρ₁ hρ₁
  let η := κ / 3
  have hη : 0 < η := div_pos hκ (by norm_num)
  have hclose : ∀ᶠ l in atTop, ∀ i, |rate l i - A i| < η := by
    apply eventually_all.mpr
    intro i
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hrate i) η hη
  obtain ⟨l, hl, ht, hn, hsource⟩ :=
    (hclose.and ((htime η hη).and ((hnormal η hη).and (H η hη)))).exists
  obtain ⟨ρ, hρ, hsmall, B⟩ := hsource (min ρ₁ 1) (lt_min hρ₁ zero_lt_one)
  refine ⟨ρ, hρ, (lt_min_iff.mp hsmall).1, B.relax_exponents hρ
    (lt_min_iff.mp hsmall).2 hη.le hη.le ?_ hA hs hσ ?_ ?_ ht hn⟩
  · dsimp only [η]
    linarith only [hκ]
  · intro i
    linarith only [(abs_lt.mp (hl i)).1]
  · intro i
    linarith only [(abs_lt.mp (hl i)).2]

/-- A single diagonal sequence of finite laws also suffices: its precision
and loss tend to zero, and its affine rates tend to the requested tuple. -/
theorem affineBlockLaws_of_finite_sequence {n : ℕ} {r : Fin 4 → Fin n}
    {ρ κ : ℕ → ℝ} {rate : ℕ → Fin n → ℝ} {A : Fin n → ℝ}
    {time normal : ℕ → ℝ} {s σ : ℝ}
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0)) (hκ : ∀ l, 0 ≤ κ l)
    (hκlim : Tendsto κ atTop (𝓝 0))
    (hA : ∀ i, 0 ≤ A i) (hs : 0 ≤ s) (hσ : 0 ≤ σ)
    (hrate : ∀ i, Tendsto (fun l => rate l i) atTop (𝓝 (A i)))
    (htime : ∀ η : ℝ, 0 < η → ∀ᶠ l in atTop, s ≤ time l + η)
    (hnormal : ∀ η : ℝ, 0 < η → ∀ᶠ l in atTop, σ ≤ normal l + η)
    (B : ∀ l, FiniteAffineBlockLaw n r (rate l) (time l) (normal l) (ρ l) (κ l)) :
    AffineBlockLaws n r A s σ := by
  intro κ₀ hκ₀ ρ₁ hρ₁
  let η := κ₀ / 3
  have hη : 0 < η := div_pos hκ₀ (by norm_num)
  have hclose : ∀ᶠ l in atTop, ∀ i, |rate l i - A i| < η := by
    apply eventually_all.mpr
    intro i
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hrate i) η hη
  obtain ⟨l, hl, ht, hn, hk, hsmall⟩ :=
    (hclose.and ((htime η hη).and ((hnormal η hη).and
      ((hκlim.eventually (gt_mem_nhds hη)).and
        (hρlim.eventually (gt_mem_nhds hρ₁)))))).exists
  refine ⟨ρ l, hρ l, hsmall, (B l).relax_exponents (hρ l) (hρ1 l)
    (hκ l) hη.le ?_ hA hs hσ ?_ ?_ ht hn⟩
  · dsimp only [η] at hk ⊢
    linarith only [hk, hκ₀]
  · intro i
    linarith only [(abs_lt.mp (hl i)).1]
  · intro i
    linarith only [(abs_lt.mp (hl i)).2]

end Submission.Obl.br3_selected_profile_affine_block_laws
