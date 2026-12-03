import Mathlib

set_option linter.unusedVariables false

namespace Submission.Obl.br3_weighted_abc_projection

open Finset

/-- The cumulative-mass selection principle: from a finite weighted population whose
`δ`-balls all carry mass `< 1/q`, select a `δ`-separated subfamily whose interval counts are
at most `q` times the interval masses (plus `2`) and which retains a `q/4` share of any
nonnegative score. -/
def SelectPrinciple : Prop :=
  ∀ (T : Finset ℕ) (pos μ s : ℕ → ℝ) (q δ : ℝ), 0 < δ → 0 < q →
    (∀ j ∈ T, 0 ≤ μ j) → (∀ j ∈ T, 0 ≤ s j) →
    (∀ z : ℝ, ∑ j ∈ T.filter (fun j => |pos j - z| ≤ δ), μ j < 1 / q) →
    ∃ J ⊆ T,
      (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → δ ≤ |pos j - pos j'|) ∧
      (∀ z r : ℝ, ((J.filter (fun j => |pos j - z| ≤ r)).card : ℝ)
          ≤ q * ∑ j ∈ T.filter (fun j => |pos j - z| ≤ r), μ j + 2) ∧
      q * ∑ j ∈ T, μ j * s j ≤ 4 * ∑ j ∈ J, s j

/-- `K δ^p ≤ δ^p'` once `δ^ε ≤ 1/K` and `p - p' ≥ ε`. -/
lemma K_mul_rpow_le {δ ε K p p' : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 0 < K)
    (hε : δ ^ ε ≤ 1 / K) (h : ε ≤ p - p') : K * δ ^ p ≤ δ ^ p' := by
  have h1 : δ ^ p = δ ^ p' * δ ^ (p - p') := by
    rw [← Real.rpow_add hδ]; congr 1; ring
  have h2 : δ ^ (p - p') ≤ 1 / K := (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h).trans hε
  have h3 : 0 < δ ^ p' := Real.rpow_pos_of_pos hδ p'
  rw [h1]
  calc K * (δ ^ p' * δ ^ (p - p')) ≤ K * (δ ^ p' * (1 / K)) := by gcongr
    _ = δ ^ p' := by field_simp

lemma card_filter_snd_eq_le {A : Finset ℝ} {B : Finset ℕ} {H : Finset (ℝ × ℕ)}
    (hH : H ⊆ A ×ˢ B) (j : ℕ) : (H.filter (fun p => p.2 = j)).card ≤ A.card := by
  have : (H.filter (fun p => p.2 = j)).card
      = ((H.filter (fun p => p.2 = j)).image Prod.fst).card := by
    rw [Finset.card_image_of_injOn]
    intro p hp p' hp' hpp'
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
    exact Prod.ext hpp' (hp.2.trans hp'.2.symm)
  rw [this]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx
  exact (Finset.mem_product.mp (hH hp)).1

lemma sum_snd_eq {A : Finset ℝ} {B : Finset ℕ} {H : Finset (ℝ × ℕ)} (hH : H ⊆ A ×ˢ B)
    (ν : ℕ → ℝ) :
    ∑ p ∈ H, ν p.2 = ∑ j ∈ B, ν j * ((H.filter (fun p => p.2 = j)).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℝ × ℕ => p.2) (t := B)
    (fun p hp => (Finset.mem_product.mp (hH hp)).2)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma card_filter_mem_eq (H : Finset (ℝ × ℕ)) (J : Finset ℕ) :
    ((H.filter (fun p => p.2 ∈ J)).card : ℝ)
      = ∑ j ∈ J, ((H.filter (fun p => p.2 = j)).card : ℝ) := by
  have hmaps : Set.MapsTo (fun p : ℝ × ℕ => p.2) ↑(H.filter (fun p => p.2 ∈ J)) ↑J := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.filter_filter]
  congr 2
  refine Finset.filter_congr (fun p _ => ?_)
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨h ▸ hj, h⟩

/-- Averaging: if `∑ ω d ≥ X`, `d ≤ Y`, and `∑ ω ≤ 1`, the indices with `d ≥ τ` carry
`ω`-mass at least `(X - τ)/Y`. -/
lemma mass_of_good {K : Finset ℕ} {ω d : ℕ → ℝ} {X Y τ : ℝ}
    (hω : ∀ k ∈ K, 0 ≤ ω k) (hωs : ∑ k ∈ K, ω k ≤ 1) (hτ : 0 ≤ τ)
    (hd : ∀ k ∈ K, d k ≤ Y) (hX : X ≤ ∑ k ∈ K, ω k * d k) :
    X ≤ Y * ∑ k ∈ K.filter (fun k => τ ≤ d k), ω k + τ := by
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k => τ ≤ d k)] at hX
  have h1 : ∑ k ∈ K.filter (fun k => τ ≤ d k), ω k * d k
      ≤ Y * ∑ k ∈ K.filter (fun k => τ ≤ d k), ω k := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro k hk
    have hk' := Finset.mem_filter.mp hk
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd k hk'.1) (hω k hk'.1)
  have h2 : ∑ k ∈ K.filter (fun k => ¬ τ ≤ d k), ω k * d k ≤ τ := by
    calc _ ≤ ∑ k ∈ K.filter (fun k => ¬ τ ≤ d k), ω k * τ := by
            apply Finset.sum_le_sum; intro k hk
            have hk' := Finset.mem_filter.mp hk
            exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hk'.2)) (hω k hk'.1)
      _ = (∑ k ∈ K.filter (fun k => ¬ τ ≤ d k), ω k) * τ := by rw [Finset.sum_mul]
      _ ≤ 1 * τ := by
            apply mul_le_mul_of_nonneg_right _ hτ
            calc _ ≤ ∑ k ∈ K, ω k :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun k hk _ => hω k hk)
              _ ≤ 1 := hωs
      _ = τ := one_mul τ
  linarith


lemma image_card_of_sep {J : Finset ℕ} {v : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → δ ≤ |v j - v j'|) : (J.image v).card = J.card := by
  apply Finset.card_image_of_injOn
  intro j hj j' hj' hjj'
  by_contra hne
  have := hsep j hj j' hj' hne
  rw [hjj', sub_self, abs_zero] at this
  linarith

lemma image_filter_card_of_sep {J : Finset ℕ} {v : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → δ ≤ |v j - v j'|) (z r : ℝ) :
    ((J.image v).filter (fun y => |y - z| ≤ r)).card
      = (J.filter (fun j => |v j - z| ≤ r)).card := by
  rw [Finset.filter_image]
  apply image_card_of_sep hδ
  intro j hj j' hj' hne
  exact hsep j (Finset.mem_filter.mp hj).1 j' (Finset.mem_filter.mp hj').1 hne

/-- The selection on the `B` side: a separated subfamily `J` of the `B` tags, of size about
`q δ^ε`, on which the chosen bad relations stay dense for an `ω`-mass `≥ δ^ε/16` of slopes. -/
lemma step_B (hsel : SelectPrinciple) {δ q ε : ℝ} (hδ : 0 < δ) (hq : 2 ≤ q)
    {A : Finset ℝ} (hA : A.Nonempty) {B K : Finset ℕ} {v ν ω : ℕ → ℝ}
    (hB : ∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0:ℝ) 1) (hBsum : ∑ j ∈ B, ν j = 1)
    (hball : ∀ z : ℝ, ∑ j ∈ B.filter (fun j => |v j - z| ≤ δ), ν j < 1 / q)
    (hω : ∀ k ∈ K, 0 ≤ ω k) (hωsum : ∑ k ∈ K, ω k = 1)
    (Hk : ℕ → Finset (ℝ × ℕ)) (hHk : ∀ k ∈ K, Hk k ⊆ A ×ˢ B)
    (hmass : ∀ k ∈ K, δ ^ ε * A.card ≤ ∑ p ∈ Hk k, ν p.2) :
    ∃ J ⊆ B, (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → δ ≤ |v j - v j'|) ∧
      (∀ z r : ℝ, ((J.filter (fun j => |v j - z| ≤ r)).card : ℝ)
          ≤ q * ∑ j ∈ B.filter (fun j => |v j - z| ≤ r), ν j + 2) ∧
      q * δ ^ ε / 4 ≤ J.card ∧ (J.card : ℝ) ≤ q + 2 ∧
      δ ^ ε / 16 ≤ ∑ k ∈ K.filter (fun k => δ ^ ε / 16 * A.card * J.card
          ≤ (((Hk k).filter (fun p => p.2 ∈ J)).card : ℝ)), ω k := by
  classical
  set s : ℕ → ℝ := fun j => ∑ k ∈ K, ω k * (((Hk k).filter (fun p => p.2 = j)).card : ℝ)
    with hs_def
  have hs0 : ∀ j ∈ B, 0 ≤ s j := fun j _ =>
    Finset.sum_nonneg (fun k hk => mul_nonneg (hω k hk) (Nat.cast_nonneg _))
  have hsA : ∀ j, s j ≤ A.card := by
    intro j
    calc s j ≤ ∑ k ∈ K, ω k * (A.card : ℝ) := by
          apply Finset.sum_le_sum; intro k hk
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast card_filter_snd_eq_le (hHk k hk) j) (hω k hk)
      _ = A.card := by rw [← Finset.sum_mul, hωsum, one_mul]
  have hq0 : 0 < q := by linarith
  obtain ⟨J, hJB, hJsep, hJint, hJs⟩ :=
    hsel B v ν s q δ hδ hq0 (fun j hj => (hB j hj).1) hs0 hball
  have htot : δ ^ ε * A.card ≤ ∑ j ∈ B, ν j * s j := by
    have : ∑ j ∈ B, ν j * s j = ∑ k ∈ K, ω k * ∑ p ∈ Hk k, ν p.2 := by
      have e1 : ∀ k ∈ K, ω k * ∑ p ∈ Hk k, ν p.2
          = ∑ j ∈ B, ν j * (ω k * (((Hk k).filter (fun p => p.2 = j)).card : ℝ)) := by
        intro k hk
        rw [sum_snd_eq (hHk k hk) ν, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j hj => by ring)
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp only [hs_def, Finset.mul_sum]
    rw [this]
    calc δ ^ ε * A.card = ∑ k ∈ K, ω k * (δ ^ ε * A.card) := by
          rw [← Finset.sum_mul, hωsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hmass k hk) (hω k hk))
  have hAc : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hJsum : ∑ j ∈ J, s j ≤ J.card * A.card := by
    calc ∑ j ∈ J, s j ≤ ∑ j ∈ J, (A.card : ℝ) := Finset.sum_le_sum (fun j _ => hsA j)
      _ = J.card * A.card := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : q * (δ ^ ε * A.card) ≤ 4 * ∑ j ∈ J, s j :=
    (mul_le_mul_of_nonneg_left htot hq0.le).trans hJs
  have hJlow : q * δ ^ ε / 4 ≤ J.card := by
    have h3 : q * δ ^ ε * A.card ≤ 4 * J.card * A.card := by nlinarith
    have h4 : q * δ ^ ε ≤ 4 * J.card := le_of_mul_le_mul_right h3 hAc
    linarith
  have hJup : (J.card : ℝ) ≤ q + 2 := by
    have hJall : J.filter (fun j => |v j - 1/2| ≤ 1) = J := Finset.filter_true_of_mem (by
      intro j hj
      obtain ⟨h0, h1⟩ := (hB j (hJB hj)).2
      rw [abs_le]; constructor <;> linarith)
    have h5 := hJint (1/2) 1
    rw [hJall] at h5
    have hsub : ∑ j ∈ B.filter (fun j => |v j - 1/2| ≤ 1), ν j ≤ 1 := by
      rw [← hBsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j hj _ => (hB j hj).1)
    have := mul_le_mul_of_nonneg_left hsub hq0.le
    linarith
  refine ⟨J, hJB, hJsep, hJint, hJlow, hJup, ?_⟩
  set d : ℕ → ℝ := fun k => (((Hk k).filter (fun p => p.2 ∈ J)).card : ℝ) with hd_def
  have hdsum : ∑ k ∈ K, ω k * d k = ∑ j ∈ J, s j := by
    simp only [hd_def, hs_def]
    rw [Finset.sum_comm (s := J)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [card_filter_mem_eq, Finset.mul_sum]
  have hdY : ∀ k ∈ K, d k ≤ A.card * J.card := by
    intro k hk
    have hsub : (Hk k).filter (fun p => p.2 ∈ J) ⊆ A ×ˢ J := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hHk k hk hp1)).1, hp2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_product] at this
    simp only [hd_def]
    exact_mod_cast this
  have hX : q * (δ ^ ε * A.card) / 4 ≤ ∑ k ∈ K, ω k * d k := by
    rw [hdsum]; linarith
  have hgood := mass_of_good (τ := δ ^ ε / 16 * A.card * J.card) hω (le_of_eq hωsum)
    (by positivity) hdY hX
  have hJpos : (0:ℝ) < J.card := lt_of_lt_of_le (by positivity) hJlow
  have hAJ : 0 < (A.card : ℝ) * J.card := mul_pos hAc hJpos
  have h5 : (J.card : ℝ) * (δ ^ ε * A.card) ≤ 2 * q * (δ ^ ε * A.card) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have key : ((A.card : ℝ) * J.card) * (δ ^ ε / 16)
      ≤ ((A.card : ℝ) * J.card) *
        ∑ k ∈ K.filter (fun k => δ ^ ε / 16 * A.card * J.card ≤ d k), ω k := by
    nlinarith
  exact le_of_mul_le_mul_left key hAJ

/-- The selection on the `C` side. -/
lemma step_C (hsel : SelectPrinciple) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    {K : Finset ℕ} {w ω : ℕ → ℝ} (hω : ∀ k ∈ K, 0 ≤ ω k)
    (hball : ∀ z : ℝ, ∑ k ∈ K.filter (fun k => |w k - z| ≤ δ), ω k < 1 / q) :
    ∃ K' ⊆ K, (∀ k ∈ K', ∀ k' ∈ K', k ≠ k' → δ ≤ |w k - w k'|) ∧
      (∀ z r : ℝ, ((K'.filter (fun k => |w k - z| ≤ r)).card : ℝ)
          ≤ q * ∑ k ∈ K.filter (fun k => |w k - z| ≤ r), ω k + 2) ∧
      q * ∑ k ∈ K, ω k ≤ 4 * K'.card := by
  obtain ⟨K', hK', hsep, hint, hs⟩ :=
    hsel K w ω (fun _ => 1) q δ hδ hq hω (fun _ _ => zero_le_one) hball
  refine ⟨K', hK', hsep, hint, ?_⟩
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hs
  exact hs

/-- `δ^(-p) = 1/δ^p`-style facts used below. -/
lemma one_div_rpow_neg {δ p : ℝ} (hδ : 0 < δ) : 1 / δ ^ (-p) = δ ^ p := by
  rw [Real.rpow_neg hδ.le, one_div, inv_inv]

lemma rpow_mul_rpow {δ x y : ℝ} (hδ : 0 < δ) : δ ^ x * δ ^ y = δ ^ (x + y) :=
  (Real.rpow_add hδ x y).symm

set_option maxHeartbeats 2000000 in
/-- Child 1 implies Child 2, given the selection principle. -/
theorem weighted_of_select (hsel : SelectPrinciple)
    (H1 : ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ A B C : Finset ℝ, A.Nonempty → B.Nonempty → C.Nonempty → (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (-b) ≤ (B.card : ℝ) → (B.card : ℝ) ≤ δ ^ (-b-h) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((B.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * B.card) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((C.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ g * C.card) → ∃ c ∈ C, ∀ H : Finset (ℝ × ℝ), H ⊆ A.product B → δ ^ e * A.card * B.card ≤ (H.card : ℝ) → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + c*p.2)/δ⌋)).card : ℝ)) :
    (∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ), A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) → (A.card : ℝ) ≤ δ ^ (-a) → (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) → (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g) → ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B → δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ)) := by
  classical
  intro a b g hb hba ha1 hg1 hg2
  -- exponents
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min b (g - (a - b)) / 2 := ⟨_, rfl⟩
  have hη : 0 < η := by
    have : 0 < min b (g - (a - b)) := lt_min hb (by linarith)
    rw [hη_def]; linarith
  have hηb : η ≤ b / 2 := by have := min_le_left b (g - (a - b)); rw [hη_def]; linarith
  have hηg : η ≤ (g - (a - b)) / 2 := by
    have := min_le_right b (g - (a - b)); rw [hη_def]; linarith
  obtain ⟨b', hb'_def⟩ : ∃ b' : ℝ, b' = b - η := ⟨_, rfl⟩
  have hb'0 : 0 < b' := by rw [hb'_def]; linarith
  have hb'b : b' ≤ b := by rw [hb'_def]; linarith
  obtain ⟨e', h', D', he', hh', hD', H1'⟩ :=
    H1 a b' g hb'0 (by linarith) ha1 (by rw [hb'_def]; linarith) hg2
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = min h' η / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    have : 0 < min h' η := lt_min hh' hη
    rw [hκ_def]; linarith
  have hκh : κ ≤ h' / 2 := by have := min_le_left h' η; rw [hκ_def]; linarith
  have hκη : κ ≤ η / 2 := by have := min_le_right h' η; rw [hκ_def]; linarith
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = min e' κ / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by
    have : 0 < min e' κ := lt_min he' hκ
    rw [hε_def]; linarith
  have hεe : ε ≤ e' / 4 := by have := min_le_left e' κ; rw [hε_def]; linarith
  have hεκ : ε ≤ κ / 4 := by have := min_le_right e' κ; rw [hε_def]; linarith
  refine ⟨ε, ε, min D' ((256:ℝ) ^ (-(1/ε))), hε, hε,
    lt_min hD' (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro δ hδ hδD A B C v w ν ω hA hA01 hAsep hAcard hB hC hBsum hCsum hBfr hCfr
  have hδD' : δ < D' := lt_of_lt_of_le hδD (min_le_left _ _)
  have hδ256 : δ < (256:ℝ) ^ (-(1/ε)) := lt_of_lt_of_le hδD (min_le_right _ _)
  have hδε : δ ^ ε ≤ 1 / 256 := by
    have h1 : δ ^ ε < ((256:ℝ) ^ (-(1/ε))) ^ ε := Real.rpow_lt_rpow hδ.le hδ256 hε
    rw [← Real.rpow_mul (by norm_num)] at h1
    have : -(1/ε) * ε = -1 := by field_simp
    rw [this, Real.rpow_neg_one] at h1
    norm_num at h1 ⊢
    linarith
  have hδ1 : δ < 1 := by
    refine lt_of_lt_of_le hδ256 (le_of_lt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_))
    have : 0 < 1 / ε := by positivity
    linarith
  have hδ1' : δ ≤ 1 := hδ1.le
  have hδε' : ∀ K : ℝ, 0 < K → K ≤ 256 → δ ^ ε ≤ 1 / K := by
    intro K hK hK256
    refine hδε.trans ?_
    exact one_div_le_one_div_of_le hK hK256
  -- the contrapositive
  by_contra hcon
  push Not at hcon
  choose! Hk hHkA hHkm hHkb using hcon
  set K := C.filter (fun k => 0 < ω k) with hK_def
  have hKC : K ⊆ C := Finset.filter_subset _ _
  have hKω : ∀ k ∈ K, 0 ≤ ω k := fun k hk => (hC k (hKC hk)).1
  have hKsum : ∑ k ∈ K, ω k = 1 := by
    rw [← hCsum, hK_def, ← Finset.sum_filter_add_sum_filter_not C (fun k => 0 < ω k)]
    have : ∑ k ∈ C.filter (fun k => ¬ 0 < ω k), ω k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
      exact le_antisymm (not_lt.mp hk2) (hC k hk1).1
    rw [this, add_zero]
  have hKmem : ∀ k ∈ K, k ∈ C ∧ 0 < ω k := fun k hk => Finset.mem_filter.mp hk
  -- the B side
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = δ ^ (-(b' + κ)) := ⟨_, rfl⟩
  have hq256 : 256 ≤ q := by
    have := K_mul_rpow_le (p := 0) (p' := -(b' + κ)) hδ hδ1' (by norm_num) hδε (by linarith)
    rw [Real.rpow_zero, mul_one] at this
    rw [hq_def]; exact this
  have hq2 : 2 ≤ q := by linarith
  have hballB : ∀ z : ℝ, ∑ j ∈ B.filter (fun j => |v j - z| ≤ δ), ν j < 1 / q := by
    intro z
    refine lt_of_le_of_lt (hBfr z δ le_rfl hδ1') ?_
    rw [hq_def, one_div_rpow_neg hδ, rpow_mul_rpow hδ]
    have := K_mul_rpow_le (p := -ε + b) (p' := b' + κ) hδ hδ1' (by norm_num) hδε
      (by rw [hb'_def]; linarith)
    have hpos : 0 < δ ^ (-ε + b) := Real.rpow_pos_of_pos hδ _
    linarith
  obtain ⟨J, hJB, hJsep, hJint, hJlow, hJup, hJgood⟩ :=
    step_B hsel hδ hq2 hA hB hBsum hballB hKω hKsum Hk
      (fun k hk => hHkA k (hKmem k hk).1 (hKmem k hk).2)
      (fun k hk => hHkm k (hKmem k hk).1 (hKmem k hk).2)
  set Kg := K.filter (fun k => δ ^ ε / 16 * A.card * J.card
          ≤ (((Hk k).filter (fun p => p.2 ∈ J)).card : ℝ)) with hKg_def
  have hKgK : Kg ⊆ K := Finset.filter_subset _ _
  -- the C side
  obtain ⟨q', hq'_def⟩ : ∃ q' : ℝ, q' = δ ^ (h' / 2 - g) := ⟨_, rfl⟩
  have hq'0 : 0 < q' := by rw [hq'_def]; exact Real.rpow_pos_of_pos hδ _
  have hballC : ∀ z : ℝ, ∑ k ∈ Kg.filter (fun k => |w k - z| ≤ δ), ω k < 1 / q' := by
    intro z
    have hsub : ∑ k ∈ Kg.filter (fun k => |w k - z| ≤ δ), ω k
        ≤ ∑ k ∈ C.filter (fun k => |w k - z| ≤ δ), ω k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (hKgK.trans hKC)) (fun k hk _ =>
          (hC k (Finset.mem_filter.mp hk).1).1)
    refine lt_of_le_of_lt (hsub.trans (hCfr z δ le_rfl hδ1')) ?_
    have h1 : 1 / q' = δ ^ (g - h' / 2) := by
      rw [hq'_def, one_div, ← Real.rpow_neg hδ.le]; congr 1; ring
    rw [h1, rpow_mul_rpow hδ]
    have := K_mul_rpow_le (p := -ε + g) (p' := g - h' / 2) hδ hδ1' (by norm_num) hδε
      (by linarith)
    have hpos : 0 < δ ^ (-ε + g) := Real.rpow_pos_of_pos hδ _
    linarith
  obtain ⟨K', hK'Kg, hK'sep, hK'int, hK'card⟩ :=
    step_C hsel hδ hq'0 (fun k hk => hKω k (hKgK hk)) hballC
  -- the sets for Child 1
  set B' := J.image v with hB'_def
  set C' := K'.image w with hC'_def
  have hB'card : B'.card = J.card := image_card_of_sep hδ hJsep
  have hC'card : C'.card = K'.card := image_card_of_sep hδ hK'sep
  have hJpos : (0:ℝ) < J.card := lt_of_lt_of_le (by positivity) hJlow
  have hKgmass : δ ^ ε / 16 ≤ ∑ k ∈ Kg, ω k := hJgood
  have hK'pos : (0:ℝ) < K'.card := by
    have : 0 < q' * ∑ k ∈ Kg, ω k := mul_pos hq'0 (lt_of_lt_of_le (by positivity) hKgmass)
    linarith
  have hB'ne : B'.Nonempty := by
    rw [← Finset.card_pos, hB'card]; exact_mod_cast hJpos
  have hC'ne : C'.Nonempty := by
    rw [← Finset.card_pos, hC'card]; exact_mod_cast hK'pos
  -- the numerics for B'
  have hB'lo : δ ^ (-b') ≤ (B'.card : ℝ) := by
    rw [hB'card]
    refine le_trans ?_ hJlow
    have := K_mul_rpow_le (p := -b') (p' := -(b' + κ) + ε) hδ hδ1' (by norm_num)
      (hδε' 4 (by norm_num) (by norm_num)) (by linarith)
    rw [← rpow_mul_rpow hδ, ← hq_def] at this
    linarith
  have hB'hi : (B'.card : ℝ) ≤ δ ^ (-b' - h') := by
    rw [hB'card]
    refine le_trans hJup ?_
    have := K_mul_rpow_le (p := -(b' + κ)) (p' := -b' - h') hδ hδ1' (by norm_num)
      (hδε' 2 (by norm_num) (by norm_num)) (by linarith)
    rw [← hq_def] at this
    linarith
  have hB'fr : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((B'.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h') * r ^ b' * B'.card := by
    intro z r hr hr1
    rw [hB'_def, image_filter_card_of_sep hδ hJsep, ← hB'_def, hB'card]
    refine le_trans (hJint z r) ?_
    have hr0 : 0 < r := lt_of_lt_of_le hδ hr
    have hmass := hBfr z r hr hr1
    have hrb : r ^ b ≤ r ^ b' := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hb'b
    have hrb'δ : δ ^ b' ≤ r ^ b' := Real.rpow_le_rpow hδ.le hr hb'0.le
    have hJb' : δ ^ (-b') ≤ (J.card : ℝ) := by rw [← hB'card]; exact hB'lo
    have hone : 1 ≤ r ^ b' * J.card := by
      have : δ ^ b' * δ ^ (-b') = 1 := by rw [rpow_mul_rpow hδ]; simp
      calc (1:ℝ) = δ ^ b' * δ ^ (-b') := this.symm
        _ ≤ r ^ b' * J.card := mul_le_mul hrb'δ hJb' (Real.rpow_pos_of_pos hδ _).le
            (Real.rpow_pos_of_pos hr0 _).le
    have hqJ : q * δ ^ (-ε) ≤ 4 * δ ^ (-2 * ε) * J.card := by
      have e1 : q * δ ^ (-ε) = 4 * δ ^ (-2 * ε) * (q * δ ^ ε / 4) := by
        rw [show (-ε) = (-2 * ε) + ε by ring, ← rpow_mul_rpow hδ]; ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left hJlow (by positivity)
    have hK8 : 8 * δ ^ (-2 * ε) ≤ δ ^ (-h') :=
      K_mul_rpow_le (p := -2 * ε) (p' := -h') hδ hδ1' (by norm_num)
        (hδε' 8 (by norm_num) (by norm_num)) (by linarith)
    have hδ2ε : 1 ≤ δ ^ (-2 * ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1' (by linarith)
    have hqm : q * ∑ j ∈ B.filter (fun j => |v j - z| ≤ r), ν j ≤ q * (δ ^ (-ε) * r ^ b) :=
      mul_le_mul_of_nonneg_left hmass (by linarith)
    have hrb'pos : 0 < r ^ b' := Real.rpow_pos_of_pos hr0 _
    calc q * ∑ j ∈ B.filter (fun j => |v j - z| ≤ r), ν j + 2
        ≤ q * δ ^ (-ε) * r ^ b' + 2 * (r ^ b' * J.card) := by
          have : q * (δ ^ (-ε) * r ^ b) ≤ q * δ ^ (-ε) * r ^ b' := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hrb
              (mul_nonneg (by linarith) (Real.rpow_pos_of_pos hδ _).le)
          linarith
      _ ≤ 4 * δ ^ (-2 * ε) * J.card * r ^ b' + 2 * (r ^ b' * J.card) := by
          have := mul_le_mul_of_nonneg_right hqJ hrb'pos.le
          linarith
      _ = (4 * δ ^ (-2 * ε) + 2) * (r ^ b' * J.card) := by ring
      _ ≤ δ ^ (-h') * (r ^ b' * J.card) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = δ ^ (-h') * r ^ b' * J.card := by ring
  -- the numerics for C'
  have hC'fr : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((C'.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h') * r ^ g * C'.card := by
    intro z r hr hr1
    rw [hC'_def, image_filter_card_of_sep hδ hK'sep, ← hC'_def, hC'card]
    refine le_trans (hK'int z r) ?_
    have hr0 : 0 < r := lt_of_lt_of_le hδ hr
    have hsub : ∑ k ∈ Kg.filter (fun k => |w k - z| ≤ r), ω k
        ≤ ∑ k ∈ C.filter (fun k => |w k - z| ≤ r), ω k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (hKgK.trans hKC)) (fun k hk _ =>
          (hC k (Finset.mem_filter.mp hk).1).1)
    have hmass := hsub.trans (hCfr z r hr hr1)
    have hK'low : q' * δ ^ ε / 64 ≤ K'.card := by
      have := mul_le_mul_of_nonneg_left hKgmass hq'0.le
      linarith
    have hrgδ : δ ^ g ≤ r ^ g := Real.rpow_le_rpow hδ.le hr (by linarith)
    have hq'K : q' * δ ^ (-ε) ≤ 64 * δ ^ (-2 * ε) * K'.card := by
      have e1 : q' * δ ^ (-ε) = 64 * δ ^ (-2 * ε) * (q' * δ ^ ε / 64) := by
        rw [show (-ε) = (-2 * ε) + ε by ring, ← rpow_mul_rpow hδ]; ring
      rw [e1]; exact mul_le_mul_of_nonneg_left hK'low (by positivity)
    have htwo : 2 ≤ 128 * δ ^ (-(h'/2) - ε) * (r ^ g * K'.card) := by
      have e2 : δ ^ (-(h'/2) - ε) * (δ ^ g * (q' * δ ^ ε)) = 1 := by
        rw [hq'_def, rpow_mul_rpow hδ, rpow_mul_rpow hδ, rpow_mul_rpow hδ]
        rw [show -(h'/2) - ε + (g + (h' / 2 - g + ε)) = 0 by ring, Real.rpow_zero]
      have hle : δ ^ g * (q' * δ ^ ε / 64) ≤ r ^ g * K'.card :=
        mul_le_mul hrgδ hK'low (by positivity) (Real.rpow_pos_of_pos hr0 _).le
      calc (2:ℝ) = 2 * (δ ^ (-(h'/2) - ε) * (δ ^ g * (q' * δ ^ ε))) := by rw [e2, mul_one]
        _ = 128 * δ ^ (-(h'/2) - ε) * (δ ^ g * (q' * δ ^ ε / 64)) := by ring
        _ ≤ 128 * δ ^ (-(h'/2) - ε) * (r ^ g * K'.card) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
    have hK256a : 256 * δ ^ (-2 * ε) ≤ δ ^ (-h') :=
      K_mul_rpow_le (p := -2 * ε) (p' := -h') hδ hδ1' (by norm_num) hδε (by linarith)
    have hK256b : 256 * δ ^ (-(h'/2) - ε) ≤ δ ^ (-h') :=
      K_mul_rpow_le (p := -(h'/2) - ε) (p' := -h') hδ hδ1' (by norm_num) hδε (by linarith)
    have hrgK : 0 ≤ r ^ g * K'.card := mul_nonneg (Real.rpow_pos_of_pos hr0 _).le (by positivity)
    have hpos1 : 0 ≤ δ ^ (-2 * ε) := (Real.rpow_pos_of_pos hδ _).le
    have hpos2 : 0 ≤ δ ^ (-(h'/2) - ε) := (Real.rpow_pos_of_pos hδ _).le
    calc q' * ∑ k ∈ Kg.filter (fun k => |w k - z| ≤ r), ω k + 2
        ≤ q' * (δ ^ (-ε) * r ^ g) + 2 := by
          have := mul_le_mul_of_nonneg_left hmass hq'0.le; linarith
      _ = (q' * δ ^ (-ε)) * r ^ g + 2 := by ring
      _ ≤ 64 * δ ^ (-2 * ε) * K'.card * r ^ g
            + 128 * δ ^ (-(h'/2) - ε) * (r ^ g * K'.card) := by
          have := mul_le_mul_of_nonneg_right hq'K (Real.rpow_pos_of_pos hr0 g).le
          linarith
      _ = (64 * δ ^ (-2 * ε) + 128 * δ ^ (-(h'/2) - ε)) * (r ^ g * K'.card) := by ring
      _ ≤ δ ^ (-h') * (r ^ g * K'.card) := by
          apply mul_le_mul_of_nonneg_right _ hrgK; linarith
      _ = δ ^ (-h') * r ^ g * K'.card := by ring
  -- the three sets are separated subsets of `[0,1]`
  have hU : ∀ U ∈ ({A, B', C'} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|) := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact ⟨hA01, hAsep⟩
    · constructor
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact (hB j (hJB hj)).2
      · intro x hx y hy hxy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hy
        exact hJsep j hj j' hj' (fun h => hxy (h ▸ rfl))
    · constructor
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact (hC k (hKC (hKgK (hK'Kg hk)))).2
      · intro x hx y hy hxy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hy
        exact hK'sep k hk k' hk' (fun h => hxy (h ▸ rfl))
  -- apply Child 1
  obtain ⟨c, hc, hcH⟩ :=
    H1' δ hδ hδD' A B' C' hA hB'ne hC'ne hU hAcard hB'lo hB'hi hB'fr hC'fr
  obtain ⟨k', hk'K', rfl⟩ := Finset.mem_image.mp hc
  have hk'Kg : k' ∈ Kg := hK'Kg hk'K'
  obtain ⟨hk'K, hk'dense⟩ := Finset.mem_filter.mp hk'Kg
  obtain ⟨hk'C, hk'pos⟩ := hKmem k' hk'K
  set G := (Hk k').filter (fun p => p.2 ∈ J) with hG_def
  set H := G.image (fun p => (p.1, v p.2)) with hH_def
  have hHsub : H ⊆ A.product B' := by
    intro p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp0H, hp0J⟩ := Finset.mem_filter.mp hp0
    have hA0 : p0.1 ∈ A := (Finset.mem_product.mp (hHkA k' hk'C hk'pos hp0H)).1
    exact Finset.mem_product.mpr ⟨hA0, Finset.mem_image_of_mem v hp0J⟩
  have hHcard : H.card = G.card := by
    apply Finset.card_image_of_injOn
    intro p hp p' hp' hpp'
    simp only [Prod.mk.injEq] at hpp'
    obtain ⟨h1, h2⟩ := hpp'
    have hpJ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hp'J := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
    have h3 : p.2 = p'.2 := by
      by_contra hne
      have := hJsep _ hpJ _ hp'J hne
      rw [h2, sub_self, abs_zero] at this; linarith
    exact Prod.ext h1 h3
  have hHdense : δ ^ e' * A.card * B'.card ≤ (H.card : ℝ) := by
    rw [hHcard, hB'card]
    refine le_trans ?_ hk'dense
    have h16 := K_mul_rpow_le (p := e') (p' := ε) hδ hδ1' (by norm_num)
      (hδε' 16 (by norm_num) (by norm_num)) (by linarith)
    have h16' : δ ^ e' ≤ δ ^ ε / 16 := by linarith
    have hAJ : 0 ≤ (A.card : ℝ) * J.card := by positivity
    calc δ ^ e' * A.card * J.card = δ ^ e' * (A.card * J.card) := by ring
      _ ≤ δ ^ ε / 16 * (A.card * J.card) := mul_le_mul_of_nonneg_right h16' hAJ
      _ = δ ^ ε / 16 * A.card * J.card := by ring
  have hbins := hcH H hHsub hHdense
  have himg : H.image (fun p => ⌊(p.1 + w k' * p.2)/δ⌋)
      ⊆ (Hk k').image (fun p => ⌊(p.1 + w k' * v p.2)/δ⌋) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨p0, (Finset.mem_filter.mp hp0).1, rfl⟩
  have hcard_le : ((H.image (fun p => ⌊(p.1 + w k' * p.2)/δ⌋)).card : ℝ)
      ≤ ((Hk k').image (fun p => ⌊(p.1 + w k' * v p.2)/δ⌋)).card := by
    exact_mod_cast Finset.card_le_card himg
  have hlt := hHkb k' hk'C hk'pos
  have hεe' : δ ^ (-ε) ≤ δ ^ (-e') := Real.rpow_le_rpow_of_exponent_ge hδ hδ1' (by linarith)
  have hAc0 : (0:ℝ) ≤ A.card := by positivity
  have := mul_le_mul_of_nonneg_right hεe' hAc0
  linarith

end Submission.Obl.br3_weighted_abc_projection
