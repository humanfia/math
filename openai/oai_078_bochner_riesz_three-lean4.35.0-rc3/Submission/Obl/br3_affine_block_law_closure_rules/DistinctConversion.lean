import Submission.Obl.br3_affine_block_law_closure_rules.Interface
import Submission.Obl.br3_affine_block_law_closure_rules.Algebra
import Submission.Obl.br3_affine_block_law_closure_rules.SeparateRateTransfer

/-!
# Distinct clocks: the frozen grouped block laws are x0484's block laws

Written by session x0840 for o211 (Mathlib and this tree's own code only).

When the middle clocks differ, the grouping `r : Fin 4 → Fin n` is a bijection
and every group is one physical coordinate. A frozen `GroupedBlockLaw` is then a
`BlockLaw` (relocated from o134/x0484) with coordinate exponents
`fun j => A (r j)`, so `separateRates_of_blockLaws` gives the four
distinct-clock chains and `rules_of_sorted_separate` the frozen rules.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset
open Submission.Lib.BR3RateModel Submission.Lib.BR3RateClosure

section Conversion

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}

/-- With an injective grouping, the group of `r j` is the single coordinate `j`. -/
theorem group_iff_of_injective (hr : Function.Injective r) (j j' : Fin 4) :
    r j' = r j ↔ j' = j := hr.eq_iff

/-- The frozen shear is x0484's `shear` of the pre-label data. -/
theorem frozen_shear_eq (y : Fin 4 → ℝ) (g e : ℝ) :
    (![y 0, y 1 + g * y 0, y 2 + e * y 0, y 3 + g * y 2 + e * y 1 + g * e * y 0] :
        Fin 4 → ℝ) = shear (y 0) (y 1) (y 2) (y 3) g e := rfl

/-- A frozen grouped block law with injective, surjective grouping and four
groups is a block law in the sense of x0484, with coordinate exponents
`A (r j)`. -/
noncomputable def blockLawOfGrouped (G : GroupedBlockLaw r A s σ ρ κ)
    (hr : Function.Injective r) (hsurj : ∀ i, ∃ j, r j = i) (hn : n = 4)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    BlockLaw ρ κ (fun j => A (r j)) s σ where
  np := G.N
  nl := G.M
  π := G.π
  nonneg a k := (G.pair a k).1
  total := G.total
  K := ρ ^ (-κ)
  K_pos := Real.rpow_pos_of_pos hρ _
  K_le := le_rfl
  pair a k := by
    have h := (G.pair a k).2
    rw [G.marginal k] at h
    simpa [pointMarginal, labelMarginal, mul_assoc] using h
  X a := G.y a 0
  Y a := G.y a 1
  W a := G.y a 2
  Z a := G.y a 3
  c := G.g
  r := G.e
  data_le a := ⟨G.data_bound a 0, G.data_bound a 1, G.data_bound a 2, G.data_bound a 3⟩
  label_le k := G.parameter_bound k
  product := by
    intro k hk t
    have hν : 0 < G.ν k := by rw [G.marginal k]; exact hk
    have h := (G.coordinate k hν).1 t
    have hlab : labelMarginal G.π k = G.ν k := (G.marginal k).symm
    rw [hlab]
    have hsh : ∀ a, G.o a k = shear (G.y a 0) (G.y a 1) (G.y a 2) (G.y a 3) (G.g k) (G.e k) :=
      fun a => G.shear a k
    -- the joint column mass
    have hjoint : colMass G.π k
        (fun P j => bin ρ (shear (G.y P 0) (G.y P 1) (G.y P 2) (G.y P 3) (G.g k) (G.e k) j)) t =
        ∑ a ∈ univ.filter (fun a => ∀ j, ⌊G.o a k j / ρ⌋ = t j), G.π a k := by
      unfold colMass
      refine sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [mem_filter, mem_univ, true_and, hsh a, bin, funext_iff]
    -- the product over groups is the product over coordinates
    let e : Fin 4 ≃ Fin n := Equiv.ofBijective r ⟨hr, hsurj⟩
    have hprod : ∏ i, ∑ a ∈ univ.filter (fun a => ∀ j, r j = i → ⌊G.o a k j / ρ⌋ = t j),
        G.π a k = ∏ j, colMass G.π k
          (fun P => bin ρ (shear (G.y P 0) (G.y P 1) (G.y P 2) (G.y P 3) (G.g k) (G.e k) j))
          (t j) := by
      rw [← e.prod_comp]
      refine prod_congr rfl fun j _ => ?_
      unfold colMass
      refine sum_congr ?_ fun _ _ => rfl
      ext a
      rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, hsh a, bin]
      constructor
      · intro h'; exact h' j rfl
      · intro h' j' hj'
        have := (group_iff_of_injective hr j j').mp hj'
        subst this
        exact h'
    rw [hjoint, ← hprod]
    have hn1 : n - 1 = 3 := by omega
    rw [hn1] at h
    exact h
  caps := by
    intro k hk j t ℓ hℓ
    have hν : 0 < G.ν k := by rw [G.marginal k]; exact hk
    have h := ((G.coordinate k hν).2 (r j) ℓ hℓ).1 (fun _ => t)
    have hlab : labelMarginal G.π k = G.ν k := (G.marginal k).symm
    rw [hlab]
    refine le_of_eq_of_le ?_ h
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [mem_filter, mem_univ, true_and]
    rw [G.shear a k]
    change _ ↔ ∀ j', r j' = r j → _
    constructor
    · intro h' j' hj'
      rw [(group_iff_of_injective hr j j').mp hj']
      exact h'
    · intro h'; exact h' j rfl
  c_caps := by
    intro t ℓ hℓ
    have h := (G.parameter_caps t ℓ hℓ).1
    refine le_of_eq_of_le ?_ h
    exact sum_congr rfl fun k _ => (G.marginal k).symm
  r_caps := by
    intro t ℓ hℓ
    have h := (G.parameter_caps t ℓ hℓ).2
    refine le_of_eq_of_le ?_ h
    exact sum_congr rfl fun k _ => (G.marginal k).symm
  support := by
    intro k hk j
    have hν : 0 < G.ν k := by rw [G.marginal k]; exact hk
    have h := ((G.coordinate k hν).2 (r j) ρ le_rfl).2 hρ1
    have hpow : ρ ^ (-κ) * ρ ^ (-A (r j)) = ρ ^ (-A (r j) - κ) := by
      rw [← Real.rpow_add hρ]; ring_nf
    rw [hpow] at h
    refine le_of_eq_of_le ?_ h
    -- the two images differ by an injective re-encoding of one integer
    let φ : ℤ → Fin 4 → ℤ := fun b j' => if j' = j then b else 0
    have hφ : Function.Injective φ := by
      intro b b' hb
      have := congrFun hb j
      simpa [φ] using this
    have hcomp : (fun a j' => if r j' = r j then ⌊G.o a k j' / ρ⌋ else 0) =
        φ ∘ (fun P => bin ρ (shear (G.y P 0) (G.y P 1) (G.y P 2) (G.y P 3) (G.g k)
          (G.e k) j)) := by
      funext a j'
      simp only [Function.comp, φ, group_iff_of_injective hr j j', bin]
      split_ifs with hj
      · subst hj; rw [G.shear a k]; rfl
      · rfl
    rw [hcomp, ← image_image, card_image_of_injective _ hφ]

end Conversion

/-- The distinct-clock block-law family of the frozen statement gives the four
chains `SeparateRates`. -/
theorem separateRates_of_frozen (H : ProjectionHypothesis) {m : ℝ} {n : ℕ}
    {v : Fin n → ℝ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (hm : 0 < m) (hm1 : m ≠ 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) (hr : ∀ i, ∃ j, r j = i)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ ∑ j : Fin 4, if r j = i then (1 : ℝ) else 0)
    (hs : 0 < s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hfam : BlockLawFamily r A s σ) :
    SeparateRates s (A (r 0)) (A (r 1)) (A (r 2)) (A (r 3)) := by
  have hinj := clocks_injective hm hm1 hv hc
  have hn := n_eq_four hm hm1 hv hc hr
  refine separateRates_of_blockLaws H (rate := fun j => A (r j))
    (fun j => distinct_bounds hm hm1 hv hc A hA j) hs hs1 hσ hσ1 ?_
  intro κ hκ ρ₁ hρ₁
  obtain ⟨ρ, hρ, hρlt, ⟨G⟩⟩ := hfam κ hκ (min ρ₁ 1) (lt_min hρ₁ one_pos)
  exact ⟨ρ, hρ, hρlt.trans_le (min_le_left _ _),
    ⟨blockLawOfGrouped G hinj hr hn hρ (hρlt.le.trans (min_le_right _ _))⟩⟩

/-- The frozen closure rules in the distinct-clock case. -/
theorem frozenRules_distinct (H : ProjectionHypothesis) {m : ℝ} {n : ℕ}
    {v : Fin n → ℝ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (hm : 0 < m) (hm1 : m ≠ 1) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j) (hr : ∀ i, ∃ j, r j = i)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ ∑ j : Fin 4, if r j = i then (1 : ℝ) else 0)
    (hs : 0 < s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hfam : BlockLawFamily r A s σ) :
    FrozenRules m s (A (r 0)) (A (r 3)) ((∑ i, A i) - 2) ((∑ i, v i * A i) - m) :=
  rules_of_sorted_separate hm hm1 hv hc hr hs hs1 A
    (separateRates_of_frozen H hm hm1 hv hc hr hA hs hs1 hσ hσ1 hfam)

end Submission.Obl.br3_affine_block_law_closure_rules
