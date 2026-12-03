/- Adapted from session x0430, o119 branch x0430 (b52190a),
Submission/Obl/br3_abc_regular_multiscale/Chain.lean, within this LOT tree. -/
import Mathlib
import Submission.Obl.br3_regular_common_graph_convolution.Collision

/-!
# Chains through a common set of rows

Let `M 0, …, M (m-1)` be nonnegative weights on a finite set `U` with the *spread*
property: every subset `R ⊆ U` carries induced weight
`κ * |R|^2 ≤ |U| * ∑_{u ∈ R} ∑_{v ∈ R} M k u v`. Then the weighted number of chains
`u_0 → u_1 → ⋯ → u_m`, with step `k` weighted by `M`, is at least
`(|U| / 2) * (κ / (2m))^m`.

Each step must avoid the rows whose weight into the remaining good set is small. Spread
bounds each such rejected set by `(η/κ)|U|`. Backward good sets therefore lose at most
half of `U` in total.

In the ABC application `M k u v` counts the edges of one dense relation, from rows `u` and
`v`, that collide at the `k`-th slope. Chains then telescope into joint collisions of a sum
of shifted dilates of `B`. This is the robust replacement for Plünnecke's inequality.
-/

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

variable {α : Type*} [DecidableEq α]

/-- Weighted number of chains of length `k` starting at `u`. Step `j` from the end uses
`M j`: `chainWeight U M (k+1) u = ∑_{v ∈ U} M k u v * chainWeight U M k v`. -/
noncomputable def chainWeight (U : Finset α) (M : ℕ → α → α → ℝ) : ℕ → α → ℝ
  | 0, _ => 1
  | k + 1, u => ∑ v ∈ U, M k u v * chainWeight U M k v

/-- Backward good sets: a row is good at level `k+1` if it sends weight at least `η` under
`M k` into the good set of level `k`. -/
noncomputable def chainGood (U : Finset α) (M : ℕ → α → α → ℝ) (η : ℝ) : ℕ → Finset α
  | 0 => U
  | k + 1 => U.filter (fun u => η ≤ ∑ v ∈ chainGood U M η k, M k u v)

omit [DecidableEq α] in
theorem chainGood_subset (U : Finset α) (M : ℕ → α → α → ℝ) (η : ℝ) :
    ∀ k, chainGood U M η k ⊆ U
  | 0 => subset_refl _
  | _ + 1 => filter_subset _ _

omit [DecidableEq α] in
theorem chainWeight_nonneg (U : Finset α) (M : ℕ → α → α → ℝ)
    (hM : ∀ k u v, 0 ≤ M k u v) : ∀ k u, 0 ≤ chainWeight U M k u
  | 0, _ => by simp [chainWeight]
  | k + 1, u => by
    simp only [chainWeight]
    exact sum_nonneg fun v _ => mul_nonneg (hM k u v) (chainWeight_nonneg U M hM k v)

/-- On the good set of level `k`, chains of length `k` have weight at least `η^k`. -/
theorem pow_le_chainWeight (U : Finset α) (M : ℕ → α → α → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ k u v, 0 ≤ M k u v) :
    ∀ k, ∀ u ∈ chainGood U M η k, η ^ k ≤ chainWeight U M k u
  | 0, u, _ => by simp [chainWeight]
  | k + 1, u, hu => by
    simp only [chainGood, mem_filter] at hu
    obtain ⟨_, hsum⟩ := hu
    simp only [chainWeight]
    have hsub := chainGood_subset U M η k
    calc
      η ^ (k + 1) = η ^ k * η := pow_succ η k
      _ ≤ η ^ k * ∑ v ∈ chainGood U M η k, M k u v :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hη k)
      _ = ∑ v ∈ chainGood U M η k, M k u v * η ^ k := by
        rw [mul_sum]; exact sum_congr rfl fun v _ => mul_comm _ _
      _ ≤ ∑ v ∈ chainGood U M η k, M k u v * chainWeight U M k v :=
        sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
          (pow_le_chainWeight U M hη hM k v hv) (hM k u v)
      _ ≤ ∑ v ∈ U, M k u v * chainWeight U M k v :=
        sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
          mul_nonneg (hM k u v) (chainWeight_nonneg U M hM k v)

/-- One backward step loses at most `(η/κ)|U|` rows, by spread on the rejected good rows. -/
theorem card_sdiff_chainGood_succ_le (U : Finset α) (M : ℕ → α → α → ℝ) {η κ : ℝ}
    (hη : 0 ≤ η) (hκ : 0 < κ) (hM : ∀ k u v, 0 ≤ M k u v) (k : ℕ)
    (hspread : ∀ R ⊆ U, κ * (R.card : ℝ) ^ 2 ≤
      U.card * ∑ u ∈ R, ∑ v ∈ R, M k u v) :
    ((U \ chainGood U M η (k + 1)).card : ℝ) ≤
      (U \ chainGood U M η k).card + η * U.card / κ := by
  classical
  set G := chainGood U M η k with hG
  set R := (U \ chainGood U M η (k + 1)) ∩ G with hR
  have hGU : G ⊆ U := chainGood_subset U M η k
  have hRU : R ⊆ U := fun x hx => (mem_sdiff.mp (mem_inter.mp hx).1).1
  -- rows of `R` send weight `< η` into `G`
  have hlow : ∀ u ∈ R, ∑ v ∈ G, M k u v < η := by
    intro u hu
    obtain ⟨hu1, _⟩ := mem_inter.mp hu
    obtain ⟨huU, hnot⟩ := mem_sdiff.mp hu1
    simp only [chainGood, mem_filter, not_and, not_le] at hnot
    exact hnot huU
  have hRG : R ⊆ G := fun x hx => (mem_inter.mp hx).2
  have hinduced : ∑ u ∈ R, ∑ v ∈ R, M k u v ≤ η * R.card := by
    calc
      ∑ u ∈ R, ∑ v ∈ R, M k u v ≤ ∑ u ∈ R, ∑ v ∈ G, M k u v :=
        sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hRG fun v _ _ => hM k u v
      _ ≤ ∑ _u ∈ R, η := sum_le_sum fun u hu => (hlow u hu).le
      _ = η * R.card := by rw [sum_const, nsmul_eq_mul]; ring
  have hsp := hspread R hRU
  have hRcard : (R.card : ℝ) ≤ η * U.card / κ := by
    rcases (Nat.cast_nonneg R.card : (0 : ℝ) ≤ R.card).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact div_nonneg (mul_nonneg hη (Nat.cast_nonneg _)) hκ.le
    · have h1 : κ * (R.card : ℝ) ^ 2 ≤ U.card * (η * R.card) :=
        hsp.trans (mul_le_mul_of_nonneg_left hinduced (Nat.cast_nonneg _))
      rw [le_div_iff₀ hκ]
      nlinarith
  -- `U \ G_{k+1} ⊆ (U \ G_k) ∪ R`
  have hcover : U \ chainGood U M η (k + 1) ⊆ (U \ G) ∪ R := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxG⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hxG⟩)
  calc
    ((U \ chainGood U M η (k + 1)).card : ℝ) ≤ ((U \ G) ∪ R).card := by
      exact_mod_cast card_le_card hcover
    _ ≤ ((U \ G).card : ℝ) + R.card := by exact_mod_cast card_union_le _ _
    _ ≤ (U \ G).card + η * U.card / κ := by linarith

/-- After `k` backward steps at most `k * (η/κ)|U|` rows have been rejected. -/
theorem card_sdiff_chainGood_le (U : Finset α) (M : ℕ → α → α → ℝ) {η κ : ℝ}
    (hη : 0 ≤ η) (hκ : 0 < κ) (hM : ∀ k u v, 0 ≤ M k u v)
    (hspread : ∀ k, ∀ R ⊆ U, κ * (R.card : ℝ) ^ 2 ≤
      U.card * ∑ u ∈ R, ∑ v ∈ R, M k u v) :
    ∀ k, ((U \ chainGood U M η k).card : ℝ) ≤ k * (η * U.card / κ)
  | 0 => by simp [chainGood]
  | k + 1 => by
    have h1 := card_sdiff_chainGood_succ_le U M hη hκ hM k (hspread k)
    have h2 := card_sdiff_chainGood_le U M hη hκ hM hspread k
    push_cast
    linarith

/-- **Chain lemma.** Under the spread hypothesis for `M 0, …, M (m-1)` with constant
`κ > 0`, the total weight of chains of length `m` is at least
`(|U| / 2) * (κ / (2m))^m`. -/
theorem chain_sum_lower (U : Finset α) (M : ℕ → α → α → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hM : ∀ k u v, 0 ≤ M k u v) (m : ℕ) (hm : 0 < m)
    (hspread : ∀ k, ∀ R ⊆ U, κ * (R.card : ℝ) ^ 2 ≤
      U.card * ∑ u ∈ R, ∑ v ∈ R, M k u v) :
    (U.card : ℝ) / 2 * (κ / (2 * m)) ^ m ≤ ∑ u ∈ U, chainWeight U M m u := by
  classical
  set η := κ / (2 * m) with hη
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hη0 : 0 ≤ η := div_nonneg hκ.le (by positivity)
  have hbad := card_sdiff_chainGood_le U M hη0 hκ hM hspread m
  have hbad' : ((U \ chainGood U M η m).card : ℝ) ≤ U.card / 2 := by
    have : (m : ℝ) * (η * U.card / κ) = U.card / 2 := by
      rw [hη]; field_simp
    linarith
  have hsplit : ((U \ chainGood U M η m).card : ℝ) + (chainGood U M η m).card = U.card := by
    have := card_sdiff_add_card_inter U (chainGood U M η m)
    rw [inter_eq_right.mpr (chainGood_subset U M η m)] at this
    exact_mod_cast this
  have hgood : (U.card : ℝ) / 2 ≤ (chainGood U M η m).card := by linarith
  calc
    (U.card : ℝ) / 2 * η ^ m ≤ (chainGood U M η m).card * η ^ m :=
      mul_le_mul_of_nonneg_right hgood (pow_nonneg hη0 m)
    _ = ∑ _u ∈ chainGood U M η m, η ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ chainGood U M η m, chainWeight U M m u :=
      sum_le_sum fun u hu => pow_le_chainWeight U M hη0 hM m u hu
    _ ≤ ∑ u ∈ U, chainWeight U M m u :=
      sum_le_sum_of_subset_of_nonneg (chainGood_subset U M η m) fun u _ _ =>
        chainWeight_nonneg U M hM m u

/-! ## The chain lemma for a common relation with rich rows -/

namespace ChainApp

open Finset

/-- Integer bin of the sheared projection with slope `μ`. -/
noncomputable def proj (δ μ : ℝ) (p : ℤ × ℝ) : ℤ := p.1 + ⌊μ * p.2 / δ⌋

/-- Collision weight between rows `u` and `v` at slope `μ`, counted along the relation. -/
noncomputable def collW (G : Finset (ℤ × ℝ)) (Y : Finset ℝ) (δ μ : ℝ) (u v : ℤ) : ℝ :=
  (((Y ×ˢ Y).filter (fun q => (u, q.1) ∈ G ∧ (v, q.2) ∈ G ∧
    proj δ μ (u, q.1) = proj δ μ (v, q.2))).card : ℝ)

theorem collW_nonneg (G : Finset (ℤ × ℝ)) (Y : Finset ℝ) (δ μ : ℝ) (u v : ℤ) :
    0 ≤ collW G Y δ μ u v := Nat.cast_nonneg _

/-- The collision weight induced on a set of rows `R` is the number of colliding ordered
pairs of edges of the relation restricted to `R`. -/
theorem sum_collW_eq (G : Finset (ℤ × ℝ)) (Y : Finset ℝ) (δ μ : ℝ) (R : Finset ℤ)
    (hGY : ∀ p ∈ G, p.2 ∈ Y) :
    ∑ u ∈ R, ∑ v ∈ R, collW G Y δ μ u v =
      ((((G.filter (fun p => p.1 ∈ R)).product (G.filter (fun p => p.1 ∈ R))).filter
        (fun pq => proj δ μ pq.1 = proj δ μ pq.2)).card : ℝ) := by
  classical
  set GR := G.filter (fun p => p.1 ∈ R) with hGR
  set P := (GR.product GR).filter (fun pq => proj δ μ pq.1 = proj δ μ pq.2) with hP
  have hfib : P.card = ∑ uv ∈ R ×ˢ R, (P.filter (fun pq => (pq.1.1, pq.2.1) = uv)).card := by
    apply card_eq_sum_card_fiberwise
    intro pq hpq
    rw [hP, Finset.product_eq_sprod] at hpq
    obtain ⟨h1, _⟩ := mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := mem_product.mp h1
    exact mem_product.mpr ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  have hfiber : ∀ uv ∈ R ×ˢ R, (P.filter (fun pq => (pq.1.1, pq.2.1) = uv)).card =
      ((Y ×ˢ Y).filter (fun q => (uv.1, q.1) ∈ G ∧ (uv.2, q.2) ∈ G ∧
        proj δ μ (uv.1, q.1) = proj δ μ (uv.2, q.2))).card := by
    intro uv huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    apply card_bij (fun pq _ => (pq.1.2, pq.2.2))
    · intro pq hpq
      rw [mem_filter, hP, mem_filter, Finset.product_eq_sprod, mem_product] at hpq
      obtain ⟨⟨⟨hp, hq⟩, hproj⟩, heq⟩ := hpq
      have h1 : pq.1.1 = uv.1 := (Prod.mk.inj heq).1
      have h2 : pq.2.1 = uv.2 := (Prod.mk.inj heq).2
      have hpG := (mem_filter.mp hp).1
      have hqG := (mem_filter.mp hq).1
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hGY _ hpG, hGY _ hqG⟩, ?_, ?_, ?_⟩
      · rw [← h1]; exact hpG
      · rw [← h2]; exact hqG
      · rw [← h1, ← h2]; exact hproj
    · intro pq hpq pq' hpq' h
      rw [mem_filter] at hpq hpq'
      have e1 : pq.1.1 = pq'.1.1 := (Prod.mk.inj hpq.2).1.trans (Prod.mk.inj hpq'.2).1.symm
      have e2 : pq.2.1 = pq'.2.1 := (Prod.mk.inj hpq.2).2.trans (Prod.mk.inj hpq'.2).2.symm
      have e3 : pq.1.2 = pq'.1.2 := (Prod.mk.inj h).1
      have e4 : pq.2.2 = pq'.2.2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.ext e1 e3) (Prod.ext e2 e4)
    · intro q hq
      obtain ⟨_, hqG1, hqG2, hqp⟩ := mem_filter.mp hq
      refine ⟨((uv.1, q.1), (uv.2, q.2)), ?_, rfl⟩
      rw [mem_filter, hP, mem_filter, Finset.product_eq_sprod, mem_product]
      exact ⟨⟨⟨mem_filter.mpr ⟨hqG1, hu⟩, mem_filter.mpr ⟨hqG2, hv⟩⟩, hqp⟩, rfl⟩
  have hnat : ∑ u ∈ R, ∑ v ∈ R, ((Y ×ˢ Y).filter (fun q => (u, q.1) ∈ G ∧ (v, q.2) ∈ G ∧
      proj δ μ (u, q.1) = proj δ μ (v, q.2))).card = P.card := by
    rw [hfib, sum_product]
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    exact (hfiber (u, v) (mem_product.mpr ⟨hu, hv⟩)).symm
  unfold collW
  exact_mod_cast hnat

/-- **Spread from rich rows.** If every row of `U` carries at least `τ |Y|` edges and the
relation has at most `K |U|` bins at slope `μ`, then every row set `R ⊆ U` carries induced
collision weight at least `(τ^2 |Y|^2 / K) |R|^2 / |U|`. -/
theorem spread_of_rich (G : Finset (ℤ × ℝ)) (U : Finset ℤ) (Y : Finset ℝ) (δ μ τ K : ℝ)
    (hK : 0 < K) (hτ : 0 ≤ τ) (hGY : ∀ p ∈ G, p.2 ∈ Y)
    (hrich : ∀ u ∈ U, τ * Y.card ≤ ((G.filter (fun p => p.1 = u)).card : ℝ))
    (hbins : ((G.image (proj δ μ)).card : ℝ) ≤ K * U.card) :
    ∀ R ⊆ U, (τ ^ 2 * (Y.card : ℝ) ^ 2 / K) * (R.card : ℝ) ^ 2 ≤
      U.card * ∑ u ∈ R, ∑ v ∈ R, collW G Y δ μ u v := by
  classical
  intro R hRU
  set GR := G.filter (fun p => p.1 ∈ R) with hGR
  rw [sum_collW_eq G Y δ μ R hGY]
  have hCS := card_sq_le_image_mul_equal_pairs GR (proj δ μ)
  -- `|GR| ≥ τ |R| |Y|`
  have hGRcard : τ * Y.card * R.card ≤ (GR.card : ℝ) := by
    have hsplit : GR.card = ∑ u ∈ R, (G.filter (fun p => p.1 = u)).card := by
      rw [card_eq_sum_card_fiberwise (s := GR) (f := Prod.fst) (t := R)
        (fun p hp => (mem_filter.mp hp).2)]
      apply sum_congr rfl
      intro u hu
      congr 1
      ext p
      simp only [hGR, mem_filter]
      constructor
      · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, h⟩
      · rintro ⟨hp, h⟩; exact ⟨⟨hp, h ▸ hu⟩, h⟩
    rw [hsplit, Nat.cast_sum]
    calc
      τ * Y.card * R.card = ∑ _u ∈ R, τ * (Y.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun u hu => hrich u (hRU hu)
  have himg : ((GR.image (proj δ μ)).card : ℝ) ≤ K * U.card :=
    le_trans (by exact_mod_cast card_le_card (image_subset_image (filter_subset _ _))) hbins
  have hcoll0 : (0 : ℝ) ≤ (((GR.product GR).filter
      (fun pq => proj δ μ pq.1 = proj δ μ pq.2)).card : ℝ) := Nat.cast_nonneg _
  set E := (((GR.product GR).filter
      (fun pq => proj δ μ pq.1 = proj δ μ pq.2)).card : ℝ) with hE
  have hsq : (τ * Y.card * R.card) ^ 2 ≤ (GR.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hGRcard 2
  have hmain : (τ * Y.card * R.card) ^ 2 ≤ K * U.card * E :=
    hsq.trans (hCS.trans (mul_le_mul_of_nonneg_right himg hcoll0))
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  nlinarith [hmain]

/-- Rounded dilate of a column value. -/
noncomputable def rd (δ μ y : ℝ) : ℤ := ⌊μ * y / δ⌋

/-- The finite set of differences of rounded dilates. -/
noncomputable def diffSet (Y : Finset ℝ) (δ μ : ℝ) : Finset ℤ :=
  (Y ×ˢ Y).image (fun q => rd δ μ q.2 - rd δ μ q.1)

/-- Autocorrelation of the rounded dilate `y ↦ ⌊μ y / δ⌋` of `Y`. -/
noncomputable def autoc (Y : Finset ℝ) (δ μ : ℝ) (d : ℤ) : ℝ :=
  (((Y ×ˢ Y).filter (fun q => rd δ μ q.2 - rd δ μ q.1 = d)).card : ℝ)

/-- Convolution powers of the autocorrelations: `convPow k` is the autocorrelation of the
sum `∑_{j<k} ⌊μ_j Y_j / δ⌋` of independent rounded dilates (in counting normalization). -/
noncomputable def convPow (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) : ℕ → ℤ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | k + 1, d => ∑ e ∈ diffSet Y δ (μ k), autoc Y δ (μ k) e * convPow Y δ μ k (d - e)

theorem autoc_nonneg (Y : Finset ℝ) (δ μ : ℝ) (d : ℤ) : 0 ≤ autoc Y δ μ d := Nat.cast_nonneg _

theorem convPow_nonneg (Y : Finset ℝ) (δ : ℝ) (μ : ℕ → ℝ) :
    ∀ k d, 0 ≤ convPow Y δ μ k d
  | 0, d => by unfold convPow; split_ifs <;> norm_num
  | k + 1, d => by
    unfold convPow
    exact sum_nonneg fun e _ => mul_nonneg (autoc_nonneg _ _ _ _) (convPow_nonneg Y δ μ k _)

/-- Collisions along the relation are dominated by the autocorrelation. -/
theorem collW_le_autoc (G : Finset (ℤ × ℝ)) (Y : Finset ℝ) (δ μ : ℝ) (u v : ℤ) :
    collW G Y δ μ u v ≤ autoc Y δ μ (u - v) := by
  unfold collW autoc
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hqY, _, _, hproj⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hqY, ?_⟩
  simp only [proj, rd] at hproj ⊢
  omega

theorem autoc_eq_zero_of_not_mem (Y : Finset ℝ) (δ μ : ℝ) (d : ℤ)
    (hd : d ∉ diffSet Y δ μ) : autoc Y δ μ d = 0 := by
  unfold autoc
  norm_cast
  rw [card_eq_zero, filter_eq_empty_iff]
  intro q hq heq
  exact hd (mem_image.mpr ⟨q, hq, heq⟩)

/-- Weighted chains through the rows of `U` are dominated by the joint collision count,
written with convolution powers of the autocorrelations. -/
theorem chainWeight_le_convPow (G : Finset (ℤ × ℝ)) (U : Finset ℤ) (Y : Finset ℝ) (δ : ℝ)
    (μ : ℕ → ℝ) :
    ∀ k, ∀ u ∈ U, chainWeight U (fun j => collW G Y δ (μ j)) k u ≤
      ∑ w ∈ U, convPow Y δ μ k (u - w)
  | 0, u, hu => by
    simp only [chainWeight, convPow]
    calc (1 : ℝ) = if u - u = 0 then 1 else 0 := by simp
      _ ≤ ∑ w ∈ U, (if u - w = 0 then (1 : ℝ) else 0) :=
        single_le_sum (f := fun w => if u - w = 0 then (1 : ℝ) else 0)
          (fun w _ => by split_ifs <;> norm_num) hu
  | k + 1, u, hu => by
    simp only [chainWeight]
    calc
      ∑ v ∈ U, collW G Y δ (μ k) u v * chainWeight U (fun j => collW G Y δ (μ j)) k v
          ≤ ∑ v ∈ U, autoc Y δ (μ k) (u - v) * ∑ w ∈ U, convPow Y δ μ k (v - w) := by
            apply sum_le_sum
            intro v hv
            exact mul_le_mul (collW_le_autoc G Y δ (μ k) u v)
              (chainWeight_le_convPow G U Y δ μ k v hv)
              (chainWeight_nonneg U _ (fun j a b => collW_nonneg G Y δ (μ j) a b) k v)
              (autoc_nonneg _ _ _ _)
      _ = ∑ w ∈ U, ∑ v ∈ U, autoc Y δ (μ k) (u - v) * convPow Y δ μ k (v - w) := by
            simp_rw [mul_sum]; exact sum_comm
      _ ≤ ∑ w ∈ U, convPow Y δ μ (k + 1) (u - w) := by
            apply sum_le_sum
            intro w _
            simp only [convPow]
            set S := U.filter (fun v => u - v ∈ diffSet Y δ (μ k)) with hS
            have hinj : Set.InjOn (fun v : ℤ => u - v) (S : Set ℤ) := by
              intro a _ b _ h; simpa using h
            calc
              ∑ v ∈ U, autoc Y δ (μ k) (u - v) * convPow Y δ μ k (v - w)
                  = ∑ v ∈ S, autoc Y δ (μ k) (u - v) * convPow Y δ μ k (v - w) := by
                    rw [hS, sum_filter_of_ne]
                    intro v _ hne
                    by_contra hnot
                    exact hne (by rw [autoc_eq_zero_of_not_mem _ _ _ _ hnot, zero_mul])
              _ = ∑ e ∈ S.image (fun v => u - v),
                    autoc Y δ (μ k) e * convPow Y δ μ k (u - w - e) := by
                    rw [sum_image hinj]
                    apply sum_congr rfl
                    intro v _
                    congr 2
                    ring
              _ ≤ ∑ e ∈ diffSet Y δ (μ k), autoc Y δ (μ k) e * convPow Y δ μ k (u - w - e) := by
                    apply sum_le_sum_of_subset_of_nonneg
                    · intro e he
                      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
                      exact (mem_filter.mp hv).2
                    · intro e _ _
                      exact mul_nonneg (autoc_nonneg _ _ _ _) (convPow_nonneg _ _ _ _ _)

/-- **Joint collisions from a common relation.** Suppose every row of `U` carries at least
`τ |Y|` edges of `G`, and `G` has at most `K |U|` bins at each of the slopes `μ 0, …, μ (m-1)`.
Then the joint collision count of `u + ∑_{j<m} ⌊μ_j y_j / δ⌋` on `U × Y^m`, written as
`∑_{u, w ∈ U} convPow m (u - w)`, is at least `(|U|/2) (τ^2 |Y|^2 / (2 m K))^m`. -/
theorem joint_collision_lower (G : Finset (ℤ × ℝ)) (U : Finset ℤ) (Y : Finset ℝ)
    (δ : ℝ) (μ : ℕ → ℝ) (τ K : ℝ) (m : ℕ) (hm : 0 < m)
    (hK : 0 < K) (hτ : 0 < τ) (hY : Y.Nonempty) (hGY : ∀ p ∈ G, p.2 ∈ Y)
    (hrich : ∀ u ∈ U, τ * Y.card ≤ ((G.filter (fun p => p.1 = u)).card : ℝ))
    (hbins : ∀ j, ((G.image (proj δ (μ j))).card : ℝ) ≤ K * U.card) :
    (U.card : ℝ) / 2 * (τ ^ 2 * (Y.card : ℝ) ^ 2 / K / (2 * m)) ^ m ≤
      ∑ u ∈ U, ∑ w ∈ U, convPow Y δ μ m (u - w) := by
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hκ : 0 < τ ^ 2 * (Y.card : ℝ) ^ 2 / K := by positivity
  have hchain := chain_sum_lower U (fun j => collW G Y δ (μ j)) hκ
    (fun j a b => collW_nonneg G Y δ (μ j) a b) m hm
    (fun j => spread_of_rich G U Y δ (μ j) τ K hK hτ.le hGY hrich (hbins j))
  exact hchain.trans (sum_le_sum fun u hu => chainWeight_le_convPow G U Y δ μ m u hu)

end ChainApp

end Submission.Obl.br3_regular_common_graph_convolution
