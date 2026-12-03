import Submission.Obl.br3_affine_block_law_closure_rules.FiniteLaw
import Submission.Lib.BR3FiniteCore.Floor

/-!
The summation argument in `mass_le_product` is adapted from this LOT tree,
o134, session x0484, branch x0484 at 2f33578e, file
Submission/Obl/br3_selected_critical_information_profile/BinProduct.lean,
`colMass_le_of_product`. That file states it was written from the supplied
Section 7 and Mathlib. Here the number of groups is arbitrary, as needed
for tied clocks.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Sum a pointwise tuple-product bound over any family of group windows. -/
theorem mass_le_product {Ω ι S : Type*} [Fintype Ω] [Fintype ι] [DecidableEq S]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (b : Ω → ι → S) {c K : ℝ} (hc : 0 ≤ c)
    (hprod : ∀ t : ι → S, fiberIn p univ b t * c ≤
      K * ∏ i, fiberIn p univ (fun ω => b ω i) (t i))
    (T : ι → Finset S) (E : Finset Ω)
    (hE : ∀ ω ∈ E, 0 < p ω → ∀ i, b ω i ∈ T i) :
    (∑ ω ∈ E, p ω) * c ≤ K * ∏ i, ∑ t ∈ T i, fiberIn p univ (fun ω => b ω i) t := by
  classical
  have h1 : (∑ ω ∈ E, p ω) ≤
      ∑ ω ∈ univ.filter (fun ω => b ω ∈ Fintype.piFinset T), p ω := by
    calc
      _ = ∑ ω ∈ E.filter (fun ω => 0 < p ω), p ω := by
        rw [sum_filter]
        apply sum_congr rfl
        intro ω hω
        split_ifs with h
        · rfl
        · exact le_antisymm (not_lt.mp h) (hp ω)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro ω hω
          obtain ⟨hωE, hωpos⟩ := mem_filter.mp hω
          exact mem_filter.mpr ⟨mem_univ ω, Fintype.mem_piFinset.mpr (hE ω hωE hωpos)⟩
        · intro ω _ _
          exact hp ω
  have h2 : (∑ ω ∈ univ.filter (fun ω => b ω ∈ Fintype.piFinset T), p ω) =
      ∑ t ∈ Fintype.piFinset T, fiberIn p univ b t := by
    unfold fiberIn
    rw [← sum_fiberwise_of_maps_to
      (s := univ.filter (fun ω => b ω ∈ Fintype.piFinset T)) (t := Fintype.piFinset T)
      (g := b) (fun ω hω => (mem_filter.mp hω).2)]
    apply sum_congr rfl
    intro t ht
    rw [filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
  have h3 : (∑ t ∈ Fintype.piFinset T, fiberIn p univ b t) * c ≤
      K * ∑ t ∈ Fintype.piFinset T, ∏ i, fiberIn p univ (fun ω => b ω i) (t i) := by
    rw [sum_mul, mul_sum]
    exact sum_le_sum (fun t _ => hprod t)
  have h4 : (∑ t ∈ Fintype.piFinset T, ∏ i, fiberIn p univ (fun ω => b ω i) (t i)) =
      ∏ i, ∑ t ∈ T i, fiberIn p univ (fun ω => b ω i) t :=
    (prod_univ_sum T (fun i t => fiberIn p univ (fun ω => b ω i) t)).symm
  calc
    _ ≤ (∑ ω ∈ univ.filter (fun ω => b ω ∈ Fintype.piFinset T), p ω) * c :=
      mul_le_mul_of_nonneg_right h1 hc
    _ = (∑ t ∈ Fintype.piFinset T, fiberIn p univ b t) * c := by rw [h2]
    _ ≤ _ := by rw [← h4]; exact h3

/-- Summing fibers over finite observation values gives their inverse-image mass. -/
theorem sum_fiberIn_values {Ω S : Type*} [Fintype Ω] [DecidableEq S]
    (p : Ω → ℝ) (F : Ω → S) (T : Finset S) :
    ∑ t ∈ T, fiberIn p univ F t = ∑ ω ∈ univ.filter (fun ω => F ω ∈ T), p ω := by
  classical
  unfold fiberIn
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => F ω ∈ T)) (t := T)
    (g := F) (fun ω hω => (mem_filter.mp hω).2)]
  apply sum_congr rfl
  intro t ht
  rw [filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ ht, h⟩, fun h => h.2⟩

/-- Coarsening the observations preserves a product bound with the same constant. -/
theorem tuple_product_comp {Ω ι S T : Type*} [Fintype Ω] [Fintype ι]
    [DecidableEq S] [DecidableEq T] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (b : Ω → ι → S) (g : ι → S → T) {c K : ℝ} (hc : 0 ≤ c)
    (hprod : ∀ t : ι → S, fiberIn p univ b t * c ≤
      K * ∏ i, fiberIn p univ (fun ω => b ω i) (t i)) (t : ι → T) :
    fiberIn p univ (fun ω i => g i (b ω i)) t * c ≤
      K * ∏ i, fiberIn p univ (fun ω => g i (b ω i)) (t i) := by
  classical
  let U : ι → Finset S := fun i => (univ.image (fun ω => b ω i)).filter (fun s => g i s = t i)
  let E : Finset Ω := univ.filter (fun ω => ∀ i, g i (b ω i) = t i)
  have h := mass_le_product p hp b hc hprod U E (by
    intro ω hω _ i
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ ω), (mem_filter.mp hω).2 i⟩)
  have hleft : fiberIn p univ (fun ω i => g i (b ω i)) t = ∑ ω ∈ E, p ω := by
    simp only [fiberIn, E, funext_iff]
  have hright (i : ι) : (∑ s ∈ U i, fiberIn p univ (fun ω => b ω i) s) =
      fiberIn p univ (fun ω => g i (b ω i)) (t i) := by
    rw [sum_fiberIn_values]
    unfold fiberIn
    apply sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [mem_filter, mem_univ, true_and, U]
    simp only [mem_filter, mem_image_of_mem _ (mem_univ ω), true_and]
  rw [hleft]
  simpa only [hright] using h

/-- A tuple bound on attained values suffices for every tuple. -/
theorem tuple_bound_of_attained {Ω ι S : Type*} [Fintype Ω] [Fintype ι] [DecidableEq S]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (b : Ω → ι → S) {c K : ℝ} (hK : 0 ≤ K)
    (hprod : ∀ ω, fiberIn p univ b (b ω) * c ≤
      K * ∏ i, fiberIn p univ (fun a => b a i) (b ω i)) :
    ∀ t : ι → S, fiberIn p univ b t * c ≤
      K * ∏ i, fiberIn p univ (fun a => b a i) (t i) := by
  classical
  intro t
  by_cases h : ∃ ω, b ω = t
  · obtain ⟨ω, rfl⟩ := h
    exact hprod ω
  · have hzero : fiberIn p univ b t = 0 := by
      unfold fiberIn
      have hf : univ.filter (fun ω => b ω = t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω hω
        exact h ⟨ω, (mem_filter.mp hω).2⟩
      rw [hf, sum_empty]
    rw [hzero, zero_mul]
    exact mul_nonneg hK (prod_nonneg (fun i _ => fiberIn_nonneg hp _ _ _))

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
  (D : GroupedBlockLaw r A s σ ρ κ)

/-- Masked finest-scale observations, one symbol for each clock group. -/
noncomputable def groupBins (k : Fin D.M) (a : Fin D.N) (i : Fin n) : Fin 4 → ℤ :=
  fun j => if r j = i then ⌊D.o a k j / ρ⌋ else 0

/-- Equality of one masked symbol records exactly the coordinates in that group. -/
theorem groupBins_eq_iff (k : Fin D.M) (a b : Fin D.N) (i : Fin n) :
    D.groupBins k a i = D.groupBins k b i ↔
      ∀ j, r j = i → ⌊D.o a k j / ρ⌋ = ⌊D.o b k j / ρ⌋ := by
  constructor
  · intro h j hj
    simpa only [groupBins, hj, ite_true] using congrFun h j
  · intro h
    funext j
    by_cases hj : r j = i
    · simp only [groupBins, hj, ite_true, h j hj]
    · simp only [groupBins, hj, ite_false]

/-- Taking all groups records all four finest-scale bins. -/
theorem all_groupBins_eq_iff (k : Fin D.M) (a b : Fin D.N) :
    D.groupBins k a = D.groupBins k b ↔
      ∀ j, ⌊D.o a k j / ρ⌋ = ⌊D.o b k j / ρ⌋ := by
  constructor
  · intro h j
    exact (D.groupBins_eq_iff k a b (r j)).mp (congrFun h (r j)) j rfl
  · intro h
    funext i
    exact (D.groupBins_eq_iff k a b i).mpr (fun j _ => h j)

/-- The frozen product assumption is the ordinary product of the masked group symbols. -/
theorem groupBins_product (k : Fin D.M) (hk : 0 < D.ν k) (hρ : 0 < ρ)
    (t : Fin n → Fin 4 → ℤ) :
    fiberIn (fun a => D.π a k) univ (D.groupBins k) t * D.ν k ^ (n - 1) ≤
      ρ ^ (-κ) * ∏ i, fiberIn (fun a => D.π a k) univ (fun a => D.groupBins k a i) (t i) := by
  apply tuple_bound_of_attained (fun a => D.π a k) (fun a => D.nonneg a k)
    (D.groupBins k) (Real.rpow_nonneg hρ.le _)
  intro a
  have h := (D.coordinate k hk).1 (fun j => ⌊D.o a k j / ρ⌋)
  simpa only [fiberIn, D.all_groupBins_eq_iff, D.groupBins_eq_iff] using h

/-- Window bounds can be applied directly to the grouped symbols. -/
theorem mass_le_group_product (k : Fin D.M) (hk : 0 < D.ν k) (hρ : 0 < ρ)
    (T : Fin n → Finset (Fin 4 → ℤ)) (E : Finset (Fin D.N))
    (hE : ∀ a ∈ E, 0 < D.π a k → ∀ i, D.groupBins k a i ∈ T i) :
    (∑ a ∈ E, D.π a k) * D.ν k ^ (n - 1) ≤
      ρ ^ (-κ) * ∏ i, ∑ t ∈ T i,
        fiberIn (fun a => D.π a k) univ (fun a => D.groupBins k a i) t :=
  mass_le_product (fun a => D.π a k) (fun a => D.nonneg a k) (D.groupBins k)
    (pow_nonneg hk.le _) (D.groupBins_product k hk hρ) T E hE

/-- All group values together carry the full label mass. -/
theorem sum_groupBins (k : Fin D.M) (i : Fin n) :
    (∑ t ∈ univ.image (fun a => D.groupBins k a i),
      fiberIn (fun a => D.π a k) univ (fun a => D.groupBins k a i) t) = D.ν k := by
  rw [sum_fiberIn_values]
  have hf : univ.filter (fun a => D.groupBins k a i ∈ univ.image (fun b => D.groupBins k b i)) =
      univ := filter_true_of_mem (fun a _ => mem_image_of_mem _ (mem_univ a))
  rw [hf]
  exact (D.marginal k).symm

/-- Equal finest-scale bins differ by less than the finest precision. -/
theorem close_of_floor_eq (hρ : 0 < ρ) {a b : ℝ} (h : ⌊a / ρ⌋ = ⌊b / ρ⌋) :
    |a - b| < ρ := by
  have h' := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_iff₀ hρ] at h'
  simpa only [one_mul] using h'

/-- Original group-bin mass over bins touching a window is controlled by the
same group cap at a window enlarged by one finest precision. -/
theorem group_window_bin_mass (k : Fin D.M) (hk : 0 < D.ν k) (hρ : 0 < ρ)
    (i : Fin n) (t : Fin 4 → ℝ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    (∑ b ∈ (univ.filter (fun a => ∀ j, r j = i → |D.o a k j - t j| ≤ ℓ)).image
      (fun a => D.groupBins k a i),
      fiberIn (fun a => D.π a k) univ (fun a => D.groupBins k a i) b) ≤
        ρ ^ (-κ) * (ℓ + ρ) ^ A i * D.ν k := by
  rw [sum_fiberIn_values]
  apply le_trans _ (((D.coordinate k hk).2 i (ℓ + ρ) (by linarith)).1 t)
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨b, hb, hbin⟩ := mem_image.mp (mem_filter.mp ha).2
    have hbwin := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ a, fun j hj => by
      have hclose := close_of_floor_eq hρ
        ((D.groupBins_eq_iff k b a i).mp hbin j hj)
      have htri := abs_sub_le (D.o a k j) (D.o b k j) (t j)
      have hba := hbwin j hj
      rw [abs_sub_comm (D.o a k j) (D.o b k j)] at htri
      linarith⟩
  · intro a _ _
    exact D.nonneg a k

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
