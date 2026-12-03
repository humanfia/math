import Submission.Obl.br3_scalar_cap_partition.Root

/-!
Adapted from this LOT tree, obligation o039, session x0144, branch x0144,
commit debd4227cfb5eaa8fc2c1b2e04b6c0fe6c9266f2, file
Submission/Obl/br3_finite_cap_regularization/Regularize.lean.
The source was written in this workspace; only its namespace and imports changed.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_scalar_cap_partition

open Finset

noncomputable section

variable {α : Type*} [DecidableEq α]

theorem pairwise_disjoint_snoc {k : ℕ} (B : Fin k → Finset α) (U : Finset α)
    (hB : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hBU : ∀ j, Disjoint (B j) U) :
    Pairwise (fun i j => Disjoint
      (Fin.snoc (α := fun _ => Finset α) B U i)
      (Fin.snoc (α := fun _ => Finset α) B U j)) := by
  intro i j hij
  refine Fin.lastCases ?_ (fun i => ?_) i hij
  · intro hij
    refine Fin.lastCases ?_ (fun j => ?_) j hij
    · exact fun h => (h rfl).elim
    · intro _
      simpa using (hBU j).symm
  · intro hij
    refine Fin.lastCases ?_ (fun j => ?_) j hij
    · intro _
      simpa using hBU i
    · intro hij
      simpa using hB (fun h => hij (congrArg Fin.castSucc h))

theorem mass_partition [Fintype α] {ι : Type*} [Fintype ι]
    (μ : α → ℝ) (B : ι → Finset α)
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcover : Finset.univ.biUnion B = Finset.univ) :
    (∑ j, mass μ (B j)) = ∑ i, μ i := by
  have hm := Finset.sum_biUnion (f := μ) (s := Finset.univ)
    (t := B) (fun i _ j _ hij => hdisj hij)
  simpa only [hcover, mass] using hm.symm

/-- Turn an indexed partition into a tag, including every zero-mass row. -/
theorem exists_partition_tag [Fintype α] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset α)
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hcover : Finset.univ.biUnion B = Finset.univ) :
    ∃ f : α → ι, ∀ j, Finset.univ.filter (fun i => f i = j) = B j := by
  classical
  have hex : ∀ i, ∃ j, i ∈ B j := by
    intro i
    have : i ∈ Finset.univ.biUnion B := by rw [hcover]; simp
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using this
  let f : α → ι := fun i => Classical.choose (hex i)
  have hf : ∀ i, i ∈ B (f i) := fun i => Classical.choose_spec (hex i)
  refine ⟨f, fun j => ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    exact hf i
  · intro hij
    by_contra h
    exact Finset.disjoint_left.mp (hdisj h) (hf i) hij

theorem normalized_cap_bound (μ : α → ℝ) (R : Finset α → ℝ → Prop)
    {t A : ℝ} (ht : 0 < t) (B : Finset α) (hB : 0 < mass μ B)
    (hg : CapBound μ R t B A) (S : Finset α) (v : ℝ) (hS : R S v) :
    mass μ (S ∩ B) / mass μ B ≤
      Real.exp (t * (A - Real.log (mass μ B) / t - v)) := by
  apply (div_le_iff₀ hB).mpr
  have heq : Real.exp (t * (A - Real.log (mass μ B) / t - v)) * mass μ B =
      Real.exp (t * (A - v)) := by
    calc
      _ = Real.exp (t * (A - Real.log (mass μ B) / t - v)) *
          Real.exp (Real.log (mass μ B)) := by rw [Real.exp_log hB]
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        field_simp [ht.ne']
        ring
  rw [heq]
  exact hg S v hS

/-- A normalized law always satisfies the trivial level `W` cap bound. -/
theorem normalized_trivial_cap (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {t W v : ℝ} (ht : 0 ≤ t) (hWv : v ≤ W)
    (B S : Finset α) (hB : 0 < mass μ B) :
    mass μ (S ∩ B) / mass μ B ≤ Real.exp (t * (W - v)) := by
  have hle : mass μ (S ∩ B) / mass μ B ≤ 1 :=
    (div_le_one hB).mpr (mass_mono μ hμ Finset.inter_subset_right)
  exact hle.trans (Real.one_le_exp_iff.mpr (mul_nonneg ht (sub_nonneg.mpr hWv)))

namespace Sweep

variable (μ : α → ℝ) (R : Finset α → ℝ → Prop) {t a ξ : ℝ} {k : ℕ}
    {T : Finset α} (D : Sweep μ R t a ξ k T)

def allBin : Fin (k + 1) → Finset α := Fin.snoc D.bin D.tail

def levels (W : ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc (fun j => a + ((j : ℕ) + 1) * ξ - Real.log (mass μ (D.bin j)) / t) W

theorem allBin_disjoint : Pairwise (fun i j => Disjoint (D.allBin μ R i) (D.allBin μ R j)) :=
  pairwise_disjoint_snoc D.bin D.tail D.bin_disjoint D.bin_tail

theorem allBin_cover : Finset.univ.biUnion (D.allBin μ R) = T := by
  rw [allBin, biUnion_snoc, Finset.union_comm]
  exact D.bin_cover

theorem allBin_cap (hμ : ∀ i, 0 ≤ μ i) (ht : 0 < t) (W : ℝ)
    (hW : ∀ S v, R S v → v ≤ W) (l : Fin (k + 1))
    (hl : 0 < mass μ (D.allBin μ R l)) (S : Finset α) (v : ℝ) (hS : R S v) :
    mass μ (S ∩ D.allBin μ R l) / mass μ (D.allBin μ R l) ≤
      Real.exp (t * (D.levels μ R W l - v)) := by
  refine Fin.lastCases ?_ (fun j => ?_) l hl
  · intro htail
    simp only [allBin, Fin.snoc_last] at htail
    simpa only [allBin, levels, Fin.snoc_last] using
      normalized_trivial_cap μ hμ ht.le (hW S v hS) D.tail S htail
  · intro hj
    simp only [allBin, Fin.snoc_castSucc] at hj
    simpa only [allBin, levels, Fin.snoc_castSucc] using
      normalized_cap_bound μ R ht (D.bin j) hj (D.bin_bound j) S v hS

theorem average_bound (hμ : ∀ i, 0 ≤ μ i) (ht : 0 < t) (hξ : 0 ≤ ξ)
    (hm : mass μ T = 1) (W : ℝ) :
    (∑ l, mass μ (D.allBin μ R l) * D.levels μ R W l) ≤
      (∑ S ∈ D.fine, mass μ S * (D.weight S + Real.log (mass μ S) / t)) +
        ξ + (k : ℝ) / t + mass μ D.tail * W := by
  classical
  have hdisj : Disjoint D.tail (Finset.univ.biUnion D.bin) :=
    Finset.disjoint_biUnion_right _ _ _ |>.mpr fun j _ => (D.bin_tail j).symm
  have hpart : mass μ D.tail + ∑ j, mass μ (D.bin j) = 1 := by
    have hbi : mass μ (Finset.univ.biUnion D.bin) = ∑ j, mass μ (D.bin j) :=
      Finset.sum_biUnion (fun i _ j _ hij => D.bin_disjoint hij)
    calc
      _ = mass μ D.tail + mass μ (Finset.univ.biUnion D.bin) := by rw [hbi]
      _ = mass μ (D.tail ∪ Finset.univ.biUnion D.bin) := (mass_union μ hdisj).symm
      _ = mass μ T := congrArg (mass μ) D.bin_cover
      _ = 1 := hm
  have hb : (∑ j, mass μ (D.bin j)) ≤ 1 := by
    linarith only [hpart, mass_nonneg μ hμ D.tail]
  have hxi : ξ * (∑ j, mass μ (D.bin j)) ≤ ξ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hξ
  have hterm : ∀ j : Fin k,
      mass μ (D.bin j) * (a + ((j : ℕ) + 1) * ξ - Real.log (mass μ (D.bin j)) / t) ≤
      mass μ (D.bin j) * (a + (j : ℕ) * ξ) + ξ * mass μ (D.bin j) + 1 / t := by
    intro j
    have hx := Real.self_sub_one_le_mul_log (mass_nonneg μ hμ (D.bin j))
    have hn : -(mass μ (D.bin j) * Real.log (mass μ (D.bin j))) ≤ 1 := by
      linarith [mass_nonneg μ hμ (D.bin j)]
    have hd := div_le_div_of_nonneg_right hn ht.le
    calc
      _ = mass μ (D.bin j) * (a + (j : ℕ) * ξ) + ξ * mass μ (D.bin j) +
          -(mass μ (D.bin j) * Real.log (mass μ (D.bin j))) / t := by ring
      _ ≤ _ := add_le_add le_rfl hd
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hbins : (∑ j : Fin k,
      mass μ (D.bin j) * (a + ((j : ℕ) + 1) * ξ - Real.log (mass μ (D.bin j)) / t)) ≤
      (∑ S ∈ D.fine, mass μ S * (D.weight S + Real.log (mass μ S) / t)) +
        ξ + (k : ℝ) / t := by
    calc
      _ ≤ (∑ j : Fin k, mass μ (D.bin j) * (a + (j : ℕ) * ξ)) +
          ξ * (∑ j : Fin k, mass μ (D.bin j)) + (k : ℝ) * (1 / t) := hsum
      _ ≤ _ := by
        simpa only [mul_one_div] using add_le_add (add_le_add D.cost_le hxi)
          (le_refl ((k : ℝ) * (1 / t)))
  rw [Fin.sum_univ_castSucc]
  simp only [allBin, levels, Fin.snoc_castSucc, Fin.snoc_last]
  exact add_le_add hbins le_rfl

end Sweep

theorem exp_neg_le_one_div {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  apply (le_div_iff₀ hx).mpr
  calc
    Real.exp (-x) * x = x * Real.exp (-x) := mul_comm _ _
    _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one x
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

/-- Choose the grid and a logarithmic precision threshold uniformly in the
number of particles and caps. A crude exponential tail estimate suffices. -/
theorem exists_regularization_grid (δ W : ℝ) (hδ : 0 < δ) (hW : 0 ≤ W) (N : ℕ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ k : ℕ, W ≤ -ξ + (k : ℝ) * ξ ∧
      ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
        ξ + ((k : ℝ) + N) / t + (N : ℝ) * W * Real.exp (t * (-ξ)) ≤ δ := by
  let ξ := δ / 4
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (W / ξ + 1)
  have htop : W ≤ -ξ + (k : ℝ) * ξ := by
    have hc : W / ξ * ξ = W := div_mul_cancel₀ _ hξ.ne'
    nlinarith
  let C : ℝ := (k : ℝ) + N + (N : ℝ) * W / ξ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let T : ℝ := 1 + 4 * C / δ
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨ξ, hξ, k, htop, T, hT, ?_⟩
  intro t htt
  have ht : 0 < t := hT.trans_le htt
  have hct : C / t ≤ δ / 4 := by
    have hpre : 4 * C / δ ≤ t := by dsimp [T] at htt; linarith
    have hp : 4 * C ≤ t * δ := (div_le_iff₀ hδ).mp hpre
    exact (div_le_iff₀ ht).mpr (by nlinarith only [hp])
  have htail : (N : ℝ) * W * Real.exp (t * (-ξ)) ≤ ((N : ℝ) * W / ξ) / t := by
    calc
      _ ≤ (N : ℝ) * W * (1 / (t * ξ)) := by
        simpa only [mul_neg] using mul_le_mul_of_nonneg_left
          (exp_neg_le_one_div (mul_pos ht hξ)) (mul_nonneg (by positivity) hW)
      _ = _ := by field_simp
  calc
    _ ≤ ξ + ((k : ℝ) + N) / t + ((N : ℝ) * W / ξ) / t :=
      add_le_add le_rfl htail
    _ = ξ + C / t := by dsimp [C]; ring
    _ ≤ δ := by dsimp [ξ]; linarith only [hct, hδ]

/-- Scalar regularization. The finite tag covers every row; bins of zero
mass are harmless and may be filtered when conditioning a joint law. -/
theorem exists_regular_partition (δ W : ℝ) (hδ : 0 < δ) (hW : 0 ≤ W)
    (N : ℕ) (hN : 0 < N) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ n : ℕ, ∀ (μ : Fin n → ℝ) (R : Finset (Fin n) → ℝ → Prop) (h : ℝ),
      (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      (∀ S v, R S v → 0 ≤ v ∧ v ≤ W) →
      (∀ S T v, T ⊆ S → R S v → R T v) →
      (∃ d : Fin N → Finset (Fin n), (∀ j, R (d j) 0) ∧ ∀ i, ∃ j, i ∈ d j) →
      (∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (v : Fin k → ℝ),
        (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) →
        (∀ j, R (Finset.univ.filter (fun i => 0 < q i j)) (v j)) →
        (∑ i, ∑ j, q i j * (v j -
          Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h) →
      ∃ k : ℕ, ∃ (f : Fin n → Fin k) (H : Fin k → ℝ),
        (∀ l S v, R S v →
          0 < mass μ (Finset.univ.filter (fun i => f i = l)) →
          mass μ (S ∩ Finset.univ.filter (fun i => f i = l)) /
            mass μ (Finset.univ.filter (fun i => f i = l)) ≤ e ^ (v - H l)) ∧
        (∑ l, mass μ (Finset.univ.filter (fun i => f i = l)) * H l) ≤ h + δ := by
  classical
  obtain ⟨ξ, hξ, k, htop, T, hT, herr⟩ := exists_regularization_grid δ W hδ hW N
  refine ⟨Real.exp (-T), Real.exp_pos _, ?_⟩
  intro e he he₀ n μ R h hμ hsum hweight hdown hcover hroot
  let t := Real.log (1 / e)
  have hlog : Real.log e = -t := by simp [t, one_div, Real.log_inv]
  have hTt : T < t := by
    have hh := Real.log_lt_log he (lt_of_lt_of_le he₀ (min_le_left _ _))
    rw [Real.log_exp, hlog] at hh
    linarith
  have ht : 0 < t := hT.trans hTt
  have hpow : ∀ x y : ℝ, e ^ (x - y) = Real.exp (t * (y - x)) := by
    intro x y
    rw [Real.rpow_def_of_pos he, hlog]
    congr 1
    ring
  have hstart : CapBound μ R t Finset.univ (-ξ + (k : ℝ) * ξ) := by
    intro S v hS
    calc
      mass μ (S ∩ Finset.univ) ≤ mass μ Finset.univ :=
        mass_mono μ hμ (Finset.subset_univ _)
      _ = 1 := hsum
      _ ≤ _ := Real.one_le_exp_iff.mpr
        (mul_nonneg ht.le (sub_nonneg.mpr ((hweight S v hS).2.trans htop)))
  obtain ⟨D⟩ := exists_sweep μ hμ R hdown ht (-ξ) ξ k Finset.univ hstart
  obtain ⟨d, hd, hdcover⟩ := hcover
  have hcost := sweep_root_cost μ hμ R hdown ht h (-ξ) ξ hroot d hd hdcover D
  have htail := mass_le_zero_cover μ hμ R t (-ξ) D.tail D.tail_bound d hd hdcover
  have havg : (∑ l, mass μ (D.allBin μ R l) * D.levels μ R W l) ≤ h + δ := by
    calc
      _ ≤ (∑ S ∈ D.fine, mass μ S * (D.weight S + Real.log (mass μ S) / t)) +
          ξ + (k : ℝ) / t + mass μ D.tail * W :=
        D.average_bound μ R hμ ht hξ.le hsum W
      _ ≤ (h + (N : ℝ) / t) + ξ + (k : ℝ) / t +
          ((N : ℝ) * Real.exp (t * (-ξ))) * W :=
        add_le_add (add_le_add (add_le_add hcost le_rfl) le_rfl)
          (mul_le_mul_of_nonneg_right htail hW)
      _ = h + (ξ + ((k : ℝ) + N) / t + (N : ℝ) * W * Real.exp (t * (-ξ))) := by ring
      _ ≤ h + δ := add_le_add le_rfl (herr t hTt.le)
  obtain ⟨f, hf⟩ := exists_partition_tag (D.allBin μ R) (D.allBin_disjoint μ R) (D.allBin_cover μ R)
  refine ⟨k + 1, f, D.levels μ R W, ?_, ?_⟩
  · intro l S v hS hl
    rw [hf l] at hl ⊢
    rw [hpow]
    exact D.allBin_cap μ R hμ ht W (fun S v hS => (hweight S v hS).2) l hl S v hS
  · simpa only [hf] using havg

end

end Submission.Obl.br3_scalar_cap_partition
