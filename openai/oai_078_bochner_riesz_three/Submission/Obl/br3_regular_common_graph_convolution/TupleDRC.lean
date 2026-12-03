/- Adapted from session x0430, o119 branch x0430 (b52190a),
Submission/Obl/br3_abc_regular_multiscale/TupleDRC.lean, within this LOT tree. -/
import Mathlib

/-!
# Dependent random choice for tuples

Let `H c ⊆ Ω` be sets of density at least `θ`, indexed by a finite `C`. Fix `r` and `t`.
Keep the labels whose sets contain `t` random points of `Ω`, then delete one label from
each remaining `r`-tuple whose common intersection has density below `τ`. Then:

* at least `θ^t |C| - |C|^r τ^t` labels survive;
* every `r`-tuple of survivors has common intersection of density at least `τ`.

In the ABC reduction the labels are slopes and `H c` is a bad dense relation. A bounded
number of partners at prescribed scales can then share one dense relation. This is what
the chain lemma needs.
-/

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]

/-- Common intersection of the sets attached to an `r`-tuple of labels. -/
def tupleInter (H : ι → Finset Ω) {r : ℕ} (c : Fin r → ι) : Finset Ω :=
  univ.filter (fun ω => ∀ i, ω ∈ H (c i))

/-- Labels whose set contains every point of `ω`. -/
def keepSet (C : Finset ι) (H : ι → Finset Ω) {t : ℕ} (ω : Fin t → Ω) : Finset ι :=
  C.filter (fun c => ∀ j, ω j ∈ H c)

/-- Bad tuples of kept labels: common intersection below `τ |Ω|`. -/
noncomputable def badTuples (C : Finset ι) (H : ι → Finset Ω) (τ : ℝ) (r : ℕ) {t : ℕ}
    (ω : Fin t → Ω) : Finset (Fin r → ι) :=
  (Fintype.piFinset (fun _ : Fin r => keepSet C H ω)).filter
    (fun c => ((tupleInter H c).card : ℝ) < τ * Fintype.card Ω)

/-- Counting the random points: `∑_ω |keep(ω)| = ∑_c |H c|^t`. -/
theorem sum_keepSet_card (C : Finset ι) (H : ι → Finset Ω) (t : ℕ) :
    ∑ ω : Fin t → Ω, ((keepSet C H ω).card : ℝ) = ∑ c ∈ C, ((H c).card : ℝ) ^ t := by
  classical
  simp only [keepSet, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  have : (univ.filter (fun ω : Fin t → Ω => ∀ j, ω j ∈ H c)) =
      Fintype.piFinset (fun _ : Fin t => H c) := by
    ext ω; simp [Fintype.mem_piFinset]
  rw [← sum_filter, sum_const, this, Fintype.card_piFinset]
  simp

/-- Counting bad tuples: a fixed tuple is bad and kept for at most `(τ |Ω|)^t` choices
of the random points. -/
theorem sum_badTuples_card_le (C : Finset ι) (H : ι → Finset Ω) (τ : ℝ) (hτ : 0 ≤ τ)
    (r t : ℕ) :
    ∑ ω : Fin t → Ω, ((badTuples C H τ r ω).card : ℝ) ≤
      (C.card : ℝ) ^ r * (τ * Fintype.card Ω) ^ t := by
  classical
  -- swap the sums: count, for each tuple of labels in `C`, the points `ω` for which it is bad
  have hswap : ∑ ω : Fin t → Ω, ((badTuples C H τ r ω).card : ℝ) =
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => C),
        (((univ : Finset (Fin t → Ω)).filter (fun ω => c ∈ badTuples C H τ r ω)).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    congr 1
    congr 1
    ext c
    simp only [badTuples, mem_filter, Fintype.mem_piFinset, keepSet]
    constructor
    · intro h; exact ⟨fun i => (h.1 i).1, h⟩
    · intro h; exact h.2
  rw [hswap]
  calc
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => C),
        (((univ : Finset (Fin t → Ω)).filter (fun ω => c ∈ badTuples C H τ r ω)).card : ℝ)
        ≤ ∑ _c ∈ Fintype.piFinset (fun _ : Fin r => C), (τ * Fintype.card Ω) ^ t := by
          apply sum_le_sum
          intro c _
          by_cases hbad : ((tupleInter H c).card : ℝ) < τ * Fintype.card Ω
          · -- every such `ω` takes values in the common intersection
            have hsub : (univ : Finset (Fin t → Ω)).filter (fun ω => c ∈ badTuples C H τ r ω) ⊆
                Fintype.piFinset (fun _ : Fin t => tupleInter H c) := by
              intro ω hω
              simp only [mem_filter, mem_univ, true_and, badTuples, Fintype.mem_piFinset,
                keepSet] at hω
              simp only [Fintype.mem_piFinset, tupleInter, mem_filter, mem_univ, true_and]
              intro j i
              exact (hω.1 i).2 j
            calc
              ((((univ : Finset (Fin t → Ω)).filter
                  (fun ω => c ∈ badTuples C H τ r ω)).card : ℝ))
                  ≤ (Fintype.piFinset (fun _ : Fin t => tupleInter H c)).card := by
                    exact_mod_cast card_le_card hsub
              _ = ((tupleInter H c).card : ℝ) ^ t := by
                    rw [Fintype.card_piFinset]; simp
              _ ≤ (τ * Fintype.card Ω) ^ t :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hbad.le t
          · have : (univ : Finset (Fin t → Ω)).filter (fun ω => c ∈ badTuples C H τ r ω) = ∅ := by
              apply filter_eq_empty_iff.mpr
              intro ω _ hω
              exact hbad (mem_filter.mp hω).2
            rw [this, card_empty, Nat.cast_zero]
            positivity
    _ = (C.card : ℝ) ^ r * (τ * Fintype.card Ω) ^ t := by
          rw [sum_const, nsmul_eq_mul, Fintype.card_piFinset]; simp

/-- **Tuple dependent random choice.** Let `Ω` be nonempty, `0 ≤ θ` and suppose every `H c`
has at least `θ |Ω|` points. Then some `C' ⊆ C` has at least `θ^t |C| - |C|^r τ^t` elements,
and every `r`-tuple from `C'` (with `r ≥ 1`) has common intersection of at least `τ |Ω|`
points. -/
theorem tuple_drc [Nonempty Ω] (C : Finset ι) (H : ι → Finset Ω) (θ τ : ℝ) (hθ : 0 ≤ θ)
    (hτ : 0 ≤ τ) (r t : ℕ) (hr : 0 < r)
    (hdense : ∀ c ∈ C, θ * Fintype.card Ω ≤ ((H c).card : ℝ)) :
    ∃ C' ⊆ C, θ ^ t * C.card - (C.card : ℝ) ^ r * τ ^ t ≤ C'.card ∧
      ∀ c : Fin r → ι, (∀ i, c i ∈ C') → τ * Fintype.card Ω ≤ ((tupleInter H c).card : ℝ) := by
  classical
  set n : ℝ := (Fintype.card Ω : ℝ) with hn
  have hpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hkeep := sum_keepSet_card C H t
  have hbad := sum_badTuples_card_le C H τ hτ r t
  have hpow : (C.card : ℝ) * (θ * n) ^ t ≤ ∑ c ∈ C, ((H c).card : ℝ) ^ t := by
    calc (C.card : ℝ) * (θ * n) ^ t = ∑ _c ∈ C, (θ * n) ^ t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ C, ((H c).card : ℝ) ^ t :=
          sum_le_sum fun c hc => pow_le_pow_left₀ (by positivity) (hdense c hc) t
  have hcount : ((Fintype.card (Fin t → Ω) : ℕ) : ℝ) = n ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  -- some choice of points beats the average of `|keep| - |bad|`
  have hexists : ∃ ω : Fin t → Ω, θ ^ t * C.card - (C.card : ℝ) ^ r * τ ^ t ≤
      ((keepSet C H ω).card : ℝ) - (badTuples C H τ r ω).card := by
    by_contra hall
    push Not at hall
    have hsum : ∑ _ω : Fin t → Ω, ((keepSet C H _ω).card - (badTuples C H τ r _ω).card : ℝ) <
        ∑ _ω : Fin t → Ω, (θ ^ t * C.card - (C.card : ℝ) ^ r * τ ^ t) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro ω _; exact hall ω
    rw [sum_sub_distrib, hkeep, sum_const, card_univ, nsmul_eq_mul, hcount] at hsum
    have e1 : (C.card : ℝ) * (θ * n) ^ t = n ^ t * (θ ^ t * C.card) := by rw [mul_pow]; ring
    have e2 : (C.card : ℝ) ^ r * (τ * n) ^ t = n ^ t * ((C.card : ℝ) ^ r * τ ^ t) := by
      rw [mul_pow]; ring
    have hnt : 0 < n ^ t := pow_pos hpos t
    nlinarith [hpow, hbad]
  obtain ⟨ω, hω⟩ := hexists
  -- delete the first label of every bad tuple
  set K := keepSet C H ω with hK
  set Bd := badTuples C H τ r ω with hBd
  let first : (Fin r → ι) → ι := fun c => c ⟨0, hr⟩
  refine ⟨K \ Bd.image first, fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).1, ?_, ?_⟩
  · have hle : K.card ≤ (K \ Bd.image first).card + Bd.card := by
      have h1 : K.card ≤ (K \ Bd.image first).card + (Bd.image first).card := by
        have := card_sdiff_add_card_inter K (Bd.image first)
        have h2 : (K ∩ Bd.image first).card ≤ (Bd.image first).card :=
          card_le_card inter_subset_right
        omega
      have h3 : (Bd.image first).card ≤ Bd.card := card_image_le
      omega
    have : (K.card : ℝ) ≤ (K \ Bd.image first).card + Bd.card := by exact_mod_cast hle
    linarith
  · intro c hc
    by_contra hlt
    push Not at hlt
    have hcK : ∀ i, c i ∈ K := fun i => (mem_sdiff.mp (hc i)).1
    have hcBd : c ∈ Bd := by
      rw [hBd, badTuples, mem_filter, Fintype.mem_piFinset]
      exact ⟨hcK, hlt⟩
    exact (mem_sdiff.mp (hc ⟨0, hr⟩)).2 (mem_image.mpr ⟨c, hcBd, rfl⟩)

end Submission.Obl.br3_regular_common_graph_convolution
