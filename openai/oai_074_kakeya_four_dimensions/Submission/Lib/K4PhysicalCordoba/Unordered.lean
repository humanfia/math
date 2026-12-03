/- Adapted from: here:o290
   Original proofs by session x1054, commit 756dc013,
   Submission/Obl/k4_profile_adapted_quadratic_completion/PhysicalCordoba/Unordered.lean.
   Physical strip geometry and weighted second moments; no outside formal code. -/
import Submission.Lib.K4PhysicalCordoba.Bound
import Submission.Lib.K4PhysicalCordoba.Ordering

namespace Submission.Lib.K4PhysicalCordoba

open MeasureTheory Set

private theorem exists_ordered_permutation {n : ℕ} (v : Fin n → ℝ)
    (hinj : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (fun i => v (σ i)) := by
  classical
  let s : Finset ℝ := Finset.univ.image v
  have hs : s.card = n := by
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let e : Fin n ↪o ℝ := s.orderEmbOfFin hs
  have hpre (i : Fin n) : ∃ j : Fin n, v j = e i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨j, hj⟩
  choose σ hσ using hpre
  have hiσ : Function.Injective σ := by
    intro i j hij
    apply e.injective
    rw [← hσ i, ← hσ j, hij]
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective σ ⟨hiσ, Finite.surjective_of_injective hiσ⟩
  refine ⟨perm, ?_⟩
  intro i j hij
  change v (σ i) < v (σ j)
  rw [hσ i, hσ j]
  exact e.strictMono hij

/-- The physical weighted Cordoba estimate needs only pairwise slope
separation. The finite family can arrive in any order. -/
theorem weighted_physical_cordoba_unordered {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a v : Fin n → ℝ) (hsep : ∀ i j, i ≠ j → δ ≤ |v i - v j|)
    (E : Fin n → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hsub : ∀ i, E i ⊆ physicalStrip (a i) (v i) δ) (w : Fin n → ENNReal) :
    (∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2
      ∂((volume : Measure ℝ).prod volume)) ≤
      ENNReal.ofReal (64 * δ * (1 + Real.log n)) * ∑ i, (w i) ^ 2 := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    have hinj : Function.Injective v := by
      intro i j hij
      by_contra hne
      have h := hsep i j hne
      rw [hij, sub_self, abs_zero] at h
      exact (not_le_of_gt hδ) h
    obtain ⟨σ, hσ⟩ := exists_ordered_permutation v hinj
    have hgap (i : Fin n) : δ ≤ v (σ i.succ) - v (σ i.castSucc) := by
      have hne : σ i.succ ≠ σ i.castSucc := by
        intro he
        have hv := congrArg Fin.val (σ.injective he)
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        omega
      have h := hsep (σ i.succ) (σ i.castSucc) hne
      have hv : v (σ i.castSucc) < v (σ i.succ) := by
        apply hσ
        change i.val < i.val + 1
        omega
      rwa [abs_of_pos (sub_pos.mpr hv)] at h
    have hindex := slope_separation_of_consecutive_gaps (fun i => v (σ i)) δ hgap
    have hout := weighted_physical_cordoba hδ (fun i => a (σ i)) (fun i => v (σ i))
      hindex (fun i => E (σ i)) (fun i => hE (σ i)) (fun i => hsub (σ i)) (fun i => w (σ i))
    have hsum (x : ℝ × ℝ) : (∑ i, (E (σ i)).indicator (fun _ => w (σ i)) x) =
        ∑ i, (E i).indicator (fun _ => w i) x :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    have hsq : (∑ i, (w (σ i)) ^ 2) = ∑ i, (w i) ^ 2 :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    simpa only [hsum, hsq] using hout

/-- Pairwise-separated physical strips may be tested under a given
original law with an explicit Lebesgue ceiling. -/
theorem unordered_cordoba_of_dominated {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a v : Fin n → ℝ) (hsep : ∀ i j, i ≠ j → δ ≤ |v i - v j|)
    (E : Fin n → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hsub : ∀ i, E i ⊆ physicalStrip (a i) (v i) δ) (w : Fin n → ENNReal)
    (P : Measure (ℝ × ℝ)) (c : ENNReal)
    (hP : P ≤ c • ((volume : Measure ℝ).prod volume)) :
    (∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2 ∂P) ≤
      c * ENNReal.ofReal (64 * δ * (1 + Real.log n)) * ∑ i, (w i) ^ 2 := by
  calc
    _ ≤ ∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2
        ∂(c • ((volume : Measure ℝ).prod volume)) := lintegral_mono' hP le_rfl
    _ = c * (∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2
        ∂((volume : Measure ℝ).prod volume)) := lintegral_smul_measure _ _
    _ ≤ c * (ENNReal.ofReal (64 * δ * (1 + Real.log n)) * ∑ i, (w i) ^ 2) :=
      mul_le_mul' le_rfl (weighted_physical_cordoba_unordered hδ a v hsep E hE hsub w)
    _ = _ := (mul_assoc _ _ _).symm

/-- The weighted loss from high physical overlap is charged directly to
the original law; no selected-source denominator appears. -/
theorem unordered_physical_overlap_pruning {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a v : Fin n → ℝ) (hsep : ∀ i j, i ≠ j → δ ≤ |v i - v j|)
    (E : Fin n → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hsub : ∀ i, E i ⊆ physicalStrip (a i) (v i) δ) (w : Fin n → ENNReal)
    (P : Measure (ℝ × ℝ)) (c M : ENNReal)
    (hP : P ≤ c • ((volume : Measure ℝ).prod volume)) :
    M * (∑ i, w i * P (E i ∩ {x | M ≤ ∑ j, (E j).indicator (fun _ => w j) x})) ≤
      c * ENNReal.ofReal (64 * δ * (1 + Real.log n)) * ∑ i, (w i) ^ 2 :=
  (weighted_overlap_tail_le_second_moment P E hE w M).trans
    (unordered_cordoba_of_dominated hδ a v hsep E hE hsub w P c hP)

end Submission.Lib.K4PhysicalCordoba
