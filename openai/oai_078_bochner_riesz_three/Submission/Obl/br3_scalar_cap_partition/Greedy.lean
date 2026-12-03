import Mathlib

/-!
Adapted from this LOT tree, obligation o039, session x0144, branch x0144,
commit debd4227cfb5eaa8fc2c1b2e04b6c0fe6c9266f2, file
Submission/Obl/br3_finite_cap_regularization/Greedy.lean.
The source was written in this workspace; only its namespace and imports changed.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_scalar_cap_partition

open Finset

variable {α : Type*} [DecidableEq α]

/-- The mass of a finite set, without a normalization assumption. -/
def mass (μ : α → ℝ) (S : Finset α) : ℝ := ∑ i ∈ S, μ i

theorem mass_nonneg (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i) (S : Finset α) :
    0 ≤ mass μ S := Finset.sum_nonneg fun i _ => hμ i

theorem mass_mono (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {S T : Finset α} (hST : S ⊆ T) : mass μ S ≤ mass μ T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ => hμ i

theorem mass_union (μ : α → ℝ) {S T : Finset α} (h : Disjoint S T) :
    mass μ (S ∪ T) = mass μ S + mass μ T := Finset.sum_union h

theorem mass_biUnion (μ : α → ℝ) {P : Finset (Finset α)}
    (hP : Set.PairwiseDisjoint (P : Set (Finset α)) (fun S : Finset α => S)) :
    mass μ (P.biUnion id) = ∑ S ∈ P, mass μ S := Finset.sum_biUnion hP

/-- An upper bound for every cap in an unnormalized remaining set. -/
def CapBound (μ : α → ℝ) (R : Finset α → ℝ → Prop) (t : ℝ)
    (T : Finset α) (A : ℝ) : Prop :=
  ∀ S v, R S v → mass μ (S ∩ T) ≤ Real.exp (t * (A - v))

theorem capBound_mono (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (R : Finset α → ℝ → Prop) (t : ℝ) {S T : Finset α} {A : ℝ}
    (hST : S ⊆ T) (hT : CapBound μ R t T A) : CapBound μ R t S A := by
  intro C v hC
  exact (mass_mono μ hμ (Finset.inter_subset_inter_left hST)).trans (hT C v hC)

/-- Saturate one level. Each chosen cap removes all its remaining points, so
the construction terminates by induction on the cardinality of the remainder. -/
theorem saturate (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (R : Finset α → ℝ → Prop)
    (hdown : ∀ S T v, T ⊆ S → R S v → R T v) (t a : ℝ) (T : Finset α) :
    ∃ (U : Finset α) (P : Finset (Finset α)) (w : Finset α → ℝ),
      U ⊆ T ∧ Set.PairwiseDisjoint (P : Set (Finset α)) (fun S : Finset α => S) ∧
      (∀ S ∈ P, S ⊆ T ∧ S.Nonempty ∧ Disjoint S U ∧ R S (w S) ∧
        Real.exp (t * (a - w S)) < mass μ S) ∧
      U ∪ P.biUnion id = T ∧ CapBound μ R t U a := by
  classical
  refine Finset.strongInductionOn T fun T ih => ?_
  by_cases hg : CapBound μ R t T a
  · exact ⟨T, ∅, fun _ => 0, by simp [hg, Set.pairwiseDisjoint_empty]⟩
  · obtain ⟨S, v, hR, hviol⟩ :
        ∃ S v, R S v ∧ Real.exp (t * (a - v)) < mass μ (S ∩ T) := by
      simpa only [CapBound, not_forall, not_le, exists_prop] using hg
    let E := S ∩ T
    have hET : E ⊆ T := Finset.inter_subset_right
    have hEpos : 0 < mass μ E := (Real.exp_pos _).trans hviol
    have hEne : E.Nonempty := by
      by_contra h
      have : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [this, mass] at hEpos
    have hlt : T \ E ⊂ T := Finset.sdiff_ssubset hET hEne
    obtain ⟨U, P, w, hUT, hP, hp, hcover, hgood⟩ := ih (T \ E) hlt
    have hEP : E ∉ P := by
      intro h
      obtain ⟨i, hi⟩ := hEne
      exact (Finset.mem_sdiff.mp ((hp E h).1 hi)).2 hi
    have hdisj : ∀ A ∈ P, Disjoint E A := by
      intro A hA
      exact Finset.disjoint_left.mpr fun i hiE hiA =>
        (Finset.mem_sdiff.mp ((hp A hA).1 hiA)).2 hiE
    refine ⟨U, insert E P, Function.update w E v,
      hUT.trans Finset.sdiff_subset, ?_, ?_, ?_, hgood⟩
    · simpa only [Finset.coe_insert] using hP.insert fun A hA _ => hdisj A hA
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · refine ⟨hET, hEne, ?_, ?_, ?_⟩
        · exact Finset.disjoint_left.mpr fun i hiE hiU =>
            (Finset.mem_sdiff.mp (hUT hiU)).2 hiE
        · simpa using hdown S E v Finset.inter_subset_left hR
        · simpa using hviol
      · have hAE : A ≠ E := fun h => hEP (h ▸ hA)
        simpa [Function.update_of_ne hAE] using
          And.intro ((hp A hA).1.trans Finset.sdiff_subset) (hp A hA).2
    · ext i
      have hc := Finset.ext_iff.mp hcover i
      simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_insert,
        exists_eq_or_imp, Finset.mem_sdiff] at hc ⊢
      constructor
      · rintro (hiU | hiE | ⟨A, hA, hiA⟩)
        · exact (hUT.trans Finset.sdiff_subset) hiU
        · exact hET hiE
        · exact ((hp A hA).1.trans Finset.sdiff_subset) hiA
      · intro hiT
        by_cases hiE : i ∈ E
        · exact Or.inr (Or.inl hiE)
        · rcases hc.mpr ⟨hiT, hiE⟩ with hiU | hP
          · exact Or.inl hiU
          · exact Or.inr (Or.inr hP)

theorem level_lt_of_exp_lt {t a v m : ℝ} (ht : 0 < t)
    (hm : Real.exp (t * (a - v)) < m) : a < v + Real.log m / t := by
  have hm0 : 0 < m := (Real.exp_pos _).trans hm
  have h := Real.log_lt_log (Real.exp_pos _) hm
  rw [Real.log_exp] at h
  have : a - v < Real.log m / t := (lt_div_iff₀ ht).mpr (by nlinarith)
  linarith

/-- The result of finitely many descending saturation steps. The fine
partition supplies a root test; the coarse partition supplies regular laws. -/
structure Sweep (μ : α → ℝ) (R : Finset α → ℝ → Prop) (t a ξ : ℝ)
    (k : ℕ) (T : Finset α) where
  tail : Finset α
  fine : Finset (Finset α)
  weight : Finset α → ℝ
  bin : Fin k → Finset α
  tail_subset : tail ⊆ T
  fine_disjoint : Set.PairwiseDisjoint (fine : Set (Finset α)) (fun S : Finset α => S)
  fine_spec : ∀ S ∈ fine, S ⊆ T ∧ S.Nonempty ∧ Disjoint S tail ∧ R S (weight S)
  fine_cover : tail ∪ fine.biUnion id = T
  tail_bound : CapBound μ R t tail a
  bin_subset : ∀ j, bin j ⊆ T
  bin_tail : ∀ j, Disjoint (bin j) tail
  bin_disjoint : Pairwise (fun i j => Disjoint (bin i) (bin j))
  bin_cover : tail ∪ Finset.univ.biUnion bin = T
  bin_bound : ∀ j, CapBound μ R t (bin j) (a + ((j : ℕ) + 1) * ξ)
  cost_le : (∑ j, mass μ (bin j) * (a + (j : ℕ) * ξ)) ≤
    ∑ S ∈ fine, mass μ S * (weight S + Real.log (mass μ S) / t)

theorem biUnion_snoc {k : ℕ} (B : Fin k → Finset α) (V : Finset α) :
    Finset.univ.biUnion (Fin.snoc B V) = Finset.univ.biUnion B ∪ V := by
  classical
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.lastCases ?_ (fun j => ?_) j hj
    · intro hi
      exact Or.inr (by simpa using hi)
    · intro hi
      exact Or.inl ⟨j, by simpa using hi⟩
  · rintro (⟨j, hj⟩ | hi)
    · exact ⟨j.castSucc, by simpa using hj⟩
    · exact ⟨Fin.last k, by simpa using hi⟩

/-- Sweep a fixed, finite grid of levels; no mass is discarded. -/
theorem exists_sweep (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (R : Finset α → ℝ → Prop)
    (hdown : ∀ S T v, T ⊆ S → R S v → R T v)
    {t : ℝ} (ht : 0 < t) (a ξ : ℝ) (k : ℕ) (T : Finset α)
    (hT : CapBound μ R t T (a + (k : ℝ) * ξ)) :
    Nonempty (Sweep μ R t a ξ k T) := by
  classical
  induction k generalizing T with
  | zero =>
    exact ⟨{
      tail := T
      fine := ∅
      weight := fun _ => 0
      bin := Fin.elim0
      tail_subset := Finset.Subset.refl _
      fine_disjoint := by simp [Set.PairwiseDisjoint]
      fine_spec := by simp
      fine_cover := by simp
      tail_bound := by simpa using hT
      bin_subset := by intro j; exact j.elim0
      bin_tail := by intro j; exact j.elim0
      bin_disjoint := by intro i; exact i.elim0
      bin_cover := by simp
      bin_bound := by intro j; exact j.elim0
      cost_le := by simp }⟩
  | succ k ih =>
    obtain ⟨U, P, w, hUT, hP, hp, hcover, hgood⟩ :=
      saturate μ hμ R hdown t (a + (k : ℝ) * ξ) T
    obtain ⟨D⟩ := ih U hgood
    let V := P.biUnion id
    have hVT : V ⊆ T := Finset.biUnion_subset.mpr fun S hS => (hp S hS).1
    have hVU : Disjoint V U :=
      Finset.disjoint_biUnion_left _ _ _ |>.mpr fun S hS => (hp S hS).2.2.1
    have hcross : ∀ S ∈ D.fine, ∀ A ∈ P, Disjoint S A := by
      intro S hS A hA
      exact ((hp A hA).2.2.1.mono_right (D.fine_spec S hS).1).symm
    have hDP : Disjoint D.fine P := by
      apply Finset.disjoint_left.mpr
      intro S hS hSP
      obtain ⟨i, hi⟩ := (D.fine_spec S hS).2.1
      exact Finset.disjoint_left.mp (hcross S hS S hSP) hi hi
    let weight : Finset α → ℝ := fun S => if S ∈ P then w S else D.weight S
    have hcost : (∑ S ∈ D.fine ∪ P,
        mass μ S * (weight S + Real.log (mass μ S) / t)) =
        (∑ S ∈ D.fine, mass μ S * (D.weight S + Real.log (mass μ S) / t)) +
        ∑ S ∈ P, mass μ S * (w S + Real.log (mass μ S) / t) := by
      rw [Finset.sum_union hDP]
      congr 1
      · apply Finset.sum_congr rfl
        intro S hS
        have hSP : S ∉ P := fun h => Finset.disjoint_left.mp hDP hS h
        simp [weight, hSP]
      · apply Finset.sum_congr rfl
        intro S hS
        simp [weight, hS]
    have htop : mass μ V * (a + (k : ℝ) * ξ) ≤
        ∑ S ∈ P, mass μ S * (w S + Real.log (mass μ S) / t) := by
      rw [show mass μ V = ∑ S ∈ P, mass μ S from mass_biUnion μ hP,
        Finset.sum_mul]
      apply Finset.sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left
        (level_lt_of_exp_lt ht (hp S hS).2.2.2.2).le (mass_nonneg μ hμ S)
    refine ⟨{
      tail := D.tail
      fine := D.fine ∪ P
      weight := weight
      bin := Fin.snoc D.bin V
      tail_subset := D.tail_subset.trans hUT
      fine_disjoint := ?_
      fine_spec := ?_
      fine_cover := ?_
      tail_bound := D.tail_bound
      bin_subset := ?_
      bin_tail := ?_
      bin_disjoint := ?_
      bin_cover := ?_
      bin_bound := ?_
      cost_le := ?_ }⟩
    · simpa only [Finset.coe_union] using
        D.fine_disjoint.union hP (fun S hS A hA _ => hcross S hS A hA)
    · intro S hS
      rcases Finset.mem_union.mp hS with hS | hS
      · have hSP : S ∉ P := fun h => Finset.disjoint_left.mp hDP hS h
        simpa [weight, hSP] using
          And.intro ((D.fine_spec S hS).1.trans hUT) (D.fine_spec S hS).2
      · refine ⟨(hp S hS).1, (hp S hS).2.1,
          (hp S hS).2.2.1.mono_right D.tail_subset, ?_⟩
        simpa [weight, hS] using (hp S hS).2.2.2.1
    · rw [Finset.union_biUnion, ← Finset.union_assoc, D.fine_cover, hcover]
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using hVT
      · simpa using (D.bin_subset j).trans hUT
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using hVU.mono_right D.tail_subset
      · simpa using D.bin_tail j
    · intro i j hij
      refine Fin.lastCases ?_ (fun i => ?_) i hij
      · intro hij
        refine Fin.lastCases ?_ (fun j => ?_) j hij
        · exact fun h => (h rfl).elim
        · intro _
          simpa using hVU.mono_right (D.bin_subset j)
      · intro hij
        refine Fin.lastCases ?_ (fun j => ?_) j hij
        · intro _
          simpa using (hVU.mono_right (D.bin_subset i)).symm
        · intro hij
          simpa using D.bin_disjoint (fun h => hij (congrArg Fin.castSucc h))
    · rw [biUnion_snoc, ← Finset.union_assoc, D.bin_cover]
      exact hcover
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.snoc_last, Fin.val_last, Nat.cast_add, Nat.cast_one] using
          capBound_mono μ hμ R t hVT hT
      · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using D.bin_bound j
    · rw [hcost, Fin.sum_univ_castSucc]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
        Fin.val_last] using add_le_add D.cost_le htop

end Submission.Obl.br3_scalar_cap_partition
