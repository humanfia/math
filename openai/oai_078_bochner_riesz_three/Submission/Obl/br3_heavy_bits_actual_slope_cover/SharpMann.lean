import Mathlib

/-!
# Sharp finite Mann/Dyson prefix-density addition

Adapted from: here:o086 -- session x0500's original proof, file
`Submission/Lib/BR3Mann.lean` (lines 15-384) on o086 branch `x0500`
(commits d5451a6, 597eb51), itself the lib candidate of x0500's
`Submission/Obl/br3_abc_own_frostman/Mann.lean`. Copied verbatim apart from
the namespace, so that o182 does not depend on lib intake of `BR3Mann`;
replace by `import Submission.Lib.BR3Mann` once that is accepted.
-/
/-!
# Finite initial-density addition

The counting lemmas in this file are for the scale-set part of the ABC
argument. All intervals count positive integers; zero is kept in each
summand so that the truncated Dyson transforms preserve the identity.
-/

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover.Mann

open scoped Pointwise

def initial (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter (fun x => 0 < x ∧ x ≤ n)

def count (S : Finset ℕ) (n : ℕ) : ℝ := (initial S n).card

def block (S : Finset ℕ) (b k : ℕ) : Finset ℕ :=
  S.filter (fun x => b ≤ x ∧ x ≤ k)

theorem mem_prefix {S : Finset ℕ} {n x : ℕ} :
    x ∈ initial S n ↔ x ∈ S ∧ 0 < x ∧ x ≤ n := by
  simp [initial]

theorem count_zero (S : Finset ℕ) : count S 0 = 0 := by
  have hh : initial S 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_, hxpos, hxzero⟩ := mem_prefix.mp hx
    omega
  simp [count, hh]

attribute [local simp] mem_prefix count_zero

theorem count_mono {S T : Finset ℕ} (hST : S ⊆ T) (n : ℕ) :
    count S n ≤ count T n := by
  unfold count initial
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hST)

theorem count_mono_prefix {S T : Finset ℕ} {n : ℕ}
    (hST : ∀ x ∈ S, x ≤ n → x ∈ T) : count S n ≤ count T n := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, hx0, hxn⟩ := mem_prefix.mp hx
  exact mem_prefix.mpr ⟨hST x hx hxn, hx0, hxn⟩

theorem count_union_add_count_inter (A B : Finset ℕ) (n : ℕ) :
    count (A ∪ B) n + count (A ∩ B) n = count A n + count B n := by
  have hi : initial (A ∩ B) n = initial A n ∩ initial B n := by
    ext x
    simp only [mem_prefix, Finset.mem_inter]
    tauto
  have hu : initial (A ∪ B) n = initial A n ∪ initial B n :=
    Finset.filter_union _ _ _
  unfold count
  rw [hi, hu]
  exact_mod_cast Finset.card_union_add_card_inter (initial A n) (initial B n)

theorem count_split (S : Finset ℕ) {b k : ℕ} (hb : 0 < b) (hbk : b ≤ k) :
    count S k = count S (b - 1) + (block S b k).card := by
  have hu : initial S k = initial S (b - 1) ∪ block S b k := by
    ext x
    by_cases hxS : x ∈ S <;> simp [mem_prefix, block, hxS] <;> omega
  have hd : Disjoint (initial S (b - 1)) (block S b k) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have := (mem_prefix.mp hx).2.2
    have := (Finset.mem_filter.mp hx').2.1
    omega
  simp only [count, hu, Finset.card_union_of_disjoint hd, Nat.cast_add]

/-- A translated initial sum population gives a block of occupied integers. -/
theorem translated_count_le_block {A C : Finset ℕ} {b k : ℕ}
    (hb : 0 < b) (hbk : b ≤ k) (hC0 : 0 ∈ C)
    (hsub : ∀ x ∈ C, x ≤ k - b → b + x ∈ A) :
    1 + count C (k - b) ≤ ((block A b k).card : ℝ) := by
  let P := insert 0 (initial C (k - b))
  have hP0 : 0 ∉ initial C (k - b) := by simp
  have hPcard : P.card = 1 + (initial C (k - b)).card := by
    simp [P, Finset.card_insert_of_notMem hP0, Nat.add_comm]
  have hPsub : P.image (fun x => b + x) ⊆ block A b k := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxC : x ∈ C := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hC0
      · exact (mem_prefix.mp hx).1
    have hxk : x ≤ k - b := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Nat.zero_le _
      · exact (mem_prefix.mp hx).2.2
    exact Finset.mem_filter.mpr ⟨hsub x hxC hxk, by omega, by omega⟩
  have hcard := Finset.card_le_card hPsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), hPcard] at hcard
  unfold count
  exact_mod_cast hcard

/-- Only removed elements whose new positions pass the cutoff are lost from
the joint initial population. -/
theorem transform_prefix_identity (A B D : Finset ℕ) (e k : ℕ)
    (hDB : D ⊆ B) (hD0 : 0 ∉ D) (he : 0 < e)
    (hnew : ∀ b ∈ D, e + b ∉ A) :
    count (A ∪ D.image (fun b => e + b)) k + count (B \ D) k +
      ((D.filter (fun b => b ≤ k ∧ k < e + b)).card : ℝ) =
        count A k + count B k := by
  let L := D.filter (fun b => e + b ≤ k)
  let R := D.filter (fun b => b ≤ k ∧ k < e + b)
  have hA : initial (A ∪ D.image (fun b => e + b)) k =
      initial A k ∪ L.image (fun b => e + b) := by
    ext x
    simp only [mem_prefix, Finset.mem_union, Finset.mem_image, L, Finset.mem_filter]
    constructor
    · rintro ⟨hx | ⟨b, hb, rfl⟩, hx0, hxk⟩
      · exact Or.inl ⟨hx, hx0, hxk⟩
      · exact Or.inr ⟨b, ⟨hb, hxk⟩, rfl⟩
    · rintro (⟨hx, hx0, hxk⟩ | ⟨b, ⟨hb, hbk⟩, rfl⟩)
      · exact ⟨Or.inl hx, hx0, hxk⟩
      · exact ⟨Or.inr ⟨b, hb, rfl⟩, by omega, hbk⟩
  have hdA : Disjoint (initial A k) (L.image (fun b => e + b)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
    exact hnew b (Finset.mem_filter.mp hb).1 (mem_prefix.mp hx).1
  have hB : initial B k = initial (B \ D) k ∪ (L ∪ R) := by
    ext b
    simp only [mem_prefix, Finset.mem_union, Finset.mem_sdiff, L, R,
      Finset.mem_filter]
    have hb0 : b ∈ D → 0 < b := fun hb => Nat.pos_of_ne_zero (by
      intro h; subst b; exact hD0 hb)
    constructor
    · rintro ⟨hb, hbpos, hbk⟩
      by_cases hbD : b ∈ D
      · by_cases heb : e + b ≤ k
        · exact Or.inr (Or.inl ⟨hbD, heb⟩)
        · exact Or.inr (Or.inr ⟨hbD, hbk, by omega⟩)
      · exact Or.inl ⟨⟨hb, hbD⟩, hbpos, hbk⟩
    · rintro (⟨⟨hb, hbD⟩, hbpos, hbk⟩ | (⟨hbD, heb⟩ | ⟨hbD, hbk, hke⟩))
      · exact ⟨hb, hbpos, hbk⟩
      · exact ⟨hDB hbD, hb0 hbD, by omega⟩
      · exact ⟨hDB hbD, hb0 hbD, hbk⟩
  have hdLR : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    have := (Finset.mem_filter.mp hb).2
    have := (Finset.mem_filter.mp hb').2.2
    omega
  have hdB : Disjoint (initial (B \ D) k) (L ∪ R) := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    have hbD := (Finset.mem_sdiff.mp (mem_prefix.mp hb).1).2
    rcases Finset.mem_union.mp hb' with hb' | hb' <;>
      exact hbD (Finset.mem_filter.mp hb').1
  have hAc : count (A ∪ D.image (fun b => e + b)) k = count A k + (L.card : ℝ) := by
    simp only [count, hA, Finset.card_union_of_disjoint hdA,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), Nat.cast_add]
  have hBc : count B k = count (B \ D) k + (L.card : ℝ) + (R.card : ℝ) := by
    simp only [count, hB, Finset.card_union_of_disjoint hdB,
      Finset.card_union_of_disjoint hdLR, Nat.cast_add]
    ring
  change _ + _ + (R.card : ℝ) = _
  linarith

theorem transform_sum_subset {A B D : Finset ℕ} {e n : ℕ}
    (hDB : D ⊆ B)
    (hkeep : ∀ b ∈ B, b ∉ D → e + b ≤ n → e + b ∈ A) :
    ∀ z ∈ (A ∪ D.image (fun b => e + b)) + (B \ D), z ≤ n → z ∈ A + B := by
  intro z hz hzn
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨hbB, hbD⟩ := Finset.mem_sdiff.mp hb
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_add.mpr ⟨a, ha, b, hbB, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_add.mpr
      ⟨e + b, hkeep b hbB hbD (by omega), d, hDB hd, by omega⟩

/-- In a least-shift transform, the shorter-prefix addition estimate pays
for every part of the joint initial population that moves past a cutoff. -/
theorem transform_preserves_density {A B D : Finset ℕ} {e n : ℕ} {γ : ℝ}
    (hγ : γ ≤ 1) (hA0 : 0 ∈ A) (hB0 : 0 ∈ B) (he : 0 < e)
    (hDB : D ⊆ B) (hD0 : 0 ∉ D) (hnew : ∀ b ∈ D, e + b ∉ A)
    (hsmall : ∀ a ∈ A, a < e → ∀ b ∈ B, a + b ≤ n → a + b ∈ A)
    (hprior : ∀ l < n, γ * l ≤ count (A + B) l)
    (hpre : ∀ k ≤ n, γ * k ≤ count A k + count B k) :
    ∀ k ≤ n, γ * k ≤
      count (A ∪ D.image (fun b => e + b)) k + count (B \ D) k := by
  intro k hkn
  let W := D.filter (fun b => b ≤ k ∧ k < e + b)
  have hid := transform_prefix_identity A B D e k hDB hD0 he hnew
  change _ + _ + (W.card : ℝ) = _ at hid
  by_cases hW : W.Nonempty
  · let b := W.min' hW
    have hbW : b ∈ W := W.min'_mem hW
    have hbD : b ∈ D := (Finset.mem_filter.mp hbW).1
    have hbB : b ∈ B := hDB hbD
    have hbpos : 0 < b := Nat.pos_of_ne_zero (fun h => hD0 (h ▸ hbD))
    have hbk : b ≤ k := (Finset.mem_filter.mp hbW).2.1
    have hke : k < e + b := (Finset.mem_filter.mp hbW).2.2
    have hWsub : W ⊆ block B b k := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hDB (Finset.mem_filter.mp hx).1,
        W.min'_le x hx, (Finset.mem_filter.mp hx).2.1⟩
    have hWcard : (W.card : ℝ) ≤ (block B b k).card := by
      exact_mod_cast Finset.card_le_card hWsub
    have hC0 : 0 ∈ A + B := Finset.mem_add.mpr ⟨0, hA0, 0, hB0, rfl⟩
    have htranslate : ∀ x ∈ A + B, x ≤ k - b → b + x ∈ A := by
      intro x hx hxk
      have hxe : x < e := by omega
      obtain ⟨a, ha, d, hd, had⟩ := Finset.mem_add.mp hx
      have hax : a ≤ x := by omega
      have hxA : x ∈ A := by
        rw [← had]
        exact hsmall a ha (by omega) d hd (by omega)
      have hh := hsmall x hxA hxe b hbB (by omega)
      simpa only [Nat.add_comm] using hh
    have hAb := translated_count_le_block hbpos hbk hC0 htranslate
    have hprior' := hprior (k - b) (by omega)
    have hpre' := hpre (b - 1) (by omega)
    have hAsplit := count_split A hbpos hbk
    have hBsplit := count_split B hbpos hbk
    have hcast : ((b - 1 : ℕ) : ℝ) + ((k - b : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (show (b - 1) + (k - b) + 1 = k by omega)
    nlinarith
  · have hW0 : W.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hW)
    rw [hW0, Nat.cast_zero, add_zero] at hid
    rw [hid]
    exact hpre k hkn

/-- The terminal case of the transform induction: addition by `B` already
preserves `A` below the final cutoff. -/
theorem stable_density {A B : Finset ℕ} {n : ℕ} {γ : ℝ}
    (hγ : γ ≤ 1) (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hstable : ∀ a ∈ A, ∀ b ∈ B, a + b ≤ n → a + b ∈ A)
    (hprior : ∀ l < n, γ * l ≤ count (A + B) l)
    (hpre : ∀ k ≤ n, γ * k ≤ count A k + count B k) :
    γ * n ≤ count (A + B) n := by
  have hAC : A ⊆ A + B := by
    intro a ha
    exact Finset.mem_add.mpr ⟨a, ha, 0, hB0, by omega⟩
  by_cases hB : (initial B n).Nonempty
  · let b := (initial B n).min' hB
    obtain ⟨hbB, hbpos, hbn⟩ := mem_prefix.mp ((initial B n).min'_mem hB)
    have hBsmall : count B (b - 1) = 0 := by
      have hempty : initial B (b - 1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxB, hxpos, hxb⟩ := mem_prefix.mp hx
        have hxmin := (initial B n).min'_le x
          (mem_prefix.mpr ⟨hxB, hxpos, by omega⟩)
        omega
      simp [count, hempty]
    have hpre' := hpre (b - 1) (by omega)
    rw [hBsmall, add_zero] at hpre'
    have hC0 : 0 ∈ A + B := Finset.mem_add.mpr ⟨0, hA0, 0, hB0, rfl⟩
    have htranslate : ∀ x ∈ A + B, x ≤ n - b → b + x ∈ A := by
      intro x hx hxn
      obtain ⟨a, ha, d, hd, had⟩ := Finset.mem_add.mp hx
      have hxA : x ∈ A := by
        rw [← had]
        exact hstable a ha d hd (by omega)
      simpa only [Nat.add_comm] using hstable x hxA b hbB (by omega)
    have hAb := translated_count_le_block hbpos hbn hC0 htranslate
    have hprior' := hprior (n - b) (by omega)
    have hAsplit := count_split A hbpos hbn
    have hcast : ((b - 1 : ℕ) : ℝ) + ((n - b : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast (show (b - 1) + (n - b) + 1 = n by omega)
    have hlower : γ * n ≤ count A n := by nlinarith
    exact hlower.trans (count_mono hAC n)
  · have hBsmall : count B n = 0 := by
      simp [count, Finset.not_nonempty_iff_eq_empty.mp hB]
    have hh := hpre n le_rfl
    rw [hBsmall, add_zero] at hh
    exact hh.trans (count_mono hAC n)

/-- Dyson's finite strengthening of Mann's theorem: a lower bound for the
sum of the two initial counting functions is inherited by the sumset. -/
theorem joint_prefix_density (n : ℕ) (A B : Finset ℕ) (γ : ℝ)
    (hγ : γ ≤ 1) (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hpre : ∀ k ≤ n, γ * k ≤ count A k + count B k) :
    γ * n ≤ count (A + B) n := by
  classical
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ihn =>
    have hcore : ∀ B A : Finset ℕ, 0 ∈ A → 0 ∈ B → B ⊆ A →
        (∀ k ≤ n, γ * k ≤ count A k + count B k) →
        γ * n ≤ count (A + B) n := by
      intro B
      refine Finset.strongInductionOn B ?_
      intro B ihB A hA0 hB0 hBA hpre
      have hprior : ∀ l < n, γ * l ≤ count (A + B) l := by
        intro l hln
        exact ihn l hln A B hA0 hB0 (fun k hk => hpre k (hk.trans hln.le))
      let E := A.filter (fun e => ∃ b ∈ B, e + b ≤ n ∧ e + b ∉ A)
      by_cases hE : E.Nonempty
      · let e := E.min' hE
        obtain ⟨heA, b, hbB, hebn, hebA⟩ := Finset.mem_filter.mp (E.min'_mem hE)
        have hepos : 0 < e := by
          apply Nat.pos_of_ne_zero
          intro he0
          apply hebA
          change e + b ∈ A
          rw [he0, zero_add]
          exact hBA hbB
        have hsmall : ∀ a ∈ A, a < e → ∀ d ∈ B, a + d ≤ n → a + d ∈ A := by
          intro a ha hae d hd hadn
          by_contra hadA
          have haE : a ∈ E := Finset.mem_filter.mpr ⟨ha, d, hd, hadn, hadA⟩
          have hea := E.min'_le a haE
          omega
        let D := B.filter (fun d => e + d ≤ n ∧ e + d ∉ A)
        have hDB : D ⊆ B := Finset.filter_subset _ _
        have hbD : b ∈ D := Finset.mem_filter.mpr ⟨hbB, hebn, hebA⟩
        have hD0 : 0 ∉ D := by
          intro h0
          have hh := (Finset.mem_filter.mp h0).2.2
          exact hh (by simpa only [Nat.add_zero] using heA)
        have hnew : ∀ d ∈ D, e + d ∉ A := fun d hd => (Finset.mem_filter.mp hd).2.2
        have hproper : B \ D ⊂ B := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro hh
          have hh' : b ∈ B \ D := hh.symm ▸ hbB
          exact (Finset.mem_sdiff.mp hh').2 hbD
        have hA'0 : 0 ∈ A ∪ D.image (fun d => e + d) := Finset.mem_union_left _ hA0
        have hB'0 : 0 ∈ B \ D := Finset.mem_sdiff.mpr ⟨hB0, hD0⟩
        have hBA' : B \ D ⊆ A ∪ D.image (fun d => e + d) := by
          intro d hd
          exact Finset.mem_union_left _ (hBA (Finset.mem_sdiff.mp hd).1)
        have hpre' := transform_preserves_density hγ hA0 hB0 hepos hDB hD0 hnew
          hsmall hprior hpre
        have hresult := ihB (B \ D) hproper (A ∪ D.image (fun d => e + d))
          hA'0 hB'0 hBA' hpre'
        apply hresult.trans
        apply count_mono_prefix
        apply transform_sum_subset hDB
        intro d hd hdD hedn
        by_contra hedA
        exact hdD (Finset.mem_filter.mpr ⟨hd, hedn, hedA⟩)
      · apply stable_density hγ hA0 hB0 ?_ hprior hpre
        intro a ha b hb habn
        by_contra habA
        exact hE ⟨a, Finset.mem_filter.mpr ⟨ha, b, hb, habn, habA⟩⟩
    have hpre' : ∀ k ≤ n, γ * k ≤ count (A ∪ B) k + count (A ∩ B) k := by
      intro k hk
      rw [count_union_add_count_inter]
      exact hpre k hk
    have hresult := hcore (A ∩ B) (A ∪ B) (Finset.mem_union_left _ hA0)
      (Finset.mem_inter.mpr ⟨hA0, hB0⟩)
      (Finset.inter_subset_left.trans (Finset.subset_union_left)) hpre'
    apply hresult.trans
    apply count_mono
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hbA, hbB⟩ := Finset.mem_inter.mp hb
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_add.mpr ⟨a, ha, b, hbB, rfl⟩
    · exact Finset.mem_add.mpr ⟨b, hbA, a, ha, by omega⟩

/-- Separate initial density bounds add, up to saturation at one. -/
theorem prefix_density_add (n : ℕ) (A B : Finset ℕ) (α β : ℝ)
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hA : ∀ k ≤ n, α * k ≤ count A k)
    (hB : ∀ k ≤ n, β * k ≤ count B k) :
    min (α + β) 1 * n ≤ count (A + B) n := by
  apply joint_prefix_density n A B (min (α + β) 1) (min_le_right _ _) hA0 hB0
  intro k hk
  have hh := mul_le_mul_of_nonneg_right (min_le_left (α + β) 1) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith [hA k hk, hB k hk]

end Submission.Obl.br3_heavy_bits_actual_slope_cover.Mann
