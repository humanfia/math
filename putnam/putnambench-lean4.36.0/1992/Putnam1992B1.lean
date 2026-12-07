import Mathlib

open Topology Filter Nat Function

abbrev putnam_1992_b1_solution : ℕ → ℤ := fun n ↦ 2 * (n : ℤ) - 3
-- fun n ↦ 2 * n - 3

private def putnam_1992_b1_avgSet (S : Finset ℝ) : Set ℝ :=
  {x | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (a + b) / 2 = x}

private noncomputable def putnam_1992_b1_avgFinset (S : Finset ℝ) : Finset ℝ := by
  classical
  exact S.offDiag.image fun p : ℝ × ℝ => (p.1 + p.2) / 2

private lemma putnam_1992_b1_avgSet_eq_coe_avgFinset (S : Finset ℝ) :
    putnam_1992_b1_avgSet S = (putnam_1992_b1_avgFinset S : Set ℝ) := by
  classical
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, hab, hxab⟩
    exact Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨(a, b), by simpa [Finset.mem_offDiag] using ⟨ha, hb, hab⟩, hxab⟩
  · intro hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, hp, hpx⟩
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
    exact ⟨p.1, hp1, p.2, hp2, hpne, hpx⟩

private lemma putnam_1992_b1_avgSet_ncard (S : Finset ℝ) :
    (putnam_1992_b1_avgSet S).ncard = (putnam_1992_b1_avgFinset S).card := by
  rw [putnam_1992_b1_avgSet_eq_coe_avgFinset, Set.ncard_coe_finset]

private lemma putnam_1992_b1_lower_bound
    (n : ℕ) (hn : n ≥ 2) (S : Finset ℝ) (hS : S.card = n) :
    2 * n - 3 ≤ (putnam_1992_b1_avgFinset S).card := by
  classical
  let e : Fin n ↪o ℝ := S.orderEmbOfFin hS
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let idxL : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
  let idxR : Fin (n - 2) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
  let L : Finset ℝ :=
    Finset.univ.image fun i : Fin (n - 1) => (e first + e (idxL i)) / 2
  let R : Finset ℝ :=
    Finset.univ.image fun i : Fin (n - 2) => (e (idxR i) + e last) / 2
  let B : Finset ℝ := L ∪ R
  have hLinj :
      Function.Injective fun i : Fin (n - 1) => (e first + e (idxL i)) / 2 := by
    intro i j hij
    have heq : e (idxL i) = e (idxL j) := by linarith
    have hidx : idxL i = idxL j := e.injective heq
    apply Fin.ext
    have hval := congrArg Fin.val hidx
    dsimp [idxL] at hval
    omega
  have hRinj :
      Function.Injective fun i : Fin (n - 2) => (e (idxR i) + e last) / 2 := by
    intro i j hij
    have heq : e (idxR i) = e (idxR j) := by linarith
    have hidx : idxR i = idxR j := e.injective heq
    apply Fin.ext
    have hval := congrArg Fin.val hidx
    dsimp [idxR] at hval
    omega
  have hLcard : L.card = n - 1 := by
    dsimp [L]
    rw [Finset.card_image_of_injective _ hLinj]
    simp
  have hRcard : R.card = n - 2 := by
    dsimp [R]
    rw [Finset.card_image_of_injective _ hRinj]
    simp
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨i, _hi, hi⟩
    rcases Finset.mem_image.mp hxR with ⟨j, _hj, hj⟩
    have hidxL_le_last : idxL i ≤ last := by
      change (idxL i : ℕ) ≤ (last : ℕ)
      dsimp [idxL, last]
      omega
    have hfirst_lt_idxR : first < idxR j := by
      change (first : ℕ) < (idxR j : ℕ)
      dsimp [first, idxR]
      omega
    have hLle : (e first + e (idxL i)) / 2 ≤ (e first + e last) / 2 := by
      have := e.monotone hidxL_le_last
      linarith
    have hRgt : (e first + e last) / 2 < (e (idxR j) + e last) / 2 := by
      have := e.strictMono hfirst_lt_idxR
      linarith
    linarith
  have hBcard : B.card = 2 * n - 3 := by
    dsimp [B]
    rw [Finset.card_union_of_disjoint hdisj, hLcard, hRcard]
    omega
  have hBsub : B ⊆ putnam_1992_b1_avgFinset S := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨i, _hi, rfl⟩
      refine Finset.mem_image.mpr ⟨(e first, e (idxL i)), ?_, rfl⟩
      rw [Finset.mem_offDiag]
      refine ⟨Finset.orderEmbOfFin_mem S hS first, Finset.orderEmbOfFin_mem S hS (idxL i), ?_⟩
      intro hsame
      have hidx : first = idxL i := e.injective hsame
      have hval := congrArg Fin.val hidx
      dsimp [first, idxL] at hval
      omega
    · rcases Finset.mem_image.mp hx with ⟨i, _hi, rfl⟩
      refine Finset.mem_image.mpr ⟨(e (idxR i), e last), ?_, rfl⟩
      rw [Finset.mem_offDiag]
      refine ⟨Finset.orderEmbOfFin_mem S hS (idxR i), Finset.orderEmbOfFin_mem S hS last, ?_⟩
      intro hsame
      have hidx : idxR i = last := e.injective hsame
      have hval := congrArg Fin.val hidx
      dsimp [idxR, last] at hval
      omega
  calc
    2 * n - 3 = B.card := hBcard.symm
    _ ≤ (putnam_1992_b1_avgFinset S).card := Finset.card_le_card hBsub

private lemma putnam_1992_b1_range_card (n : ℕ) :
    ((Finset.range n).image fun i : ℕ => (i : ℝ)).card = n := by
  classical
  have hinj : Function.Injective fun i : ℕ => (i : ℝ) := by
    intro a b h
    exact Nat.cast_injective h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma putnam_1992_b1_arithmetic_progression_upper (n : ℕ) (hn : n ≥ 2) :
    (putnam_1992_b1_avgFinset ((Finset.range n).image fun i : ℕ => (i : ℝ))).card ≤
      2 * n - 3 := by
  classical
  let S : Finset ℝ := (Finset.range n).image fun i : ℕ => (i : ℝ)
  let T : Finset ℝ := (Finset.Icc 1 (2 * n - 3)).image fun m : ℕ => (m : ℝ) / 2
  have hsub : putnam_1992_b1_avgFinset S ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, hpx⟩
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
    rcases Finset.mem_image.mp hp1 with ⟨i, hi, hpi⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, hj, hpj⟩
    have hij : i ≠ j := by
      intro hij
      exact hpne (by rw [← hpi, ← hpj, hij])
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hsum_ge : 1 ≤ i + j := by omega
    have hsum_le : i + j ≤ 2 * n - 3 := by omega
    refine Finset.mem_image.mpr ⟨i + j, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      exact ⟨hsum_ge, hsum_le⟩
    · rw [← hpx]
      rw [← hpi, ← hpj]
      norm_num [Nat.cast_add]
  have hTcard : T.card = 2 * n - 3 := by
    dsimp [T]
    have hinj : Function.Injective fun m : ℕ => (m : ℝ) / 2 := by
      intro a b h
      have hcast : (a : ℝ) = b := by linarith
      exact_mod_cast hcast
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  calc
    (putnam_1992_b1_avgFinset S).card ≤ T.card := Finset.card_le_card hsub
    _ = 2 * n - 3 := hTcard
/--
Let $S$ be a set of $n$ distinct real numbers. Let $A_S$ be the set of numbers that occur as averages of two distinct elements of $S$. For a given $n \geq 2$, what is the smallest possible number of elements in $A_S$?
-/
theorem putnam_1992_b1
  (n : ℕ) (hn : n ≥ 2)
  (A : Finset ℝ → Set ℝ)
  (hA : A = fun S ↦ {x | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (a + b) / 2 = x}) :
  IsLeast {k : ℤ | ∃ S : Finset ℝ, S.card = n ∧ k = (A S).ncard} (putnam_1992_b1_solution n) :=
by
  classical
  subst A
  constructor
  · let S : Finset ℝ := (Finset.range n).image fun i : ℕ => (i : ℝ)
    have hScard : S.card = n := putnam_1992_b1_range_card n
    have hlower := putnam_1992_b1_lower_bound n hn S hScard
    have hupper := putnam_1992_b1_arithmetic_progression_upper n hn
    have hcard : (putnam_1992_b1_avgFinset S).card = 2 * n - 3 :=
      le_antisymm hupper hlower
    have hncard : (putnam_1992_b1_avgSet S).ncard = 2 * n - 3 := by
      rw [putnam_1992_b1_avgSet_ncard, hcard]
    refine ⟨S, hScard, ?_⟩
    change putnam_1992_b1_solution n = ((putnam_1992_b1_avgSet S).ncard : ℤ)
    rw [putnam_1992_b1_solution, hncard]
    omega
  · intro k hk
    rcases hk with ⟨S, hScard, hk⟩
    rw [hk]
    change putnam_1992_b1_solution n ≤ ((putnam_1992_b1_avgSet S).ncard : ℤ)
    have hlower := putnam_1992_b1_lower_bound n hn S hScard
    have hncard := putnam_1992_b1_avgSet_ncard S
    rw [putnam_1992_b1_solution, hncard]
    omega
