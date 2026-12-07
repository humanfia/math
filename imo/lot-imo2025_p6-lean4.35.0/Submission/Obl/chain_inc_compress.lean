import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.chain_inc_compress`

Increasing drop under the deletion compression.

`B` is a black set with at most one cell in each row and in each column, containing `(r, c)`,
and `B'` is the compressed black set of the `(n-1) x (n-1)` board, with compression maps
`rho`, `gam` that are strictly order preserving off `r` and off `c`, and with the cell
membership equivalence `(i,j) ∈ B ↔ (rho i, gam j) ∈ B'` for `i ≠ r`, `j ≠ c`.

Row uniqueness forces every black cell in row `r` to be `(r, c)` (and every black cell in
column `c` likewise), so a strictly increasing chain has at most one cell that cannot be
compressed: the cell `(r, c)`.  Deleting it and applying `(rho, gam)` to the rest gives a
strictly increasing chain of `B'` of length `L - 1` (of length `L` when the chain avoids
`(r, c)`).

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.chain_inc_compress`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/chain_inc_compress/`
belong to this obligation.
-/

namespace Submission.Obl.chain_inc_compress

/-- Row-uniqueness of the black set: a black cell whose row is `r` is the black cell `(r, c)`. -/
theorem snd_eq_of_fst_eq {n : ℕ} {B : Finset (Imo2025P6.Point n)} {r c : Fin n}
    (hmem : (r, c) ∈ B)
    (hrow : ∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B →
      p.1.val = q.1.val → p = q)
    {i j : Fin n} (h : (i, j) ∈ B) (hi : i = r) : j = c := by
  have h1 : ((i, j) : Imo2025P6.Point n) = (r, c) := hrow (i, j) h (r, c) hmem (by simp [hi])
  exact (Prod.mk.inj h1).2

/-- Column-uniqueness of the black set: a black cell whose column is `c` is the black cell
`(r, c)`. -/
theorem fst_eq_of_snd_eq {n : ℕ} {B : Finset (Imo2025P6.Point n)} {r c : Fin n}
    (hmem : (r, c) ∈ B)
    (hcol : ∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B →
      p.2.val = q.2.val → p = q)
    {i j : Fin n} (h : (i, j) ∈ B) (hj : j = c) : i = r := by
  have h1 : ((i, j) : Imo2025P6.Point n) = (r, c) := hcol (i, j) h (r, c) hmem (by simp [hj])
  exact (Prod.mk.inj h1).1

/-- A strictly increasing chain of `B` all of whose cells avoid row `r` compresses under
`(rho, gam)` to a strictly increasing chain of `B'` of the same length. -/
theorem chain_image_le {n : ℕ} {B : Finset (Imo2025P6.Point n)}
    {B' : Finset (Imo2025P6.Point (n - 1))} {rho gam : Fin n → Fin (n - 1)} {r c : Fin n}
    (hmem : (r, c) ∈ B)
    (hcol : ∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B →
      p.2.val = q.2.val → p = q)
    (hrho : ∀ (i i' : Fin n), i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i'))
    (hgam : ∀ (j j' : Fin n), j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j'))
    (hequiv : ∀ (i j : Fin n), i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B'))
    {L : ℕ} {row col : Fin L → Fin n}
    (hchainmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrowinc : ∀ i j : Fin L, i < j → row i < row j)
    (hcolinc : ∀ i j : Fin L, i < j → col i < col j)
    (hall : ∀ i : Fin L, row i ≠ r) (L' : ℕ)
    (hL' : ∀ (L2 : ℕ) (row col : Fin L2 → Fin (n - 1)),
      (∀ i : Fin L2, (row i, col i) ∈ B') →
      (∀ i j : Fin L2, i < j → row i < row j) →
      (∀ i j : Fin L2, i < j → col i < col j) → L2 ≤ L') :
    L ≤ L' := by
  have hcolne : ∀ i : Fin L, col i ≠ c := by
    intro i hi
    exact hall i (fst_eq_of_snd_eq hmem hcol (hchainmem i) hi)
  exact hL' L (fun i => rho (row i)) (fun i => gam (col i))
    (fun i => (hequiv (row i) (col i) (hall i) (hcolne i)).mp (hchainmem i))
    (fun i j hij => (hrho (row i) (row j) (hall i) (hall j)).mpr (hrowinc i j hij))
    (fun i j hij => (hgam (col i) (col j) (hcolne i) (hcolne j)).mpr (hcolinc i j hij))

end Submission.Obl.chain_inc_compress

theorem Submission.chain_inc_compress : ∀ (n : ℕ) [NeZero n] [NeZero (n - 1)], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (B' : Finset (Imo2025P6.Point (n - 1))) (rho : Fin n → Fin (n - 1)) (gam : Fin n → Fin (n - 1)) (r c : Fin n), (r, c) ∈ B → (∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B → p.1.val = q.1.val → p = q) → (∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B → p.2.val = q.2.val → p = q) → (∀ (i i' : Fin n), i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i')) → (∀ (j j' : Fin n), j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j')) → (∀ (i j : Fin n), i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B')) → ∀ (L : ℕ), (∃ (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) ∧ (∀ i j : Fin L, i < j → row i < row j) ∧ (∀ i j : Fin L, i < j → col i < col j)) → ∀ (L' : ℕ), (∀ (L2 : ℕ) (row col : Fin L2 → Fin (n - 1)), (∀ i : Fin L2, (row i, col i) ∈ B') → (∀ i j : Fin L2, i < j → row i < row j) → (∀ i j : Fin L2, i < j → col i < col j) → L2 ≤ L') → L ≤ L' + 1 ∧ (¬ (∀ (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → ∃ i : Fin L, row i = r ∧ col i = c) → L ≤ L') := by
  intro n _ _ hn B B' rho gam r c hmem hrow hcol hrho hgam hequiv L hchain L' hL'
  obtain ⟨row, col, hchainmem, hrowinc, hcolinc⟩ := hchain
  -- A chain avoiding row `r`: all its cells compress, giving a chain of the same length.
  have good : ∀ (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) →
      (∀ i j : Fin L, i < j → row i < row j) →
      (∀ i j : Fin L, i < j → col i < col j) →
      (∀ i : Fin L, row i ≠ r) → L ≤ L' := by
    intro row col hcm hri hci hall
    exact Submission.Obl.chain_inc_compress.chain_image_le hmem hcol hrho hgam hequiv
      hcm hri hci hall L' hL'
  constructor
  · by_cases hb : ∃ i : Fin L, row i = r
    · -- One chain cell sits in row `r`, so it is `(r, c)`; deleting it leaves a chain of
      -- length `L - 1`, which compresses into `B'`.
      obtain ⟨a, ha⟩ := hb
      obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := by
        refine ⟨L - 1, ?_⟩
        have := a.isLt
        omega
      have hrowinj : ∀ x y : Fin (m + 1), row x = r → row y = r → x = y := by
        intro x y hx hy
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h := hrowinc x y hlt
          rw [hx, hy] at h
          exact absurd h (lt_irrefl _)
        · have h := hrowinc y x hlt
          rw [hx, hy] at h
          exact absurd h (lt_irrefl _)
      let psi : Fin m → Fin (m + 1) := Fin.succAbove a
      have hpsi : StrictMono psi := Fin.strictMono_succAbove a
      have hpsine : ∀ i : Fin m, psi i ≠ a := fun i => Fin.succAbove_ne a i
      have hrowne : ∀ i : Fin m, row (psi i) ≠ r := by
        intro i hi
        exact hpsine i (hrowinj (psi i) a hi ha)
      have hcolne : ∀ i : Fin m, col (psi i) ≠ c := by
        intro i hi
        exact hrowne i
          (Submission.Obl.chain_inc_compress.fst_eq_of_snd_eq hmem hcol (hchainmem (psi i)) hi)
      have hmL' : m ≤ L' := by
        refine hL' m (fun i => rho (row (psi i))) (fun i => gam (col (psi i))) ?_ ?_ ?_
        · intro i
          exact (hequiv (row (psi i)) (col (psi i)) (hrowne i) (hcolne i)).mp
            (hchainmem (psi i))
        · intro i j hij
          exact (hrho (row (psi i)) (row (psi j)) (hrowne i) (hrowne j)).mpr
            (hrowinc (psi i) (psi j) (hpsi hij))
        · intro i j hij
          exact (hgam (col (psi i)) (col (psi j)) (hcolne i) (hcolne j)).mpr
            (hcolinc (psi i) (psi j) (hpsi hij))
      omega
    · push_neg at hb
      exact le_trans (good row col hchainmem hrowinc hcolinc hb) (Nat.le_succ L')
  · -- If some maximum chain avoids `(r, c)`, then that chain avoids row `r` and column `c`
    -- entirely, and compresses to a chain of `B'` of length `L`.
    intro hnot
    rw [not_forall] at hnot
    obtain ⟨row2, hnot⟩ := hnot
    rw [not_forall] at hnot
    obtain ⟨col2, hnot⟩ := hnot
    rw [not_imp] at hnot
    obtain ⟨hcm2, hnot⟩ := hnot
    rw [not_imp] at hnot
    obtain ⟨hri2, hnot⟩ := hnot
    rw [not_imp] at hnot
    obtain ⟨hci2, hnot⟩ := hnot
    rw [not_exists] at hnot
    have hrowne2 : ∀ i : Fin L, row2 i ≠ r := by
      intro i hi
      exact hnot i ⟨hi, Submission.Obl.chain_inc_compress.snd_eq_of_fst_eq hmem hrow (hcm2 i) hi⟩
    exact good row2 col2 hcm2 hri2 hci2 hrowne2
