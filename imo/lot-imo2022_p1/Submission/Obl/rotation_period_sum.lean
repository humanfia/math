import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.rotation_period_sum`

In a phase where every step moves the last chain, the number of chains is a constant
`m ≥ 4`, the first and last coins differ, and every last chain is long, the last-chain
lengths over `m` consecutive steps are exactly the `m` chain lengths of the row; they sum
to `2n`, giving `m * (2 * n - k + 1) ≤ 2 * n`.

The proof: the chain containing position `k-1` is the last chain, so each step is a
rotation of the row moving the last chain to the front.  Because the end coins differ,
the moved chain does not merge with the first chain, so the chain lengths are cyclically
permuted.  Tracking the rotation amount (a descending walk through the chain starts of
the initial row) shows the last-chain lengths over `m` steps are the `m` chain lengths.
-/

namespace Submission.Obl.rotation_period_sum

open Imo2022P1

variable {n : ℕ}

/-! ### Chains and chain starts -/

/-- The positions that start a chain of a row: position `0`, or a position whose
predecessor coin differs. -/
def chainStarts (c : Row n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i)

/-- A position that starts a chain of a row. -/
def IsChainStart (c : Row n) (i : Fin (2 * n)) : Prop :=
  i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i

/-- A position is a cyclic chain start if its cyclic predecessor coin differs. -/
def IsCycStart (c : Row n) (i : Fin (2 * n)) : Prop :=
  c ⟨(i.val + (2 * n - 1)) % (2 * n),
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩ ≠ c i

theorem mem_chainStarts (c : Row n) (i : Fin (2 * n)) :
    i ∈ chainStarts c ↔ IsChainStart c i := by
  simp [chainStarts, IsChainStart]

private theorem chainLeftSet_nonempty (c : Row n) (p : Fin (2 * n)) :
    (Finset.Iic p |>.filter (fun j => ∀ i, j ≤ i → i ≤ p → c i = c p)).Nonempty :=
  ⟨p, by
    simp only [Finset.mem_filter, Finset.mem_Iic, le_refl, true_and]
    rintro i hpi hip
    rw [le_antisymm hpi hip]⟩

private theorem chainRightSet_nonempty (c : Row n) (p : Fin (2 * n)) :
    (Finset.Ici p |>.filter (fun j => ∀ i, p ≤ i → i ≤ j → c i = c p)).Nonempty :=
  ⟨p, by
    simp only [Finset.mem_filter, Finset.mem_Ici, le_refl, true_and]
    rintro i hpi hip
    rw [le_antisymm hpi hip]⟩

theorem chainLeft_mem (c : Row n) (p : Fin (2 * n)) :
    c.chainLeft p ∈ (Finset.Iic p |>.filter (fun j => ∀ i, j ≤ i → i ≤ p → c i = c p)) := by
  rw [show c.chainLeft p = (Finset.Iic p |>.filter (fun j => ∀ i, j ≤ i → i ≤ p → c i = c p)).min' (chainLeftSet_nonempty c p) from rfl]
  exact Finset.min'_mem _ _

theorem chainRight_mem (c : Row n) (p : Fin (2 * n)) :
    c.chainRight p ∈ (Finset.Ici p |>.filter (fun j => ∀ i, p ≤ i → i ≤ j → c i = c p)) := by
  rw [show c.chainRight p = (Finset.Ici p |>.filter (fun j => ∀ i, p ≤ i → i ≤ j → c i = c p)).max' (chainRightSet_nonempty c p) from rfl]
  exact Finset.max'_mem _ _

theorem chainLeft_le (c : Row n) (p : Fin (2 * n)) : (c.chainLeft p).val ≤ p.val := by
  have h := chainLeft_mem c p
  simp only [Finset.mem_filter, Finset.mem_Iic] at h
  exact h.1

theorem chainLeft_prop (c : Row n) (p : Fin (2 * n)) :
    ∀ i, (c.chainLeft p).val ≤ i.val → i.val ≤ p.val → c i = c p := by
  have h := chainLeft_mem c p
  simp only [Finset.mem_filter, Finset.mem_Iic] at h
  intro i hi hip
  exact h.2 i (Fin.le_def.mpr hi) (Fin.le_def.mpr hip)

theorem le_chainRight (c : Row n) (p : Fin (2 * n)) : p.val ≤ (c.chainRight p).val := by
  have h := chainRight_mem c p
  simp only [Finset.mem_filter, Finset.mem_Ici] at h
  exact h.1

theorem chainRight_prop (c : Row n) (p : Fin (2 * n)) :
    ∀ i, p.val ≤ i.val → i.val ≤ (c.chainRight p).val → c i = c p := by
  have h := chainRight_mem c p
  simp only [Finset.mem_filter, Finset.mem_Ici] at h
  intro i hi hip
  exact h.2 i (Fin.le_def.mpr hi) (Fin.le_def.mpr hip)

theorem chainLeft_min (c : Row n) (p : Fin (2 * n)) {j : Fin (2 * n)}
    (hj : j.val ≤ p.val)
    (h : ∀ i, j.val ≤ i.val → i.val ≤ p.val → c i = c p) :
    (c.chainLeft p).val ≤ j.val := by
  have hmem : j ∈ (Finset.Iic p |>.filter (fun j => ∀ i, j ≤ i → i ≤ p → c i = c p)) := by
    simp only [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨Fin.le_def.mpr hj, fun i hi hip => h i (Fin.le_def.mp hi) (Fin.le_def.mp hip)⟩
  have := Finset.min'_le _ _ hmem
  exact this

theorem chainRight_max (c : Row n) (p : Fin (2 * n)) {j : Fin (2 * n)}
    (hj : p.val ≤ j.val)
    (h : ∀ i, p.val ≤ i.val → i.val ≤ j.val → c i = c p) :
    j.val ≤ (c.chainRight p).val := by
  have hmem : j ∈ (Finset.Ici p |>.filter (fun j => ∀ i, p ≤ i → i ≤ j → c i = c p)) := by
    simp only [Finset.mem_filter, Finset.mem_Ici]
    exact ⟨Fin.le_def.mpr hj, fun i hi hip => h i (Fin.le_def.mp hi) (Fin.le_def.mp hip)⟩
  have := Finset.le_max' _ _ hmem
  exact this

theorem chainLeft_eq (c : Row n) (p : Fin (2 * n)) : c (c.chainLeft p) = c p :=
  chainLeft_prop c p _ le_rfl (chainLeft_le c p)

/-- The left end of a chain is a chain start. -/
theorem isChainStart_chainLeft (c : Row n) (p : Fin (2 * n)) :
    IsChainStart c (c.chainLeft p) := by
  unfold IsChainStart
  by_cases h0 : (c.chainLeft p).val = 0
  · exact Or.inl h0
  · right
    intro hcontra
    have ha_pos : 0 < (c.chainLeft p).val := Nat.pos_of_ne_zero h0
    have hle := chainLeft_le c p
    have h : ∀ i, ((c.chainLeft p).val - 1) ≤ i.val → i.val ≤ p.val → c i = c p := by
      intro i hi hip
      by_cases hi' : i.val = (c.chainLeft p).val - 1
      · rw [show i = ⟨(c.chainLeft p).val - 1, by omega⟩ from Fin.ext hi', hcontra, chainLeft_eq c p]
      · exact chainLeft_prop c p i (by omega) hip
    have hj : (⟨(c.chainLeft p).val - 1, by omega⟩ : Fin (2 * n)).val ≤ p.val := by
      have hval : (⟨(c.chainLeft p).val - 1, by omega⟩ : Fin (2 * n)).val =
          (c.chainLeft p).val - 1 := rfl
      rw [hval]; omega
    have hmin := chainLeft_min c p (j := ⟨(c.chainLeft p).val - 1, by omega⟩) hj h
    have hval : (⟨(c.chainLeft p).val - 1, by omega⟩ : Fin (2 * n)).val =
        (c.chainLeft p).val - 1 := rfl
    rw [hval] at hmin
    omega

/-- The largest chain start is the left end of the chain containing `p`,
when that chain is the last one. -/
theorem max_chainStarts {c : Row n} {p : Fin (2 * n)}
    (hcr : (c.chainRight p).val = 2 * n - 1) (hne : (chainStarts c).Nonempty) :
    ((chainStarts c).max' hne).val = (c.chainLeft p).val := by
  have hN : 0 < 2 * n := by
    have := hne
    obtain ⟨i, hi⟩ := hne
    exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hall : ∀ i : Fin (2 * n), (c.chainLeft p).val ≤ i.val → i.val ≤ 2 * n - 1 → c i = c p := by
    intro i hai hiN
    by_cases hip : i.val ≤ p.val
    · exact chainLeft_prop c p i hai hip
    · exact chainRight_prop c p i (by omega) (by rw [hcr]; exact hiN)
  have ha_mem : c.chainLeft p ∈ chainStarts c := by
    rw [mem_chainStarts]; exact isChainStart_chainLeft c p
  have hle : ∀ s ∈ chainStarts c, s.val ≤ (c.chainLeft p).val := by
    intro s hs
    rw [mem_chainStarts] at hs
    by_contra hlt
    push_neg at hlt
    have hspos : 0 < s.val := by omega
    have hsstart : c ⟨s.val - 1, by omega⟩ ≠ c s := by
      unfold IsChainStart at hs
      rcases hs with h | h
      · omega
      · exact h
    have hs1 : (c.chainLeft p).val ≤ s.val - 1 := by omega
    have hs2 : s.val - 1 ≤ 2 * n - 1 := by omega
    have h1 : c ⟨s.val - 1, by omega⟩ = c p := hall ⟨s.val - 1, by omega⟩ hs1 hs2
    have hs3 : (c.chainLeft p).val ≤ s.val := by omega
    have hs4 : s.val ≤ 2 * n - 1 := by omega
    have h2 : c s = c p := hall s hs3 hs4
    exact hsstart (h1.trans h2.symm)
  have hmaxle : ((chainStarts c).max' hne).val ≤ (c.chainLeft p).val := by
    have h' := Finset.max'_le (chainStarts c) hne (c.chainLeft p)
      (fun y hy => Fin.le_def.mpr (hle y hy))
    exact h'
  have hlemax : (c.chainLeft p).val ≤ ((chainStarts c).max' hne).val := by
    have := Finset.le_max' (chainStarts c) (c.chainLeft p) ha_mem
    exact this
  omega

/-! ### The operation is a rotation -/

/-- Rotate the positions of a row by `a`. -/
def rotFin (a : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(i.val + a) % (2 * n), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

theorem rotFin_apply (a : ℕ) (i : Fin (2 * n)) :
    (rotFin a i).val = (i.val + a) % (2 * n) := rfl

theorem operation_apply {c : Row n} {p : Fin (2 * n)}
    (hcr : (c.chainRight p).val = 2 * n - 1) (hn : 0 < n) (i : Fin (2 * n)) :
    c.operation p i = c (rotFin (c.chainLeft p).val i) := by
  simp only [Row.operation, Row.move]
  have hbi : ¬ (c.chainRight p < i) := by
    rw [Fin.lt_def, not_lt]
    omega
  rw [if_neg hbi]
  have h1 : (c.chainRight p).val + 1 = 2 * n := by omega
  simp only [h1]
  rfl

/-- If `0 < x < N` then `(x + (N-1)) % N = x - 1`. -/
theorem add_pred_mod {N x : ℕ} (hN : 0 < N) (hxN : x < N) (hx : 0 < x) :
    (x + (N - 1)) % N = x - 1 := by
  have h : x + (N - 1) = (x - 1) + N := by omega
  rw [h, show (x - 1) + N = (x - 1) + 1 * N from by ring, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega)]

/-- Without the end coins differing, the linear and cyclic chain starts agree. -/
theorem isChainStart_iff_isCycStart {c : Row n} (hn : 0 < n)
    (hend : c ⟨0, by omega⟩ ≠ c ⟨2 * n - 1, by omega⟩) (i : Fin (2 * n)) :
    IsChainStart c i ↔ IsCycStart c i := by
  have hN : 0 < 2 * n := by omega
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, hN⟩ := Fin.ext h0
    subst hi
    constructor
    · intro _
      have hfin : (⟨(0 + (2 * n - 1)) % (2 * n), Nat.mod_lt _ hN⟩ : Fin (2 * n)) =
          ⟨2 * n - 1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_mk]
        rw [Nat.zero_add, Nat.mod_eq_of_lt]; omega
      show c _ ≠ c _
      rw [hfin]
      exact Ne.symm hend
    · intro _
      exact Or.inl rfl
  · have hi0 : 0 < i.val := Nat.pos_of_ne_zero h0
    have hfin : (⟨(i.val + (2 * n - 1)) % (2 * n), Nat.mod_lt _ hN⟩ : Fin (2 * n)) =
        ⟨i.val - 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk]
      exact add_pred_mod hN i.isLt hi0
    unfold IsChainStart IsCycStart
    rw [hfin]
    simp only [h0, false_or]

theorem isCycStart_operation {c : Row n} {p : Fin (2 * n)}
    (hcr : (c.chainRight p).val = 2 * n - 1) (hn : 0 < n) (i : Fin (2 * n)) :
    IsCycStart (c.operation p) i ↔ IsCycStart c (rotFin (c.chainLeft p).val i) := by
  have hN : 0 < 2 * n := by omega
  have hstep : rotFin (c.chainLeft p).val ⟨(i.val + (2 * n - 1)) % (2 * n), Nat.mod_lt _ hN⟩
      = ⟨((rotFin (c.chainLeft p).val i).val + (2 * n - 1)) % (2 * n), Nat.mod_lt _ hN⟩ := by
    apply Fin.ext
    simp only [rotFin_apply]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  unfold IsCycStart
  rw [operation_apply hcr hn, operation_apply hcr hn, hstep]

theorem operation_end_ne {c : Row n} {p : Fin (2 * n)}
    (hcr : (c.chainRight p).val = 2 * n - 1) (hn : 0 < n)
    (hend : c ⟨0, by omega⟩ ≠ c ⟨2 * n - 1, by omega⟩) :
    (c.operation p) ⟨0, by omega⟩ ≠ (c.operation p) ⟨2 * n - 1, by omega⟩ := by
  have hN : 0 < 2 * n := by omega
  have hcN : c ⟨2 * n - 1, by omega⟩ = c p := by
    apply chainRight_prop c p
    · have h := le_chainRight c p; rw [hcr] at h; omega
    · rw [hcr]
  have ha_pos : 0 < (c.chainLeft p).val := by
    rcases Nat.eq_zero_or_pos (c.chainLeft p).val with h | h
    · exfalso
      have hle : c.chainLeft p = ⟨0, hN⟩ := Fin.ext h
      have hc0 : c ⟨0, hN⟩ = c p := by rw [← hle]; exact chainLeft_eq c p
      exact hend (hc0.trans hcN.symm)
    · exact h
  have ha_ne : c ⟨(c.chainLeft p).val - 1, by omega⟩ ≠ c (c.chainLeft p) := by
    have h := isChainStart_chainLeft c p
    unfold IsChainStart at h
    rcases h with h | h
    · omega
    · exact h
  rw [operation_apply hcr hn, operation_apply hcr hn]
  have h0 : rotFin (c.chainLeft p).val ⟨0, hN⟩ = c.chainLeft p := by
    apply Fin.ext
    show ((0 : ℕ) + (c.chainLeft p).val) % (2 * n) = (c.chainLeft p).val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (c.chainLeft p).isLt]
  have h1 : rotFin (c.chainLeft p).val ⟨2 * n - 1, Nat.sub_lt hN Nat.one_pos⟩
      = ⟨(c.chainLeft p).val - 1, by omega⟩ := by
    apply Fin.ext
    show ((2 * n - 1) + (c.chainLeft p).val) % (2 * n) = (c.chainLeft p).val - 1
    rw [show 2 * n - 1 + (c.chainLeft p).val = (c.chainLeft p).val + (2 * n - 1) from by omega]
    exact add_pred_mod hN (c.chainLeft p).isLt ha_pos
  rw [h0, h1]
  exact Ne.symm ha_ne

/-- The operation rotates the chain starts: the chain starts of the image are the chain
starts of the source, rotated by the left end of the moved chain. -/
theorem isChainStart_operation {c : Row n} {p : Fin (2 * n)}
    (hcr : (c.chainRight p).val = 2 * n - 1) (hn : 0 < n)
    (hend : c ⟨0, by omega⟩ ≠ c ⟨2 * n - 1, by omega⟩) (i : Fin (2 * n)) :
    IsChainStart (c.operation p) i ↔ IsChainStart c (rotFin (c.chainLeft p).val i) := by
  have hN : 0 < 2 * n := by omega
  rw [isChainStart_iff_isCycStart hn (operation_end_ne hcr hn hend) i]
  rw [isCycStart_operation hcr hn i]
  exact (isChainStart_iff_isCycStart hn hend (rotFin (c.chainLeft p).val i)).symm

/-! ### The maximum of a finite set of naturals -/

/-- Maximum of a finite set of naturals (`0` for the empty set). -/
def supNat (s : Finset ℕ) : ℕ := s.sup id

theorem le_supNat {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ supNat s :=
  Finset.le_sup (f := id) hx

theorem supNat_le {s : Finset ℕ} {x : ℕ} (h : ∀ y ∈ s, y ≤ x) : supNat s ≤ x :=
  Finset.sup_le_iff.mpr h

theorem supNat_eq_max' {s : Finset ℕ} (h : s.Nonempty) : supNat s = s.max' h := by
  apply le_antisymm
  · exact supNat_le (fun y hy => Finset.le_max' s y hy)
  · exact Finset.max'_le s h _ (fun y hy => le_supNat hy)

theorem supNat_mem {s : Finset ℕ} (h : s.Nonempty) : supNat s ∈ s := by
  rw [supNat_eq_max' h]
  exact Finset.max'_mem _ _

/-- The maximum element of `S` that is below `B` (`0` if there is none). -/
def predS (S : Finset ℕ) (B : ℕ) : ℕ := supNat (S.filter (fun s => s < B))

theorem predS_mem {S : Finset ℕ} {B : ℕ} (h0 : 0 ∈ S) (hB : 0 < B) : predS S B ∈ S := by
  have hne : (S.filter (fun s => s < B)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨h0, hB⟩⟩
  exact (Finset.mem_filter.mp (supNat_mem hne)).1

theorem predS_lt {S : Finset ℕ} {B : ℕ} (h0 : 0 ∈ S) (hB : 0 < B) : predS S B < B := by
  have hne : (S.filter (fun s => s < B)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨h0, hB⟩⟩
  exact (Finset.mem_filter.mp (supNat_mem hne)).2

theorem le_predS {S : Finset ℕ} {B s : ℕ} (hs : s ∈ S) (hsB : s < B) : s ≤ predS S B :=
  le_supNat (Finset.mem_filter.mpr ⟨hs, hsB⟩)

/-- The maximum of a set of naturals rotated by `N - 0`. -/
theorem supNat_image_rot_zero {S : Finset ℕ} {N : ℕ} (hbd : ∀ s ∈ S, s < N) :
    supNat (S.image (fun s => (s + (N - 0)) % N)) = supNat S := by
  have hfun : ∀ s ∈ S, (s + (N - 0)) % N = s := by
    intro s hs
    rw [Nat.sub_zero]
    have h : s + N = s + 1 * N := by ring
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hbd s hs)]
  rw [Finset.image_congr hfun]
  simp

theorem supNat_image_rot_pos {S : Finset ℕ} {N B : ℕ} (hN : 0 < N)
    (h0 : 0 ∈ S) (hbd : ∀ s ∈ S, s < N) (hB0 : 0 < B) (hBN : B < N) :
    supNat (S.image (fun s => (s + (N - B)) % N)) =
      supNat (S.filter (fun s => s < B)) + (N - B) := by
  set T := S.filter (fun s => s < B) with hTdef
  have hTne : T.Nonempty := ⟨0, by simp [hTdef, h0, hB0]⟩
  have hqT : supNat T ∈ T := supNat_mem hTne
  have hqS : supNat T ∈ S := (Finset.mem_filter.mp hqT).1
  have hqB : supNat T < B := (Finset.mem_filter.mp hqT).2
  apply le_antisymm
  · apply supNat_le
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have hsN : s < N := hbd s hs
    by_cases hsB : s < B
    · have hmod : (s + (N - B)) % N = s + (N - B) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hle : s ≤ supNat T := le_supNat (Finset.mem_filter.mpr ⟨hs, hsB⟩)
      omega
    · have hsB' : B ≤ s := by omega
      have hmod : (s + (N - B)) % N = s - B := by
        rw [Nat.mod_eq_sub_mod (by omega : N ≤ s + (N - B))]
        have harith : s + (N - B) - N = s - B := by omega
        rw [harith, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
  · have hqval : (supNat T + (N - B)) % N = supNat T + (N - B) :=
      Nat.mod_eq_of_lt (by omega)
    have hle := le_supNat (s := S.image (fun s => (s + (N - B)) % N))
      (x := (supNat T + (N - B)) % N) (Finset.mem_image.mpr ⟨supNat T, hqS, rfl⟩)
    omega

/-- The maximum of a set of naturals rotated by `N - B`. -/
theorem supNat_image_rot {S : Finset ℕ} {N B : ℕ} (hN : 0 < N)
    (h0 : 0 ∈ S) (hbd : ∀ s ∈ S, s < N) (hBN : B < N) :
    supNat (S.image (fun s => (s + (N - B)) % N)) =
      if B = 0 then supNat S else supNat (S.filter (fun s => s < B)) + (N - B) := by
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB
    rw [if_pos rfl]
    exact supNat_image_rot_zero hbd
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hB)]
    exact supNat_image_rot_pos hN h0 hbd hB hBN

/-- Membership in a rotated set of naturals. -/
theorem mem_image_rot {S : Finset ℕ} {N B z : ℕ} (hN : 0 < N) (hB : B < N)
    (hS : ∀ s ∈ S, s < N) :
    z ∈ S.image (fun s => (s + (N - B)) % N) ↔ z < N ∧ (z + B) % N ∈ S := by
  constructor
  · intro hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hsN : s < N := hS s hs
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    have harith : s + (N - B) + B = s + N := by omega
    rw [Nat.mod_add_mod (s + (N - B)) N B, harith,
      show s + N = s + 1 * N from by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsN]
    exact hs
  · rintro ⟨hzN, hzS⟩
    rw [Finset.mem_image]
    refine ⟨(z + B) % N, hzS, ?_⟩
    have h1 : ((z + B) % N + (N - B)) % N = (z + B + (N - B)) % N :=
      Nat.mod_add_mod (z + B) N (N - B)
    have h2 : z + B + (N - B) = z + N := by omega
    rw [h1, h2, show z + N = z + 1 * N from by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hzN]

/-- The value set of the chain starts of a row. -/
theorem supNat_chainStartVals (c : Row n) (hne : (chainStarts c).Nonempty) :
    supNat ((chainStarts c).image Fin.val) = ((chainStarts c).max' hne).val := by
  apply le_antisymm
  · apply supNat_le
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Fin.le_def.mp (Finset.le_max' _ _ hi)
  · have hmem : ((chainStarts c).max' hne).val ∈ (chainStarts c).image Fin.val :=
      Finset.mem_image.mpr ⟨_, Finset.max'_mem _ _, rfl⟩
    exact le_supNat hmem

/-! ### The descending walk through the chain starts -/

/-- The descending sequence through `S` starting at its maximum, then `0` again. -/
def Bseq (S : Finset ℕ) (M0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if Bseq S M0 j = 0 then M0 else predS S (Bseq S M0 j)

@[simp] theorem Bseq_zero (S : Finset ℕ) (M0 : ℕ) : Bseq S M0 0 = 0 := rfl

theorem Bseq_succ (S : Finset ℕ) (M0 : ℕ) (j : ℕ) :
    Bseq S M0 (j + 1) = if Bseq S M0 j = 0 then M0 else predS S (Bseq S M0 j) := rfl

theorem Bseq_mem {S : Finset ℕ} {M0 : ℕ} (hM0 : M0 = supNat S) (h0 : 0 ∈ S) :
    ∀ j, Bseq S M0 j ∈ S := by
  intro j
  induction j with
  | zero => simpa [Bseq] using h0
  | succ j ih =>
    rw [Bseq_succ]
    by_cases h : Bseq S M0 j = 0
    · rw [if_pos h, hM0]
      exact supNat_mem ⟨0, h0⟩
    · rw [if_neg h]
      exact predS_mem h0 (Nat.pos_of_ne_zero h)

theorem Bseq_lt {S : Finset ℕ} {M0 N : ℕ} (hM0 : M0 = supNat S) (h0 : 0 ∈ S)
    (hbd : ∀ s ∈ S, s < N) : ∀ j, Bseq S M0 j < N :=
  fun j => hbd _ (Bseq_mem hM0 h0 j)

theorem orderEmb_zero {S : Finset ℕ} {m : ℕ} (h : S.card = m) (h0 : 0 ∈ S) (hm : 0 < m) :
    S.orderEmbOfFin h ⟨0, hm⟩ = 0 := by
  rw [Finset.orderEmbOfFin_zero h hm]
  exact le_antisymm (Finset.min'_le _ _ h0) (Nat.zero_le _)

theorem orderEmb_succ {S : Finset ℕ} {m : ℕ} (h : S.card = m) {i : Fin m}
    (hi : 0 < i.val) :
    predS S (S.orderEmbOfFin h i) = S.orderEmbOfFin h ⟨i.val - 1, by omega⟩ := by
  set e := S.orderEmbOfFin h with he
  have hlt : e ⟨i.val - 1, by omega⟩ < e i := by
    apply e.strictMono
    simp only [Fin.lt_def, Fin.val_mk]
    omega
  apply le_antisymm
  · have hne : (S.filter (fun s => s < e i)).Nonempty :=
      ⟨e ⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S h _, hlt⟩⟩
    have hp := supNat_mem hne
    have hpS : predS S (e i) ∈ S := (Finset.mem_filter.mp hp).1
    have hrange : predS S (e i) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hpS
    obtain ⟨k, hk⟩ := hrange
    have hkB : e k < e i := by rw [hk]; exact (Finset.mem_filter.mp hp).2
    have hki : k < i := by
      by_contra hcon
      push_neg at hcon
      have hle : e i ≤ e k := e.monotone hcon
      omega
    have hkval : k.val ≤ i.val - 1 := by
      have := hki
      simp only [Fin.lt_def] at this
      omega
    have hmont : e k ≤ e ⟨i.val - 1, by omega⟩ := by
      apply e.monotone
      simp only [Fin.le_def, Fin.val_mk]
      exact hkval
    rw [← hk]
    exact hmont
  · exact le_predS (Finset.orderEmbOfFin_mem S h _) hlt

theorem Bseq_eq_orderEmb {S : Finset ℕ} {m : ℕ} (hcard : S.card = m) (h0 : 0 ∈ S)
    (hm : 0 < m) :
    ∀ (j : ℕ), (hj1 : 1 ≤ j) → (hjm : j ≤ m) →
      Bseq S (supNat S) j = S.orderEmbOfFin hcard ⟨m - j, Nat.sub_lt hm (by omega)⟩ := by
  intro j
  induction j with
  | zero => intro h1 _; omega
  | succ k ih =>
    intro hk1 hkm
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      rw [Bseq_succ, Bseq_zero, if_pos rfl]
      rw [supNat_eq_max' ⟨0, h0⟩, Finset.orderEmbOfFin_last hcard hm]
    · have ihk := ih hkpos (by omega)
      have hbk_ne : Bseq S (supNat S) k ≠ 0 := by
        rw [ihk]
        intro hz
        have he0 : S.orderEmbOfFin hcard ⟨0, hm⟩ = 0 := orderEmb_zero hcard h0 hm
        have heq : (⟨m - k, Nat.sub_lt hm (by omega)⟩ : Fin m) = ⟨0, hm⟩ := by
          apply (S.orderEmbOfFin hcard).injective
          rw [hz, he0]
        have := congrArg Fin.val heq
        simp only [Fin.val_mk] at this
        omega
      rw [Bseq_succ, if_neg hbk_ne, ihk]
      rw [orderEmb_succ hcard (i := ⟨m - k, Nat.sub_lt hm (by omega)⟩) (by simp; omega)]
      congr 1

/-- Telescoping sum of a decreasing sequence of naturals. -/
theorem sum_range_tsub_antitone {f : ℕ → ℕ} :
    ∀ n, (∀ i, i < n → f (i + 1) ≤ f i) →
      ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [Finset.sum_range_succ, ih (fun i hi => h i (by omega))]
    have hmono : ∀ k, k ≤ n + 1 → f k ≤ f 0 := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ihk => intro hk; exact le_trans (h k (by omega)) (ihk (by omega))
    have hfn1 : f (n + 1) ≤ f n := h n (by omega)
    have hfn0 : f n ≤ f 0 := hmono n (by omega)
    omega

/-! ### The sum of the last-chain lengths over one full rotation -/

/-- If from time `T'` on the chain containing position `k-1` is the last chain, the chain
count is the constant `m ≥ 4` and the end coins differ, then the last-chain lengths over
`m` consecutive steps sum to `2n`. -/
theorem sum_lastChain {n : ℕ} (hn : 0 < n) (c : ℕ → Row n) (p : Fin (2 * n)) (T' m : ℕ)
    (hstep : ∀ t, c (t + 1) = (c t).operation p)
    (hcr : ∀ t, T' ≤ t → ((c t).chainRight p).val = 2 * n - 1)
    (hcard : ∀ t, T' ≤ t → (chainStarts (c t)).card = m)
    (hend : ∀ t, T' ≤ t → c t ⟨0, by omega⟩ ≠ c t ⟨2 * n - 1, by omega⟩)
    (hm : 4 ≤ m) :
    ∑ j ∈ Finset.range m, (2 * n - ((c (T' + j)).chainLeft p).val) = 2 * n := by
  have hN : 0 < 2 * n := by omega
  have hm0 : 0 < m := by omega
  set S0 : Finset ℕ := (chainStarts (c T')).image Fin.val with hS0def
  have hS0card : S0.card = m := by
    rw [hS0def, Finset.card_image_of_injective _ Fin.val_injective, hcard T' le_rfl]
  have hS0mem : 0 ∈ S0 := by
    rw [hS0def, Finset.mem_image]
    exact ⟨⟨0, hN⟩, by rw [mem_chainStarts]; exact Or.inl rfl, rfl⟩
  have hS0bdd : ∀ s ∈ S0, s < 2 * n := by
    intro s hs
    rw [hS0def, Finset.mem_image] at hs
    obtain ⟨i, -, rfl⟩ := hs
    exact i.isLt
  set M0 : ℕ := supNat S0 with hM0def
  have hBlt : ∀ j, (Bseq S0 M0) j < 2 * n := Bseq_lt hM0def hS0mem hS0bdd
  have hsupVal : ∀ t, T' ≤ t →
      supNat ((chainStarts (c t)).image Fin.val) = ((c t).chainLeft p).val := by
    intro t ht
    have hne : (chainStarts (c t)).Nonempty :=
      Finset.card_pos.mp (by rw [hcard t ht]; omega)
    rw [supNat_chainStartVals _ hne, max_chainStarts (hcr t ht) hne]
  set Sv : ℕ → Finset ℕ := fun j => (chainStarts (c (T' + j))).image Fin.val with hSvdef
  set aj : ℕ → ℕ := fun j => ((c (T' + j)).chainLeft p).val with hajdef
  have haj_sup : ∀ j, aj j = supNat (Sv j) := by
    intro j
    exact (hsupVal (T' + j) (by omega)).symm
  -- the value set of the chain starts is a rotation of `S0`
  have hSv_chars : ∀ j, ∀ z, z ∈ Sv j ↔ z < 2 * n ∧ (z + (Bseq S0 M0) j) % (2 * n) ∈ S0 := by
    intro j
    induction j with
    | zero =>
      intro z
      have hB0 : (Bseq S0 M0) 0 = 0 := Bseq_zero S0 M0
      constructor
      · intro hz
        have hzS : z ∈ S0 := by simpa [hSvdef, hS0def] using hz
        exact ⟨hS0bdd z hzS, by rw [hB0, Nat.add_zero, Nat.mod_eq_of_lt (hS0bdd z hzS)]; exact hzS⟩
      · rintro ⟨hzN, hzS⟩
        rw [hB0, Nat.add_zero, Nat.mod_eq_of_lt hzN] at hzS
        simpa [hSvdef, hS0def] using hzS
    | succ j ih =>
      intro z
      have hstepj : c (T' + (j + 1)) = (c (T' + j)).operation p := by
        have h : T' + (j + 1) = T' + j + 1 := by omega
        rw [h, hstep]
      have hcrj : ((c (T' + j)).chainRight p).val = 2 * n - 1 := hcr (T' + j) (by omega)
      have hhe : c (T' + j) ⟨0, by omega⟩ ≠ c (T' + j) ⟨2 * n - 1, by omega⟩ :=
        hend (T' + j) (by omega)
      have hrot : ∀ i : Fin (2 * n),
          (i ∈ chainStarts (c (T' + (j + 1))) ↔ rotFin (aj j) i ∈ chainStarts (c (T' + j))) := by
        intro i
        rw [mem_chainStarts, mem_chainStarts, hstepj]
        exact isChainStart_operation hcrj hn hhe i
      have hz_iff : z ∈ Sv (j + 1) ↔
          z < 2 * n ∧ ((z + aj j) % (2 * n)) ∈ Sv j := by
        constructor
        · intro hz
          rw [hSvdef, Finset.mem_image] at hz
          obtain ⟨i, hi, hival⟩ := hz
          have hri := (hrot i).mp hi
          refine ⟨by omega, ?_⟩
          rw [hSvdef, Finset.mem_image]
          exact ⟨rotFin (aj j) i, hri, by rw [rotFin_apply, hival]⟩
        · rintro ⟨hzN, hz⟩
          rw [hSvdef, Finset.mem_image] at hz
          obtain ⟨i, hi, hival⟩ := hz
          have hback : rotFin (aj j) ⟨z, hzN⟩ ∈ chainStarts (c (T' + j)) := by
            have hfin : rotFin (aj j) ⟨z, hzN⟩ = i := by
              apply Fin.ext
              rw [rotFin_apply, hival]
            rw [hfin]; exact hi
          rw [hSvdef, Finset.mem_image]
          exact ⟨⟨z, hzN⟩, (hrot ⟨z, hzN⟩).mpr hback, rfl⟩
      have hkeyj : (aj j + (Bseq S0 M0) j) % (2 * n) = (Bseq S0 M0) (j + 1) := by
        rw [haj_sup j]
        have himg : Sv j = S0.image (fun s => (s + (2 * n - (Bseq S0 M0) j)) % (2 * n)) := by
          ext w
          rw [ih w, mem_image_rot hN (hBlt j) hS0bdd]
        rw [himg, supNat_image_rot hN hS0mem hS0bdd (hBlt j), Bseq_succ]
        by_cases hj : (Bseq S0 M0) j = 0
        · rw [if_pos hj, if_pos hj, hj, Nat.add_zero]
          have hM0lt : supNat S0 < 2 * n := hS0bdd _ (supNat_mem ⟨0, hS0mem⟩)
          rw [Nat.mod_eq_of_lt hM0lt]
        · rw [if_neg hj, if_neg hj]
          have hpredN : predS S0 ((Bseq S0 M0) j) < 2 * n :=
            lt_trans (predS_lt hS0mem (Nat.pos_of_ne_zero hj)) (hBlt j)
          have harith : predS S0 ((Bseq S0 M0) j) + (2 * n - (Bseq S0 M0) j) + (Bseq S0 M0) j = predS S0 ((Bseq S0 M0) j) + 2 * n := by
            rw [Nat.add_assoc, Nat.sub_add_cancel (le_of_lt (hBlt j))]
          have hpred_eq : supNat (S0.filter (fun s => s < (Bseq S0 M0) j)) = predS S0 ((Bseq S0 M0) j) := rfl
          rw [hpred_eq, harith,
            show predS S0 ((Bseq S0 M0) j) + 2 * n = predS S0 ((Bseq S0 M0) j) + 1 * (2 * n) from by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpredN]
      rw [hz_iff]
      have hA : ((z + aj j) % (2 * n) + (Bseq S0 M0) j) % (2 * n) = (z + (Bseq S0 M0) (j + 1)) % (2 * n) := by
        rw [Nat.mod_add_mod]
        have h2 : (z + aj j + (Bseq S0 M0) j) % (2 * n) = (z + (Bseq S0 M0) (j + 1)) % (2 * n) := by
          rw [show z + aj j + (Bseq S0 M0) j = z + (aj j + (Bseq S0 M0) j) from by omega,
            ← Nat.add_mod_mod z (aj j + (Bseq S0 M0) j) (2 * n), hkeyj]
        exact h2
      constructor
      · rintro ⟨hzN, hz⟩
        obtain ⟨-, hzS⟩ := (ih ((z + aj j) % (2 * n))).mp hz
        refine ⟨hzN, ?_⟩
        rwa [hA] at hzS
      · rintro ⟨hzN, hzS⟩
        refine ⟨hzN, ?_⟩
        rw [← hA] at hzS
        exact (ih ((z + aj j) % (2 * n))).mpr ⟨Nat.mod_lt _ hN, hzS⟩
  have hSv_img : ∀ j, Sv j = S0.image (fun s => (s + (2 * n - (Bseq S0 M0) j)) % (2 * n)) := by
    intro j
    ext z
    rw [hSv_chars j z, mem_image_rot hN (hBlt j) hS0bdd]
  -- the maximal chain start of step `j`
  have haj_eq : ∀ j, aj j =
      if (Bseq S0 M0) j = 0 then M0 else predS S0 ((Bseq S0 M0) j) + (2 * n - (Bseq S0 M0) j) := by
    intro j
    rw [haj_sup j, hSv_img j, supNat_image_rot hN hS0mem hS0bdd (hBlt j), hM0def]
    rfl
  -- structure of the descending walk
  have hB1 : (Bseq S0 M0) 1 = M0 := by rw [Bseq_succ, Bseq_zero, if_pos rfl]
  have hBm : (Bseq S0 M0) m = 0 := by
    have hEq := Bseq_eq_orderEmb hS0card hS0mem hm0 m (by omega) le_rfl
    rw [hEq]
    have hfin : (⟨m - m, Nat.sub_lt hm0 (by omega)⟩ : Fin m) = ⟨0, hm0⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk, Nat.sub_self]
    rw [hfin]
    exact orderEmb_zero hS0card hS0mem hm0
  have hBpos : ∀ j, 1 ≤ j → j ≤ m - 1 → 0 < (Bseq S0 M0) j := by
    intro j hj1 hjm
    have hEq := Bseq_eq_orderEmb hS0card hS0mem hm0 j hj1 (by omega)
    rw [hEq]
    have h0eq : S0.orderEmbOfFin hS0card ⟨0, hm0⟩ = 0 := orderEmb_zero hS0card hS0mem hm0
    have hlt : (⟨0, hm0⟩ : Fin m) < ⟨m - j, Nat.sub_lt hm0 (by omega)⟩ := by
      simp only [Fin.lt_def, Fin.val_mk, Fin.zero_eta]
      omega
    have hstep := (S0.orderEmbOfFin hS0card).strictMono hlt
    rw [h0eq] at hstep
    exact hstep
  have hBdec : ∀ j, 1 ≤ j → j ≤ m - 1 → (Bseq S0 M0) (j + 1) ≤ (Bseq S0 M0) j := by
    intro j hj1 hjm
    have hpos : 0 < (Bseq S0 M0) j := hBpos j hj1 hjm
    rw [Bseq_succ, if_neg (Nat.pos_iff_ne_zero.mp hpos)]
    exact le_of_lt (predS_lt hS0mem hpos)
  have hell : ∀ j, 1 ≤ j → j ≤ m - 1 → 2 * n - aj j = (Bseq S0 M0) j - (Bseq S0 M0) (j + 1) := by
    intro j hj1 hjm
    have hpos : 0 < (Bseq S0 M0) j := hBpos j hj1 hjm
    have hajeq := haj_eq j
    rw [if_neg (Nat.pos_iff_ne_zero.mp hpos)] at hajeq
    rw [Bseq_succ, if_neg (Nat.pos_iff_ne_zero.mp hpos)]
    rw [hajeq]
    have hpred : predS S0 ((Bseq S0 M0) j) < (Bseq S0 M0) j := predS_lt hS0mem hpos
    have hBN : (Bseq S0 M0) j < 2 * n := hBlt j
    omega
  have hell0 : 2 * n - aj 0 = 2 * n - M0 := by
    rw [haj_sup 0]
    have hSv0 : Sv 0 = S0 := by
      rw [hSvdef, hS0def]
      simp
    rw [hSv0, hM0def]
  -- splitting the sum
  have hsplit : ∑ j ∈ Finset.range m, (2 * n - aj j) =
      (2 * n - aj 0) + ∑ j ∈ Finset.range (m - 1), (2 * n - aj (j + 1)) := by
    conv_lhs => rw [show m = (m - 1) + 1 from by omega]
    rw [Finset.sum_range_succ']
    omega
  have hsum2 : ∑ j ∈ Finset.range (m - 1), (2 * n - aj (j + 1)) = M0 := by
    have hcongr : ∑ j ∈ Finset.range (m - 1), (2 * n - aj (j + 1)) =
        ∑ j ∈ Finset.range (m - 1), ((Bseq S0 M0) (j + 1) - (Bseq S0 M0) (j + 2)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have := hell (j + 1) (by omega) (by omega)
      simpa [Nat.add_assoc] using this
    rw [hcongr]
    have htel := sum_range_tsub_antitone (f := fun j => (Bseq S0 M0) (j + 1)) (m - 1)
      (fun i hi => by
        have := hBdec (i + 1) (by omega) (by omega)
        simpa [Nat.add_assoc] using this)
    rw [htel]
    have hBm' : (Bseq S0 M0) ((m - 1) + 1) = 0 := by rw [show (m - 1) + 1 = m from by omega]; exact hBm
    rw [hB1, hBm', Nat.sub_zero]
  rw [hsplit, hell0, hsum2]
  have hM0le : M0 ≤ 2 * n := le_of_lt (hS0bdd M0 (supNat_mem ⟨0, hS0mem⟩))
  omega

end Submission.Obl.rotation_period_sum

theorem Submission.rotation_period_sum : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (c : ℕ → Imo2022P1.Row n) (T T' m : ℕ), (∀ t : ℕ, c (t + 1) = Imo2022P1.Row.operationOneBased hk1 hkn (c t)) → (∀ t : ℕ, T ≤ t → ((Imo2022P1.Row.chainRight (c t) ⟨k - 1, by omega⟩ : ℕ) = 2 * n - 1)) → T ≤ T' → 4 ≤ m → (∀ t : ℕ, T' ≤ t → ((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) => i.val = 0 ∨ c t ⟨i.val - 1, by omega⟩ ≠ c t i)).card = m) → (∀ t : ℕ, T' ≤ t → c t ⟨0, by omega⟩ ≠ c t ⟨2 * n - 1, by omega⟩) → (∀ t : ℕ, T' ≤ t → 2 * n - k + 1 ≤ 2 * n - ((Imo2022P1.Row.chainLeft (c t) ⟨k - 1, by omega⟩ : ℕ))) → m * (2 * n - k + 1) ≤ 2 * n := by
  intro n k hk1 hkn c T T' m hstep hlast hTT' hm4 hchain hend hlen
  have hn : 0 < n := by omega
  let p : Fin (2 * n) := ⟨k - 1, by omega⟩
  have hstep' : ∀ t, c (t + 1) = (c t).operation p := by
    intro t
    rw [hstep t]
    rfl
  have hcr : ∀ t, T' ≤ t → ((c t).chainRight p).val = 2 * n - 1 := by
    intro t ht
    exact hlast t (le_trans hTT' ht)
  have hcard : ∀ t, T' ≤ t → (Submission.Obl.rotation_period_sum.chainStarts (c t)).card = m := by
    intro t ht
    simpa [Submission.Obl.rotation_period_sum.chainStarts] using hchain t ht
  have hend' : ∀ t, T' ≤ t →
      c t ⟨0, by omega⟩ ≠ c t ⟨2 * n - 1, by omega⟩ := hend
  have hsum := Submission.Obl.rotation_period_sum.sum_lastChain hn c p T' m hstep' hcr hcard hend' hm4
  have hbound : m * (2 * n - k + 1) ≤
      ∑ j ∈ Finset.range m, (2 * n - ((c (T' + j)).chainLeft p).val) := by
    have h1 : ∑ j ∈ Finset.range m, (2 * n - k + 1) ≤
        ∑ j ∈ Finset.range m, (2 * n - ((c (T' + j)).chainLeft p).val) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hlen (T' + j) (by omega)
    have h2 : ∑ j ∈ Finset.range m, (2 * n - k + 1) = m * (2 * n - k + 1) := by
      rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    rwa [h2] at h1
  rw [hsum] at hbound
  exact hbound
