import Submission.WeakSequences

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix

namespace Submission.Helpers

def finLastDomain (m : ℕ) (j : Fin m) : Fin (Fin.last m).1 :=
  ⟨j.1, by
    change j.1 < m
    exact j.2⟩

@[simp]
lemma finLastDomain_val (m : ℕ) (j : Fin m) :
    (finLastDomain m j).1 = j.1 :=
  rfl

/-- A subset chain written in increasing-coordinate form. -/
def StrictSubsetChain {N m : ℕ} (bottom : SizedSubset N m) :=
  { rows : (r : Fin (m + 1)) → Fin r.1 → Fin N //
      (∀ r, StrictMono (rows r)) ∧
        (∀ j : Fin m,
          rows (Fin.last m) (finLastDomain m j) =
            sortedPositions bottom j) ∧
          ∀ i : Fin m,
            CoordinateInterlaces (rows i.castSucc) (rows i.succ) }

instance instFiniteStrictSubsetChain {N m : ℕ}
    (bottom : SizedSubset N m) :
    Finite (StrictSubsetChain bottom) :=
  Finite.of_injective (fun T => T.1) Subtype.val_injective

noncomputable instance instFintypeStrictSubsetChain {N m : ℕ}
    (bottom : SizedSubset N m) :
    Fintype (StrictSubsetChain bottom) :=
  Fintype.ofFinite _

def subsetChainToStrict {N m : ℕ} {bottom : SizedSubset N m}
    (T : SubsetChain N m bottom) :
    StrictSubsetChain bottom :=
  ⟨fun r => sortedPositions (T.1 r), by
    refine ⟨fun r => sortedPositions_strictMono (T.1 r), ?_, ?_⟩
    · intro j
      change
        sortedPositions (T.1 (Fin.last m))
            (finLastDomain m j) =
          sortedPositions bottom j
      rw [T.property.1]
      congr 1
    · intro i
      exact
        (subsetInterlaces_iff_coordinateInterlaces
          (T.1 i.castSucc) (T.1 i.succ)).1 (T.property.2 i)⟩

def strictToSubsetChain {N m : ℕ} {bottom : SizedSubset N m}
    (T : StrictSubsetChain bottom) :
    SubsetChain N m bottom :=
  ⟨fun r => strictRowToSubset ⟨T.1 r, T.property.1 r⟩, by
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      change Finset.image (T.1 (Fin.last m)) Finset.univ = bottom.1
      have hlast :
          T.1 (Fin.last m) = sortedPositions bottom := by
        funext j
        let jj : Fin m :=
          ⟨j.1, by
            exact j.2⟩
        change T.1 (Fin.last m) j = sortedPositions bottom jj
        rw [show j = finLastDomain m jj by
          apply Fin.ext
          rfl]
        exact T.property.2.1 jj
      rw [hlast]
      exact sortedPositions_image_univ bottom
    · intro i
      apply (subsetInterlaces_iff_coordinateInterlaces _ _).2
      change CoordinateInterlaces
        (sortedPositions (strictRowToSubset
          ⟨T.1 i.castSucc, T.property.1 i.castSucc⟩))
        (sortedPositions (strictRowToSubset
          ⟨T.1 i.succ, T.property.1 i.succ⟩))
      have key : ∀ {k : ℕ} (a : FinStrictRow N k) (b : FinStrictRow N (k + 1)),
          CoordinateInterlaces a.1 b.1 →
            CoordinateInterlaces (sortedPositions (strictRowToSubset a))
              (sortedPositions (strictRowToSubset b)) := by
        intro k a b h
        rw [sortedPositions_strictRowToSubset, sortedPositions_strictRowToSubset]
        exact h
      exact key ⟨T.1 i.castSucc, T.property.1 i.castSucc⟩ ⟨T.1 i.succ, T.property.1 i.succ⟩
        (T.property.2.2 i)⟩

@[simp]
lemma strictToSubsetChain_subsetChainToStrict
    {N m : ℕ} {bottom : SizedSubset N m}
    (T : SubsetChain N m bottom) :
    strictToSubsetChain (subsetChainToStrict T) = T := by
  apply Subtype.ext
  funext r
  exact (sizedSubsetStrictRowEquiv N r.1).left_inv (T.1 r)

@[simp]
lemma subsetChainToStrict_strictToSubsetChain
    {N m : ℕ} {bottom : SizedSubset N m}
    (T : StrictSubsetChain bottom) :
    subsetChainToStrict (strictToSubsetChain T) = T := by
  apply Subtype.ext
  funext r
  exact sortedPositions_strictRowToSubset
    ⟨T.1 r, T.property.1 r⟩

def subsetStrictChainEquiv {N m : ℕ} (bottom : SizedSubset N m) :
    SubsetChain N m bottom ≃ StrictSubsetChain bottom where
  toFun := subsetChainToStrict
  invFun := strictToSubsetChain
  left_inv := strictToSubsetChain_subsetChainToStrict
  right_inv := subsetChainToStrict_strictToSubsetChain

/-- The zero-based bottom row
`0,1,...,n-1,n+R` in the universe `Fin (n+R+1)`. -/
def extendedBottomRow (n R : ℕ) :
    Fin (n + 1) → Fin (n + R + 1) :=
  fun i =>
    if hi : i.1 < n then ⟨i.1, by omega⟩
    else ⟨n + R, by omega⟩

lemma extendedBottomRow_strictMono (n R : ℕ) :
    StrictMono (extendedBottomRow n R) := by
  intro i j hij
  simp only [extendedBottomRow]
  split_ifs with hi hj
  · exact Fin.mk_lt_mk.mpr hij
  · apply Fin.mk_lt_mk.mpr
    omega
  · exfalso
    omega
  · exfalso
    omega

def extendedBottom (n R : ℕ) :
    SizedSubset (n + R + 1) (n + 1) :=
  strictRowToSubset
    ⟨extendedBottomRow n R, extendedBottomRow_strictMono n R⟩

@[simp]
lemma sortedPositions_extendedBottom (n R : ℕ) :
    sortedPositions (extendedBottom n R) = extendedBottomRow n R :=
  sortedPositions_strictRowToSubset
    ⟨extendedBottomRow n R, extendedBottomRow_strictMono n R⟩

def clampFin (n R : ℕ) (x : Fin (n + R + 1)) : Fin (n + 1) :=
  ⟨min x.1 n, by omega⟩

@[simp]
lemma clampFin_val (n R : ℕ) (x : Fin (n + R + 1)) :
    (clampFin n R x).1 = min x.1 n :=
  rfl

lemma clampFin_eq_of_lt {n R : ℕ} {x : Fin (n + R + 1)}
    (hx : x.1 < n) :
    (clampFin n R x).1 = x.1 := by
  simp [clampFin, Nat.min_eq_left hx.le]

@[simp]
lemma sortedPositions_fullSubset (N : ℕ) :
    sortedPositions (fullSubset N) = fun i => i := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro i
    simp [fullSubset]
  · exact fun _ _ h => h

lemma strictExtendedChain_nonlast_lt
    {n R : ℕ} (T : StrictSubsetChain (extendedBottom n R))
    (r : Fin (n + 2)) (j : Fin r.1)
    (hj : j.1 + 1 < r.1) :
    (T.1 r j).1 < n := by
  induction r using Fin.reverseInduction with
  | last =>
      let jj : Fin (n + 1) :=
        ⟨j.1, by
          exact j.2⟩
      change
        (T.1 (Fin.last (n + 1))
          (finLastDomain (n + 1) jj)).1 < n
      rw [T.property.2.1 jj]
      have hjn : j.1 < n := by
        change j.1 + 1 < n + 1 at hj
        omega
      simp [sortedPositions_extendedBottom, extendedBottomRow, jj, hjn]
  | cast i ih =>
      change j.1 + 1 < i.1 at hj
      have hjLower : j.succ.1 + 1 < i.succ.1 := by
        simp only [Fin.val_succ]
        omega
      have hlower := ih j.succ hjLower
      have hinter := (T.property.2.2 i j).2
      exact lt_of_le_of_lt hinter hlower

def clampedStrictRows {n R : ℕ}
    (T : StrictSubsetChain (extendedBottom n R))
    (r : Fin (n + 2)) : Fin r.1 → Fin (n + 1) :=
  fun j => clampFin n R (T.1 r j)

lemma clampedStrictRows_strictMono {n R : ℕ}
    (T : StrictSubsetChain (extendedBottom n R))
    (r : Fin (n + 2)) :
    StrictMono (clampedStrictRows T r) := by
  intro i j hij
  have hleft :
      (T.1 r i).1 < n :=
    strictExtendedChain_nonlast_lt T r i (by
      have hijVal : i.1 < j.1 := hij
      exact (Nat.add_one_le_iff.mpr hijVal).trans_lt j.2)
  have hstrict := T.property.1 r hij
  have hstrictVal : (T.1 r i).1 < (T.1 r j).1 := hstrict
  change min (T.1 r i).1 n < min (T.1 r j).1 n
  rw [Nat.min_eq_left hleft.le]
  exact Nat.lt_min.mpr ⟨hstrictVal, hleft⟩

lemma clampedStrictRows_interlaces {n R : ℕ}
    (T : StrictSubsetChain (extendedBottom n R))
    (i : Fin (n + 1)) :
    CoordinateInterlaces
      (clampedStrictRows T i.castSucc)
      (clampedStrictRows T i.succ) := by
  intro j
  have hinter := T.property.2.2 i j
  constructor
  · apply Fin.le_iff_val_le_val.mpr
    exact min_le_min
      (Fin.le_iff_val_le_val.mp hinter.1) le_rfl
  · apply Fin.le_iff_val_le_val.mpr
    exact min_le_min
      (Fin.le_iff_val_le_val.mp hinter.2) le_rfl

lemma clampedStrictRows_last {n R : ℕ}
    (T : StrictSubsetChain (extendedBottom n R)) :
    ∀ j : Fin (n + 1),
      clampedStrictRows T (Fin.last (n + 1))
          (finLastDomain (n + 1) j) =
        sortedPositions (fullSubset (n + 1)) j := by
  intro j
  rw [sortedPositions_fullSubset]
  apply Fin.ext
  change
    (clampFin n R
      (T.1 (Fin.last (n + 1))
        (finLastDomain (n + 1) j))).1 = j.1
  rw [T.property.2.1 j]
  simp only [sortedPositions_extendedBottom, clampFin_val]
  by_cases hjn : j.1 < n
  · rw [show extendedBottomRow n R j =
        ⟨j.1, by omega⟩ by simp [extendedBottomRow, hjn]]
    simp [Nat.min_eq_left hjn.le]
  · have hjval : j.1 = n := by omega
    rw [show extendedBottomRow n R j =
        ⟨n + R, by omega⟩ by simp [extendedBottomRow, hjn]]
    simp [hjval]

def clampStrictChain {n R : ℕ}
    (T : StrictSubsetChain (extendedBottom n R)) :
    StrictSubsetChain (fullSubset (n + 1)) :=
  ⟨clampedStrictRows T, by
    exact ⟨clampedStrictRows_strictMono T,
      clampedStrictRows_last T, clampedStrictRows_interlaces T⟩⟩

end Submission.Helpers
