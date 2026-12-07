import Submission.TerminalMatching

open scoped BigOperators symmDiff

namespace Submission.TorusChains

open Submission.TerminalFourier Submission.TerminalMatching

abbrev Bit := ZMod 2

abbrev FinChain (L : ℕ) := FinBond L → Bit

def horizontalPart {L : ℕ} (z : FinChain L) (p : FinSite L) : Bit :=
  z (Sum.inl p)

def verticalPart {L : ℕ} (z : FinChain L) (p : FinSite L) : Bit :=
  z (Sum.inr p)

def IsCycle {L : ℕ} [NeZero L] (z : FinChain L) : Prop :=
  ∀ p : FinSite L,
    horizontalPart z p + verticalPart z p +
        horizontalPart z (cyclicPred L p.1, p.2) +
        verticalPart z (p.1, cyclicPred L p.2) = 0

def faceBoundary {L : ℕ} [NeZero L]
    (c : FinSite L → Bit) : FinChain L
  | Sum.inl p => c p + c (p.1, cyclicPred L p.2)
  | Sum.inr p => c p + c (cyclicPred L p.1, p.2)

def horizontalLoop {L : ℕ} [NeZero L] (e : FinBond L) : Bit :=
  match e with
  | Sum.inl p => if p.2 = 0 then 1 else 0
  | Sum.inr _ => 0

def verticalLoop {L : ℕ} [NeZero L] (e : FinBond L) : Bit :=
  match e with
  | Sum.inl _ => 0
  | Sum.inr p => if p.1 = 0 then 1 else 0

def horizontalWinding {L : ℕ} [NeZero L] (z : FinChain L) : Bit :=
  ∑ y : Fin L, horizontalPart z (lastFin L, y)

def verticalWinding {L : ℕ} [NeZero L] (z : FinChain L) : Bit :=
  ∑ x : Fin L, verticalPart z (x, lastFin L)

/-- Sum over the strictly positive coordinates up to and including `x`.
Writing the summation backwards makes the successor calculation definitionally
simple. -/
def positivePrefix {L : ℕ} [NeZero L]
    (f : Fin L → Bit) (x : Fin L) : Bit :=
  ∑ k : Fin x.val,
    f ⟨x.val - k.val, by
      have hk := k.isLt
      have hx := x.isLt
      omega⟩

@[simp]
theorem positivePrefix_zero {L : ℕ} [NeZero L]
    (f : Fin L → Bit) :
    positivePrefix f 0 = 0 := by
  unfold positivePrefix
  exact Finset.sum_eq_zero fun k _ => absurd k.isLt (by simp)

theorem positivePrefix_succValue {L : ℕ} [NeZero L]
    (f : Fin L → Bit) (n : ℕ) (hn : n + 1 < L) :
    positivePrefix f ⟨n + 1, hn⟩ =
      f ⟨n + 1, hn⟩ +
        positivePrefix f ⟨n, Nat.lt_trans (Nat.lt_succ_self n) hn⟩ := by
  rw [positivePrefix, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero]
  congr 1
  rw [positivePrefix]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg f
  apply Fin.ext
  simp

theorem cyclicPred_of_succValue {L : ℕ} [NeZero L]
    (n : ℕ) (hn : n + 1 < L) :
    cyclicPred L (⟨n + 1, hn⟩ : Fin L) =
      ⟨n, Nat.lt_trans (Nat.lt_succ_self n) hn⟩ := by
  apply Fin.ext
  change ((⟨n + 1, hn⟩ : Fin L) - 1).val = n
  rw [Fin.val_sub_one_of_ne_zero]
  · simp
  · exact Fin.ne_of_val_ne (by simp)

theorem positivePrefix_adjacent
    {L : ℕ} [NeZero L] (f : Fin L → Bit) (x : Fin L) :
    positivePrefix
        (fun k => f k + f (cyclicPred L k)) x =
      f x + f 0 := by
  let P : ℕ → Prop := fun n =>
    ∀ hn : n < L,
      positivePrefix
          (fun k => f k + f (cyclicPred L k)) ⟨n, hn⟩ =
        f ⟨n, hn⟩ + f 0
  have hP : ∀ n, P n := by
    intro n
    induction n with
    | zero =>
        intro hn
        have hzero : (⟨0, hn⟩ : Fin L) = 0 := Fin.ext rfl
        rw [hzero, positivePrefix_zero]
        exact (CharTwo.add_self_eq_zero (f (0 : Fin L))).symm
    | succ n ih =>
        intro hn
        rw [positivePrefix_succValue]
        rw [cyclicPred_of_succValue]
        rw [ih]
        have hself (a : Bit) : a + a = 0 := by
          exact CharTwo.add_self_eq_zero a
        rw [add_assoc, ← add_assoc
          (f ⟨n, Nat.lt_trans (Nat.lt_succ_self n) hn⟩)]
        rw [hself, zero_add]
  exact hP x.val x.isLt

theorem zero_add_positivePrefix_last_eq_sum
    {L : ℕ} [NeZero L] (f : Fin L → Bit) :
    f 0 + positivePrefix f (lastFin L) = ∑ x : Fin L, f x := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      rw [Fin.sum_univ_succ]
      congr 1
      rw [positivePrefix]
      have hreverse :=
        Equiv.sum_comp (@Fin.revPerm n) (fun k : Fin n => f k.succ)
      rw [← hreverse]
      apply Finset.sum_congr rfl
      intro k _
      apply congrArg f
      apply Fin.ext
      simp [lastFin, Fin.revPerm]
      have hk := k.isLt
      simp only [lastFin] at hk
      show n - (k : ℕ) = (n - ((k : ℕ) + 1)) + 1
      omega

def cyclicPredEquiv (L : ℕ) [NeZero L] : Equiv.Perm (Fin L) where
  toFun := cyclicPred L
  invFun := cyclicSucc L
  left_inv := cyclicSucc_cyclicPred L
  right_inv x := by
    simp [cyclicPred, cyclicSucc]

theorem sum_comp_cyclicPred {L : ℕ} [NeZero L] (f : Fin L → Bit) :
    (∑ x : Fin L, f (cyclicPred L x)) = ∑ x : Fin L, f x := by
  exact Equiv.sum_comp (cyclicPredEquiv L) f

@[simp]
theorem cyclicPred_zero {L : ℕ} [NeZero L] :
    cyclicPred L (0 : Fin L) = lastFin L := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      apply Fin.ext
      simp [cyclicPred, lastFin]

theorem cycle_relation {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (p : FinSite L) :
    verticalPart z p +
        verticalPart z (p.1, cyclicPred L p.2) =
      horizontalPart z p +
        horizontalPart z (cyclicPred L p.1, p.2) := by
  apply CharTwo.add_eq_zero.mp
  simpa [add_comm, add_left_comm, add_assoc] using hz p

def horizontalCut {L : ℕ} (z : FinChain L) (x : Fin L) : Bit :=
  ∑ y : Fin L, horizontalPart z (x, y)

theorem horizontalCut_eq_pred {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (x : Fin L) :
    horizontalCut z x = horizontalCut z (cyclicPred L x) := by
  have hsum :
      horizontalCut z x +
          horizontalCut z (cyclicPred L x) = 0 := by
    calc
      horizontalCut z x +
          horizontalCut z (cyclicPred L x) =
        ∑ y : Fin L,
          (horizontalPart z (x, y) +
            horizontalPart z (cyclicPred L x, y)) := by
              simp [horizontalCut, Finset.sum_add_distrib]
      _ = ∑ y : Fin L,
          (verticalPart z (x, y) +
            verticalPart z (x, cyclicPred L y)) := by
              apply Finset.sum_congr rfl
              intro y _
              exact (cycle_relation hz (x, y)).symm
      _ = (∑ y : Fin L, verticalPart z (x, y)) +
          ∑ y : Fin L, verticalPart z (x, cyclicPred L y) := by
              rw [Finset.sum_add_distrib]
      _ = (∑ y : Fin L, verticalPart z (x, y)) +
          ∑ y : Fin L, verticalPart z (x, y) := by
              congr 1
              exact sum_comp_cyclicPred
                (fun y => verticalPart z (x, y))
      _ = 0 := by
              exact CharTwo.add_self_eq_zero _
  have hneg :
      horizontalCut z x =
        -horizontalCut z (cyclicPred L x) :=
    (eq_neg_iff_add_eq_zero).2 hsum
  simpa only [CharTwo.neg_eq] using hneg

theorem horizontalCut_eq_zeroCut {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (x : Fin L) :
    horizontalCut z x = horizontalCut z 0 := by
  let P : ℕ → Prop := fun n =>
    ∀ hn : n < L,
      horizontalCut z ⟨n, hn⟩ = horizontalCut z 0
  have hP : ∀ n, P n := by
    intro n
    induction n with
    | zero =>
        intro hn
        congr
    | succ n ih =>
        intro hn
        rw [horizontalCut_eq_pred hz]
        rw [cyclicPred_of_succValue]
        exact ih _
  exact hP x.val x.isLt

def verticalCut {L : ℕ} (z : FinChain L) (y : Fin L) : Bit :=
  ∑ x : Fin L, verticalPart z (x, y)

theorem verticalCut_eq_pred {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (y : Fin L) :
    verticalCut z y = verticalCut z (cyclicPred L y) := by
  have hsum :
      verticalCut z y +
          verticalCut z (cyclicPred L y) = 0 := by
    calc
      verticalCut z y +
          verticalCut z (cyclicPred L y) =
        ∑ x : Fin L,
          (verticalPart z (x, y) +
            verticalPart z (x, cyclicPred L y)) := by
              simp [verticalCut, Finset.sum_add_distrib]
      _ = ∑ x : Fin L,
          (horizontalPart z (x, y) +
            horizontalPart z (cyclicPred L x, y)) := by
              apply Finset.sum_congr rfl
              intro x _
              exact cycle_relation hz (x, y)
      _ = (∑ x : Fin L, horizontalPart z (x, y)) +
          ∑ x : Fin L, horizontalPart z (cyclicPred L x, y) := by
              rw [Finset.sum_add_distrib]
      _ = (∑ x : Fin L, horizontalPart z (x, y)) +
          ∑ x : Fin L, horizontalPart z (x, y) := by
              congr 1
              exact sum_comp_cyclicPred
                (fun x => horizontalPart z (x, y))
      _ = 0 := by
              exact CharTwo.add_self_eq_zero _
  have hneg :
      verticalCut z y =
        -verticalCut z (cyclicPred L y) :=
    (eq_neg_iff_add_eq_zero).2 hsum
  simpa only [CharTwo.neg_eq] using hneg

theorem verticalCut_eq_zeroCut {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (y : Fin L) :
    verticalCut z y = verticalCut z 0 := by
  let P : ℕ → Prop := fun n =>
    ∀ hn : n < L,
      verticalCut z ⟨n, hn⟩ = verticalCut z 0
  have hP : ∀ n, P n := by
    intro n
    induction n with
    | zero =>
        intro hn
        congr
    | succ n ih =>
        intro hn
        rw [verticalCut_eq_pred hz]
        rw [cyclicPred_of_succValue]
        exact ih _
  exact hP y.val y.isLt

def facePotential {L : ℕ} [NeZero L] (z : FinChain L)
    (p : FinSite L) : Bit :=
  positivePrefix (fun y => horizontalPart z (0, y)) p.2 +
    positivePrefix (fun x => verticalPart z (x, p.2)) p.1

theorem positivePrefix_add {L : ℕ} [NeZero L]
    (f g : Fin L → Bit) (x : Fin L) :
    positivePrefix (fun k => f k + g k) x =
      positivePrefix f x + positivePrefix g x := by
  simp [positivePrefix, Finset.sum_add_distrib]

theorem positivePrefix_cycle_relation {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (x y : Fin L) :
    positivePrefix
        (fun k =>
          verticalPart z (k, y) +
            verticalPart z (k, cyclicPred L y)) x =
      horizontalPart z (x, y) + horizontalPart z (0, y) := by
  calc
    positivePrefix
        (fun k =>
          verticalPart z (k, y) +
            verticalPart z (k, cyclicPred L y)) x =
      positivePrefix
        (fun k =>
          horizontalPart z (k, y) +
            horizontalPart z (cyclicPred L k, y)) x := by
        apply congrArg (fun g : Fin L → Bit => positivePrefix g x)
        funext k
        exact cycle_relation hz (k, y)
    _ = horizontalPart z (x, y) + horizontalPart z (0, y) :=
      positivePrefix_adjacent (fun k => horizontalPart z (k, y)) x

theorem faceBoundary_facePotential_horizontal {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (p : FinSite L) :
    faceBoundary (facePotential z) (Sum.inl p) =
      horizontalPart z p +
        (if p.2 = 0 then horizontalWinding z else 0) := by
  rcases p with ⟨x, y⟩
  by_cases hy : y = 0
  · subst y
    simp only [faceBoundary, facePotential, positivePrefix_zero,
      zero_add, if_pos]
    have hpred : cyclicPred L (0 : Fin L) = lastFin L :=
      cyclicPred_zero
    rw [hpred]
    have hprefix :=
      zero_add_positivePrefix_last_eq_sum
        (fun y => horizontalPart z (0, y))
    have hcuts := horizontalCut_eq_zeroCut hz (lastFin L)
    simp only [horizontalCut] at hcuts
    rw [← hcuts] at hprefix
    have hVertical :=
      positivePrefix_cycle_relation hz x (0 : Fin L)
    rw [hpred] at hVertical
    rw [positivePrefix_add] at hVertical
    let v0 : Bit :=
      positivePrefix (fun k => verticalPart z (k, 0)) x
    let vl : Bit :=
      positivePrefix (fun k => verticalPart z (k, lastFin L)) x
    let hp : Bit :=
      positivePrefix (fun y => horizontalPart z (0, y)) (lastFin L)
    let hx : Bit := horizontalPart z (x, 0)
    let h0 : Bit := horizontalPart z (0, 0)
    let w : Bit := horizontalWinding z
    have hVertical' : v0 + vl = hx + h0 := by
      simpa [v0, vl, hx, h0] using hVertical
    have hprefix' : h0 + hp = w := by
      simpa [h0, hp, w, horizontalWinding] using hprefix
    change v0 + (hp + vl) = hx + w
    calc
      _ = hp + (v0 + vl) := by abel
      _ = hp + (hx + h0) := by rw [hVertical']
      _ = hx + (h0 + hp) := by abel
      _ = hx + w := by rw [hprefix']
  · rcases y with ⟨y, hyL⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
      intro hyZero
      apply hy
      apply Fin.ext
      simpa using hyZero)
    have hyFin : (⟨n + 1, hyL⟩ : Fin L) ≠ 0 :=
      Fin.ne_of_val_ne (by simp)
    have hyPrefix :
        positivePrefix
            (fun y => horizontalPart z (0, y)) ⟨n + 1, hyL⟩ =
          horizontalPart z (0, ⟨n + 1, hyL⟩) +
            positivePrefix (fun y => horizontalPart z (0, y))
              (cyclicPred L ⟨n + 1, hyL⟩) := by
      rw [positivePrefix_succValue, cyclicPred_of_succValue]
    have hVertical :
        positivePrefix
              (fun k => verticalPart z (k, ⟨n + 1, hyL⟩)) x +
            positivePrefix
              (fun k =>
                verticalPart z
                  (k, cyclicPred L ⟨n + 1, hyL⟩)) x =
          horizontalPart z (x, ⟨n + 1, hyL⟩) +
            horizontalPart z (0, ⟨n + 1, hyL⟩) := by
      calc
        _ = positivePrefix
              (fun k =>
                verticalPart z (k, ⟨n + 1, hyL⟩) +
                  verticalPart z
                    (k, cyclicPred L ⟨n + 1, hyL⟩)) x :=
              (positivePrefix_add _ _ x).symm
        _ = _ := positivePrefix_cycle_relation hz x ⟨n + 1, hyL⟩
    simp only [faceBoundary, facePotential, if_neg hyFin, add_zero]
    rw [hyPrefix]
    let h0 : Bit := horizontalPart z (0, ⟨n + 1, hyL⟩)
    let hp : Bit :=
      positivePrefix (fun y => horizontalPart z (0, y))
        (cyclicPred L ⟨n + 1, hyL⟩)
    let vx : Bit :=
      positivePrefix
        (fun k => verticalPart z (k, ⟨n + 1, hyL⟩)) x
    let vp : Bit :=
      positivePrefix
        (fun k =>
          verticalPart z (k, cyclicPred L ⟨n + 1, hyL⟩)) x
    let hx : Bit := horizontalPart z (x, ⟨n + 1, hyL⟩)
    have hVertical' : vx + vp = hx + h0 := by
      simpa [vx, vp, hx, h0] using hVertical
    change (h0 + hp + vx) + (hp + vp) = hx
    calc
      _ = (hp + hp) + (h0 + (vx + vp)) := by abel
      _ = h0 + (vx + vp) := by
        rw [CharTwo.add_self_eq_zero, zero_add]
      _ = h0 + (hx + h0) := by rw [hVertical']
      _ = hx + (h0 + h0) := by abel
      _ = hx := by rw [CharTwo.add_self_eq_zero, add_zero]

theorem faceBoundary_facePotential_vertical {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (p : FinSite L) :
    faceBoundary (facePotential z) (Sum.inr p) =
      verticalPart z p +
        (if p.1 = 0 then verticalWinding z else 0) := by
  rcases p with ⟨x, y⟩
  by_cases hx : x = 0
  · subst x
    simp only [faceBoundary, facePotential, positivePrefix_zero,
      add_zero, if_pos]
    rw [cyclicPred_zero]
    have hprefix :=
      zero_add_positivePrefix_last_eq_sum
        (fun x => verticalPart z (x, y))
    have hcuts :
        verticalCut z y = verticalCut z (lastFin L) := by
      rw [verticalCut_eq_zeroCut hz y,
        verticalCut_eq_zeroCut hz (lastFin L)]
    simp only [verticalCut] at hcuts
    rw [hcuts] at hprefix
    let hp : Bit :=
      positivePrefix (fun y => horizontalPart z (0, y)) y
    let vp : Bit :=
      positivePrefix (fun x => verticalPart z (x, y)) (lastFin L)
    let v0 : Bit := verticalPart z (0, y)
    let w : Bit := verticalWinding z
    have hprefix' : v0 + vp = w := by
      simpa [v0, vp, w, verticalWinding] using hprefix
    change hp + (hp + vp) = v0 + w
    calc
      _ = (hp + hp) + vp := by abel
      _ = vp := by rw [CharTwo.add_self_eq_zero, zero_add]
      _ = v0 + (v0 + vp) := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      _ = v0 + w := by rw [hprefix']
  · rcases x with ⟨x, hxL⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
      intro hxZero
      apply hx
      apply Fin.ext
      simpa using hxZero)
    have hxFin : (⟨n + 1, hxL⟩ : Fin L) ≠ 0 :=
      Fin.ne_of_val_ne (by simp)
    have hxPrefix :
        positivePrefix
            (fun x => verticalPart z (x, y)) ⟨n + 1, hxL⟩ =
          verticalPart z (⟨n + 1, hxL⟩, y) +
            positivePrefix (fun x => verticalPart z (x, y))
              (cyclicPred L ⟨n + 1, hxL⟩) := by
      rw [positivePrefix_succValue, cyclicPred_of_succValue]
    simp only [faceBoundary, facePotential, if_neg hxFin, add_zero]
    rw [hxPrefix]
    let hp : Bit :=
      positivePrefix (fun y => horizontalPart z (0, y)) y
    let vp : Bit :=
      positivePrefix (fun x => verticalPart z (x, y))
        (cyclicPred L ⟨n + 1, hxL⟩)
    let vx : Bit := verticalPart z (⟨n + 1, hxL⟩, y)
    change (hp + (vx + vp)) + (hp + vp) = vx
    calc
      _ = (hp + hp) + (vp + vp) + vx := by abel
      _ = vx := by
        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
        simp

theorem faceBoundary_facePotential {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) (e : FinBond L) :
    faceBoundary (facePotential z) e =
      z e + horizontalWinding z * horizontalLoop e +
        verticalWinding z * verticalLoop e := by
  cases e with
  | inl p =>
      rw [faceBoundary_facePotential_horizontal hz p]
      by_cases h : p.2 = 0 <;>
        simp [horizontalPart, horizontalLoop, verticalLoop, h]
  | inr p =>
      rw [faceBoundary_facePotential_vertical hz p]
      by_cases h : p.1 = 0 <;>
        simp [verticalPart, horizontalLoop, verticalLoop, h]

theorem cycle_decomposition {L : ℕ} [NeZero L]
    {z : FinChain L} (hz : IsCycle z) :
    z = fun e =>
      faceBoundary (facePotential z) e +
        horizontalWinding z * horizontalLoop e +
        verticalWinding z * verticalLoop e := by
  funext e
  rw [faceBoundary_facePotential hz e]
  let a := horizontalWinding z * horizontalLoop e
  let b := verticalWinding z * verticalLoop e
  have hself (x : Bit) : x + x = 0 := by
    exact CharTwo.add_self_eq_zero x
  change z e = (z e + a + b) + a + b
  calc
    z e = z e + (a + a) + (b + b) := by simp [hself]
    _ = (z e + a + b) + a + b := by abel

def finsetChain {L : ℕ}
    (A : Finset (FinBond L)) : FinChain L :=
  fun e => if e ∈ A then 1 else 0

@[simp]
theorem finsetChain_apply {L : ℕ}
    (A : Finset (FinBond L)) (e : FinBond L) :
    finsetChain A e = if e ∈ A then 1 else 0 := rfl

@[simp]
theorem finsetChain_empty {L : ℕ} :
    finsetChain (∅ : Finset (FinBond L)) = 0 := by
  funext e
  simp [finsetChain]

theorem finsetChain_symmDiff {L : ℕ}
    (A B : Finset (FinBond L)) :
    finsetChain (A ∆ B) = finsetChain A + finsetChain B := by
  funext e
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;>
    simp [finsetChain, Finset.mem_symmDiff, hA, hB,
      CharTwo.add_self_eq_zero]

end Submission.TorusChains
