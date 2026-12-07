import Mathlib

namespace Putnam2006A3

abbrev State := Fin 2006 → ZMod 2006

def stepFun (v : State) : State :=
  Fin.cons (v 0 + v (Fin.last 2005)) (fun i : Fin 2005 => v i.castSucc)

def invFun (w : State) : State :=
  Fin.snoc (fun i : Fin 2005 => w i.succ) (w 0 - w 1)

def step : Equiv.Perm State where
  toFun := stepFun
  invFun := invFun
  left_inv := by
    intro v
    funext i
    induction i using Fin.lastCases with
    | last =>
        change invFun (stepFun v) (Fin.last 2005) = v (Fin.last 2005)
        rw [invFun, Fin.snoc_last]
        simp [stepFun]
    | cast j => simp [stepFun, invFun]
  right_inv := by
    intro w
    funext i
    induction i using Fin.cases with
    | zero =>
        change w 1 + invFun w (Fin.last 2005) = w 0
        rw [show invFun w (Fin.last 2005) = w 0 - w 1 by
          rw [invFun, Fin.snoc_last]]
        abel
    | succ j => simp [stepFun, invFun]

def zeroState : State :=
  Fin.cons 1 (fun _ : Fin 2005 => 0)

lemma zeroState_succ (k : Fin 2005) : zeroState k.succ = 0 := by
  simp [zeroState]

def initState : State :=
  fun i => ((1 + (2005 - i.val : ℕ) : ℤ) : ZMod 2006)

def phase1 (n : ℕ) : State :=
  fun i => if i.val ≤ n then 1 else 0

def phase2 (n : ℕ) : State :=
  fun i => if i.val ≤ n then ((n + 1 - i.val : ℕ) : ZMod 2006) else 1

lemma zero_phase1 : zeroState = phase1 0 := by
  funext i
  induction i using Fin.cases with
  | zero => simp [zeroState, phase1]
  | succ j =>
      change (0 : ZMod 2006) = phase1 0 j.succ
      rw [phase1, if_neg (by simp [Fin.val_succ])]

lemma phase1_step {n : ℕ} (hn : n < 2005) : step (phase1 n) = phase1 (n + 1) := by
  funext i
  induction i using Fin.cases with
  | zero =>
      change phase1 n 0 + phase1 n (Fin.last 2005) = phase1 (n + 1) 0
      rw [phase1, phase1, phase1]
      rw [if_pos (by omega : (0 : Fin 2006).val ≤ n)]
      rw [if_neg (by rw [Fin.val_last]; exact Nat.not_le.mpr hn)]
      rw [if_pos (by omega : (0 : Fin 2006).val ≤ n + 1)]
      simp
  | succ j =>
      change phase1 n j.castSucc = phase1 (n + 1) j.succ
      rw [phase1, phase1]
      by_cases h : j.val ≤ n
      · rw [if_pos (by simpa using h)]
        rw [if_pos (by simpa [Fin.val_succ] using Nat.succ_le_succ h)]
      · rw [if_neg (by simpa using h)]
        rw [if_neg (by simpa [Fin.val_succ] using (mt Nat.le_of_succ_le_succ h))]

lemma phase1_iter (n : ℕ) (hn : n ≤ 2005) : (step ^ n) zeroState = phase1 n := by
  induction n with
  | zero =>
      simpa using zero_phase1
  | succ n ih =>
      have hn' : n ≤ 2005 := by omega
      have hnlt : n < 2005 := by omega
      calc
        (step ^ (n + 1)) zeroState = step ((step ^ n) zeroState) := by
          rw [pow_succ']
          rfl
        _ = step (phase1 n) := by rw [ih hn']
        _ = phase1 (n + 1) := phase1_step hnlt

lemma phase1_2005_phase2_zero : phase1 2005 = phase2 0 := by
  funext i
  rw [phase1, phase2]
  have hi : i.val ≤ 2005 := Nat.le_of_lt_succ i.isLt
  rw [if_pos hi]
  by_cases h0 : i.val = 0
  · rw [if_pos (by omega)]
    have hcalc : 0 + 1 - i.val = 1 := by omega
    rw [hcalc]
    norm_num
  · rw [if_neg (by omega)]

lemma phase2_step {n : ℕ} (hn : n < 2005) : step (phase2 n) = phase2 (n + 1) := by
  funext i
  induction i using Fin.cases with
  | zero =>
      change phase2 n 0 + phase2 n (Fin.last 2005) = phase2 (n + 1) 0
      rw [phase2, phase2, phase2]
      rw [if_pos (by omega : (0 : Fin 2006).val ≤ n)]
      rw [if_neg (by rw [Fin.val_last]; exact Nat.not_le.mpr hn)]
      rw [if_pos (by omega : (0 : Fin 2006).val ≤ n + 1)]
      rw [show n + 1 - (0 : Fin 2006).val = n + 1 by omega]
      rw [show n + 1 + 1 - (0 : Fin 2006).val = n + 2 by omega]
      change ((n + 1 : ℕ) : ZMod 2006) + ((1 : ℕ) : ZMod 2006) =
        ((n + 2 : ℕ) : ZMod 2006)
      rw [← Nat.cast_add]
  | succ j =>
      change phase2 n j.castSucc = phase2 (n + 1) j.succ
      rw [phase2, phase2]
      by_cases h : j.val ≤ n
      · rw [if_pos (by simpa using h)]
        rw [if_pos (by simpa [Fin.val_succ] using Nat.succ_le_succ h)]
        congr 1
        simp [Fin.val_succ]
      · rw [if_neg (by simpa using h)]
        rw [if_neg (by simpa [Fin.val_succ] using (mt Nat.le_of_succ_le_succ h))]

lemma phase12_iter (n : ℕ) (hn : n ≤ 2005) : (step ^ (2005 + n)) zeroState = phase2 n := by
  induction n with
  | zero =>
      calc
        (step ^ (2005 + 0)) zeroState = phase1 2005 := by
          simpa using phase1_iter 2005 (by omega)
        _ = phase2 0 := phase1_2005_phase2_zero
  | succ n ih =>
      have hn' : n ≤ 2005 := by omega
      have hnlt : n < 2005 := by omega
      calc
        (step ^ (2005 + (n + 1))) zeroState =
            step ((step ^ (2005 + n)) zeroState) := by
          rw [show 2005 + (n + 1) = (2005 + n) + 1 by omega]
          rw [pow_succ']
          rfl
        _ = step (phase2 n) := by rw [ih hn']
        _ = phase2 (n + 1) := phase2_step hnlt

lemma phase2_2005_init : phase2 2005 = initState := by
  funext i
  rw [phase2, initState]
  rw [if_pos (Nat.le_of_lt_succ i.isLt)]
  congr 1
  omega

lemma seed_to_init : (step ^ (2005 + 2005)) zeroState = initState := by
  calc
    (step ^ (2005 + 2005)) zeroState = phase2 2005 := phase12_iter 2005 (by omega)
    _ = initState := phase2_2005_init

lemma exists_return : ∃ t : ℕ, 0 < t ∧ (step ^ t) initState = zeroState := by
  let M : ℕ := 2005 + 2005
  let r : ℕ := orderOf step
  refine ⟨M * (r - 1), ?_, ?_⟩
  · have hrpos : 0 < r := by
      dsimp [r]
      exact orderOf_pos step
    have hrne : r ≠ 1 := by
      intro hr
      have hstep : step = 1 := by
        exact orderOf_eq_one_iff.mp (by simpa [r] using hr)
      have hz : step zeroState = zeroState := by
        rw [hstep]
        rfl
      have hz1 := congrFun hz (1 : Fin 2006)
      change stepFun zeroState 1 = zeroState 1 at hz1
      norm_num [stepFun, zeroState] at hz1
      haveI : Fact (1 < 2006) := ⟨by norm_num⟩
      have hzval := congrArg ZMod.val hz1
      rw [ZMod.val_one, ZMod.val_zero] at hzval
      norm_num at hzval
    have hrgt : 1 < r := by omega
    have hMpos : 0 < M := by
      dsimp [M]
      omega
    exact Nat.mul_pos hMpos (Nat.sub_pos_of_lt hrgt)
  · have hseed : (step ^ M) zeroState = initState := by
      simpa [M] using seed_to_init
    have horder : step ^ r = 1 := by
      dsimp [r]
      exact pow_orderOf_eq_one step
    calc
      (step ^ (M * (r - 1))) initState =
          (step ^ (M * (r - 1))) ((step ^ M) zeroState) := by
        rw [hseed]
      _ = (step ^ (M * (r - 1) + M)) zeroState := by
        change ((step ^ (M * (r - 1)) * step ^ M) zeroState) =
          (step ^ (M * (r - 1) + M)) zeroState
        rw [← pow_add]
      _ = (step ^ (M * r)) zeroState := by
        rw [show M * (r - 1) + M = M * r by
          have hrpos : 0 < r := by
            dsimp [r]
            exact orderOf_pos step
          omega]
      _ = ((step ^ r) ^ M) zeroState := by
        rw [show M * r = r * M by omega]
        rw [← pow_mul]
      _ = zeroState := by
        rw [horder, one_pow]
        rfl

def stateOf (x : ℤ → ℤ) (a : ℤ) : State :=
  fun i => ((x (a + ((2005 - i.val : ℕ) : ℤ)) : ℤ) : ZMod 2006)

lemma state_succ (x : ℤ → ℤ)
    (hxhi : ∀ k : ℤ, k ≥ 2006 → x (k + 1) = x k + x (k - 2005))
    {a : ℤ} (ha : 1 ≤ a) : stateOf x (a + 1) = step (stateOf x a) := by
  funext i
  induction i using Fin.cases with
  | zero =>
      have hrec := hxhi (a + 2005) (by omega)
      have hsub : a + 2005 - 2005 = a := by ring
      rw [hsub] at hrec
      change ((x (a + 1 + ((2005 - (0 : Fin 2006).val : ℕ) : ℤ)) : ℤ) :
          ZMod 2006) =
        ((x (a + ((2005 - (0 : Fin 2006).val : ℕ) : ℤ)) : ℤ) : ZMod 2006) +
          ((x (a + ((2005 - (Fin.last 2005).val : ℕ) : ℤ)) : ℤ) : ZMod 2006)
      norm_num [Fin.val_last]
      rw [show a + 1 + 2005 = a + 2005 + 1 by ring]
      rw [hrec]
      norm_num
  | succ j =>
      change ((x (a + 1 + ((2005 - j.succ.val : ℕ) : ℤ)) : ℤ) : ZMod 2006) =
        ((x (a + ((2005 - j.castSucc.val : ℕ) : ℤ)) : ℤ) : ZMod 2006)
      congr 2
      have hj : j.val < 2005 := j.isLt
      simp [Fin.val_succ]
      omega

lemma state_one (x : ℤ → ℤ)
    (hxlo : ∀ k : ℤ, 0 ≤ k ∧ k ≤ 2006 → x k = k) :
    stateOf x 1 = initState := by
  funext i
  change ((x (1 + ((2005 - i.val : ℕ) : ℤ)) : ℤ) : ZMod 2006) =
    ((1 + (2005 - i.val : ℕ) : ℤ) : ZMod 2006)
  have hbounds : 0 ≤ 1 + ((2005 - i.val : ℕ) : ℤ) ∧
      1 + ((2005 - i.val : ℕ) : ℤ) ≤ 2006 := by
    have hi : i.val ≤ 2005 := Nat.le_of_lt_succ i.isLt
    constructor <;> omega
  rw [hxlo (1 + ((2005 - i.val : ℕ) : ℤ)) hbounds]

lemma state_iter (x : ℤ → ℤ)
    (hxhi : ∀ k : ℤ, k ≥ 2006 → x (k + 1) = x k + x (k - 2005))
    (n : ℕ) : stateOf x ((1 + n : ℕ) : ℤ) = (step ^ n) (stateOf x 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have harg : ((1 + (n + 1) : ℕ) : ℤ) = ((1 + n : ℕ) : ℤ) + 1 := by omega
      calc
        stateOf x ((1 + (n + 1) : ℕ) : ℤ) =
            stateOf x (((1 + n : ℕ) : ℤ) + 1) := by
          rw [harg]
        _ = step (stateOf x ((1 + n : ℕ) : ℤ)) := state_succ x hxhi (by omega)
        _ = step ((step ^ n) (stateOf x 1)) := by rw [ih]
        _ = (step ^ (n + 1)) (stateOf x 1) := by
          rw [pow_succ']
          rfl

lemma zeroState_tail {x : ℤ → ℤ} {a : ℕ}
    (hstate : stateOf x (a : ℤ) = zeroState)
    (j : ℕ) (hj : j < 2005) : (2006 : ℤ) ∣ x (a + j) := by
  let k : Fin 2005 := ⟨2004 - j, by omega⟩
  let idx : Fin 2006 := k.succ
  have hz := congrFun hstate idx
  change ((x ((a : ℤ) + ((2005 - idx.val : ℕ) : ℤ)) : ℤ) : ZMod 2006) =
    zeroState idx at hz
  have hzero : zeroState idx = 0 := by
    dsimp [idx]
    exact zeroState_succ k
  rw [hzero] at hz
  have harg : (a : ℤ) + ((2005 - idx.val : ℕ) : ℤ) = (a + j : ℕ) := by
    dsimp [idx, k]
    simp
    omega
  rw [harg] at hz
  have hm : x (↑(a + j : ℕ)) ≡ 0 [ZMOD (2006 : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff (x (↑(a + j : ℕ))) 0 2006).mp hz
  simpa using (Int.modEq_zero_iff_dvd.mp hm)

end Putnam2006A3

/--
Let $1, 2, 3, \dots, 2005, 2006, 2007, 2009, 2012, 2016, \dots$ be a sequence defined by $x_k = k$ for $k=1, 2, \dots, 2006$ and $x_{k+1} = x_k + x_{k-2005}$ for $k \geq 2006$. Show that the sequence has $2005$ consecutive terms each divisible by $2006$.
-/
theorem putnam_2006_a3
(x : ℤ → ℤ)
(hxlo : ∀ k : ℤ, 0 ≤ k ∧ k ≤ 2006 → x k = k)
(hxhi : ∀ k : ℤ, k ≥ 2006 → x (k + 1) = x k + x (k - 2005))
: (∃ i : ℕ, i > 0 ∧ ∀ j : Finset.range 2005, 2006 ∣ x (i + j)) :=
by
  obtain ⟨t, _, htzero⟩ := Putnam2006A3.exists_return
  refine ⟨1 + t, by omega, ?_⟩
  intro j
  have hstate : Putnam2006A3.stateOf x (((1 + t : ℕ) : ℤ)) =
      Putnam2006A3.zeroState := by
    calc
      Putnam2006A3.stateOf x (((1 + t : ℕ) : ℤ)) =
          (Putnam2006A3.step ^ t) (Putnam2006A3.stateOf x 1) :=
        Putnam2006A3.state_iter x hxhi t
      _ = (Putnam2006A3.step ^ t) Putnam2006A3.initState := by
        rw [Putnam2006A3.state_one x hxlo]
      _ = Putnam2006A3.zeroState := htzero
  exact Putnam2006A3.zeroState_tail hstate j.val (Finset.mem_range.mp j.property)
