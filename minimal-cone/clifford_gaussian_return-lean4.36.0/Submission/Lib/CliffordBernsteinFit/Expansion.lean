import Submission.Lib.CliffordBernsteinFit.Code

/-! # Conversion to the Bernstein basis

The same homogeneous expression can be evaluated at a large integer to
encode the coefficients and at a point of a real interval to recover the
original Chebyshev series.
-/
open Finset
open Submission.Lib.CliffordJetWindow (accumulate)
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4000
namespace Submission.Lib.CliffordBernsteinFit

def value {α : Type} [CommRing α] (n : ℕ) (a : ℕ → ℤ) (x y : α) :=
  ∑ j ∈ range (n+1), (a j : α)*x^j*y^(n-j)

def increase (n : ℕ) (a : ℕ → ℤ) (l : ℤ) (i : ℕ) :=
  (if i = 0 then 0 else a (i-1)) + if i ≤ n then l*a i else 0

variable {n : ℕ} {a : ℕ → ℤ} {l : ℤ}

theorem value_increase {α : Type} [CommRing α] (x y : α) :
    value (n+1) (increase n a l) x y = (x + l*y)*value n a x y := by
  unfold increase value
  simp only [Int.cast_add,add_mul,sum_add_distrib]
  rw [sum_range_succ', sum_range_succ (fun j => ((if j ≤ n then l*a j else 0 : ℤ) : α)
    * x ^ j * y ^ (n+1-j))]
  simp only [ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    Nat.not_succ_le_self,Int.cast_zero,zero_mul,add_zero]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.succ_sub_succ_eq_sub,pow_succ]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [ite_eq_left h, Int.cast_mul, show n+1-j = n-j+1 by omega, pow_succ y (n-j)]
    ring

def Expansion (n : ℕ) (s : ℝ) (w b : ℤ) (f : ℝ) : Prop :=
  ∃ a : ℕ → ℤ, (∀ i ≤ n, |a i| ≤ b) ∧ code a (n+1) = w ∧ value n a s (1-s) = f

variable {s f g : ℝ} {b b' w w' : ℤ}

theorem code_value (n : ℕ) (a : ℕ → ℤ) : code a (n+1) = value n a (R:ℤ) 1 := by
  simp only [code,value,Int.cast_id,one_pow,mul_one]

theorem Expansion.weaken (h : Expansion n s w b f) (hl : b ≤ b') :
    Expansion n s w b' f := by
  obtain ⟨a,ha,hc,hv⟩ := h
  exact ⟨a,fun i hi => (ha i hi).trans hl,hc,hv⟩

theorem Expansion.add (h : Expansion n s w b f) (h' : Expansion n s w' b' g) :
    Expansion n s (w+w') (b+b') (f+g) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  obtain ⟨a',ha',rfl,rfl⟩ := h'
  refine ⟨fun i => a i + a' i,fun i hi =>
    (abs_add_le _ _).trans (add_le_add (ha i hi) (ha' i hi)),?_,?_⟩
  · simp only [code,add_mul,sum_add_distrib]
  · simp only [value,Int.cast_add,add_mul,sum_add_distrib]

theorem Expansion.scale (h : Expansion n s w b f) (k : ℤ) :
    Expansion n s (k*w) (|k| *b) (k*f) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  refine ⟨fun i => k*a i,fun i hi => ?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i hi) (abs_nonneg k)
  · simp only [code,mul_assoc,mul_sum]
  · simp only [value,Int.cast_mul,mul_assoc,mul_sum]

theorem Expansion.inc (h : Expansion n s w b f) (hl : |l| = 1) :
    Expansion (n+1) s (((R:ℤ)+l)*w) (2*b) ((s+l*(1-s))*f) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  have hb := (abs_nonneg _).trans (ha 0 (Nat.zero_le n))
  refine ⟨increase n a l,fun i hi => ?_,?_,value_increase s (1-s)⟩
  · unfold increase
    rw [two_mul]
    apply (abs_add_le ..).trans
    apply add_le_add
    · split
      · rwa [abs_zero]
      exact ha _ (by omega)
    split
    · rw [abs_mul,hl,one_mul]
      exact ha _ (by omega)
    rwa [abs_zero]
  rw [code_value,code_value,value_increase,Int.cast_id,mul_one]

theorem Expansion.read (h : Expansion n s w b f) (hb : b ≤ 2^520) :
    (∀ i ≤ n, |digit w i| ≤ b) ∧ value n (digit w) s (1-s) = f := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  have e (i : ℕ) (hi : i ≤ n) : digit (code a (n+1)) i = a i :=
    digit_code (Nat.lt_succ_of_le hi) fun j hj => (ha j (Nat.le_of_lt_succ hj)).trans hb
  constructor
  · intro i hi
    rw [e _ hi]
    exact ha i hi
  · apply sum_congr rfl
    intro j hj
    rw [e j (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem Expansion.zero (n : ℕ) (s : ℝ) : Expansion n s 0 0 0 := by
  refine ⟨fun _ => 0, by simp,?_,?_⟩
  · simp [code]
  · simp [value]

theorem Expansion.sum {m : ℕ} {u : ℕ → ℤ} {v : ℕ → ℝ}
    (h : ∀ k < m, Expansion n s (u k) b (v k)) :
    Expansion n s (accumulate Int.add 0 u m) (↑m*b) (∑ k ∈ range m, v k) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,range_zero,sum_empty]
    exact Expansion.zero n s
  | succ m ih =>
    have hf := (ih fun k hk => h k (Nat.lt_succ_of_lt hk)).add (h m (Nat.lt_succ_self m))
    rw [Nat.cast_succ, add_mul, one_mul,sum_range_succ]
    exact hf

theorem Expansion.one (s : ℝ) : Expansion 0 s 1 1 1 := by
  refine ⟨fun _ => 1, by simp,?_,?_⟩
  · simp [code]
  · simp [value]

theorem Expansion.up (h : Expansion n s w b f) :
    Expansion (n+1) s (↑(R+1)*w) (2*b) f := by
  simpa using h.inc (l := 1) (by decide)

theorem Expansion.shift (h : Expansion n s w b f) :
    Expansion (n+1) s (((R:ℤ)-1)*w) (2*b) ((2*s-1)*f) := by
  have ht := h.inc (l := -1) (by decide)
  rw [show s + ((-1:ℤ):ℝ)*(1-s) = 2*s-1 by push_cast; ring] at ht
  exact ht

theorem basic_spec (k : ℕ) (s : ℝ) :
    Expansion k s (basic k).1 (8^k) (cheb k (2*s-1)) ∧
    Expansion (k+1) s (basic k).2 (8^(k+1)) (cheb (k+1) (2*s-1)) := by
  induction k with
  | zero =>
    have h := Expansion.one s
    constructor
    · simpa [cheb,basic] using h
    · simpa [cheb,basic] using h.shift.weaken (show (2:ℤ)*1 ≤ 8^1 by decide)
  | succ k ih =>
    obtain ⟨h,h'⟩ := ih
    refine ⟨h',?_⟩
    have ht := (h'.shift.scale 2).add (h.up.up.scale (-1))
    have hb : |(2:ℤ)| * (2*8^(k+1)) + |-1| * (2*(2*8^k)) ≤ 8^(k+1+1) := by
      rw [pow_succ _ (k+1),pow_succ _ k]
      norm_num
      linarith [show (0:ℤ) ≤ 8^k by positivity]
    have e : (basic (k+1)).2 =
        2*(((R:ℤ)-1)*(basic k).2) + -1*(↑(R+1)*(↑(R+1)*(basic k).1)) := by
      change 2*((R:ℤ)-1)*(basic k).2 - ↑((R+1)^2:ℕ)*(basic k).1 = _
      rw [Nat.cast_pow]
      ring
    rw [e]
    convert ht.weaken hb using 1
    unfold cheb
    rw [show ((k+1+1:ℕ):ℤ) = ↑k+2 by omega, Polynomial.Chebyshev.T_add_two]
    simp only [Nat.cast_add,Nat.cast_one, Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_X]
    push_cast
    ring

theorem packed_spec {k n : ℕ} (h : k ≤ n) (s : ℝ) :
    Expansion n s (packed n k) (2^n*4^k) (cheb k (2*s-1)) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [packed,Nat.sub_self,pow_zero,Nat.cast_one,mul_one,← mul_pow]
    exact (basic_spec k s).1
  | succ n h ih =>
    rw [pow_succ _ n,mul_right_comm, mul_comm _ (2:ℤ)]
    have he : packed (n+1) k = ↑(R+1) * packed n k := by
      unfold packed
      rw [show n+1-k = n-k+1 by omega,pow_succ, Nat.cast_mul]
      ring
    rw [he]
    exact ih.up

open Submission.Lib.CliffordJetTable (B)
open Polynomial.Chebyshev

theorem B_size : ∀ m : Fin 16, ∀ k : Fin 36, |B m k| ≤ 2^45 := by decide +kernel

theorem radial_ok (m : Fin 16) (s : ℝ) :
    (∀ i ≤ N, |digit (radial m) i| ≤ 2^281) ∧
    value N (digit (radial m)) s (1-s) =
      ∑ k : Fin 36, (B m k:ℝ)*cheb k.val (2*s-1) := by
  let v := fun k : ℕ => (B m (Fin.ofNat 36 k):ℝ)*cheb k (2*s-1)
  have h : Expansion N s (radial m) ((36:ℕ) * (2^45 * (2^N*4^35))) (∑ k ∈ range 36, v k) := by
    apply Expansion.sum
    intro k hk
    have h' := (packed_spec (n := N) (k := k) (by unfold N; omega) s).scale (B m (Fin.ofNat 36 k))
    apply h'.weaken
    gcongr
    · exact B_size _ _
    all_goals omega
  have hv : (∑ k ∈ range 36, v k) = ∑ k : Fin 36, (B m k:ℝ)*cheb k.val (2*s-1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    have he : Fin.ofNat 36 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [v,he]
  rw [← hv]
  exact (h.weaken (show _ ≤ (2:ℤ)^281 by norm_num [N])).read (by norm_num)

theorem double_angle (m : ℕ) (z : ℝ) :
    cheb (2*m) (2*((1+z)/2)-1) = cheb m (2*z^2-1) := by
  unfold cheb
  rw [show 2*((1+z)/2)-1 = z by ring, Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℤ),T_mul,
    T_two,Polynomial.eval_comp]
  simp

noncomputable def term (i : ℕ) (z : ℝ) (m : Fin 16) :=
  (digit (radial m) i:ℝ)*cheb m.val (2*z^2-1)

theorem row_ok {i : ℕ} (hi : i ≤ N) (z : ℝ) :
    value i (c i) ((1+z)/2) (1-(1+z)/2) =
      ∑ m : Fin 16, if 2*m.val ≤ i then term i z m else 0 := by
  let v := fun m : ℕ => if 2*m ≤ i then term i z (Fin.ofNat 16 m) else (0:ℝ)
  have h : Expansion i ((1+z)/2) (row i) ((16:ℕ)*(2^281*(2^N*4^30))) (∑ m ∈ range 16, v m) := by
    apply Expansion.sum
    intro m hm
    dsimp only [v]
    split
    next hmi =>
      have hm' : (Fin.ofNat 16 m).val = m := Nat.mod_eq_of_lt hm
      rw [term,hm',← double_angle]
      apply ((packed_spec hmi ((1+z)/2)).scale _).weaken
      gcongr
      · exact (radial_ok _ 0).1 i hi
      all_goals omega
    next => exact (Expansion.zero i _).weaken (by positivity)
  have he := (h.read (by norm_num [N])).2
  rw [← Fin.sum_univ_eq_sum_range] at he
  refine he.trans (sum_congr rfl fun m _ => ?_)
  have h' : Fin.ofNat 16 m.val = m := Fin.ext (Nat.mod_eq_of_lt m.isLt)
  simp only [v,h']

end Submission.Lib.CliffordBernsteinFit
