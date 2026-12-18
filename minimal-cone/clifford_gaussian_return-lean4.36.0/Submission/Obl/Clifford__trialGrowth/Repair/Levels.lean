import Submission.Obl.Clifford__trialGrowth.Repair.Defect

/-! ## Error test for the lower degree projections of the 248-bit table -/
open Set
open Submission.Lib.CliffordAngular.Spectral (cheb cheb_bound)
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Series Tensor Pack

def validRows : ℕ → List (List ℤ) → List (List ℤ) → Bool
  | _,_,[] => true
  | k,l::L,q::Q => layout k l q && validRows (k+1) L Q
  | _,_,_ => false

def amount (j : ℕ) (l q : List ℤ) :=
  magnitude 1690 601
    (((bit 1692 + 1 : ℕ) : ℤ)^(4*j) * Digits.fast 1692 (300-2*j) q -
      (bit 472 : ℤ) * Digits.fast 1692 300 l)

def bill : ℕ → List (List ℤ) → List (List ℤ) → ℕ
  | k,l::L,q::Q => (if k = 0 then 1 else 2) * amount k l q + bill (k+1) L Q
  | k,L,_ => moment 0 0 k L * bit 472

def validLevel (n : ℕ) (L Q : List (List ℤ)) (a b : ℕ) :=
  validRows 0 L Q = true ∧ fitsDegree n 0 Q = true ∧ bill 0 L Q * b ≤ a * bit 720

def adjust (B j : ℕ) (q : List ℤ) := q.map (fun c => c * (bit (720 - B - 4*j) : ℤ))

noncomputable section

variable {k n a b : ℕ} {l q : List ℤ} {L Q : List (List ℤ)} {s x : ℝ}

theorem distance_le (ht : layout k l q) (hs : s ∈ Icc (0:ℝ) 1) :
    |radial k q s / 2^328 - rawRow l s / 2^96| ≤ (amount k l q:ℝ)/2^720 := by
  have h := (loose ht).2.2.2.norm_mass (w := 601) (b := 1690) (by decide)
    (by decide +kernel) (by decide +kernel) (norm_wave s) (norm_one (α := ℂ))
  have e := congrArg norm (delta_eval ht hs)
  rw [norm_div,norm_pow,norm_wave,one_pow,div_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^720)] at e
  rw [le_div_iff₀ (by positivity),mul_comm,← e,amount,← code]
  exact h

theorem angular_le (k : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |amplitude k * cheb k (2*x-1)| ≤ ((if k = 0 then 1 else 2 : ℕ):ℝ) := by
  have hc : |cheb k (2*x-1)| ≤ 1 := by
    have hx1 : |2*x-1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,mul_zero,pow_zero] using cheb_bound k 0 hx1
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans ?_
  unfold amplitude
  split <;> norm_num

theorem error_le (h : validRows k L Q) (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |pull (build k Q) (s,x) / 2^328 - baseline k L (s,x) / 2^96| ≤
      (bill k L Q:ℝ) / 2^720 := by
  induction Q generalizing k L with
  | nil =>
    have he := (baselineEstimate 0 0 k L 248).bound (s,x) ⟨hs,hx⟩
    change |2^152 * baseline k L (s,x) / 2^248| ≤ _ at he
    rw [show bill k L [] = moment 0 0 k L * bit 472 by cases L <;> rfl]
    simp only [pull,build,zero_div,zero_sub,abs_neg,Nat.cast_mul,bit_eq,Nat.cast_pow,Nat.cast_ofNat]
    convert he using 1
    · apply congrArg (fun u : ℝ => |u|)
      ring
    · ring
  | cons q Q ih =>
    cases L with
    | nil => simp [validRows] at h
    | cons l L =>
      rw [validRows,Bool.and_eq_true] at h
      have hd := mul_le_mul (angular_le k hx) (distance_le h.1 hs)
        (abs_nonneg _) (Nat.cast_nonneg _)
      rw [← abs_mul,← mul_div_assoc] at hd
      rw [build_pull,baseline,bill,Nat.cast_add,Nat.cast_mul,add_div _ _ ((2:ℝ)^720)]
      convert (abs_add_le _ _).trans (add_le_add hd (ih h.2)) using 1
      apply congrArg (fun u : ℝ => |u|)
      ring

def NearTable (L : List (List ℤ)) (n : ℕ) (ε : ℝ) :=
  ∃ f, Deg n f ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
    |pull f (s,x) - table 248 L (s,x)| ≤ ε

theorem testNear (h : validLevel n L Q a b) (hb : 0 < b) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      |pull (trial Q) (s,x) - table 248 L (s,x)| ≤ (a:ℝ)/b := by
  intro s hs x hx
  have hv := error_le h.1 hs hx
  rw [baseline_zero,show ∀ u : ℝ, u/2^152/2^96=u/2^248 by intro u; ring] at hv
  refine hv.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc := h.2.2
  rw [bit_eq] at hc
  exact_mod_cast hc

theorem near (h : validLevel n L Q a b) (hb : 0 < b) : NearTable L n ((a:ℝ)/b) :=
  ⟨trial Q,(build_degree h.2.1).div _,testNear h hb⟩

end
end Submission.Obl.Clifford__trialGrowth.Repair.High
