import Mathlib

/-! # Weights for a smooth extension across a half-space

Block n corrects the nth moment using n+1 negative nodes, preserving every
earlier moment. Taking these nodes far enough from zero makes each earlier
absolute moment of the new block at most 2⁻ⁿ. -/

open Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordEven.Seeley

structure Block (n : ℕ) where
  a : Fin (n+1) → ℝ
  s : Fin (n+1) → ℝ

def moment {n : ℕ} (b : Block n) (m : ℕ) := ∑ i, b.a i * (b.s i)^m
def mass {n : ℕ} (b : Block n) (m : ℕ) := ∑ i, |b.a i * (b.s i)^m|

def Good {n : ℕ} (b : Block n) (d : ℝ) : Prop :=
  (∀ i, b.s i ≤ -1) ∧ moment b n = d ∧
    ∀ m < n, moment b m = 0 ∧ mass b m ≤ (1/2:ℝ)^n

theorem finite_moments (n : ℕ) (d : ℝ) :
    ∃ b : Block n, (∀ i, b.s i ≤ -1) ∧ moment b n = d ∧
      ∀ m < n, moment b m = 0 := by
  let x : Fin (n+1) → ℝ := fun i => -((i.val : ℝ)+1)
  have hx : Function.Injective x := by
    intro i j h
    apply Fin.ext
    dsimp [x] at h
    exact_mod_cast (show (i.val:ℝ) = j.val by linarith)
  let A := Matrix.vandermonde x
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  let w := fun i : Fin (n+1) => if i.val = n then d else (0:ℝ)
  let b : Block n := ⟨Matrix.vecMul w A⁻¹, x⟩
  have h (i : Fin (n+1)) : moment b i.val = w i := by
    have he : Matrix.vecMul (Matrix.vecMul w A⁻¹) A = w := by
      rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hA,Matrix.vecMul_one]
    exact congrFun he i
  refine ⟨b,fun i => ?_,?_,fun m hm => ?_⟩
  · change -((i.val : ℝ)+1) ≤ -1
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · simpa [w] using h (Fin.last n)
  · simpa [w,hm.ne] using h ⟨m,hm.trans (Nat.lt_succ_self n)⟩

def stretch {n : ℕ} (b : Block n) (L : ℝ) : Block n :=
  ⟨fun i => b.a i / L^n,fun i => L*b.s i⟩

theorem stretch_moment {n : ℕ} (b : Block n) (L : ℝ) (m : ℕ) :
    moment (stretch b L) m = L^m/L^n * moment b m := by
  rw [moment,moment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [stretch,mul_pow]
  ring

theorem stretch_mass {n : ℕ} {b : Block n} (hs : ∀ i, b.s i ≤ -1)
    {L : ℝ} (hl : 1 ≤ L) {m : ℕ} (hm : m < n) :
    mass (stretch b L) m ≤ mass b n / L := by
  have hp : 0 < L := by linarith
  rw [mass,mass,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  simp only [stretch,abs_mul,abs_div,abs_pow,abs_of_pos hp]
  have h₁ := pow_le_pow_right₀ hl hm
  have h₂ := pow_le_pow_right₀ (show 1 ≤ |b.s i| by linarith [neg_le_abs (b.s i),hs i]) hm.le
  rw [pow_succ] at h₁
  field_simp
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      (abs_nonneg (b.a i))]

theorem block_exists (n : ℕ) (d : ℝ) : ∃ b : Block n, Good b d := by
  obtain ⟨b,hs,hm,hz⟩ := finite_moments n d
  have hb : 0 ≤ mass b n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let L := 1 + mass b n / (1/2:ℝ)^n
  have hl : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hp : 0 < L := by linarith
  refine ⟨stretch b L,?_,?_,fun m h => ⟨?_,?_⟩⟩
  · intro i
    change L * b.s i ≤ -1
    exact (mul_le_mul_of_nonneg_left (hs i) hp.le).trans (by linarith)
  · rw [stretch_moment,div_self (pow_ne_zero _ hp.ne'),one_mul,hm]
  · rw [stretch_moment,hz m h,mul_zero]
  · apply (stretch_mass hs hl h).trans
    rw [div_le_iff₀ hp,mul_comm,← div_le_iff₀ (by positivity : (0:ℝ) < (1/2:ℝ)^n)]
    exact le_add_of_nonneg_left zero_le_one

def make (n : ℕ) (h : ∀ m, m < n → Block m) : Block n :=
  (block_exists n (1 - ∑ i : Fin n, moment (h i i.isLt) n)).choose

def blocks (n : ℕ) : Block n := Nat.strongRecOn (motive := Block) n make

theorem blocks_good (n : ℕ) :
    Good (blocks n) (1 - ∑ m ∈ Finset.range n, moment (blocks m) n) := by
  rw [← Fin.sum_univ_eq_sum_range (fun m => moment (blocks m) n) n]
  have he : blocks n = make n (fun m _ => blocks m) := Nat.strongRecOn_eq make n
  rw [he]
  exact (block_exists n _).choose_spec

abbrev Index := Σ n : ℕ, Fin (n+1)
def weight (i : Index) := (blocks i.1).a i.2
def node (i : Index) := (blocks i.1).s i.2

theorem node_neg (i : Index) : node i ≤ -1 := (blocks_good i.1).1 i.2

theorem moments (m : ℕ) : HasSum (fun i => weight i * node i^m) 1 := by
  have h : Summable (fun i => weight i * node i^m) := by
    apply summable_abs_iff.mp
    rw [summable_sigma_of_nonneg (fun _ => abs_nonneg _)]
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simp_rw [tsum_fintype]
    change Summable (fun n => mass (blocks n) m)
    apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop m] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ mass (blocks n) m from Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact ((blocks_good n).2.2 m hn).2
  rw [h.hasSum_iff,h.tsum_sigma]
  simp_rw [tsum_fintype]
  change ∑' n, moment (blocks n) m = 1
  rw [tsum_eq_sum (s := Finset.range (m+1)) ?_,Finset.sum_range_succ,(blocks_good m).2.1]
  · ring
  · intro n hn
    exact ((blocks_good n).2.2 m (by simp at hn; omega)).1

end Submission.Lib.CliffordEven.Seeley
