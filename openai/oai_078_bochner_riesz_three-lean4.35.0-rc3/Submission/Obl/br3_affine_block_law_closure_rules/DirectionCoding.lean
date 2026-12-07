import Submission.Obl.br3_isotropic_uniform_rate_gap.NestedGrid
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsDeficits

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Two bounded charts for an unoriented planar direction. -/
structure ProjectiveDirection where
  chart : Bool
  value : ℝ
  bound : |value| ≤ 1

private theorem bounded_ratio {a b : ℝ} (h : |a| ≤ |b|) : |a / b| ≤ 1 := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [abs_div]
    exact (div_le_one (abs_pos.mpr hb)).mpr h

/-- This includes the zero vector, assigned the first chart and value zero. -/
noncomputable def projectiveDirection (x y : ℝ) : ProjectiveDirection :=
  if h : |y| ≤ |x| then ⟨false, y / x, bounded_ratio h⟩
  else ⟨true, x / y, bounded_ratio (le_of_not_ge h)⟩

namespace ProjectiveDirection

/-- The finite alphabet for one dyadic direction dyadicCode. -/
abbrev Code (b : ℕ) := Bool × (Icc (-((2 : ℕ) ^ b : ℤ)) ((2 : ℕ) ^ b : ℤ))

theorem card_code (b : ℕ) : Fintype.card (Code b) = 2 * (2 * 2 ^ b + 1) := by
  simp only [Code, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Int.card_Icc]
  have h : (0 : ℤ) ≤ (2 : ℕ) ^ b := by positivity
  omega

theorem scalar_bounds (d : ProjectiveDirection) (b : ℕ) :
    -((2 : ℕ) ^ b : ℤ) ≤ scalarPrefix 2 b d.value ∧
      scalarPrefix 2 b d.value ≤ ((2 : ℕ) ^ b : ℤ) := by
  have hp : 0 ≤ (2 : ℝ) ^ b := by positivity
  have hlo : -(((2 : ℕ) ^ b : ℕ) : ℝ) ≤ (2 : ℝ) ^ b * d.value := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_neg_one] using
      mul_le_mul_of_nonneg_left (abs_le.mp d.bound).1 hp
  have hhi : (2 : ℝ) ^ b * d.value ≤ (((2 : ℕ) ^ b : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_one] using
      mul_le_mul_of_nonneg_left (abs_le.mp d.bound).2 hp
  constructor
  · unfold scalarPrefix
    apply Int.le_floor.mpr
    simpa only [Int.cast_neg, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using hlo
  · unfold scalarPrefix
    have h := Int.floor_le_floor hhi
    rw [Int.floor_natCast] at h
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- The chart tag is kept at every depth; the scalar grid is exactly nested. -/
noncomputable def dyadicCode (b : ℕ) (d : ProjectiveDirection) : Code b :=
  (d.chart, ⟨scalarPrefix 2 b d.value, mem_Icc.mpr (d.scalar_bounds b)⟩)

/-- The scalar-dyadicCode code is injective on its raw chart-and-integer description. -/
def decode {b : ℕ} (c : Code b) : Bool × ℤ := (c.1, c.2.1)

theorem decode_injective (b : ℕ) : Function.Injective (@decode b) := by
  intro a c h
  refine Prod.ext ?_ ?_
  · exact congrArg (fun p : Bool × ℤ => p.1) h
  · exact Subtype.ext (congrArg Prod.snd h)

theorem prefix_nested {b c : ℕ} (hbc : b ≤ c) (d e : ProjectiveDirection)
    (h : dyadicCode c d = dyadicCode c e) : dyadicCode b d = dyadicCode b e := by
  refine Prod.ext ?_ ?_
  · exact congrArg (fun p : Code c => p.1) h
  · apply Subtype.ext
    exact scalarPrefix_nested (by decide : 0 < 2) hbc
      (congrArg (fun p : Code c => p.2.1) h)

/-- Every child over a given dyadic parent lies in one fixed integer interval. -/
theorem prefix_child_mem {b c : ℕ} (hbc : b ≤ c) (d : ProjectiveDirection) :
    scalarPrefix 2 c d.value ∈
      Ico (((2 : ℕ) ^ (c - b) : ℤ) * scalarPrefix 2 b d.value)
        (((2 : ℕ) ^ (c - b) : ℤ) * scalarPrefix 2 b d.value + (2 : ℕ) ^ (c - b)) := by
  have hm : (0 : ℤ) < ((2 : ℕ) ^ (c - b) : ℤ) := by positivity
  have hd := scalarPrefix_div (by decide : 0 < 2) hbc d.value
  simp only [Nat.cast_pow] at hd
  have hlo := Int.ediv_mul_le (scalarPrefix 2 c d.value) hm.ne'
  have hhi := Int.emod_lt_of_pos (scalarPrefix 2 c d.value) hm
  have hsum := Int.emod_add_mul_ediv (scalarPrefix 2 c d.value) ((2 : ℕ) ^ (c - b) : ℤ)
  rw [hd] at hlo hsum
  exact mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩

/-- A direction parent has at most two to the depth difference children. -/
theorem prefix_branching {Ω : Type*} {b c : ℕ} (hbc : b ≤ c)
    (S : Finset Ω) (D : Ω → ProjectiveDirection) (a : Code b) :
    ((S.filter (fun ω => dyadicCode b (D ω) = a)).image (fun ω => dyadicCode c (D ω))).card ≤
      (2 : ℕ) ^ (c - b) := by
  classical
  let T := (S.filter (fun ω => dyadicCode b (D ω) = a)).image (fun ω => dyadicCode c (D ω))
  have hsub : T.image decode ⊆
      ({a.1} ×ˢ Ico (((2 : ℕ) ^ (c - b) : ℤ) * a.2.1)
        (((2 : ℕ) ^ (c - b) : ℤ) * a.2.1 + (2 : ℕ) ^ (c - b))) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hw
    have hparent := (mem_filter.mp hω).2
    have hchart := congrArg Prod.fst hparent
    have hscalar := congrArg (fun p : Code b => p.2.1) hparent
    have hchild := prefix_child_mem hbc (D ω)
    rw [show scalarPrefix 2 b (D ω).value = a.2.1 from hscalar] at hchild
    exact mem_product.mpr ⟨mem_singleton.mpr hchart, hchild⟩
  calc
    _ = (T.image decode).card := (card_image_of_injective T (decode_injective c)).symm
    _ ≤ _ := card_le_card hsub
    _ = (2 : ℕ) ^ (c - b) := by
      simp only [card_product, card_singleton, one_mul, Int.card_Ico,
        add_sub_cancel_left, ← Nat.cast_pow, Int.toNat_natCast]

/-- The chart bit contributes no new entropy inside a direction parent. -/
theorem prefix_conditional_increment {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (D : Ω → ProjectiveDirection) (X : Ω → P) {b c : ℕ} (hbc : b ≤ c) :
    0 ≤ Obs.condEnt p (fun ω => dyadicCode c (D ω)) X -
      Obs.condEnt p (fun ω => dyadicCode b (D ω)) X ∧
    Obs.condEnt p (fun ω => dyadicCode c (D ω)) X -
      Obs.condEnt p (fun ω => dyadicCode b (D ω)) X ≤ (c - b : ℕ) * Real.log 2 := by
  classical
  have heq := obs_nested_conditional_increment p
    (fun ω => dyadicCode c (D ω)) (fun ω => dyadicCode b (D ω)) X
    (fun ω ω' h => prefix_nested hbc _ _ h)
  rw [← heq]
  refine ⟨Obs.condEnt_nonneg hp _ _, ?_⟩
  have hcard (ω : Ω) (_hω : 0 < p ω) :
      (((univ.filter (fun ω' => 0 < p ω' ∧
        (X ω', dyadicCode b (D ω')) = (X ω, dyadicCode b (D ω)))).image
          (fun ω' => dyadicCode c (D ω'))).card : ℝ) ≤ ((2 : ℝ) ^ (c - b)) := by
    have hsub : univ.filter (fun ω' => 0 < p ω' ∧
        (X ω', dyadicCode b (D ω')) = (X ω, dyadicCode b (D ω))) ⊆
          univ.filter (fun ω' => dyadicCode b (D ω') = dyadicCode b (D ω)) := by
      intro ω' hω'
      exact mem_filter.mpr ⟨mem_univ ω', congrArg Prod.snd (mem_filter.mp hω').2.2⟩
    have h := (card_le_card (image_subset_image hsub)).trans
      (prefix_branching hbc univ D (dyadicCode b (D ω)))
    exact_mod_cast h
  have h := Obs.condEnt_le_log_of_card hp (fun ω => dyadicCode c (D ω))
    (fun ω => (X ω, dyadicCode b (D ω))) hcard
  rw [hp1, mul_one, Real.log_pow] at h
  exact h

theorem prefix_conditional_bound {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (D : Ω → ProjectiveDirection) (X : Ω → P) (b : ℕ) :
    0 ≤ Obs.condEnt p (fun ω => dyadicCode b (D ω)) X ∧
      Obs.condEnt p (fun ω => dyadicCode b (D ω)) X ≤ Real.log 6 + b * Real.log 2 := by
  classical
  refine ⟨Obs.condEnt_nonneg hp _ _, ?_⟩
  have hcard (ω : Ω) (_ : 0 < p ω) :
      (((univ.filter (fun ω' => 0 < p ω' ∧ X ω' = X ω)).image
        (fun ω' => dyadicCode b (D ω'))).card : ℝ) ≤ 6 * (2 : ℝ) ^ b := by
    have hc : ((univ.filter (fun ω' => 0 < p ω' ∧ X ω' = X ω)).image
      (fun ω' => dyadicCode b (D ω'))).card ≤ Fintype.card (Code b) := card_le_univ _
    rw [card_code] at hc
    have hpow : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_pow _ _ (by decide)
    have hc' : ((univ.filter (fun ω' => 0 < p ω' ∧ X ω' = X ω)).image
      (fun ω' => dyadicCode b (D ω'))).card ≤ 6 * (2 : ℕ) ^ b := by omega
    exact_mod_cast hc'
  have h := Obs.condEnt_le_log_of_card hp (fun ω => dyadicCode b (D ω)) X hcard
  rw [hp1, mul_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  exact h

theorem prefix_conditional_dist {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (D : Ω → ProjectiveDirection) (X : Ω → P) (b c : ℕ) :
    |Obs.condEnt p (fun ω => dyadicCode b (D ω)) X -
      Obs.condEnt p (fun ω => dyadicCode c (D ω)) X| ≤
        |(b : ℝ) - c| * Real.log 2 := by
  rcases le_total b c with h | h
  · have hi := prefix_conditional_increment p hp hp1 D X h
    have hcast : (b : ℝ) ≤ c := Nat.cast_le.mpr h
    rw [abs_of_nonpos (by linarith [hi.1]),
      abs_of_nonpos (sub_nonpos.mpr hcast)]
    rw [Nat.cast_sub h] at hi
    linarith [hi.2]
  · have hi := prefix_conditional_increment p hp hp1 D X h
    have hcast : (c : ℝ) ≤ b := Nat.cast_le.mpr h
    rw [abs_of_nonneg hi.1, abs_of_nonneg (sub_nonneg.mpr hcast)]
    rw [Nat.cast_sub h] at hi
    exact hi.2

end ProjectiveDirection

end Submission.Obl.br3_affine_block_law_closure_rules
