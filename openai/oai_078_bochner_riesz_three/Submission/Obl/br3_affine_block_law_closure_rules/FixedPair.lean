import Submission.Obl.br3_affine_block_law_closure_rules.ThirdScalar
import Submission.Obl.br3_affine_block_law_closure_rules.OneSidedCore

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

theorem double_parent_product_le {Ω V : Type*} (p : Ω → V → ℝ)
    (μ : Ω → ℝ) (ν : V → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ l, 0 ≤ ν l)
    {K m₀ m₁ Q : ℝ} (hK : 0 ≤ K) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (hQ : m₀ * m₁ ≤ Q) (hpair : ∀ a l, p a l ≤ K * μ a * m₁ * ν l) (a : Ω) (l : V) :
    p a l / Q ≤ K * (μ a / m₀) * ν l := by
  have h := parent_product_le p (fun a => μ a * m₁) ν (fun a => mul_nonneg (hμ a) hm₁.le)
    hν hK (mul_pos hm₀ hm₁) hQ (fun a l => by simpa only [mul_assoc] using hpair a l) a l
  convert h using 1 <;> field_simp <;> ring

namespace PairDirectionData

variable {x q z s σ ρ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ ε}
    (P : PairDirectionData D ε)

structure FixedPairData (γ : ℝ) (J : ℕ) where
  b : D.PairIndex
  pair_pos : 0 < P.pairMass b
  label₀_pos : 0 < D.ν (D.pairAt b).1
  label₁_pos : 0 < D.ν (D.pairAt b).2
  law : Fin D.N → Fin D.M → ℝ
  nonneg : ∀ a l, 0 ≤ law a l
  total : ∑ a, ∑ l, law a l = 1
  ν : Fin D.M → ℝ
  ν_nonneg : ∀ l, 0 ≤ ν l
  ν_total : ∑ l, ν l = 1
  support : ∀ a l, 0 < law a l → 0 < D.π a (D.pairAt b).1 ∧
    0 < D.π a (D.pairAt b).2 ∧ 0 < D.π a l
  point₀ : ∀ a, (∑ l, law a l) ≤ (8 * P.K * ρ ^ (-ε) * ρ ^ (-ε)) * D.frameLaw (D.pairAt b).1 a
  point₁ : ∀ a, (∑ l, law a l) ≤ (8 * P.K * ρ ^ (-ε) * ρ ^ (-ε)) * D.frameLaw (D.pairAt b).2 a
  pair : ∀ a l, law a l ≤ (32 * P.K * ρ ^ (-ε) * ρ ^ (-ε)) * (∑ j, law a j) * ν l
  scalar_cap : ∀ t R, ρ ≤ R → R ≤ 1 →
    ∑ l ∈ univ.filter (fun l => |P.thirdScalar l b - t| ≤ R), ν l ≤
      (128 * ρ ^ (-(γ + s / J))) * R ^ s

theorem ScalarTrimData.fixed_pair (hρ : 0 < ρ) {γ : ℝ} {J : ℕ} (T : ScalarTrimData P γ J) :
    Nonempty (FixedPairData P γ J) := by
  classical
  let Q := fun b => ∑ l, P.thirdTable l b * T.weight l b
  have hQ (b : D.PairIndex) : 0 ≤ Q b :=
    sum_nonneg (fun l _ => mul_nonneg (P.tripleLabels_nonneg l (D.pairAt b)) (T.nonneg l b))
  have hQ1 : ∑ b, Q b = 1 := by rw [show (∑ b, Q b) = ∑ b, ∑ l, P.thirdTable l b * T.weight l b from rfl,
    sum_comm, T.total]
  let w := fun b => D.ν (D.pairAt b).1 * D.ν (D.pairAt b).2
  have hw (b : D.PairIndex) : 0 ≤ w b := mul_nonneg (D.label_nonneg _) (D.label_nonneg _)
  have hw1 : ∑ b, w b = 1 := by
    rw [show (∑ b, w b) = ∑ b, (fun b : Fin D.M × Fin D.M => D.ν b.1 * D.ν b.2) (D.pairAt b) from rfl,
      D.sum_pairAt (fun b : Fin D.M × Fin D.M => D.ν b.1 * D.ν b.2), Fintype.sum_prod_type]
    simp only [← mul_sum, D.label_total, mul_one]
  obtain ⟨b, hbQ, hret⟩ := exists_reference_heavy_parent w Q hw hQ hw1 hQ1 id
  simp only [Submission.Lib.BR3FiniteCore.fiberIn, id_eq, filter_eq', mem_univ, if_pos, sum_singleton] at hbQ hret
  have hQB : Q b ≤ 2 * P.pairMass b := by
    calc
      _ ≤ ∑ l, 2 * P.thirdTable l b := by
        apply sum_le_sum
        intro l _
        have hh := mul_le_mul_of_nonneg_left (T.bound l b) (P.tripleLabels_nonneg l (D.pairAt b))
        simpa only [thirdTable, mul_comm] using hh
      _ = _ := by rw [← mul_sum, P.thirdTable_pair]
  have hb : 0 < P.pairMass b := by linarith
  let p := fun a l => P.physicalTriple a (D.pairAt b) l * T.weight l b / Q b
  have hp (a : Fin D.N) (l : Fin D.M) : 0 ≤ p a l :=
    div_nonneg (mul_nonneg (P.physicalTriple_nonneg a _ l) (T.nonneg l b)) hbQ.le
  have hcol (l : Fin D.M) : ∑ a, p a l = P.thirdTable l b * T.weight l b / Q b := by
    dsimp [p]
    rw [← sum_div, ← sum_mul]
    rfl
  have hp1 : ∑ a, ∑ l, p a l = 1 := by
    rw [sum_comm]
    simp_rw [hcol]
    rw [← sum_div]
    exact div_self hbQ.ne'
  have hsupp (a : Fin D.N) (l : Fin D.M) (ha : 0 < p a l) :
      0 < D.π a (D.pairAt b).1 ∧ 0 < D.π a (D.pairAt b).2 ∧ 0 < D.π a l := by
    have hh : 0 < P.physicalTriple a (D.pairAt b) l * T.weight l b :=
      (div_pos_iff_of_pos_right hbQ).mp ha
    obtain ⟨h₀, h₁, h₂, _⟩ := P.physicalTriple_support
      (pos_of_mul_pos_left hh (T.nonneg l b))
    exact ⟨h₀, h₁, h₂⟩
  have hex : ∃ a l, 0 < p a l := by
    have hh : 0 < ∑ a, ∑ l, p a l := by rw [hp1]; norm_num
    obtain ⟨a, _, ha⟩ := (sum_pos_iff_of_nonneg (fun a _ => sum_nonneg (fun l _ => hp a l))).mp hh
    obtain ⟨l, _, hl⟩ := (sum_pos_iff_of_nonneg (fun l _ => hp a l)).mp ha
    exact ⟨a, l, hl⟩
  obtain ⟨a₀, l₀, ha₀⟩ := hex
  have hk₀ := D.label_pos (hsupp a₀ l₀ ha₀).1
  have hk₁ := D.label_pos (hsupp a₀ l₀ ha₀).2.1
  let C := 2 * P.K * ρ ^ (-ε) * ρ ^ (-ε)
  have hC : 0 < C := by have hh := P.K_pos; dsimp [C]; positivity
  have hprod₀ (a : Fin D.N) (l : Fin D.M) : p a l ≤ C * D.frameLaw (D.pairAt b).1 a * D.ν l := by
    apply double_parent_product_le (fun a l => P.physicalTriple a (D.pairAt b) l * T.weight l b)
      (D.π · (D.pairAt b).1) D.ν (fun a => D.nonneg a _) D.label_nonneg hC.le hk₀ hk₁ hret
      (fun a l => ?_) a l
    have hh := mul_le_mul_of_nonneg_left (P.physicalTriple_product₀ hρ a (D.pairAt b) l)
      (by norm_num : (0 : ℝ) ≤ 2)
    have hh' := mul_le_mul_of_nonneg_left (T.bound l b) (P.physicalTriple_nonneg a (D.pairAt b) l)
    dsimp [C]
    nlinarith only [hh, hh']
  have hprod₁ (a : Fin D.N) (l : Fin D.M) : p a l ≤ C * D.frameLaw (D.pairAt b).2 a * D.ν l := by
    apply double_parent_product_le (fun a l => P.physicalTriple a (D.pairAt b) l * T.weight l b)
      (D.π · (D.pairAt b).2) D.ν (fun a => D.nonneg a _) D.label_nonneg hC.le hk₁ hk₀
      (by simpa only [w, mul_comm] using hret) (fun a l => ?_) a l
    have hh := mul_le_mul_of_nonneg_left (P.physicalTriple_product₁ hρ a (D.pairAt b) l)
      (by norm_num : (0 : ℝ) ≤ 2)
    have hh' := mul_le_mul_of_nonneg_left (T.bound l b) (P.physicalTriple_nonneg a (D.pairAt b) l)
    dsimp [C]
    nlinarith only [hh, hh']
  obtain ⟨p₁, hp₁, hp₁1, hdom₁, hsupp₁, hpair₁⟩ := exists_column_core p hp hp1
    (D.frameLaw (D.pairAt b).1) (D.frameLaw_nonneg _) D.ν D.label_nonneg D.label_total hC.le hprod₀
  let ν := fun l => ∑ a, p₁ a l
  have hν (l : Fin D.M) : 0 ≤ ν l := sum_nonneg (fun a _ => hp₁ a l)
  have hν1 : ∑ l, ν l = 1 := by rw [show (∑ l, ν l) = ∑ l, ∑ a, p₁ a l from rfl, sum_comm, hp₁1]
  obtain ⟨p₂, hp₂, hp₂1, hdom₂, hsupp₂, hpair₂⟩ := exists_row_core p₁ hp₁ hp₁1
    (D.frameLaw (D.pairAt b).1) (D.frameLaw_nonneg _) (D.frameLaw_total _ hk₀)
    ν hν (by positivity : 0 ≤ 4 * C) hpair₁
  have hdom (a : Fin D.N) (l : Fin D.M) : p₂ a l ≤ 4 * p a l := by
    have hh := mul_le_mul_of_nonneg_left (hdom₁ a l) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [hdom₂ a l]
  refine ⟨{
    b := b
    pair_pos := hb
    label₀_pos := hk₀
    label₁_pos := hk₁
    law := p₂
    nonneg := hp₂
    total := hp₂1
    ν := ν
    ν_nonneg := hν
    ν_total := hν1
    support := fun a l ha => hsupp a l (hsupp₁ a l (hsupp₂ a l ha))
    point₀ := ?_
    point₁ := ?_
    pair := ?_
    scalar_cap := ?_ }⟩
  · intro a
    calc
      _ ≤ ∑ l, 4 * (C * D.frameLaw (D.pairAt b).1 a * D.ν l) :=
        sum_le_sum (fun l _ => (hdom a l).trans (mul_le_mul_of_nonneg_left (hprod₀ a l) (by norm_num)))
      _ = _ := by simp only [← mul_assoc, ← mul_sum, D.label_total, mul_one]; dsimp [C]; ring
  · intro a
    calc
      _ ≤ ∑ l, 4 * (C * D.frameLaw (D.pairAt b).2 a * D.ν l) :=
        sum_le_sum (fun l _ => (hdom a l).trans (mul_le_mul_of_nonneg_left (hprod₁ a l) (by norm_num)))
      _ = _ := by simp only [← mul_assoc, ← mul_sum, D.label_total, mul_one]; dsimp [C]; ring
  · intro a l
    convert hpair₂ a l using 1 <;> dsimp [C] <;> ring
  · intro t R hR hR1
    have hcap := T.cap b hbQ t R hR hR1
    have hνdom (l : Fin D.M) : ν l ≤ 2 * (P.thirdTable l b * T.weight l b / Q b) := by
      apply (sum_le_sum (fun a _ => hdom₁ a l)).trans_eq
      rw [← mul_sum, hcol]
    calc
      _ ≤ ∑ l ∈ univ.filter (fun l => |P.thirdScalar l b - t| ≤ R),
          2 * (P.thirdTable l b * T.weight l b / Q b) := sum_le_sum (fun l _ => hνdom l)
      _ = 2 * ∑ l ∈ univ.filter (fun l => |P.thirdScalar l b - t| ≤ R),
          (P.thirdTable l b * T.weight l b / Q b) := by rw [mul_sum]
      _ ≤ 2 * ((64 * ρ ^ (-(γ + s / J))) * R ^ s) := mul_le_mul_of_nonneg_left hcap (by norm_num)
      _ = _ := by ring

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
