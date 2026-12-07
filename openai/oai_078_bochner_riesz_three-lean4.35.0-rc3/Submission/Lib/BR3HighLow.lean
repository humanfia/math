import Mathlib
import Submission.Lib.BR3Incidence

/-!
# Weighted consequences of an unweighted planar high-low incidence bound

Adapted from: here:o036

The high-low input is a hypothesis. Finite weight layers extend it to arbitrary
multiplicities; dyadic layers of positive integer multiplicities cost a square
root of the number of layer pairs in the high term, with only a fixed loss in
the low coefficient. No analytic high-low estimate is assumed without being
passed as an explicit hypothesis.
-/

namespace Submission.Lib.BR3HighLow

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The incidence count at the indicated vertical width. -/
noncomputable def incidenceCount (r : ℝ) (P L : Finset Plane) : ℝ := by
  classical
  exact ∑ x ∈ P, ((L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ r)).card : ℝ)

/-- The independent analytic hypothesis, at a specified constant. -/
def HighLow (C : ℝ) : Prop := by
  classical
  exact ∀ ρ K : ℝ, 0 < ρ → 2 ≤ K → K * ρ ≤ 1 →
    ∀ P L : Finset Plane,
    (∀ S ∈ ({P, L} : Finset (Finset Plane)),
      (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) →
    incidenceCount ρ P L ≤
      C * K ^ 2 * Real.sqrt ((P.card : ℝ) * L.card / ρ) +
        C / K * incidenceCount (K * ρ) P L

theorem incidenceCount_nonneg (r : ℝ) (P L : Finset Plane) :
    0 ≤ incidenceCount r P L := by
  classical
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- Every assigned incidence contributes to the incidence count of the union. -/
theorem assigned_le_incidenceCount {r m : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane}
    (hcard : ∀ x ∈ P, m ≤ ((T x).card : ℝ))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ r) :
    (P.card : ℝ) * m ≤ incidenceCount r P (P.biUnion T) := by
  classical
  calc
    (P.card : ℝ) * m = ∑ _x ∈ P, m := by simp
    _ ≤ ∑ x ∈ P, ((T x).card : ℝ) := Finset.sum_le_sum hcard
    _ ≤ incidenceCount r P (P.biUnion T) := by
      apply Finset.sum_le_sum
      intro x hx
      exact_mod_cast Finset.card_le_card (show T x ⊆ _ from fun l hl =>
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hl⟩, hinc x hx l hl⟩)

/-- The high case after squaring; the statement keeps all constants explicit. -/
theorem high_case_squared {C K ρ p l m : ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hp : 0 < p) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h : p * m ≤ 2 * (C * K ^ 2 * Real.sqrt (p * l / ρ))) :
    ρ * p * m ^ 2 ≤ 4 * C ^ 2 * K ^ 4 * l := by
  have hq : 0 ≤ p * l / ρ := by positivity
  have hleft : 0 ≤ p * m := mul_nonneg hp.le hm
  have hright : 0 ≤ 2 * (C * K ^ 2 * Real.sqrt (p * l / ρ)) := by positivity
  have hsq := pow_le_pow_left₀ hleft h 2
  have hsqrt := Real.sq_sqrt hq
  have hs : p ^ 2 * m ^ 2 ≤ 4 * C ^ 2 * K ^ 4 * (p * l / ρ) := by
    calc
      p ^ 2 * m ^ 2 = (p * m) ^ 2 := by ring
      _ ≤ (2 * (C * K ^ 2 * Real.sqrt (p * l / ρ))) ^ 2 := hsq
      _ = 4 * C ^ 2 * K ^ 4 * (Real.sqrt (p * l / ρ)) ^ 2 := by ring
      _ = _ := by rw [hsqrt]
  have hs' := mul_le_mul_of_nonneg_right hs hρ.le
  have hid : (4 * C ^ 2 * K ^ 4 * (p * l / ρ)) * ρ =
      (4 * C ^ 2 * K ^ 4 * l) * p := by field_simp
  rw [hid] at hs'
  have hcancel : (ρ * p * m ^ 2) * p ≤ (4 * C ^ 2 * K ^ 4 * l) * p := by
    nlinarith [hs']
  exact le_of_mul_le_mul_right hcancel hp

/-- Fine assigned incidences either force a large line set or grow at the next width. -/
theorem HighLow.dichotomy {C ρ K m : ℝ} (h : HighLow C)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hK : 2 ≤ K) (hKρ : K * ρ ≤ 1)
    {P L : Finset Plane} (hP : P.Nonempty) (hm : 0 ≤ m)
    (hsets : ∀ S ∈ ({P, L} : Finset (Finset Plane)),
      (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y))
    (hI : (P.card : ℝ) * m ≤ incidenceCount ρ P L) :
    ρ * (P.card : ℝ) * m ^ 2 ≤ 4 * C ^ 2 * K ^ 4 * (L.card : ℝ) ∨
      (P.card : ℝ) * m ≤ 2 * (C / K * incidenceCount (K * ρ) P L) := by
  classical
  have ha := h ρ K hρ hK hKρ P L hsets
  by_cases hh : (P.card : ℝ) * m ≤
      2 * (C * K ^ 2 * Real.sqrt ((P.card : ℝ) * L.card / ρ))
  · exact Or.inl (high_case_squared hρ hC
      (by exact_mod_cast Finset.card_pos.mpr hP) (Nat.cast_nonneg _) hm hh)
  · exact Or.inr (by linarith)


open scoped BigOperators

/-- A finite sum of incidence counts with weights constant on each layer. -/
noncomputable def layeredCount {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (P : ι → Finset Plane) (L : κ → Finset Plane)
    (r : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, a i * b j * incidenceCount r (P i) (L j)

/-- Cauchy--Schwarz sums the high errors of arbitrary nonnegative layers. -/
theorem layered_sqrt_bound {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (P : ι → Finset Plane) (L : κ → Finset Plane)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∑ i ∈ A, ∑ j ∈ B, a i * b j *
      Real.sqrt (((P i).card : ℝ) * (L j).card / ρ)) ≤
      Real.sqrt (((A.card : ℝ) * B.card) *
        (∑ i ∈ A, a i ^ 2 * (P i).card) *
        (∑ j ∈ B, b j ^ 2 * (L j).card) / ρ) := by
  classical
  let t (ij : ι × κ) : ℝ := a ij.1 * b ij.2 *
    Real.sqrt (((P ij.1).card : ℝ) * (L ij.2).card / ρ)
  have he : ∑ ij ∈ (A ×ˢ B), t ij ^ 2 =
      (∑ i ∈ A, a i ^ 2 * (P i).card) *
        (∑ j ∈ B, b j ^ 2 * (L j).card) / ρ := by
    rw [Finset.sum_product]
    calc
      _ = ∑ i ∈ A, ∑ j ∈ B,
          (a i ^ 2 * (P i).card) * (b j ^ 2 * (L j).card) / ρ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [t]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      _ = _ := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.sum_div]
  have hc := sq_sum_le_card_mul_sum_sq (s := (A ×ˢ B)) (f := t)
  rw [he, Finset.card_product, Nat.cast_mul] at hc
  have hc' : (∑ ij ∈ (A ×ˢ B), t ij) ^ 2 ≤
      ((A.card : ℝ) * B.card) * (∑ i ∈ A, a i ^ 2 * (P i).card) *
        (∑ j ∈ B, b j ^ 2 * (L j).card) / ρ := by
    convert hc using 1
    ring
  simpa only [Finset.sum_product, t] using Real.le_sqrt_of_sq_le hc'

/-- The high-low input extends to finitely many nonnegative multiplicity layers.
Only the high error grows with the number of layers; the low coefficient is unchanged. -/
theorem HighLow.layered {ι κ : Type*} {C ρ K : ℝ} (h : HighLow C)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hK : 2 ≤ K) (hKρ : K * ρ ≤ 1)
    (A : Finset ι) (B : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (P : ι → Finset Plane) (L : κ → Finset Plane)
    (ha : ∀ i ∈ A, 0 ≤ a i) (hb : ∀ j ∈ B, 0 ≤ b j)
    (hsets : ∀ i ∈ A, ∀ j ∈ B,
      ∀ S ∈ ({P i, L j} : Finset (Finset Plane)),
        (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) :
    layeredCount A B a b P L ρ ≤
      C * K ^ 2 * Real.sqrt (((A.card : ℝ) * B.card) *
        (∑ i ∈ A, a i ^ 2 * (P i).card) *
        (∑ j ∈ B, b j ^ 2 * (L j).card) / ρ) +
      C / K * layeredCount A B a b P L (K * ρ) := by
  classical
  calc
    layeredCount A B a b P L ρ ≤
        ∑ i ∈ A, ∑ j ∈ B, a i * b j *
          (C * K ^ 2 * Real.sqrt (((P i).card : ℝ) * (L j).card / ρ) +
            C / K * incidenceCount (K * ρ) (P i) (L j)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (h ρ K hρ hK hKρ (P i) (L j) (hsets i hi j hj)) (mul_nonneg (ha i hi) (hb j hj))
    _ = C * K ^ 2 *
          (∑ i ∈ A, ∑ j ∈ B, a i * b j * Real.sqrt (((P i).card : ℝ) * (L j).card / ρ)) +
        C / K * layeredCount A B a b P L (K * ρ) := by
      simp only [layeredCount]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
        apply Finset.sum_congr rfl <;> intro j hj <;> ring
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (layered_sqrt_bound A B a b P L hρ)
          (mul_nonneg hC (sq_nonneg K))
      · exact le_rfl

/-- Incidences with arbitrary real multiplicities on the two finite vertex sets. -/
noncomputable def weightedCount (r : ℝ) (P L : Finset Plane)
    (w v : Plane → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ P, ∑ l ∈ L,
    if |x 1 - l 0 * x 0 - l 1| ≤ r then w x * v l else 0

theorem weightedCount_const (r a b : ℝ) (P L : Finset Plane) :
    weightedCount r P L (fun _ => a) (fun _ => b) = a * b * incidenceCount r P L := by
  classical
  calc
    _ = ∑ x ∈ P, ∑ l ∈ L, (a * b) *
        (if |x 1 - l 0 * x 0 - l 1| ≤ r then (1 : ℝ) else 0) := by
      simp only [weightedCount, mul_ite, mul_one, mul_zero]
    _ = a * b * ∑ x ∈ P, ∑ l ∈ L,
        (if |x 1 - l 0 * x 0 - l 1| ≤ r then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
    _ = _ := by simp only [Finset.sum_boole, incidenceCount]

theorem weightedCount_mono {r : ℝ} {P L : Finset Plane} {w v w' v' : Plane → ℝ}
    (hw : ∀ x ∈ P, w x ≤ w' x) (hv : ∀ l ∈ L, v l ≤ v' l)
    (hw' : ∀ x ∈ P, 0 ≤ w' x) (hv0 : ∀ l ∈ L, 0 ≤ v l) :
    weightedCount r P L w v ≤ weightedCount r P L w' v' := by
  classical
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro l hl
  dsimp
  split_ifs
  · exact mul_le_mul (hw x hx) (hv l hl) (hv0 l hl) (hw' x hx)
  · exact le_rfl

/-- Partitioning both vertex sets partitions the weighted count exactly. -/
theorem weightedCount_partition {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (r : ℝ) (P L : Finset Plane) (w v : Plane → ℝ)
    (A : Finset ι) (B : Finset κ) (f : Plane → ι) (g : Plane → κ)
    (hf : ∀ x ∈ P, f x ∈ A) (hg : ∀ l ∈ L, g l ∈ B) :
    weightedCount r P L w v =
      ∑ i ∈ A, ∑ j ∈ B,
        weightedCount r (P.filter (fun x => f x = i)) (L.filter (fun l => g l = j)) w v := by
  classical
  let H (x l : Plane) : ℝ :=
    if |x 1 - l 0 * x 0 - l 1| ≤ r then w x * v l else 0
  change (∑ x ∈ P, ∑ l ∈ L, H x l) = _
  calc
    _ = ∑ i ∈ A, ∑ x ∈ P.filter (fun x => f x = i), ∑ l ∈ L, H x l :=
      (Finset.sum_fiberwise_of_maps_to hf _).symm
    _ = ∑ i ∈ A, ∑ x ∈ P.filter (fun x => f x = i),
        ∑ j ∈ B, ∑ l ∈ L.filter (fun l => g l = j), H x l := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro x hx
      exact (Finset.sum_fiberwise_of_maps_to hg _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      rfl

/-- Approximately constant multiplicities compare to their lower layer values. -/
theorem weightedCount_flat_bounds {r a b : ℝ} (P L : Finset Plane)
    (w v : Plane → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ x ∈ P, a ≤ w x ∧ w x ≤ 2 * a)
    (hv : ∀ l ∈ L, b ≤ v l ∧ v l ≤ 2 * b) :
    a * b * incidenceCount r P L ≤ weightedCount r P L w v ∧
      weightedCount r P L w v ≤ 4 * (a * b * incidenceCount r P L) := by
  have hlo := weightedCount_mono (r := r)
    (fun x hx => (hw x hx).1) (fun l hl => (hv l hl).1)
    (fun x hx => ha.trans (hw x hx).1) (fun _ _ => hb)
  have hhi := weightedCount_mono (r := r)
    (fun x hx => (hw x hx).2) (fun l hl => (hv l hl).2)
    (fun _ _ => by positivity : ∀ x ∈ P, (0 : ℝ) ≤ 2 * a)
    (fun l hl => hb.trans (hv l hl).1)
  rw [weightedCount_const] at hlo hhi
  exact ⟨hlo, hhi.trans_eq (by ring)⟩

/-- The lower values of multiplicity layers have no more squared mass than the original weights. -/
theorem layer_energy_le {ι : Type*} [DecidableEq ι]
    (P : Finset Plane) (w : Plane → ℝ) (A : Finset ι) (f : Plane → ι) (a : ι → ℝ)
    (hf : ∀ x ∈ P, f x ∈ A) (ha : ∀ i ∈ A, 0 ≤ a i)
    (hw : ∀ x ∈ P, a (f x) ≤ w x) :
    (∑ i ∈ A, a i ^ 2 * (P.filter (fun x => f x = i)).card) ≤ ∑ x ∈ P, w x ^ 2 := by
  classical
  calc
    _ = ∑ i ∈ A, ∑ x ∈ P.filter (fun x => f x = i), a (f x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        _ = ∑ _x ∈ P.filter (fun x => f x = i), a i ^ 2 := by simp [mul_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x ∈ P, a (f x) ^ 2 := Finset.sum_fiberwise_of_maps_to hf _
    _ ≤ _ := Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (ha _ (hf x hx)) (hw x hx) 2

/-- The unweighted high-low hypothesis controls arbitrary multiplicities after a
finite partition into weight ranges of ratio two. -/
theorem HighLow.weighted_of_layers {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {C ρ K : ℝ} (h : HighLow C) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hK : 2 ≤ K) (hKρ : K * ρ ≤ 1)
    (P L : Finset Plane) (w v : Plane → ℝ)
    (A : Finset ι) (B : Finset κ) (f : Plane → ι) (g : Plane → κ)
    (a : ι → ℝ) (b : κ → ℝ)
    (hf : ∀ x ∈ P, f x ∈ A) (hg : ∀ l ∈ L, g l ∈ B)
    (ha : ∀ i ∈ A, 0 ≤ a i) (hb : ∀ j ∈ B, 0 ≤ b j)
    (hw : ∀ x ∈ P, a (f x) ≤ w x ∧ w x ≤ 2 * a (f x))
    (hv : ∀ l ∈ L, b (g l) ≤ v l ∧ v l ≤ 2 * b (g l))
    (hsets : ∀ S ∈ ({P, L} : Finset (Finset Plane)),
      (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) :
    weightedCount ρ P L w v ≤
      4 * C * K ^ 2 * Real.sqrt (((A.card : ℝ) * B.card) *
        (∑ x ∈ P, w x ^ 2) * (∑ l ∈ L, v l ^ 2) / ρ) +
      4 * C / K * weightedCount (K * ρ) P L w v := by
  classical
  let Ps (i : ι) := P.filter (fun x => f x = i)
  let Ls (j : κ) := L.filter (fun l => g l = j)
  have hw' (i : ι) : ∀ x ∈ Ps i, a i ≤ w x ∧ w x ≤ 2 * a i := by
    intro x hx
    simpa only [(Finset.mem_filter.mp hx).2] using hw x (Finset.mem_filter.mp hx).1
  have hv' (j : κ) : ∀ l ∈ Ls j, b j ≤ v l ∧ v l ≤ 2 * b j := by
    intro l hl
    simpa only [(Finset.mem_filter.mp hl).2] using hv l (Finset.mem_filter.mp hl).1
  have hflat (i : ι) (hi : i ∈ A) (j : κ) (hj : j ∈ B) (r : ℝ) :=
    weightedCount_flat_bounds (r := r) (Ps i) (Ls j) w v (ha i hi) (hb j hj) (hw' i) (hv' j)
  have hfine : weightedCount ρ P L w v ≤ 4 * layeredCount A B a b Ps Ls ρ := by
    rw [weightedCount_partition ρ P L w v A B f g hf hg]
    simp only [layeredCount, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact (hflat i hi j hj ρ).2
  have hlow : layeredCount A B a b Ps Ls (K * ρ) ≤ weightedCount (K * ρ) P L w v := by
    rw [weightedCount_partition (K * ρ) P L w v A B f g hf hg]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact (hflat i hi j hj (K * ρ)).1
  have hsets' : ∀ i ∈ A, ∀ j ∈ B,
      ∀ S ∈ ({Ps i, Ls j} : Finset (Finset Plane)),
        (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) := by
    intro i hi j hj S hS
    have hP := hsets P (by simp)
    have hL := hsets L (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact ⟨fun x hx => hP.1 x (Finset.mem_filter.mp hx).1,
        fun x hx y hy hne => hP.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne⟩
    · exact ⟨fun x hx => hL.1 x (Finset.mem_filter.mp hx).1,
        fun x hx y hy hne => hL.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne⟩
  have hanalytic := h.layered hC hρ hK hKρ A B a b Ps Ls ha hb hsets'
  have heP := layer_energy_le P w A f a hf ha (fun x hx => (hw x hx).1)
  have heL := layer_energy_le L v B g b hg hb (fun l hl => (hv l hl).1)
  have he : ((A.card : ℝ) * B.card) * (∑ i ∈ A, a i ^ 2 * (Ps i).card) *
      (∑ j ∈ B, b j ^ 2 * (Ls j).card) / ρ ≤
      ((A.card : ℝ) * B.card) * (∑ x ∈ P, w x ^ 2) * (∑ l ∈ L, v l ^ 2) / ρ := by
    apply div_le_div_of_nonneg_right _ hρ.le
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left heP (by positivity)
    · exact heL
    · exact Finset.sum_nonneg (fun j hj => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    · positivity
  have hK0 : 0 ≤ K := by linarith
  have hCdiv : 0 ≤ C / K := div_nonneg hC hK0
  calc
    _ ≤ 4 * layeredCount A B a b Ps Ls ρ := hfine
    _ ≤ 4 * (C * K ^ 2 * Real.sqrt (((A.card : ℝ) * B.card) *
          (∑ i ∈ A, a i ^ 2 * (Ps i).card) *
          (∑ j ∈ B, b j ^ 2 * (Ls j).card) / ρ) +
          C / K * layeredCount A B a b Ps Ls (K * ρ)) :=
      mul_le_mul_of_nonneg_left hanalytic (by norm_num)
    _ ≤ 4 * (C * K ^ 2 * Real.sqrt (((A.card : ℝ) * B.card) *
          (∑ x ∈ P, w x ^ 2) * (∑ l ∈ L, v l ^ 2) / ρ) +
          C / K * weightedCount (K * ρ) P L w v) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (mul_nonneg hC (sq_nonneg K)))
        (mul_le_mul_of_nonneg_left hlow hCdiv)
    _ = _ := by ring

/-- Positive integer multiplicities need at most logarithmically many layers. -/
theorem HighLow.natWeighted {C ρ K : ℝ} (h : HighLow C)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hK : 2 ≤ K) (hKρ : K * ρ ≤ 1)
    (P L : Finset Plane) (w v : Plane → ℕ) (Jp Jl : ℕ)
    (hw : ∀ x ∈ P, 0 < w x ∧ w x < 2 ^ Jp)
    (hv : ∀ l ∈ L, 0 < v l ∧ v l < 2 ^ Jl)
    (hsets : ∀ S ∈ ({P, L} : Finset (Finset Plane)),
      (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) :
    weightedCount ρ P L (fun x => (w x : ℝ)) (fun l => (v l : ℝ)) ≤
      4 * C * K ^ 2 * Real.sqrt (((Jp : ℝ) * Jl) *
        (∑ x ∈ P, (w x : ℝ) ^ 2) * (∑ l ∈ L, (v l : ℝ) ^ 2) / ρ) +
      4 * C / K * weightedCount (K * ρ) P L (fun x => (w x : ℝ)) (fun l => (v l : ℝ)) := by
  classical
  have hrange {S : Finset Plane} {u : Plane → ℕ} {J : ℕ}
      (hu : ∀ x ∈ S, 0 < u x ∧ u x < 2 ^ J) :
      ∀ x ∈ S, Nat.log 2 (u x) ∈ Finset.range J := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.log_lt_of_lt_pow (hu x hx).1.ne' (hu x hx).2)
  have hflat {u : ℕ} (hu : 0 < u) :
      (2 : ℝ) ^ Nat.log 2 u ≤ (u : ℝ) ∧
      (u : ℝ) ≤ 2 * (2 : ℝ) ^ Nat.log 2 u := by
    constructor
    · exact_mod_cast Nat.pow_log_le_self 2 hu.ne'
    · have hi : u ≤ 2 ^ (Nat.log 2 u + 1) := (Nat.lt_pow_succ_log_self (by norm_num) u).le
      have hi' : (u : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 u + 1) := by exact_mod_cast hi
      simpa only [pow_succ, mul_comm] using hi'
  simpa only [Finset.card_range] using
    h.weighted_of_layers hC hρ hK hKρ P L (fun x => (w x : ℝ)) (fun l => (v l : ℝ))
      (Finset.range Jp) (Finset.range Jl) (fun x => Nat.log 2 (w x)) (fun l => Nat.log 2 (v l))
      (fun i => (2 : ℝ) ^ i) (fun j => (2 : ℝ) ^ j)
      (hrange hw) (hrange hv) (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun x hx => hflat (hw x hx).1) (fun l hl => hflat (hv l hl).1) hsets

end Submission.Lib.BR3HighLow
