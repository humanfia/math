import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing.Differential
import Submission.Lib.LeeFiltered

namespace Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

open Submission.Lib BraidLee SparseLeePairing
open LeeFiltered (highSpace cycles boundaries inMatrix)
open scoped SparseLeePairing

noncomputable section

variable {b : KnotBraid}

local instance basisFintype (b : KnotBraid) (i : ℤ) : Fintype (Basis b i) := Fintype.ofFinite _

def vector (b : KnotBraid) (v : Chain) : LeeFiltered.Chain b 0 :=
  fun a => sumAt v (key a.val)

open scoped Classical in
private theorem vector_cons (u : Basis b 0) (n : ℤ) (v : Chain) (a : Basis b 0) :
    vector b ((key u.val,n)::v) a = (if u = a then (n : ℚ) else 0) + vector b v a := by
  classical
  have eqs : key u.val = key a.val ↔ u = a := key_injective.eq_iff.trans Subtype.val_inj
  simp [vector, sumAt, eqs, apply_ite Int.cast]

/-- Transfer a sum in degree-zero enhancement coordinates to a sum over the
listed terms. Repetitions and zero terms are allowed in the list. -/
private theorem vector_sum (v : Chain) (f : Basis b 0 → ℚ) (g : Key × ℤ → ℚ)
    (h : ∀ x ∈ v, ∃ a : Basis b 0, key a.val = x.1 ∧ x.2 * f a = g x) :
    ∑ a, vector b v a * f a = (v.map g).sum := by
  classical
  induction v with
  | nil => simp [vector, sumAt]
  | cons x v ih =>
    obtain ⟨a,he,hg⟩ := h x List.mem_cons_self
    rcases x with ⟨k,n⟩
    dsimp only at he
    subst k
    simp only [vector_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, List.map_cons, List.sum_cons]
    rw [hg, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

def row (b : KnotBraid) (v : Chain) : LeeFiltered.Chain b 0 →ₗ[ℚ] ℚ :=
  ∑ a : Basis b 0, vector b v a • LinearMap.proj a

theorem row_apply (v : Chain) (w : LeeFiltered.Chain b 0) :
    row b v w = ∑ a, vector b v a * w a := by
  simp [row, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

structure Verified (b : KnotBraid) (low d : Bool) (v : Chain) : Prop where
  supported : ∀ x ∈ v, ∃ a : Basis b 0, key a.val = x.1 ∧ supportTest low d (quantumDegree a.val)
  closed : ∀ z : Enhancement b,
    (∑ a : Basis b 0, vector b v a * (if d then coefficient z a.val else coefficient a.val z)) = 0

theorem verified_of_checkChain {t : Layouts} {low d : Bool} {v : Chain}
    (hc : Covers b t v) (h : checkChain b t low d v = true) : Verified b low d v := by
  obtain ⟨hs,hz⟩ := checkChain_spec hc h
  have supp := fun x hx => compatible_basis (hs x hx)
  refine ⟨supp, fun z => ?_⟩
  calc
    _ = (v.map fun x => (sumAt (terms b t d x) (key z) : ℚ)).sum := by
      apply vector_sum
      intro x hx
      obtain ⟨a,ha,_⟩ := supp x hx
      refine ⟨a,ha,?_⟩
      obtain ⟨k,n⟩ := x
      dsimp only at ha
      subst k
      exact (terms_coefficient d a.val z n (hc _ hx)).symm
    _ = (sumAt (v.flatMap (terms b t d)) (key z) : ℚ) := by
      rw [sumAt_flatMap, Int.cast_list_sum, List.map_map]
      rfl
    _ = 0 := by rw [hz, Int.cast_zero]

theorem Verified.pair {low d : Bool} {z : Chain} (h : Verified b low d z) (f : Chain) :
    row b f (vector b z) = (SparseLeePairing.pair (coefficients f) z : ℚ) := by
  rw [row_apply, pair_sum, Int.cast_list_sum, List.map_map]
  simp_rw [mul_comm (vector b f _)]
  apply vector_sum
  intro x hx
  obtain ⟨a,ha,_⟩ := h.supported x hx
  exact ⟨a, ha, by simp [vector, Function.comp_apply, coefficients_lookup, ha]⟩

theorem Verified.cycle {low : Bool} {v : Chain} (h : Verified b low false v) :
    vector b v ∈ cycles b := by
  change LeeFiltered.outgoingMap b (vector b v) = 0
  funext z
  change ∑ a : Basis b 0, coefficient a.val z.val * vector b v a = 0
  simpa only [Bool.false_eq_true, ite_false, mul_comm] using h.closed z.val

theorem Verified.kill_boundaries {low : Bool} {v : Chain} (h : Verified b low true v) :
    boundaries b ≤ (row b v).ker := by
  rintro _ ⟨w,rfl⟩
  rw [LinearMap.mem_ker, row_apply]
  change (∑ a : Basis b 0, vector b v a *
    ∑ i : Basis b (-1), coefficient i.val a.val * w i) = 0
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_mul]
  simpa only [ite_true, h.closed i.val, zero_mul] using
    congrArg (· * w i) (h.closed i.val)

private theorem Verified.vector_zero {low d : Bool} {v : Chain} (h : Verified b low d v)
    (a : Basis b 0) (ha : ¬supportTest low d (quantumDegree a.val)) : vector b v a = 0 := by
  have he : ∀ x ∈ v, x.1 ≠ key a.val := by
    intro x hx e
    obtain ⟨u,hu,hs⟩ := h.supported x hx
    exact ha ((key_injective (hu.trans e)) ▸ hs)
  have hz : sumAt v (key a.val) = 0 := by
    unfold sumAt
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    simp [he _ hx]
  simp [vector, hz]

theorem Verified.high_cycle {v : Chain} (h : Verified b false false v) :
    vector b v ∈ highSpace b := by
  change LeeFiltered.lowProjection b (vector b v) = 0
  funext i
  exact h.vector_zero i.val (by simp [supportTest, not_le.mpr i.property])

theorem Verified.kill_high {v : Chain} (h : Verified b true true v) :
    highSpace b ≤ (row b v).ker := by
  intro w hw
  change LeeFiltered.lowProjection b w = 0 at hw
  rw [LinearMap.mem_ker, row_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : quantumDegree a.val < 1
  · exact mul_eq_zero_of_right _ (congrFun hw ⟨a,ha⟩)
  · simp [h.vector_zero a (by simpa [supportTest] using ha)]

end

end Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
