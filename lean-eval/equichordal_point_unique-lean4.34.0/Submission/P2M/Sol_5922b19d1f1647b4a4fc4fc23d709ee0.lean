import Submission.P2M.Context_c89a06e49f83454bb2ade381b62940ee
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_activeTrace_index_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
                                                                         
                                                                             
                                   
                                
                     

open Geometry.Equichordal Set

private lemma finite_bounded_lists (S : Set ℤ) (hS : S.Finite) (N : ℕ) :
    {l : List ℤ | l.length ≤ N ∧ ∀ k ∈ l, k ∈ S}.Finite := by
  induction N with
  | zero =>
    apply (finite_singleton ([] : List ℤ)).subset
    intro l hl
    have hl0 : l.length ≤ 0 := hl.1
    have : l = [] := List.length_eq_zero_iff.mp (by omega : l.length = 0)
    simp [this]
  | succ N ih =>
    apply ((finite_singleton ([] : List ℤ)).union (hS.image2 List.cons ih)).subset
    intro l hl
    cases l with
    | nil => exact Or.inl (by simp)
    | cons k l =>
      right
      refine ⟨k, hl.2 k (by simp), l, ?_, rfl⟩
      refine ⟨by simpa using hl.1, fun a ha => hl.2 a (by simp [ha])⟩

/- A positive cutoff bounds both the trace length and its finite alphabet. -/
theorem _root_.P2M_Sol_5922b19d1f1647b4a4fc4fc23d709ee0.solution (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2)
    (c : ℝ) (hc : 0 < c) :
    {ν : ℝ | c ≤ ν ∧ ∃ w : List Bool, fanWordCharacteristic b w = ν}.Finite := by
  let q := ((1 - 2 * b) / (1 + 2 * b)) * ((3 + 2 * b) / (3 - 2 * b))
  obtain ⟨hq0, hq1, hword⟩ := fanWordCharacteristic_product_bounds b hb hb'
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc hq1
  let S : Set ℤ := Icc (-(2 * N : ℤ)) (2 * N)
  have hS : S.Finite := finite_Icc _ _
  let L : Set (List ℤ) := {l | l.length ≤ N ∧ ∀ k ∈ l, k ∈ S}
  have hL : L.Finite := finite_bounded_lists S hS N
  apply (hL.image (fun l => (l.map (fanAxialMultiplier b)).prod)).subset
  rintro ν ⟨hcν, w, rfl⟩
  have hlen : (fanWordActiveTrace w).length ≤ N := by
    by_contra hlarge
    have hpow : q ^ (fanWordActiveTrace w).length ≤ q ^ N :=
      pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hh := (hword w).2.2.1
    exact (not_lt_of_ge hcν) (hh.trans hpow |>.trans_lt hN)
  refine ⟨fanWordActiveTrace w, ⟨hlen, ?_⟩, (hword w).1.symm⟩
  intro k hk
  have hbound := (fanWord_activeTrace_index_bounds w).2 k hk |>.1
  have hnat : k.natAbs ≤ 2 * N := hbound.trans (Nat.mul_le_mul_left 2 hlen)
  have habs : |k| ≤ (2 * N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnat
  exact abs_le.mp habs

