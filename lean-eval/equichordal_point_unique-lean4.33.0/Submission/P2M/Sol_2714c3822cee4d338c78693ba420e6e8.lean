import Submission.P2M.Context_32bf06362e374635a420c4cfb73978a3
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Theorems.Thm_Geometry_Equichordal_half_integer_transverse_factor_bound
import Mathlib.Tactic
                                                              
                                                                             
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_2714c3822cee4d338c78693ba420e6e8.solution (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    let q := ((1 - 2 * b) / (1 + 2 * b)) * ((3 + 2 * b) / (3 - 2 * b))
    0 < q ∧ q < 1 ∧ ∀ w : List Bool,
      fanWordCharacteristic b w =
        ((fanWordActiveTrace w).map (fanAxialMultiplier b)).prod ∧
      0 < fanWordCharacteristic b w ∧
      fanWordCharacteristic b w ≤ q ^ (fanWordActiveTrace w).length ∧
      (fanWordCharacteristic b w = 1 ↔ fanWordActiveTrace w = []) := by
  let q := ((1 - 2 * b) / (1 + 2 * b)) * ((3 + 2 * b) / (3 - 2 * b))
  obtain ⟨hq0, hq1, hfactor⟩ := half_integer_transverse_factor_bound b hb hb'
  change 0 < q ∧ q < 1 ∧ _
  have hf0 : fanAxialMultiplier b 0 = 1 := (hfactor 0).2.2.1.mpr rfl
  have hfilter : ∀ l : List ℤ,
      (l.map (fanAxialMultiplier b)).prod =
        ((l.filter (fun k => k ≠ 0)).map (fanAxialMultiplier b)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      by_cases hk : k = 0
      · simp [hk, hf0, ih]
      · simp [hk, ih]
  have hlist : ∀ l : List ℤ, (∀ k ∈ l, k ≠ 0) →
      0 < (l.map (fanAxialMultiplier b)).prod ∧
        (l.map (fanAxialMultiplier b)).prod ≤ q ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro hne
      obtain ⟨hp, hbound⟩ := ih (fun k hk => hne k (by simp [hk]))
      have hkpos : 0 < fanAxialMultiplier b k := (hfactor k).1
      have hkbound : fanAxialMultiplier b k ≤ q :=
        (hfactor k).2.2.2 (hne k (by simp))
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine ⟨mul_pos hkpos hp, ?_⟩
      calc
        fanAxialMultiplier b k * (l.map (fanAxialMultiplier b)).prod ≤
            q * q ^ l.length := mul_le_mul hkbound hbound hp.le hq0.le
        _ = q ^ (l.length + 1) := by rw [pow_succ]; ring
  refine ⟨hq0, hq1, ?_⟩
  intro w
  have heq := hfilter (fanWordTrace w)
  change fanWordCharacteristic b w =
    ((fanWordActiveTrace w).map (fanAxialMultiplier b)).prod at heq
  have hne : ∀ k ∈ fanWordActiveTrace w, k ≠ 0 := by
    intro k hk
    simp only [fanWordActiveTrace, List.mem_filter, decide_eq_true_eq] at hk
    exact hk.2
  obtain ⟨hp, hbound⟩ := hlist (fanWordActiveTrace w) hne
  rw [← heq] at hp hbound
  refine ⟨heq, hp, hbound, ?_⟩
  constructor
  · intro hone
    by_contra hnil
    have hlen : 0 < (fanWordActiveTrace w).length := List.length_pos_iff.mpr hnil
    have hlt : q ^ (fanWordActiveTrace w).length < 1 :=
      pow_lt_one₀ hq0.le hq1 (by omega)
    linarith
  · intro hnil
    simp [heq, hnil]

