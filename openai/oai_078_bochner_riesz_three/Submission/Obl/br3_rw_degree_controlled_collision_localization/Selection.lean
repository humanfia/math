/- o190/x0699: the coarse degree budget and the selection of one spatial cell.

The collision score, its cap and the weighted score/cost/population selection
are x0693's (this obligation, `SlopeAtoms.lean`, `FiniteSelection.lean`). -/
import Submission.Obl.br3_rw_degree_controlled_collision_localization.SlopeAtoms
import Submission.Obl.br3_rw_degree_controlled_collision_localization.FiniteSelection

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open scoped BigOperators

/-- Tags `Fin 2 → ℤ` and the library's `ℤ × ℤ` cells index the same cells. -/
theorem card_image_pointTag (a : ℝ) (P : Finset Plane) :
    (P.image (pointTag a)).card = (P.image (Submission.Lib.BR3TwoSided.cells a)).card := by
  classical
  have h : P.image (pointTag a) = (P.image (Submission.Lib.BR3TwoSided.cells a)).image
      (fun c : ℤ × ℤ => ![c.1, c.2]) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    funext j
    fin_cases j <;> rfl
  rw [h, Finset.card_image_of_injective]
  intro c c' hcc'
  have h0 := congrFun hcc' 0
  have h1 := congrFun hcc' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

/-- Centered lower populations bound the number of occupied point cells. -/
theorem occupied_pointTags {ρ η d a : ℝ} {P : Finset Plane}
    (hL : LowerPopulation ρ η d P) (hP : P.Nonempty)
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (ha1 : a ≤ 1) :
    ((P.image (pointTag a)).card : ℝ) * (ρ ^ η * a ^ d) ≤ 9 := by
  rw [card_image_pointTag]
  exact Submission.Lib.BR3TwoSided.Lower.occupied_cells hL hP hρ hρa ha1

/-- The number of occupied point cells, solved for. -/
theorem occupied_pointTags_le {ρ η d a : ℝ} {P : Finset Plane}
    (hL : LowerPopulation ρ η d P) (hP : P.Nonempty)
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (ha1 : a ≤ 1) :
    ((P.image (pointTag a)).card : ℝ) ≤ 9 * (ρ ^ (-η) * a ^ (-d)) := by
  have ha : 0 < a := hρ.trans_le hρa
  have hpos : 0 < ρ ^ η * a ^ d := by positivity
  have h := occupied_pointTags hL hP hρ hρa ha1
  have hinv : (ρ ^ η * a ^ d) * (ρ ^ (-η) * a ^ (-d)) = 1 := by
    rw [Real.rpow_neg hρ.le, Real.rpow_neg ha.le]
    field_simp
  calc
    ((P.image (pointTag a)).card : ℝ) =
        ((P.image (pointTag a)).card : ℝ) * (ρ ^ η * a ^ d) * (ρ ^ (-η) * a ^ (-d)) := by
      rw [mul_assoc, hinv, mul_one]
    _ ≤ 9 * (ρ ^ (-η) * a ^ (-d)) :=
      mul_le_mul_of_nonneg_right h (by positivity)

/-- One point cell of side `a` lies in a ball of radius `a`. -/
theorem cell_card_le {ρ η d a : ℝ} {P : Finset Plane}
    (hU : Submission.Lib.BR3TwoSided.Upper ρ η d P) (hρ : 0 < ρ)
    (hρa : ρ ≤ a) (ha1 : a ≤ 1) (i : Fin 2 → ℤ) :
    ((P.filter (fun x => pointTag a x = i)).card : ℝ) ≤ ρ ^ (-η) * a ^ d * P.card := by
  classical
  have ha : 0 < a := hρ.trans_le hρa
  let z : Plane := WithLp.toLp 2 ![a * ((i 0 : ℝ) + 1 / 2), a * ((i 1 : ℝ) + 1 / 2)]
  have hz0 : z 0 = a * ((i 0 : ℝ) + 1 / 2) := by simp [z]
  have hz1 : z 1 = a * ((i 1 : ℝ) + 1 / 2) := by simp [z]
  have hsub : P.filter (fun x => pointTag a x = i) ⊆ P.filter (fun x => dist x z ≤ a) := by
    intro x hx
    obtain ⟨hxP, hxi⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxP, ?_⟩
    have hc (j : Fin 2) : |x j - a * ((i j : ℝ) + 1 / 2)| ≤ a / 2 := by
      have hf : ⌊x j / a⌋ = i j := congrFun hxi j
      have h1 := Int.floor_le (x j / a)
      have h2 := Int.lt_floor_add_one (x j / a)
      rw [hf] at h1 h2
      have h1' : (i j : ℝ) * a ≤ x j := (le_div_iff₀ ha).mp h1
      have h2' : x j < ((i j : ℝ) + 1) * a := (div_lt_iff₀ ha).mp h2
      rw [abs_le]
      constructor <;> nlinarith
    have hsq := Submission.Lib.BR3Incidence.plane_dist_sq x z
    rw [hz0, hz1] at hsq
    have h0 := hc 0
    have h1 := hc 1
    have e0 := sq_abs (x 0 - a * ((i 0 : ℝ) + 1 / 2))
    have e1 := sq_abs (x 1 - a * ((i 1 : ℝ) + 1 / 2))
    have hd2 : dist x z ^ 2 ≤ a ^ 2 := by
      rw [hsq]
      nlinarith [abs_nonneg (x 0 - a * ((i 0 : ℝ) + 1 / 2)),
        abs_nonneg (x 1 - a * ((i 1 : ℝ) + 1 / 2))]
    nlinarith [dist_nonneg (x := x) (y := z)]
  calc
    ((P.filter (fun x => pointTag a x = i)).card : ℝ) ≤
        ((P.filter (fun x => dist x z ≤ a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ ρ ^ (-η) * a ^ d * P.card := hU z a hρa ha1

/-- The coarse degree cap bounds the total size of the cellwise line unions:
every original line lies in at most `K` of them. -/
theorem sum_cell_union_card_le (a K : ℝ) (P : Finset Plane) (T : Plane → Finset Plane)
    (hdeg : ∀ j : Fin 2 → ℤ,
      (((P.filter (fun x => ∃ l ∈ T x, pointTag a l = j)).image (pointTag a)).card : ℝ) ≤ K) :
    ∑ i ∈ P.image (pointTag a),
        (((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ) ≤
      K * (P.biUnion T).card := by
  classical
  have hcell (i : Fin 2 → ℤ) : (P.filter (fun x => pointTag a x = i)).biUnion T =
      (P.biUnion T).filter (fun l => l ∈ (P.filter (fun x => pointTag a x = i)).biUnion T) := by
    ext l
    simp only [Finset.mem_filter]
    constructor
    · intro hl
      exact ⟨Finset.biUnion_subset_biUnion_of_subset_left T (Finset.filter_subset _ _) hl, hl⟩
    · exact fun h => h.2
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := P.image (pointTag a)) (t := P.biUnion T)
    (r := fun i l => l ∈ (P.filter (fun x => pointTag a x = i)).biUnion T)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
  have hrow (l : Plane) (_hl : l ∈ P.biUnion T) :
      ((((P.image (pointTag a)).filter
        (fun i => l ∈ (P.filter (fun x => pointTag a x = i)).biUnion T))).card : ℝ) ≤ K := by
    refine le_trans ?_ (hdeg (pointTag a l))
    exact_mod_cast Finset.card_le_card (by
      intro i hi
      obtain ⟨_, hli⟩ := Finset.mem_filter.mp hi
      obtain ⟨x, hx, hlx⟩ := Finset.mem_biUnion.mp hli
      obtain ⟨hxP, hxi⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxP, l, hlx, rfl⟩, hxi⟩)
  calc
    ∑ i ∈ P.image (pointTag a),
        (((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ) =
      ∑ i ∈ P.image (pointTag a), ((((P.biUnion T).filter
        (fun l => l ∈ (P.filter (fun x => pointTag a x = i)).biUnion T))).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hcell i]
    _ = ∑ l ∈ P.biUnion T, ((((P.image (pointTag a)).filter
        (fun i => l ∈ (P.filter (fun x => pointTag a x = i)).biUnion T))).card : ℝ) := by
      exact_mod_cast hdc
    _ ≤ ∑ _l ∈ P.biUnion T, K := Finset.sum_le_sum hrow
    _ = K * (P.biUnion T).card := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The population weighted average of the normalized cellwise line unions. -/
theorem weighted_cell_union_le {ρ η d a Kdeg Λ : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane}
    (hU : Submission.Lib.BR3TwoSided.Upper ρ η d P) (hP : P.Nonempty) (hm : 0 < m)
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (ha1 : a ≤ 1)
    (hdeg : ∀ j : Fin 2 → ℤ,
      (((P.filter (fun x => ∃ l ∈ T x, pointTag a l = j)).image (pointTag a)).card : ℝ) ≤ Kdeg)
    (hunion : ((P.biUnion T).card : ℝ) ≤ Λ * m) :
    ∑ i ∈ P.image (pointTag a),
        (((P.filter (fun x => pointTag a x = i)).card : ℝ) / P.card) *
          ((((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ) / m) ≤
      ρ ^ (-η) * a ^ d * (Kdeg * Λ) := by
  classical
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : 0 < a := hρ.trans_le hρa
  have hc0 : 0 ≤ ρ ^ (-η) * a ^ d := by positivity
  have hK : 0 ≤ Kdeg := (Nat.cast_nonneg _).trans (hdeg 0)
  have hw (i : Fin 2 → ℤ) :
      ((P.filter (fun x => pointTag a x = i)).card : ℝ) / P.card ≤ ρ ^ (-η) * a ^ d :=
    (div_le_iff₀ hPpos).mpr (cell_card_le hU hρ hρa ha1 i)
  have hsum := sum_cell_union_card_le a Kdeg P T hdeg
  calc
    _ ≤ ∑ i ∈ P.image (pointTag a), (ρ ^ (-η) * a ^ d) *
          ((((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ) / m) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hw i) (by positivity)
    _ = (ρ ^ (-η) * a ^ d) * ((∑ i ∈ P.image (pointTag a),
          (((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ)) / m) := by
      rw [Finset.sum_div, Finset.mul_sum]
    _ ≤ (ρ ^ (-η) * a ^ d) * ((Kdeg * (P.biUnion T).card) / m) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hmpos.le) hc0
    _ ≤ (ρ ^ (-η) * a ^ d) * (Kdeg * Λ) := by
      refine mul_le_mul_of_nonneg_left ?_ hc0
      rw [div_le_iff₀ hmpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left hunion hK

/-- One populous point cell carries half the spatial collision and a line union
bounded by the averaged degree budget. The cost is the ORIGINAL line union
of the cell; the weights are the ORIGINAL point populations. -/
theorem exists_selected_cell {ρ η s d a h A B Kdeg Λ wmin : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane}
    (hcfg : ExactConfiguration ρ η s d P m T) (hLP : LowerPopulation ρ η d P)
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (ha1 : a ≤ 1) (hρh : ρ ≤ h) (hρ1 : ρ ≤ 1)
    (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hwmin : 0 ≤ wmin)
    (hdeg : ∀ j : Fin 2 → ℤ,
      (((P.filter (fun x => ∃ l ∈ T x, pointTag a l = j)).image (pointTag a)).card : ℝ) ≤ Kdeg)
    (hunion : ((P.biUnion T).card : ℝ) ≤ Λ * m)
    (hbudget : ρ ^ (-η) * a ^ d * (Kdeg * Λ) ≤ B)
    (hcoll : A ≤ spatialCollision h a P m T)
    (hpop : 4 * ρ ^ (-η) * h ^ s * (wmin * (9 * (ρ ^ (-η) * a ^ (-d)))) ≤ A / 8) :
    ∃ i ∈ P.image (pointTag a),
      A / 2 ≤ incidenceCollision (P.filter (fun x => pointTag a x = i)) m T (slopeTag h) ∧
      (((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ) ≤
        (32 * ρ ^ (-η) * h ^ s * B / A) * m ∧
      wmin * P.card ≤ ((P.filter (fun x => pointTag a x = i)).card : ℝ) := by
  classical
  have hP : P.Nonempty := hcfg.1
  have hm : 0 < m := hcfg.2.2.2.2.1
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  set S := P.image (pointTag a) with hSdef
  let cell : (Fin 2 → ℤ) → Finset Plane := fun i => P.filter (fun x => pointTag a x = i)
  let w : (Fin 2 → ℤ) → ℝ := fun i => ((cell i).card : ℝ) / P.card
  let score : (Fin 2 → ℤ) → ℝ := fun i => incidenceCollision (cell i) m T (slopeTag h)
  let cost : (Fin 2 → ℤ) → ℝ := fun i => (((cell i).biUnion T).card : ℝ) / m
  let M : ℝ := 4 * ρ ^ (-η) * h ^ s
  let K : ℝ := 8 * M * B / A
  have hh : 0 < h := hρ.trans_le hρh
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hcellne (i : Fin 2 → ℤ) (hi : i ∈ S) : (cell i).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hwpos : ∀ i ∈ S, 0 < w i := fun i hi =>
    div_pos (Nat.cast_pos.mpr (hcellne i hi).card_pos) hPpos
  have hprob : ∑ i ∈ S, w i ≤ 1 := by
    have hcard : (∑ i ∈ S, ((cell i).card : ℝ)) = P.card := by
      have h := Finset.card_eq_sum_card_image (pointTag a) P
      exact_mod_cast h.symm
    rw [← Finset.sum_div, hcard, div_self hPpos.ne']
  have hscore : ∀ i ∈ S, score i ≤ M := fun i hi =>
    slopeCollision_le hcfg hρ hρ1 hη hs hs1 hρh (Finset.filter_subset _ _) (hcellne i hi)
  have hcost : ∀ i ∈ S, 0 ≤ cost i := fun i _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have havg : A ≤ ∑ i ∈ S, w i * score i := hcoll
  have hbud : ∑ i ∈ S, w i * cost i ≤ B :=
    (weighted_cell_union_le hcfg.2.2.2.1 hP hm hρ hρa ha1 hdeg hunion).trans hbudget
  have hScard := occupied_pointTags_le hLP hP hρ hρa ha1
  have hsmall : M * (B / K + wmin * S.card) ≤ A / 4 := by
    have h1 : M * (B / K) = A / 8 := by
      dsimp [K]
      field_simp
    have h2 : M * (wmin * S.card) ≤ A / 8 := by
      refine le_trans ?_ hpop
      change 4 * ρ ^ (-η) * h ^ s * (wmin * S.card) ≤ _
      gcongr
    rw [mul_add, h1]
    linarith
  obtain ⟨i, hi, hlarge, hcheap, hpopi⟩ := exists_score_cost_and_population S w score cost
    hA hM.le hK hwmin hwpos hprob hscore hcost havg hbud hsmall
  refine ⟨i, hi, hlarge, ?_, ?_⟩
  · have hc := (div_le_iff₀ hmpos).mp hcheap
    calc
      _ ≤ K * m := hc
      _ = (32 * ρ ^ (-η) * h ^ s * B / A) * m := by
        dsimp [K, M]
        ring
  · exact (le_div_iff₀ hPpos).mp hpopi

end Submission.Obl.br3_rw_degree_controlled_collision_localization
