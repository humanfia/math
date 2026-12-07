import Submission.Lib.LeeFiltered
import Submission.Lib.LeeSaddles

namespace Submission.Obl.Piccirillo__leeFusionRetraction

open Submission.Lib.BraidLee

variable (b : KnotBraid)

/-- Smoothing every crossing compatibly with the braid orientation leaves one
vertical circle on each strand. -/
def vertical : Resolution b := fun j => decide (b.word[j] < 0)

private theorem crossing_pos : 0 < b.word.length :=
  List.length_pos_iff.mpr b.nonempty

def verticalStrand : Circle (vertical b) → Fin b.strands :=
  Quot.lift Prod.snd fun _ _ ⟨_, h⟩ => h.elim (fun h => h.2.2.1) (fun h => (h.1 rfl).elim)

private def baseLevel : Crossing b := ⟨0, crossing_pos b⟩

theorem vertical_circle_base (j : Crossing b) (k : Fin b.strands) :
    circleOf (vertical b) (baseLevel b, k) = circleOf (vertical b) (j, k) := by
  obtain ⟨i, hi⟩ := j
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < b.word.length := by omega
    refine (ih hi').trans (Quot.sound ⟨⟨i, hi'⟩, Or.inl ⟨rfl, ?_, rfl, Or.inl rfl⟩⟩)
    exact (Nat.mod_eq_of_lt hi).symm

def verticalCircles : Circle (vertical b) ≃ Fin b.strands where
  toFun := verticalStrand b
  invFun k := circleOf (vertical b) (baseLevel b, k)
  left_inv := by
    intro c
    induction c using Quot.ind with
    | _ p => exact vertical_circle_base b p.1 p.2
  right_inv _ := rfl

@[simp] theorem verticalCircles_node (p : Node b) :
    verticalCircles b (circleOf (vertical b) p) = p.2 := rfl

private theorem countP_fin {α : Type*} (w : List α) (f : α → Bool) :
    Nat.card {j : Fin w.length // f w[j] = true} = w.countP f := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := (List.nodup_finRange w.length).card_eq_countP
    (P := fun j : Fin w.length => f w[j] = true)
  calc
    _ = (List.finRange w.length).countP (fun j => f w[j]) := by simpa using h
    _ = ((List.finRange w.length).map (fun j => w[j])).countP f := by rw [List.countP_map]; rfl
    _ = _ := congrArg (List.countP f) (List.map_getElem_finRange w)

theorem vertical_degree (a : Circle (vertical b) → Bool) :
    homDegree ⟨vertical b, a⟩ = 0 := by
  have h := countP_fin b.word (fun x => decide (x < 0))
  change (Nat.card {j : Crossing b // decide (b.word[j] < 0) = true} : ℤ) - _ = 0
  rw [h, sub_self]

def orientedBasis (a : Circle (vertical b) → Bool) : Basis b 0 :=
  ⟨⟨vertical b, a⟩, vertical_degree b a⟩

/-- The two canonical colorings differ by reversing the orientation. -/
def orientationColor (o : Bool) (c : Circle (vertical b)) : Bool :=
  o ^^ decide ((verticalCircles b c).val % 2 = 1)

open Submission.Lib.LeeSaddles Submission.Lib.LeeFiltered

theorem orientationColor_ports (o : Bool) (j : Crossing b) :
    orientationColor b o (leftCircle j (vertical b)) ≠
      orientationColor b o (rightCircle j (vertical b)) := by
  have h : (leftStrand j).val + 1 = (rightStrand j).val := leftStrand_succ j
  change (o ^^ decide ((leftStrand j).val % 2 = 1)) ≠
    (o ^^ decide ((rightStrand j).val % 2 = 1))
  rw [← h]
  cases o <;> simp <;> omega

section Character

variable {C : Type*} [Fintype C]

def weight (c a : Bool) : ℚ := if c && a then -1 else 1

def character (c a : C → Bool) : ℚ := ∏ i, weight (c i) (a i)

open scoped Classical in
theorem character_orthogonal (c d : C → Bool) :
    ∑ a, character c a * character d a = if c = d then 2 ^ Fintype.card C else 0 := by
  classical
  simp only [character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => weight (c i) a * weight (d i) a)]
  have h (u v : Bool) : (∑ a : Bool, weight u a * weight v a) = if u = v then 2 else 0 := by
    cases u <;> cases v <;> norm_num [Fintype.sum_bool, weight]
  simp_rw [h]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

open scoped Classical

private noncomputable def flip (x : C) (a : C → Bool) : C → Bool := fun i => a i ^^ decide (i = x)

private theorem character_flip (x : C) (c a : C → Bool) :
    character c (flip x a) = weight (c x) true * character c a := by
  classical
  have h (i : C) : weight (c i) (flip x a i) =
      (if i = x then weight (c x) true else 1) * weight (c i) (a i) := by
    by_cases hi : i = x
    · subst i
      cases hc : c x <;> cases ha : a x <;> norm_num [flip, hc, ha, weight]
    · simp [flip, hi]
  simp only [character, h, Finset.prod_mul_distrib]
  simp

private noncomputable def flipPair (x y : C) (a : C → Bool) := flip x (flip y a)

omit [Fintype C] in
private theorem flipPair_involutive (x y : C) : Function.Involutive (flipPair x y) := by
  intro a
  funext i
  by_cases hi : i = x <;> by_cases hj : i = y <;> simp [flipPair, flip, hi, hj]

private theorem weighted_sum_zero (x y : C) (c : C → Bool) (hxy : c x ≠ c y)
    (v : (C → Bool) → ℚ) (hv : ∀ a, v (flipPair x y a) = v a) :
    ∑ a, v a * character c a = 0 := by
  classical
  let e := (flipPair_involutive x y).toPerm
  have hneg (a : C → Bool) : v (e a) * character c (e a) = -(v a * character c a) := by
    change v (flipPair x y a) * character c (flip x (flip y a)) = _
    rw [hv, character_flip, character_flip]
    cases h : c x <;> cases k : c y <;> simp_all [weight]
  have h := Equiv.sum_comp e (fun a => v a * character c a)
  simp_rw [hneg] at h
  rw [Finset.sum_neg_distrib] at h
  linarith

end Character

noncomputable section

open scoped Classical

local instance circleFinite {b : KnotBraid} (s : Resolution b) : Fintype (Circle s) :=
  Fintype.ofFinite _

local instance basisFinite (b : KnotBraid) (k : ℤ) : Fintype (Basis b k) := Fintype.ofFinite _

private theorem flipPorts_off {s : Resolution b} (j : Crossing b) (a : Circle s → Bool)
    (u : Unaffected j s) : flipPair (leftCircle j s) (rightCircle j s) a u.val = a u.val := by
  have h := not_or.mp (mt (meets_iff_source j s u.val).mpr u.property)
  change u.val ≠ leftCircle j s ∧ u.val ≠ rightCircle j s at h
  simp [flipPair, flip, h.1, h.2]

private theorem flipPorts_xor {s : Resolution b} (j : Crossing b) (a : Circle s → Bool)
    (h : leftCircle j s ≠ rightCircle j s) :
    let z := flipPair (leftCircle j s) (rightCircle j s) a
    (z (leftCircle j s) ^^ z (rightCircle j s)) = (a (leftCircle j s) ^^ a (rightCircle j s)) := by
  dsimp only
  simp [flipPair, flip, h, Ne.symm h]

private theorem outgoing_edge_sum {b : KnotBraid} (o : Bool) (z : Enhancement b) (j : Crossing b) :
    ∑ a : Circle (vertical b) → Bool,
      (if cubeEdge j (vertical b) z.1 ∧ saddleLabels j ⟨vertical b, a⟩ z then
        (-1 : ℚ) ^ Nat.card {k : Crossing b // k < j ∧ vertical b k = true} else 0) *
        character (orientationColor b o) a = 0 := by
  by_cases he : cubeEdge j (vertical b) z.1
  · have hc := orientationColor_ports b o j
    have hm := mt (congrArg (orientationColor b o)) hc
    apply weighted_sum_zero _ _ _ hc
    intro a
    rcases z with ⟨t, v⟩
    have ho : AgreeOutside he.2.2 (flipPair (leftCircle j _) (rightCircle j _) a) v ↔ AgreeOutside he.2.2 a v := by
      constructor
      · intro h u
        exact (flipPorts_off b j a u).symm.trans (h u)
      · intro h u
        exact (flipPorts_off b j a u).trans (h u)
    have hlabel := (saddle_merge he hm (flipPair (leftCircle j _) (rightCircle j _) a) v).trans
      ((and_congr ho (by rw [flipPorts_xor b j a hm])).trans (saddle_merge he hm a v).symm)
    exact if_congr (and_congr Iff.rfl hlabel) rfl rfl
  · simp [he]

private theorem incoming_edge_sum {b : KnotBraid} (o : Bool) (a : Enhancement b) (j : Crossing b) :
    ∑ z : Circle (vertical b) → Bool,
      (if cubeEdge j a.1 (vertical b) ∧ saddleLabels j a ⟨vertical b, z⟩ then
        (-1 : ℚ) ^ Nat.card {k : Crossing b // k < j ∧ a.1 k = true} else 0) *
        character (orientationColor b o) z = 0 := by
  by_cases he : cubeEdge j a.1 (vertical b)
  · have hc := orientationColor_ports b o j
    have ht := mt (congrArg (orientationColor b o)) hc
    have hm : leftCircle j a.1 = rightCircle j a.1 := Classical.byContradiction
      (fun hn => ht ((source_circle_eq_toggle he).mpr hn))
    apply weighted_sum_zero _ _ _ hc
    intro z
    rcases a with ⟨s, v⟩
    have ho : AgreeOutside he.2.2 v (flipPair (leftCircle j _) (rightCircle j _) z) ↔ AgreeOutside he.2.2 v z := by
      constructor
      · intro h u
        exact (h u).trans (flipPorts_off b j z (offEquiv he.2.2 u))
      · intro h u
        exact (h u).trans (flipPorts_off b j z (offEquiv he.2.2 u)).symm
    have hlabel := (saddle_split he hm v (flipPair (leftCircle j _) (rightCircle j _) z)).trans
      ((and_congr ho (by rw [flipPorts_xor b j z ht])).trans (saddle_split he hm v z).symm)
    exact if_congr (and_congr Iff.rfl hlabel) rfl rfl
  · simp [he]

private theorem oriented_column_sum (o : Bool) (z : Enhancement b) :
    ∑ a : Circle (vertical b) → Bool,
      coefficient ⟨vertical b, a⟩ z * character (orientationColor b o) a = 0 := by
  delta coefficient
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun j _ => outgoing_edge_sum o z j)

private theorem oriented_row_sum (o : Bool) (a : Enhancement b) :
    ∑ z : Circle (vertical b) → Bool,
      coefficient a ⟨vertical b, z⟩ * character (orientationColor b o) z = 0 := by
  delta coefficient
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun j _ => incoming_edge_sum o a j)

/-- A canonical orientation cycle, scaled to have coefficients ±1. -/
def orientationVector (o : Bool) : Chain b 0 :=
  ∑ a : Circle (vertical b) → Bool, Pi.single (orientedBasis b a) (character (orientationColor b o) a)

theorem orientationVector_cycle (o : Bool) : orientationVector b o ∈ cycles b := by
  change outgoingMap b (orientationVector b o) = 0
  ext z
  delta outgoingMap
  simp only [orientationVector, map_sum, Finset.sum_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single, Pi.zero_apply]
  exact oriented_column_sum b o z.val

/-- Evaluate degree-zero chains on the two alternating strand colorings. -/
def orientationEvaluation : Chain b 0 →ₗ[ℚ] (Bool → ℚ) where
  toFun v o := ∑ z : Circle (vertical b) → Bool,
    character (orientationColor b o) z * v (orientedBasis b z)
  map_add' v w := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by ext; simp [mul_left_comm, Finset.mul_sum]

theorem evaluation_kills_boundaries : boundaries b ≤ (orientationEvaluation b).ker := by
  rintro _ ⟨v, rfl⟩
  ext o
  change (∑ z : Circle (vertical b) → Bool, character (orientationColor b o) z *
    ∑ a : Basis b (-1), coefficient a.val ⟨vertical b, z⟩ * v a) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  have h := oriented_row_sum b o a.val
  calc
    _ = (∑ z : Circle (vertical b) → Bool, coefficient a.val ⟨vertical b, z⟩ *
        character (orientationColor b o) z) * v a := by
      rw [Finset.sum_mul]; congr 1; ext; ring
    _ = 0 := by rw [h, zero_mul]

theorem orientationColor_injective : Function.Injective (orientationColor b) := by
  intro o p h
  let c := circleOf (vertical b) (baseLevel b, leftStrand (baseLevel b))
  have hh := congrFun h c
  simpa [orientationColor] using hh

private theorem orientedBasis_injective : Function.Injective (orientedBasis b) := by
  intro a z h
  simpa [orientedBasis] using h

theorem orientationVector_on_vertical (o : Bool) (z : Circle (vertical b) → Bool) :
    orientationVector b o (orientedBasis b z) = character (orientationColor b o) z := by
  simp [orientationVector, Finset.sum_apply, Pi.single_apply, (orientedBasis_injective b).eq_iff]

/-- The representatives of the two coherent orientations pair diagonally with
their evaluations. The common nonzero scalar counts vertical labelings. -/
theorem orientationEvaluation_vector (u o : Bool) :
    orientationEvaluation b (orientationVector b o) u =
      if u = o then (2 : ℚ) ^ b.strands else 0 := by
  change (∑ z : Circle (vertical b) → Bool, character (orientationColor b u) z *
    orientationVector b o (orientedBasis b z)) = _
  have hcard : Fintype.card (Circle (vertical b)) = b.strands := by
    rw [Fintype.card_congr (verticalCircles b), Fintype.card_fin]
  simp_rw [orientationVector_on_vertical]
  simp only [character_orthogonal, hcard, (orientationColor_injective b).eq_iff]

def orientationClass (o : Bool) : homology b :=
  ⟨(boundaries b).mkQ (orientationVector b o),
    ⟨_, orientationVector_cycle b o, rfl⟩⟩

def homologyCoordinates : homology b →ₗ[ℚ] (Bool → ℚ) :=
  (boundaries b).liftQ (orientationEvaluation b) (evaluation_kills_boundaries b) ∘ₗ
    (homology b).subtype

theorem coordinates_class (u o : Bool) :
    homologyCoordinates b (orientationClass b o) u =
      if u = o then (2 : ℚ) ^ b.strands else 0 :=
  orientationEvaluation_vector b u o

theorem homologyCoordinates_surjective : Function.Surjective (homologyCoordinates b) := by
  intro v
  refine ⟨∑ o : Bool, (v o / (2 : ℚ) ^ b.strands) • orientationClass b o, ?_⟩
  ext u
  cases u <;> simp [coordinates_class]

/-- When knot homology has rank two, these explicit evaluations are coordinates
on the entire vector space. -/
def orientationEquiv (hdim : Module.finrank ℚ (homology b) = 2) :
    homology b ≃ₗ[ℚ] (Bool → ℚ) := by
  have hd : Module.finrank ℚ (homology b) = Module.finrank ℚ (Bool → ℚ) := by simp [hdim]
  exact LinearEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
    (homologyCoordinates_surjective b), homologyCoordinates_surjective b⟩

/-- One can compute the high subspace in orientation coordinates by evaluating
high cycles directly. -/
theorem coordinates_high :
    (filteredHomology b).map (homologyCoordinates b) =
      (highSpace b ⊓ cycles b).map (orientationEvaluation b) := by
  rw [homologyCoordinates, Submodule.map_comp, filteredHomology, Submodule.map_comap_subtype,
    inf_eq_right.mpr (filteredImage_le_homology b)]
  delta filteredImage
  rw [← Submodule.map_comp]
  congr 1

end

end Submission.Obl.Piccirillo__leeFusionRetraction
