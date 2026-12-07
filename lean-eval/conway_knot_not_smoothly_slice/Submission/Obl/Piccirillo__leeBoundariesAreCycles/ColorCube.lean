-- From the differential-square proof developed on o004, commit ff7c3a6.
import Submission.Lib.LeeSaddles
import Submission.Lib.LeeFiltered

/-! The full Lee differential preserves node colorings after a tensor change of basis
over the complex numbers. Each resulting weighted cube has anticommuting directions.
The square-zero relation descends to the frozen rational matrices in degree zero. -/

namespace Submission.Obl.Piccirillo__leeBoundariesAreCycles

noncomputable section

/-- Scale the two Lee eigenvectors so multiplication and comultiplication
both have the same coefficient on a compatible coloring. -/
def scale (c : Bool) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (if c then (-1/2 : ℂ) else 1/2) (n := 2) (by decide)).choose

theorem scale_sq (c : Bool) : scale c ^ 2 = if c then (-1/2 : ℂ) else 1/2 :=
  (IsAlgClosed.exists_pow_nat_eq _ (n := 2) (by decide)).choose_spec

theorem scale_ne_zero (c : Bool) : scale c ≠ 0 := by
  intro hz
  have h := scale_sq c
  cases c <;> norm_num [hz] at h

def eigenCoeff (c x : Bool) : ℂ := if c && x then -scale c else scale c

def dualCoeff (c x : Bool) : ℂ := if c && x then -(2 * scale c)⁻¹ else (2 * scale c)⁻¹

def tensorCoeff {A : Type*} [Fintype A] (c x : A → Bool) : ℂ :=
  ∏ i, eigenCoeff (c i) (x i)

def dualTensorCoeff {A : Type*} [Fintype A] (c x : A → Bool) : ℂ :=
  ∏ i, dualCoeff (c i) (x i)

theorem eigenCoeff_complete (x y : Bool) :
    (∑ c, eigenCoeff c x * dualCoeff c y) = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp [eigenCoeff, dualCoeff, scale_ne_zero]
  norm_num

open scoped Classical in
theorem tensorCoeff_complete {A : Type*} [Fintype A] (x y : A → Bool) :
    ∑ c, tensorCoeff c x * dualTensorCoeff c y = if x = y then 1 else 0 := by
  classical
  simp only [tensorCoeff, dualTensorCoeff, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i c => eigenCoeff c (x i) * dualCoeff c (y i))]
  simp only [eigenCoeff_complete]
  by_cases h : x = y
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

/-- On a merge, distinct colors vanish and equal colors multiply by twice the scale. -/
theorem eigenCoeff_merge (p q z : Bool) :
    (∑ l : Bool, ∑ r : Bool, if (l ^^ r) = z then eigenCoeff p l * eigenCoeff q r else 0) =
      if p = q then (2 * scale p) * eigenCoeff p z else 0 := by
  cases p <;> cases q <;> cases z <;> simp [eigenCoeff] <;> ring

/-- The split has the same scalar as the merge after rescaling the eigenvectors. -/
theorem eigenCoeff_split (c x y : Bool) :
    (∑ a : Bool, if (x ^^ y) = !a then eigenCoeff c a else 0) =
      (2 * scale c) * (eigenCoeff c x * eigenCoeff c y) := by
  have h := scale_sq c
  cases c <;> cases x <;> cases y <;> norm_num [eigenCoeff] at h ⊢ <;>
    first | linear_combination -2 * scale _ * h | linear_combination 2 * scale _ * h

/-- Group the local and unaffected circle labels into two independent sets of coordinates. -/
def chartLabels {I D A : Type*} (e : I ⊕ D ≃ A) :
    (A → Bool) ≃ (I → Bool) × (D → Bool) :=
  (e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem tensorCoeff_chart {I D A : Type*} [Fintype I] [Fintype D] [Fintype A]
    (e : I ⊕ D ≃ A) (c x : A → Bool) :
    tensorCoeff c x = tensorCoeff ((chartLabels e c).1) ((chartLabels e x).1) *
      tensorCoeff ((chartLabels e c).2) ((chartLabels e x).2) := by
  unfold tensorCoeff
  rw [← e.prod_comp (fun a => eigenCoeff (c a) (x a)), Fintype.prod_sum_type]
  rfl

open scoped Classical in
theorem sum_fixed_outside {I D A : Type*} [Fintype I] [Fintype D] [Fintype A]
    (e : I ⊕ D ≃ A) (u : D → Bool) (term : (I → Bool) → ℂ) (outside : (D → Bool) → ℂ) :
    (∑ f : A → Bool, if (chartLabels e f).2 = u then
        term (chartLabels e f).1 * outside (chartLabels e f).2 else 0) =
      (∑ l, term l) * outside u := by
  classical
  rw [show (∑ f : A → Bool, if (chartLabels e f).2 = u then
        term (chartLabels e f).1 * outside (chartLabels e f).2 else 0) =
        ∑ ld : (I → Bool) × (D → Bool), if ld.2 = u then term ld.1 * outside ld.2 else 0 from
        (chartLabels e).sum_comp (fun ld => if ld.2 = u then term ld.1 * outside ld.2 else 0),
      Fintype.sum_prod_type]
  simp [Finset.sum_mul]

open scoped Classical in
theorem tensor_sum_input {I D A : Type*} [Fintype I] [Fintype D] [Fintype A]
    (e : I ⊕ D ≃ A) (c : A → Bool) (u : D → Bool) (P : (I → Bool) → Prop) :
    (∑ f : A → Bool, if (chartLabels e f).2 = u ∧ P (chartLabels e f).1 then
      tensorCoeff c f else 0) =
    (∑ l, if P l then tensorCoeff (chartLabels e c).1 l else 0) *
      tensorCoeff (chartLabels e c).2 u := by
  classical
  rw [← sum_fixed_outside e u (fun l => if P l then tensorCoeff (chartLabels e c).1 l else 0)]
  apply Finset.sum_congr rfl
  intro f _
  rw [tensorCoeff_chart e c f]
  split_ifs <;> simp_all

open scoped Classical in
theorem tensor_sum_color {I D A : Type*} [Fintype I] [Fintype D] [Fintype A]
    (e : I ⊕ D ≃ A) (z : A → Bool) (u : D → Bool) (P : (I → Bool) → Prop) :
    (∑ f : A → Bool, if (chartLabels e f).2 = u ∧ P (chartLabels e f).1 then
      tensorCoeff f z else 0) =
    (∑ l, if P l then tensorCoeff l (chartLabels e z).1 else 0) *
      tensorCoeff u (chartLabels e z).2 := by
  classical
  rw [← sum_fixed_outside e u (fun l => if P l then tensorCoeff l (chartLabels e z).1 else 0)
    (fun d => tensorCoeff d (chartLabels e z).2)]
  apply Finset.sum_congr rfl
  intro f _
  rw [tensorCoeff_chart e f z]
  split_ifs <;> simp_all

theorem sum_bool_fun (term : (Bool → Bool) → ℂ) :
    (∑ a, term a) = ∑ l : Bool, ∑ r : Bool, term (fun i : Bool => if i then r else l) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp term, Fintype.sum_prod_type]
  rfl

theorem sum_unit_fun (term : (Unit → Bool) → ℂ) :
    (∑ a, term a) = ∑ l : Bool, term (fun _ => l) := by
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp term]
  rfl

theorem tensor_single (c x : Unit → Bool) : tensorCoeff c x = eigenCoeff (c ()) (x ()) := by
  apply Fintype.prod_unique

theorem tensor_pair (c x : Bool → Bool) :
    tensorCoeff c x = eigenCoeff (c false) (x false) * eigenCoeff (c true) (x true) := by
  rw [tensorCoeff, Fintype.prod_bool, mul_comm]

end

end Submission.Obl.Piccirillo__leeBoundariesAreCycles

namespace Submission.Obl.Piccirillo__leeBoundariesAreCycles

open Submission.Lib.BraidLee Function
open scoped Classical

variable {b : KnotBraid}

noncomputable section

def cubeSign (j : Crossing b) (s : Resolution b) : ℂ :=
  (-1 : ℂ) ^ Nat.card {k : Crossing b // k < j ∧ s k = true}

theorem cubeEdge_iff_update (j : Crossing b) (s t : Resolution b) :
    cubeEdge j s t ↔ s j = false ∧ t = update s j true := by
  refine ⟨fun h => ⟨h.1, ?_⟩, ?_⟩
  · funext k
    by_cases hk : k = j
    · simpa [hk] using h.2.1
    · simpa [update_of_ne hk] using (h.2.2 k hk).symm
  · rintro ⟨hs, rfl⟩
    exact ⟨hs, update_self .., fun k hk => (update_of_ne hk ..).symm⟩

theorem cubeSign_update (j k : Crossing b) (s : Resolution b) (hk : s k = false) :
    cubeSign j (update s k true) = if k < j then -cubeSign j s else cubeSign j s := by
  classical
  let A := Finset.univ.filter (fun l => l < j ∧ s l = true)
  have hnot : k ∉ A := by simp [A, hk]
  have hset : Finset.univ.filter (fun l => l < j ∧ update s k true l = true) =
      if k < j then insert k A else A := by
    ext l
    by_cases h : k < j <;> by_cases he : l = k <;> simp [A, h, he, hk, update_of_ne]
  simp only [cubeSign, Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
  by_cases h : k < j <;> simp [h, hnot, pow_succ, A] at *

def direction (b : KnotBraid) (j : Crossing b) : Matrix (Resolution b) (Resolution b) ℂ :=
  fun t s => if cubeEdge j s t then cubeSign j s else 0

theorem mul_direction_apply {ι : Type*} (M : Matrix ι (Resolution b) ℂ)
    (k : Crossing b) (z : ι) (s : Resolution b) :
    (M * direction b k) z s =
    if s k = false then M z (update s k true) * cubeSign k s else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : s k = false <;> simp [direction, cubeEdge_iff_update, h]

private theorem direction_anticommutes_lt (i j : Crossing b) (hij : i < j) :
    direction b j * direction b i = -(direction b i * direction b j) := by
  ext t s
  rw [Matrix.neg_apply, mul_direction_apply, mul_direction_apply]
  simp only [direction, cubeEdge_iff_update, update_of_ne hij.ne, update_of_ne hij.ne']
  rw [update_comm hij.ne true true s]
  by_cases hi : s i = false <;> by_cases hj : s j = false <;>
    simp [hi, hj, cubeSign_update, hij, hij.not_gt, mul_comm]
  split <;> simp

theorem direction_anticommutes (i j : Crossing b) :
    direction b i * direction b j = -(direction b j * direction b i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [direction_anticommutes_lt i j h, neg_neg]
  · have hz : direction b i * direction b i = 0 := by
      ext t s
      rw [mul_direction_apply]
      simp [direction, cubeEdge_iff_update]
    rw [hz, neg_zero]
  · exact direction_anticommutes_lt j i h

/-- The signed cube still squares to zero when each direction is multiplied
by an arbitrary scalar depending only on the crossing. -/
def weightedCube (b : KnotBraid) (w : Crossing b → ℂ) : Matrix (Resolution b) (Resolution b) ℂ :=
  ∑ j, w j • direction b j

theorem weightedCube_sq (w : Crossing b → ℂ) : weightedCube b w * weightedCube b w = 0 := by
  classical
  let D := fun j => w j • direction b j
  have anti (i j) : D i * D j = -(D j * D i) := by
    simp only [D, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [direction_anticommutes, smul_neg, mul_comm (w i)]
  have he : (∑ j, D j) * (∑ j, D j) = -((∑ j, D j) * (∑ j, D j)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => anti j i))
  ext t s
  have hx := congrFun (congrFun he t) s
  change (weightedCube b w * weightedCube b w) t s = -((weightedCube b w * weightedCube b w) t s) at hx
  change _ = (0 : ℂ)
  linear_combination hx / 2

end

end Submission.Obl.Piccirillo__leeBoundariesAreCycles

namespace Submission.Obl.Piccirillo__leeBoundariesAreCycles

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open scoped Classical

variable {b : KnotBraid}

noncomputable section

local instance circleFinite (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

private theorem merge_local (c : Bool → Bool) (q : Unit → Bool) :
    (∑ l : Bool → Bool, if (l false ^^ l true) = q () then tensorCoeff c l else 0) =
      2 * scale (c false) * ∑ v : Unit → Bool,
        if c false = v () ∧ c true = v () then tensorCoeff v q else 0 := by
  rw [sum_bool_fun, sum_unit_fun]
  simp only [tensor_pair, tensor_single, Bool.false_eq_true, ite_false, ite_true]
  rw [eigenCoeff_merge]
  by_cases h : c false = c true
  · simp [h]
  · have hh (i : Bool) : ¬(c false = i ∧ c true = i) := fun ⟨e, e'⟩ => h (e.trans e'.symm)
    simp [h, hh]

private theorem split_local (c : Unit → Bool) (q : Bool → Bool) :
    (∑ l : Unit → Bool, if (q false ^^ q true) = !l () then tensorCoeff c l else 0) =
      2 * scale (c ()) * ∑ v : Bool → Bool,
        if c () = v false ∧ v true = v false then tensorCoeff v q else 0 := by
  rw [sum_unit_fun, sum_bool_fun]
  simp only [tensor_pair, tensor_single, Bool.false_eq_true, ite_false, ite_true]
  rw [eigenCoeff_split]
  cases h : c () <;> simp

private theorem edge_in_charts {s t : Resolution b} {j : Crossing b} (he : cubeEdge j s t)
    {I J : Type} [Fintype I] [Fintype J] (e : I ≃ Affected j s) (g : J ≃ Affected j t)
    (c : Circle s → Bool) (z : Circle t → Bool) (w : ℂ)
    (P : (I → Bool) → Prop) (Q : (J → Bool) → Prop)
    (hp : ∀ a, saddleLabels j ⟨s, a⟩ ⟨t, z⟩ ↔ AgreeOutside he.2.2 a z ∧ P (fun i => a (e i).val))
    (hq : ∀ v, SameColoring c v ↔ AgreeOutside he.2.2 c v ∧ Q (fun i => v (g i).val))
    (hloc : (∑ l, if P l then tensorCoeff (fun i => c (e i).val) l else 0) =
      w * (∑ v, if Q v then tensorCoeff v (fun i => z (g i).val) else 0)) :
    (∑ a : Circle s → Bool, if saddleLabels j ⟨s, a⟩ ⟨t, z⟩ then tensorCoeff c a else 0) =
      w * ∑ v : Circle t → Bool, if SameColoring c v then tensorCoeff v z else 0 := by
  classical
  let : Fintype (Unaffected j s) := Fintype.ofFinite _
  let E := circleChart e (Equiv.refl (Unaffected j s))
  let G := circleChart g (offEquiv he.2.2)
  let cs := chartLabels E c
  let zt := chartLabels G z
  have h₁ (a : Circle s → Bool) : saddleLabels j ⟨s, a⟩ ⟨t, z⟩ ↔
      (chartLabels E a).2 = zt.2 ∧ P (chartLabels E a).1 := by
    rw [hp]
    apply and_congr_left'
    exact funext_iff.symm
  have h₂ (v : Circle t → Bool) : SameColoring c v ↔
      (chartLabels G v).2 = cs.2 ∧ Q (chartLabels G v).1 := by
    rw [hq]
    symm
    apply and_congr_left'
    exact ⟨fun hv i => (congrFun hv i).symm, fun hv => funext (fun i => (hv i).symm)⟩
  simp_rw [h₁, h₂]
  rw [tensor_sum_input, tensor_sum_color]
  change (∑ l, if P l then tensorCoeff (fun i => c (e i).val) l else 0) * _ = _
  rw [hloc, mul_assoc]
  rfl

/-- In the tensor product of the normalized eigenbases an unsigned saddle is diagonal
in the node coloring, with the same local scalar in either direction of surgery. -/
theorem colored_edge {s t : Resolution b} {j : Crossing b} (he : cubeEdge j s t)
    (c : Circle s → Bool) (z : Circle t → Bool) :
    (∑ a : Circle s → Bool, if saddleLabels j ⟨s, a⟩ ⟨t, z⟩ then tensorCoeff c a else 0) =
      (2 * scale (c (leftCircle j s))) *
      ∑ v : Circle t → Bool, if SameColoring c v then tensorCoeff v z else 0 := by
  by_cases hm : leftCircle j s = rightCircle j s
  · have ht : leftCircle j t ≠ rightCircle j t := (source_circle_eq_toggle he).not.mpr (not_not.mpr hm)
    apply edge_in_charts he (singleAffected hm) (pairAffected ht) c z _
      (fun l => (z (leftCircle j t) ^^ z (rightCircle j t)) = !l ())
      (fun v => c (leftCircle j s) = v false ∧ v true = v false)
    · exact fun a => saddle_split he hm a z
    · intro v
      rw [sameColoring_iff he c v]
      apply and_congr_right
      intro _
      change (_ ∧ c (rightCircle j s) = _ ∧ _) ↔
        c (leftCircle j s) = v (leftCircle j t) ∧ v (rightCircle j t) = v (leftCircle j t)
      rw [← hm]
      tauto
    · have H := split_local (fun i => c (singleAffected hm i).val) (fun i => z (pairAffected ht i).val)
      convert! H using 5
  · have ht : leftCircle j t = rightCircle j t := (source_circle_eq_toggle he).mpr hm
    apply edge_in_charts he (pairAffected hm) (singleAffected ht) c z _
      (fun l => (l false ^^ l true) = z (leftCircle j t))
      (fun v => c (leftCircle j s) = v () ∧ c (rightCircle j s) = v ())
    · exact fun a => saddle_merge he hm a z
    · intro v
      rw [sameColoring_iff he c v]
      apply and_congr_right
      intro _
      change (_ ∧ _ ∧ v (rightCircle j t) = _) ↔
        c (leftCircle j s) = v (leftCircle j t) ∧ c (rightCircle j s) = v (leftCircle j t)
      rw [← ht]
      tauto
    · have H := merge_local (fun i => c (pairAffected hm i).val) (fun i => z (singleAffected ht i).val)
      convert! H using 5

end

end Submission.Obl.Piccirillo__leeBoundariesAreCycles

namespace Submission.Obl.Piccirillo__leeBoundariesAreCycles

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open scoped Classical

variable {b : KnotBraid}

noncomputable section

local instance packetCircleFintype (s : Resolution b) : Fintype (Circle s) := circleFinite s

def Factors (φ : Node b → Bool) {s : Resolution b} (c : Circle s → Bool) : Prop :=
  ∀ p, φ p = c (circleOf s p)

/-- The character specified by a coloring of all nodes, or zero if that coloring
does not descend to the circles of this resolution. -/
def packet (φ : Node b → Bool) (s : Resolution b) (z : Circle s → Bool) : ℂ :=
  ∑ c, if Factors φ c then tensorCoeff c z else 0

theorem factors_unique {φ : Node b → Bool} {s : Resolution b} {c d : Circle s → Bool}
    (hc : Factors φ c) (hd : Factors φ d) : c = d := by
  funext x
  obtain ⟨p, rfl⟩ := x.exists_rep
  exact (hc p).symm.trans (hd p)

theorem packet_of_factors {φ : Node b → Bool} {s : Resolution b} {c : Circle s → Bool}
    (hc : Factors φ c) (z : Circle s → Bool) : packet φ s z = tensorCoeff c z := by
  have h (v : Circle s → Bool) : Factors φ v ↔ v = c :=
    ⟨fun hv => factors_unique hv hc, fun hv => hv ▸ hc⟩
  simp [packet, h]

theorem packet_zero {φ : Node b → Bool} {s : Resolution b}
    (hn : ¬∃ c : Circle s → Bool, Factors φ c) (z : Circle s → Bool) : packet φ s z = 0 := by
  simp [packet, not_exists.mp hn]

def Monochrome (j : Crossing b) (φ : Node b → Bool) : Prop :=
  ∀ p, incident j p → φ p = φ (sourceLeft j)

def colorWeight (φ : Node b → Bool) (j : Crossing b) : ℂ :=
  if Monochrome j φ then 2 * scale (φ (sourceLeft j)) else 0

theorem monochrome_of_factors {j : Crossing b} {s t : Resolution b} {φ : Node b → Bool}
    {c : Circle s → Bool} {v : Circle t → Bool} (he : cubeEdge j s t)
    (hc : Factors φ c) (hv : Factors φ v) : Monochrome j φ := by
  have hs : SameColoring c v := fun p => (hc p).symm.trans (hv p)
  obtain ⟨_, h₁, h₂, _⟩ := (sameColoring_iff he c v).mp hs
  intro p hp
  rw [hc p, hc (sourceLeft j)]
  rcases (meets_iff_source j s _).mp ⟨p, hp, rfl⟩ with hl | hr
  · rw [hl]
  · exact (congrArg c hr).trans (h₂.trans h₁.symm)

theorem factors_of_monochrome {j : Crossing b} {s t : Resolution b} (h : AgreeOff j t s)
    {φ : Node b → Bool} (hm : Monochrome j φ) {c : Circle s → Bool} (hc : Factors φ c) :
    ∃ v : Circle t → Bool, Factors φ v := by
  refine ⟨Quot.lift φ ?_, fun _ => rfl⟩
  intro p q hpq
  rcases joined_or_incident h hpq with h | ⟨hp, hq⟩
  · exact (hc p).trans ((congrArg c (Quot.sound h)).trans (hc q).symm)
  · exact (hm p hp).trans (hm q hq).symm

theorem packet_edge {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t)
    (φ : Node b → Bool) (z : Circle t → Bool) :
    (∑ a : Circle s → Bool, if saddleLabels j ⟨s, a⟩ ⟨t, z⟩ then packet φ s a else 0) =
      colorWeight φ j * packet φ t z := by
  by_cases hs : ∃ c : Circle s → Bool, Factors φ c
  · obtain ⟨c, hc⟩ := hs
    simp_rw [packet_of_factors hc]
    rw [colored_edge he c z]
    have h (v : Circle t → Bool) : SameColoring c v ↔ Factors φ v :=
      ⟨fun h p => (hc p).trans (h p), fun h p => (hc p).symm.trans (h p)⟩
    simp_rw [h]
    change _ * packet φ t z = _
    by_cases hm : Monochrome j φ
    · simp [colorWeight, hm, hc (sourceLeft j), leftCircle]
    · have ht : ¬∃ v : Circle t → Bool, Factors φ v := fun ⟨v, hv⟩ =>
        hm (monochrome_of_factors he hc hv)
      simp [packet_zero ht]
  · simp only [packet_zero hs, ite_self, Finset.sum_const_zero]
    by_cases hm : Monochrome j φ
    · have ht : ¬∃ v : Circle t → Bool, Factors φ v := fun ⟨v, hv⟩ =>
        hs (factors_of_monochrome he.2.2 hm hv)
      simp [packet_zero ht]
    · simp [colorWeight, hm]

/-- The full Lee matrix on the direct sum over resolutions. -/
def leeMatrix (b : KnotBraid) : Matrix (Enhancement b) (Enhancement b) ℂ :=
  fun z a => (coefficient a z : ℂ)

def packetMatrix (b : KnotBraid) (φ : Node b → Bool) : Matrix (Enhancement b) (Resolution b) ℂ :=
  fun z s => if z.1 = s then packet φ z.1 z.2 else 0

theorem packet_block (s t : Resolution b) (z : Circle t → Bool) (φ : Node b → Bool) :
    (∑ a : Circle s → Bool, leeMatrix b ⟨t, z⟩ ⟨s, a⟩ * packet φ s a) =
    weightedCube b (colorWeight φ) t s * packet φ t z := by
  classical
  delta leeMatrix coefficient
  push_cast
  simp only [weightedCube, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : cubeEdge j s t
  · have h := congrArg (cubeSign j s * ·) (packet_edge he φ z)
    rw [Finset.mul_sum] at h
    convert! h using 1
    · apply Finset.sum_congr rfl
      intro a _
      by_cases hs : saddleLabels j ⟨s, a⟩ ⟨t, z⟩ <;> simp [he, hs, cubeSign]
    · simp [direction, he, mul_assoc, mul_left_comm]
  · simp [he, direction]

theorem leeMatrix_mul_packetMatrix (b : KnotBraid) (φ : Node b → Bool) :
    leeMatrix b * packetMatrix b φ = packetMatrix b φ * weightedCube b (colorWeight φ) := by
  classical
  ext ⟨t, z⟩ s
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [packetMatrix, Fintype.sum_sigma, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [show (∑ x : Resolution b, ∑ y : Circle x → Bool,
        if x = s then leeMatrix b ⟨t, z⟩ ⟨x, y⟩ * packet φ x y else 0) =
      ∑ y : Circle s → Bool, leeMatrix b ⟨t, z⟩ ⟨s, y⟩ * packet φ s y by
      rw [Finset.sum_eq_single s] <;> simp_all]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact (packet_block s t z φ).trans (mul_comm _ _)

theorem leeMatrix_sq (b : KnotBraid) : leeMatrix b * leeMatrix b = 0 := by
  classical
  let M := leeMatrix b * leeMatrix b
  have hφ (φ : Node b → Bool) : M * packetMatrix b φ = 0 := by
    dsimp only [M]
    rw [Matrix.mul_assoc, leeMatrix_mul_packetMatrix, ← Matrix.mul_assoc, leeMatrix_mul_packetMatrix,
      Matrix.mul_assoc, weightedCube_sq, Matrix.mul_zero]
  ext z ⟨s, a⟩
  have hz (c : Circle s → Bool) : ∑ x : Circle s → Bool, M z ⟨s, x⟩ * tensorCoeff c x = 0 := by
    let φ := fun p => c (circleOf s p)
    have hc : Factors φ c := fun _ => rfl
    have h := congrFun (congrFun (hφ φ) z) s
    rw [Matrix.mul_apply, Matrix.zero_apply] at h
    simp only [packetMatrix, Fintype.sum_sigma, mul_ite, mul_zero] at h
    rw [Finset.sum_eq_single s] at h
    · simpa only [ite_true, packet_of_factors hc] using h
    · intros
      simp_all
    · simp
  have h := calc
    M z ⟨s, a⟩ = ∑ x : Circle s → Bool, M z ⟨s, x⟩ * (if x = a then 1 else 0) := by simp
    _ = ∑ x : Circle s → Bool, M z ⟨s, x⟩ * ∑ c, tensorCoeff c x * dualTensorCoeff c a := by
      simp only [tensorCoeff_complete]
    _ = ∑ c, (∑ x : Circle s → Bool, M z ⟨s, x⟩ * tensorCoeff c x) * dualTensorCoeff c a := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hz]
  exact h

theorem homDegree_of_coefficient_ne_zero {a z : Enhancement b} (h : coefficient a z ≠ 0) :
    homDegree z = homDegree a + 1 := by
  classical
  by_contra hn
  apply h
  delta coefficient
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with he
  · have ho := ones_edge he.1
    apply False.elim (hn ?_)
    change (ones z.1 : ℤ) - _ = (ones a.1 : ℤ) - _ + 1
    omega
  · rfl

theorem sum_coefficient_comp (b : KnotBraid) (a z : Enhancement b) :
    ∑ x : Enhancement b, coefficient x z * coefficient a x = 0 := by
  have h := congrFun (congrFun (leeMatrix_sq b) z) a
  rw [Matrix.mul_apply, Matrix.zero_apply] at h
  change ∑ x : Enhancement b, (coefficient x z : ℂ) * (coefficient a x : ℂ) = 0 at h
  exact_mod_cast h

open Submission.Lib.LeeFiltered
local instance chainFintype (b : KnotBraid) (i : ℤ) : Fintype (Basis b i) := basisFintype b i

/-- Restrict the square-zero differential to homological degrees −1, 0, and 1. -/
theorem boundaries_le_cycles (b : KnotBraid) : boundaries b ≤ cycles b := by
  classical
  apply LinearMap.range_le_ker_iff.mpr
  change (differential b 0).mulVecLin.comp (inMatrix b).mulVecLin = 0
  rw [← Matrix.mulVecLin_mul]
  suffices h : differential b 0 * inMatrix b = 0 by rw [h, Matrix.mulVecLin_zero]
  ext z a
  change (∑ y : Basis b 0, coefficient y.val z.val * coefficient a.val y.val) = 0
  have hs := sum_coefficient_comp b a.val z.val
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y : Enhancement b => homDegree y = 0)] at hs
  have hz (y : {v : Enhancement b // ¬ homDegree v = 0}) : coefficient a.val y.val = 0 := by
    by_contra h
    exact y.property (by rw [homDegree_of_coefficient_ne_zero h, a.property]; rfl)
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at hs
  convert! hs using 2
  congr 3
  exact Subsingleton.elim _ _

end

end Submission.Obl.Piccirillo__leeBoundariesAreCycles
