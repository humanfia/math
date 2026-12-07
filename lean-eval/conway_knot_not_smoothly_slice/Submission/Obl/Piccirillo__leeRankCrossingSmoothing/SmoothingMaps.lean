import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.Dots

namespace Submission.Obl.Piccirillo__leeRankCrossingSmoothing

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

noncomputable section

theorem sum_on_support {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (v : ι → ℚ) (hv : ∀ a, ¬ P a → v a = 0) : ∑ a, v a = ∑ a : Subtype P, v a.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype P v]
  simpa using (Finset.sum_eq_zero (s := Finset.univ) (fun (a : {x // ¬ P x}) _ => hv a a.property))

/-- Restrict the columns of a chain endomorphism to a set of generators. The
restricted map is a chain map when its product with the differential vanishes
in the block which would leave the chosen rows. -/
private theorem chain_columns {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (D M : Matrix ι ι ℚ) (hcomm : D * M = M * D)
    (hM : ∀ z a, M z a ≠ 0 → (P z ↔ P a))
    (hout : ∀ z a, ¬ P z → P a → (D * M) z a = 0) :
    D * M.submatrix id (Subtype.val : Subtype P → ι) =
      M.submatrix id (Subtype.val : Subtype P → ι) *
        D.submatrix (Subtype.val : Subtype P → ι) (Subtype.val : Subtype P → ι) := by
  ext z a
  change (D * M) z a.val = ∑ x : Subtype P, M z x.val * D x.val a.val
  by_cases hz : P z
  · rw [hcomm, Matrix.mul_apply]
    apply sum_on_support
    intro k hk
    have hzero : M z k = 0 := by
      by_contra h
      exact hk ((hM _ _ h).mp hz)
    rw [hzero, zero_mul]
  · rw [hout _ _ hz a.property]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hzero : M z k.val = 0 := by
      by_contra h
      exact hz ((hM _ _ h).mpr k.property)
    rw [hzero, zero_mul]

private theorem chain_rows {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (D M : Matrix ι ι ℚ) (hcomm : D * M = M * D)
    (hM : ∀ z a, M z a ≠ 0 → (P z ↔ P a))
    (hin : ∀ z a, P z → ¬ P a → (M * D) z a = 0) :
    D.submatrix (Subtype.val : Subtype P → ι) (Subtype.val : Subtype P → ι) *
        M.submatrix (Subtype.val : Subtype P → ι) id =
      M.submatrix (Subtype.val : Subtype P → ι) id * D := by
  have ht := chain_columns P D.transpose M.transpose
    (by simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hcomm.symm)
    (fun z a hn => (hM a z hn).symm)
    (fun z a hz ha => by rw [← Matrix.transpose_mul]; exact hin a z ha hz)
  simpa only [Matrix.transpose_mul, Matrix.transpose_submatrix, Matrix.transpose_transpose]
    using congrArg Matrix.transpose ht.symm

variable {d : Diagram}

local instance smoothCircleFintype (s : Resolution d) : Fintype (Circle s) := Fintype.ofFinite _

def fullDifferential (d : Diagram) : Matrix (Enhancement d) (Enhancement d) ℚ :=
  fun z a => coefficient a z

def dotMatrix (p : Node d) : Matrix (Enhancement d) (Enhancement d) ℚ :=
  fun z a => if z = dot p a then 1 else 0

theorem mul_dotMatrix {ι : Type*} (M : Matrix ι (Enhancement d) ℚ) (p : Node d)
    (z : ι) (a : Enhancement d) : (M * dotMatrix p) z a = M z (dot p a) := by
  simp [Matrix.mul_apply, dotMatrix, mul_ite]

theorem dotMatrix_mul {ι : Type*} (M : Matrix (Enhancement d) ι ℚ) (p : Node d)
    (z : Enhancement d) (a : ι) : (dotMatrix p * M) z a = M (dot p z) a := by
  have h (k : Enhancement d) : z = dot p k ↔ k = dot p z := by
    constructor <;> rintro rfl <;> simp only [dot_twice]
  simp [Matrix.mul_apply, dotMatrix, h, ite_mul]

theorem dotMatrix_commutes (p : Node d) :
    fullDifferential d * dotMatrix p = dotMatrix p * fullDifferential d := by
  ext z a
  rw [mul_dotMatrix, dotMatrix_mul]
  exact coefficient_dot p a z

def leftStrand (hd : d.Valid) (j : Crossing d) : Fin d.strands :=
  ⟨d.word[j].natAbs - 1, (Nat.sub_le _ _).trans_lt (hd.2 _ (List.getElem_mem _)).2⟩

def rightStrand (hd : d.Valid) (j : Crossing d) : Fin d.strands :=
  ⟨d.word[j].natAbs, (hd.2 _ (List.getElem_mem _)).2⟩

theorem leftStrand_succ (hd : d.Valid) (j : Crossing d) :
    (leftStrand hd j).val + 1 = d.word[j].natAbs :=
  Nat.sub_add_cancel (hd.2 _ (List.getElem_mem _)).1

/-- The difference of the two dot actions kills the differential block across the crossing. -/
def crossingDots (hd : d.Valid) (j : Crossing d) : Matrix (Enhancement d) (Enhancement d) ℚ :=
  dotMatrix (j, leftStrand hd j) - dotMatrix (j, rightStrand hd j)

theorem crossingDots_commutes (hd : d.Valid) (j : Crossing d) :
    fullDifferential d * crossingDots hd j = crossingDots hd j * fullDifferential d := by
  simp only [crossingDots, Matrix.mul_sub, Matrix.sub_mul, dotMatrix_commutes]

private theorem dots_cross (hd : d.Valid) {j : Crossing d} {z a : Enhancement d} (h : a.1 j ≠ z.1 j) :
    (fullDifferential d * crossingDots hd j) z a = 0 := by
  simp only [crossingDots, Matrix.mul_sub, Matrix.sub_apply, mul_dotMatrix, fullDifferential]
  apply sub_eq_zero.mpr
  have hl : incident j (j, leftStrand hd j) := ⟨Or.inl rfl, Or.inl (leftStrand_succ hd j)⟩
  have hr : incident j (j, rightStrand hd j) := ⟨Or.inl rfl, Or.inr rfl⟩
  exact (coefficient_dot_incident h hl hr).trans (coefficient_dot _ _ _).symm

private theorem dotMatrix_resolution {p : Node d} {z a : Enhancement d} (h : dotMatrix p z a ≠ 0) :
    z.1 = a.1 := by
  by_contra hn
  have hne : z ≠ dot p a := by
    rintro rfl
    exact hn rfl
  exact h (by simp [dotMatrix, hne])

private theorem crossingDots_resolution (hd : d.Valid) {j : Crossing d} {z a : Enhancement d}
    (h : crossingDots hd j z a ≠ 0) : z.1 = a.1 := by
  by_contra hn
  have hz (p : Node d) : dotMatrix p z a = 0 := by
    by_contra h
    exact hn (dotMatrix_resolution h)
  exact h (by simp [crossingDots, hz])

private theorem no_backwards (j : Crossing d) (z a : Enhancement d)
    (ha : a.1 j = true) (hz : z.1 j = false) : fullDifferential d z a = 0 := by
  unfold fullDifferential coefficient
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with he
  · by_cases h : k = j
    · subst k
      exact ((show true ≠ false by decide) (ha.symm.trans he.1.1)).elim
    · exact ((show true ≠ false by decide) (ha.symm.trans ((he.1.2.2 j (Ne.symm h)).trans hz))).elim
  · rfl

abbrev Face {d : Diagram} (j : Crossing d) (r : Bool) := {a : Enhancement d // a.1 j = r}

def faceDifferential (j : Crossing d) (r : Bool) : Matrix (Face j r) (Face j r) ℚ :=
  (fullDifferential d).submatrix Subtype.val Subtype.val

/-- In a positive oriented smoothing, project onto the zero face. The reverse
map includes that face after applying the difference of the two adjacent dots.
On the negative oriented smoothing the ordinary inclusion and dotted projection
use the one face. -/
def smoothingIn (hd : d.Valid) (j : Crossing d) (r : Bool) : Matrix (Enhancement d) (Face j r) ℚ :=
  (if r then 1 else crossingDots hd j).submatrix id Subtype.val

def smoothingOut (hd : d.Valid) (j : Crossing d) (r : Bool) : Matrix (Face j r) (Enhancement d) ℚ :=
  (if r then crossingDots hd j else 1).submatrix Subtype.val id

private theorem one_resolution {z a : Enhancement d}
    (h : (1 : Matrix (Enhancement d) (Enhancement d) ℚ) z a ≠ 0) : z.1 = a.1 := by
  by_contra hn
  exact h (by rw [Matrix.one_apply, ite_eq_right (fun he => hn (congrArg Sigma.fst he))])

theorem smoothingIn_chain (hd : d.Valid) (j : Crossing d) (r : Bool) :
    fullDifferential d * smoothingIn hd j r = smoothingIn hd j r * faceDifferential j r := by
  cases r with
  | false =>
    exact chain_columns (fun a : Enhancement d => a.1 j = false) _ _ (crossingDots_commutes hd j)
      (fun _ _ h => by rw [crossingDots_resolution hd h])
      (fun _ _ hz ha => dots_cross hd (fun he => hz (he ▸ ha)))
  | true =>
    apply chain_columns (fun a : Enhancement d => a.1 j = true) (fullDifferential d) 1
      (by rw [Matrix.mul_one, Matrix.one_mul]) (fun _ _ h => by rw [one_resolution h])
    intro z a hz ha
    rw [Matrix.mul_one]
    exact no_backwards j z a ha (Bool.eq_false_iff.mpr hz)

theorem smoothingOut_chain (hd : d.Valid) (j : Crossing d) (r : Bool) :
    faceDifferential j r * smoothingOut hd j r = smoothingOut hd j r * fullDifferential d := by
  cases r with
  | false =>
    apply chain_rows (fun a : Enhancement d => a.1 j = false) (fullDifferential d) 1
      (by rw [Matrix.mul_one, Matrix.one_mul]) (fun _ _ h => by rw [one_resolution h])
    intro z a hz ha
    rw [Matrix.one_mul]
    exact no_backwards j z a (Bool.eq_true_of_not_eq_false ha) hz
  | true =>
    apply chain_rows (fun a : Enhancement d => a.1 j = true) _ _ (crossingDots_commutes hd j)
      (fun _ _ h => by rw [crossingDots_resolution hd h])
    intro z a hz ha
    rw [← crossingDots_commutes hd]
    exact dots_cross hd (fun he => ha (he.symm ▸ hz))


/-- Removing an oriented positive crossing subtracts one from the quantum shift.
Removing an oriented negative crossing adds one. -/
def faceQuantumDegree {j : Crossing d} {r : Bool} (a : Face j r) : ℤ :=
  quantumDegree a.val + if r then 1 else -1

private theorem crossingDots_support (hd : d.Valid) {j : Crossing d} {z a : Enhancement d}
    (h : crossingDots hd j z a ≠ 0) :
    z = dot (j, leftStrand hd j) a ∨ z = dot (j, rightStrand hd j) a := by
  by_contra! hn
  exact h (by simp [crossingDots, dotMatrix, hn.1, hn.2])

private theorem one_support {z a : Enhancement d}
    (h : (1 : Matrix (Enhancement d) (Enhancement d) ℚ) z a ≠ 0) : z = a := by
  by_contra hn
  exact h (by simp [hn])

/-- Each elementary band map preserves homological degree and has quantum filtration
degree at least minus one, with the oriented smoothing given its own grading. -/
theorem smoothingIn_degrees (hd : d.Valid) (j : Crossing d) (r : Bool) (z : Enhancement d) (a : Face j r)
    (h : smoothingIn hd j r z a ≠ 0) :
    homDegree z = homDegree a.val ∧ faceQuantumDegree a - 1 ≤ quantumDegree z := by
  cases r with
  | false =>
    obtain ⟨p, hp⟩ : ∃ p : Node d, z = dot p a.val :=
      (crossingDots_support hd (j := j) h).elim (fun hl => ⟨_, hl⟩) (fun hr => ⟨_, hr⟩)
    subst z
    refine ⟨rfl, ?_⟩
    change quantumDegree a.val + (-1) - 1 ≤ quantumDegree (dot p a.val)
    have := quantumDegree_dot p a.val
    omega
  | true =>
    have he := one_support (z := z) (a := a.val) h
    subst z
    simp [faceQuantumDegree]

theorem smoothingOut_degrees (hd : d.Valid) (j : Crossing d) (r : Bool) (z : Face j r) (a : Enhancement d)
    (h : smoothingOut hd j r z a ≠ 0) :
    homDegree z.val = homDegree a ∧ quantumDegree a - 1 ≤ faceQuantumDegree z := by
  cases r with
  | false =>
    have he := one_support (z := z.val) (a := a) h
    simp [faceQuantumDegree, he]
  | true =>
    obtain ⟨p, hp⟩ : ∃ p : Node d, z.val = dot p a :=
      (crossingDots_support hd (j := j) h).elim (fun hl => ⟨_, hl⟩) (fun hr => ⟨_, hr⟩)
    simp only [faceQuantumDegree, ite_true, hp]
    refine ⟨rfl, ?_⟩
    have := quantumDegree_dot p a
    omega

/-- Smoothing, inserting the crossing and smoothing again acts on the face by
the difference of the two dots. -/
theorem smoothingOut_mul_in (hd : d.Valid) (j : Crossing d) (r : Bool) :
    smoothingOut hd j r * smoothingIn hd j r = (crossingDots hd j).submatrix Subtype.val Subtype.val := by
  cases r with
  | false =>
    change ((1 : Matrix (Enhancement d) (Enhancement d) ℚ) * crossingDots hd j).submatrix
      (Subtype.val : Face j false → Enhancement d) Subtype.val = _
    rw [Matrix.one_mul]
  | true =>
    change (crossingDots hd j * 1).submatrix (Subtype.val : Face j true → Enhancement d) Subtype.val = _
    rw [Matrix.mul_one]

end
end Submission.Obl.Piccirillo__leeRankCrossingSmoothing
