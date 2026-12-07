import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMeet__coverBelow
set_option linter.unusedVariables false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# `Submission.FoolingSlackMeetCover.leftCover`

The left-side cover above the cross row.  The rows `r < rstar` with `σ r < cstar` are carried
to the rows below the cross row of the **vertically reflected** board
`rho r = n - 1 - r`, which exchanges "above `rstar`, left of `cstar`" with "below `rstar`,
left of `cstar`".  The accepted low-side cover `low_side` of the module
`Submission.Obl.FoolingSlackMeet__coverBelow` is applied to that reflected board, and its
conclusion is carried back: a lower cross flag becomes an upper left cross flag, a lower own
flag becomes an upper left own flag, and non-separation is preserved because `rho` reverses
the row order and the closed bounding box is symmetric.

The two chains also exchange roles: the increasing chain above `rstar` becomes a decreasing
chain below `rho rstar`, and vice versa.  This is why the frozen count contains `aL` and `bL`
(the two chains' rows above `rstar` on the left): `bL` is zero because a decreasing chain's
rows above `rstar` necessarily have black column `> cstar`.
-/

namespace Submission.Obl.FoolingSlackMeetCover__leftCover

open Imo2025P6
open Submission.Obl.FoolingSlackMeet__coverBelow

variable {n : ℕ} [NeZero n]

/-! ## The vertical reflection -/

/-- The vertical reflection of the board: `rho r = n - 1 - r`. -/
def rho (r : Fin n) : Fin n := ⟨n - 1 - r.val, by omega⟩

@[simp] lemma rho_val (r : Fin n) : (rho r).val = n - 1 - r.val := rfl

@[simp] lemma rho_rho (r : Fin n) : rho (rho r) = r := by
  apply Fin.ext
  simp only [rho_val]
  omega

lemma rho_injective : Function.Injective (rho (n := n)) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [rho_val] at h'
  exact Fin.ext (by omega)

lemma rho_lt_iff {a b : Fin n} : rho a < rho b ↔ b < a := by
  rw [Fin.lt_def, Fin.lt_def]
  simp only [rho_val]
  omega

lemma rho_le_iff {a b : Fin n} : rho a ≤ rho b ↔ b ≤ a := by
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
  simp only [rho_val]
  omega

/-! ## The sets of the frozen statement -/

/-- The left rows above `rstar`. -/
def NL (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (σ r).val < cstar.val)

/-- The left coincidences above `rstar`. -/
def DL (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun r : Fin n =>
    r.val < rstar.val ∧
      ∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val)

/-- The increasing chain's rows above `rstar` on the left. -/
def AL (σ : Fin n → Fin n) (rstar cstar : Fin n) (L : ℕ) (row : Fin L → Fin n) : Finset (Fin L) :=
  Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val ∧ (σ (row i)).val < cstar.val)

/-- The decreasing chain's rows above `rstar` on the left. -/
def BL (σ : Fin n → Fin n) (rstar cstar : Fin n) (D : ℕ) (row2 : Fin D → Fin n) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val ∧ (σ (row2 j)).val < cstar.val)

/-! ## The two chains above the cross row -/

/-- A row of the increasing chain above `rstar` has its black cell left of `cstar`. -/
lemma chain_above_left {σ : Fin n → Fin n} {B : Finset (Point n)}
    (hgraph : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r)
    {L : ℕ} {row col : Fin L → Fin n}
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {rstar cstar : Fin n} (hc : cstar = σ rstar)
    (hx : ∃ i : Fin L, row i = rstar)
    {i : Fin L} (hi : (row i).val < rstar.val) :
    (σ (row i)).val < cstar.val := by
  obtain ⟨i0, hi0⟩ := hx
  have hcol0 : col i0 = cstar := by
    have h1 : col i0 = σ (row i0) := (hgraph (row i0) (col i0)).mp (hmem i0)
    rw [hi0] at h1
    rw [← hc] at h1
    exact h1
  have hii0 : i < i0 := by
    by_contra h
    have hle : i0 ≤ i := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hrow i0 i hlt
      rw [hi0] at this
      omega
    · subst heq
      rw [hi0] at hi
      exact absurd hi (lt_irrefl _)
  have h2 : col i = σ (row i) := (hgraph (row i) (col i)).mp (hmem i)
  have h3 := hcol i i0 hii0
  rw [hcol0, h2] at h3
  exact h3

/-- A row of the decreasing chain above `rstar` has its black cell right of `cstar`. -/
lemma chain_above_right {σ : Fin n → Fin n} {B : Finset (Point n)}
    (hgraph : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r)
    {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hmem2 : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {rstar cstar : Fin n} (hc : cstar = σ rstar)
    (hx2 : ∃ j : Fin D, row2 j = rstar)
    {j : Fin D} (hj : (row2 j).val < rstar.val) :
    cstar.val < (σ (row2 j)).val := by
  obtain ⟨j0, hj0⟩ := hx2
  have hcol0 : col2 j0 = cstar := by
    have h1 : col2 j0 = σ (row2 j0) := (hgraph (row2 j0) (col2 j0)).mp (hmem2 j0)
    rw [hj0] at h1
    rw [← hc] at h1
    exact h1
  have hjj0 : j < j0 := by
    by_contra h
    have hle : j0 ≤ j := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hrow2 j0 j hlt
      rw [hj0] at this
      omega
    · subst heq
      rw [hj0] at hj
      exact absurd hj (lt_irrefl _)
  have h2 : col2 j = σ (row2 j) := (hgraph (row2 j) (col2 j)).mp (hmem2 j)
  have h3 := hcol2 j j0 hjj0
  rw [hcol0, h2] at h3
  exact h3

/-! ## The reflected sets -/

/-- The reflected form of `NL`: the lower-left rows of the reflected board. -/
lemma lowRows_reflect_eq (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    lowRows (fun r => σ (rho r)) (rho rstar) cstar = (NL σ rstar cstar).image rho := by
  ext r'
  rw [mem_lowRows, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨rho r', ?_, rho_rho r'⟩
    rw [NL, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [rho_val] at h1 ⊢; omega, h2⟩
  · rintro ⟨r, hr, rfl⟩
    rw [NL, Finset.mem_filter] at hr
    obtain ⟨-, hr1, hr2⟩ := hr
    exact ⟨by rw [rho_val, rho_val]; omega, by simpa only [rho_rho] using hr2⟩

lemma lowRows_reflect_card (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    (lowRows (fun r => σ (rho r)) (rho rstar) cstar).card = (NL σ rstar cstar).card := by
  rw [lowRows_reflect_eq, Finset.card_image_of_injective _ rho_injective]

/-- The reflected form of `DL`: the lower-left coincidences of the reflected board. -/
lemma dLow_reflect_eq (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    dLow (fun r => σ (rho r)) (rho rstar) cstar = (DL σ rstar cstar).image rho := by
  ext r'
  rw [mem_dLow, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, s', hs', hval'⟩
    refine ⟨rho r', ?_, rho_rho r'⟩
    rw [DL, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [rho_val] at h1 ⊢; omega,
      rho s', by rw [rho_val, rho_val]; omega, hval', h2⟩
  · rintro ⟨r, hr, rfl⟩
    rw [DL, Finset.mem_filter] at hr
    obtain ⟨-, hr1, s, hs, hval, hlt⟩ := hr
    exact ⟨by rw [rho_val, rho_val]; omega, by simpa only [rho_rho] using hlt,
      rho s, by rw [rho_val, rho_val]; omega, by simpa only [rho_rho] using hval⟩

lemma dLow_reflect_card (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    (dLow (fun r => σ (rho r)) (rho rstar) cstar).card = (DL σ rstar cstar).card := by
  rw [dLow_reflect_eq, Finset.card_image_of_injective _ rho_injective]

/-- The reflected form of `AL`: the increasing chain's above rows, reflected. -/
lemma AL_card {σ : Fin n → Fin n} {rstar cstar : Fin n} {L : ℕ} {row : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hσrow : ∀ i : Fin L, (row i).val < rstar.val → (σ (row i)).val < cstar.val) :
    ((Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).image
        (fun i => rho (row i))).card = (AL σ rstar cstar L row).card := by
  have hrowinj : Function.Injective row := by
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hrow i j hlt
      rw [h] at this
      exact absurd this (lt_irrefl _)
    · have := hrow j i hgt
      rw [h] at this
      exact absurd this (lt_irrefl _)
  have hinj : Function.Injective (fun i : Fin L => rho (row i)) := by
    intro i j h
    exact hrowinj (rho_injective h)
  have hAL : AL σ rstar cstar L row =
      Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val) := by
    ext i
    simp only [AL, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, hσrow i h⟩
  rw [hAL, Finset.card_image_of_injective _ hinj]

/-- The frozen `bL` filter is empty: a decreasing chain row above `rstar` is right of `cstar`. -/
lemma BL_eq_empty {σ : Fin n → Fin n} {rstar cstar : Fin n} {D : ℕ} {row2 : Fin D → Fin n}
    (hσrow : ∀ j : Fin D, (row2 j).val < rstar.val → cstar.val < (σ (row2 j)).val) :
    BL σ rstar cstar D row2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j
  simp only [BL, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨h1, h2⟩
  have := hσrow j h1
  omega

end Submission.Obl.FoolingSlackMeetCover__leftCover

open Imo2025P6 Submission.Obl.FoolingSlackMeet__coverBelow
open Submission.Obl.FoolingSlackMeetCover__leftCover

set_option linter.unusedSectionVars false in
/-- The auxiliary form of `Submission.FoolingSlackMeetCover.leftCover` with the same frozen
statement. -/
theorem Submission.Obl.FoolingSlackMeetCover__leftCover.leftCover_aux :
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (σ : Fin n → Fin n) (rstar cstar : Fin n) (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r) → Function.Injective σ → cstar = σ rstar → (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∃ i : Fin L, row i = rstar) → (∃ j : Fin D, row2 j = rstar) → ∃ W : Finset (Imo2025P6.Point n), W.card + (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val))).card + (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val ∧ (σ (row i)).val < cstar.val)).card + (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val ∧ (σ (row2 j)).val < cstar.val)).card ≤ (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (σ r).val < cstar.val)).card ∧ (∀ z : Imo2025P6.Point n, z ∈ W → (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ (σ s).val < cstar.val) ∨ (z.1.val < rstar.val ∧ z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val))) ∧ (∀ z : Imo2025P6.Point n, (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ (σ s).val < cstar.val)) → ∀ z' : Imo2025P6.Point n, (z'.1.val < rstar.val ∧ z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < cstar.val) → z ≠ z' → z'.1.val ≤ z.1.val → ¬ (∃ b : Imo2025P6.Point n, b ∈ B ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → z ∈ W ∨ z' ∈ W) := by
  intro n inst hn B σ rstar cstar L D row col row2 col2 hgraph hσ hc hmem hrow hcol hmem2 hrow2 hcol2 hx hx2
  classical
  -- the reflected board
  set σ' : Fin n → Fin n := fun r => σ (rho r) with hσ'_def
  set rstar' : Fin n := rho rstar with hrstar'_def
  set B' : Finset (Point n) := B.image (fun p : Point n => (rho p.1, p.2)) with hB'_def
  -- the chain rows above `rstar`, reflected
  set I : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val) with hI_def
  set A' : Finset (Fin n) := I.image (fun i : Fin L => rho (row i)) with hA'_def
  -- the hypotheses of the low-side cover on the reflected board
  have hσ' : Function.Injective σ' := by
    intro a b h
    have h2 : rho a = rho b := hσ h
    exact rho_injective h2
  have hc' : cstar = σ' rstar' := by
    simp only [σ', rstar']
    rw [rho_rho]
    exact hc
  have hB' : ∀ r : Fin n, (r, σ' r) ∈ B' := by
    intro r
    rw [hB'_def]
    refine Finset.mem_image.mpr ⟨(rho r, σ (rho r)), ?_, ?_⟩
    · exact (hgraph (rho r) (σ (rho r))).mpr rfl
    · simp only [rho_rho, hσ'_def]
  have hσrow : ∀ i : Fin L, (row i).val < rstar.val → (σ (row i)).val < cstar.val :=
    fun i hi => chain_above_left hgraph hmem hrow hcol hc hx hi
  have hAsub' : A' ⊆ lowRows σ' rstar' cstar := by
    intro r' hr'
    rw [hA'_def] at hr'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr'
    rw [hI_def] at hi
    rw [Finset.mem_filter] at hi
    obtain ⟨-, hi⟩ := hi
    rw [mem_lowRows]
    constructor
    · simp only [rstar']
      rw [rho_val, rho_val]
      omega
    · simp only [σ']
      rw [rho_rho]
      exact hσrow i hi
  have hanti' : ∀ a ∈ A', ∀ b ∈ A', a < b → (σ' b).val < (σ' a).val := by
    intro a ha b hb hab
    rw [hA'_def] at ha hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rw [hI_def] at hi hj
    rw [Finset.mem_filter] at hi hj
    obtain ⟨-, hi⟩ := hi
    obtain ⟨-, hj⟩ := hj
    rw [rho_lt_iff] at hab
    have hji : j < i := by
      by_contra h
      have hle : i ≤ j := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := hrow i j hlt
        omega
      · subst heq
        exact absurd hab (lt_irrefl _)
    have hcolji := hcol j i hji
    have h1 : col j = σ (row j) := (hgraph (row j) (col j)).mp (hmem j)
    have h2 : col i = σ (row i) := (hgraph (row i) (col i)).mp (hmem i)
    simp only [σ']
    rw [rho_rho, rho_rho]
    rw [h1, h2] at hcolji
    exact hcolji
  -- apply the accepted low-side cover to the reflected board
  obtain ⟨W', hW'flag, hW'cover, hW'card⟩ :=
    low_side (σ := σ') (rstar := rstar') (cstar := cstar) (B := B') (A := A')
      hσ' hc' hB' hAsub' hanti'
  -- the candidate cover: reflect back and keep only upper left flags
  set W : Finset (Point n) :=
    (W'.image (fun p : Point n => (rho p.1, p.2))).filter (fun z : Point n =>
      (z.1.val < rstar.val ∧
          (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ (σ s).val < cstar.val)) ∨
        (z.1.val < rstar.val ∧ z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val)) with hW_def
  refine ⟨W, ?_, ?_, ?_⟩
  · -- the cardinality bound
    change W.card + (DL σ rstar cstar).card + (AL σ rstar cstar L row).card +
        (BL σ rstar cstar D row2).card ≤ (NL σ rstar cstar).card
    have hNLc : (lowRows σ' rstar' cstar).card = (NL σ rstar cstar).card := by
      simpa only [hσ'_def, hrstar'_def] using lowRows_reflect_card σ rstar cstar
    have hDLc : (dLow σ' rstar' cstar).card = (DL σ rstar cstar).card := by
      simpa only [hσ'_def, hrstar'_def] using dLow_reflect_card σ rstar cstar
    have hA'c : A'.card = (AL σ rstar cstar L row).card := by
      rw [hA'_def, hI_def]
      exact AL_card hrow hσrow
    have hBLc : (BL σ rstar cstar D row2).card = 0 := by
      rw [BL_eq_empty (fun j hj => chain_above_right hgraph hmem2 hrow2 hcol2 hc hx2 hj),
        Finset.card_empty]
    have hWle : W.card ≤ W'.card := by
      rw [hW_def]
      calc ((W'.image (fun p : Point n => (rho p.1, p.2))).filter _).card
          ≤ (W'.image (fun p : Point n => (rho p.1, p.2))).card := Finset.card_filter_le _ _
        _ = W'.card := Finset.card_image_of_injective _ (by
            intro a b h
            exact Prod.ext (rho_injective (by simpa using congrArg Prod.fst h))
              (by simpa using congrArg Prod.snd h))
    have hA'le : A'.card ≤ (lowRows σ' rstar' cstar).card := Finset.card_le_card hAsub'
    rw [← hNLc, ← hDLc, ← hA'c, hBLc]
    omega
  · -- every cell of `W` is a left cross or own flag
    intro z hz
    rw [hW_def] at hz
    exact (Finset.mem_filter.mp hz).2
  · -- the covering property
    intro z hzcross z' hz'own hne hle hsep
    obtain ⟨hz1, s, hs, hzs, hzsc⟩ := hzcross
    obtain ⟨hz'1, hz'own1, hz'low⟩ := hz'own
    -- the reflected cells
    set Z : Point n := (rho z.1, z.2) with hZ_def
    set Z' : Point n := (rho z'.1, z'.2) with hZ'_def
    have hZ1 : rstar'.val < Z.1.val := by
      rw [hZ_def, hrstar'_def]
      show (rho rstar).val < (rho z.1).val
      rw [rho_val, rho_val]
      omega
    have hZcross : ∃ s' : Fin n, s'.val + 1 = Z.1.val ∧ Z.2 = σ' s' := by
      refine ⟨rho s, ?_, ?_⟩
      · rw [hZ_def]
        show (rho s).val + 1 = (rho z.1).val
        rw [rho_val, rho_val]
        omega
      · rw [hZ_def, hσ'_def]
        simp only [rho_rho]
        exact hzs
    have hZ'1 : rstar'.val < Z'.1.val := by
      rw [hZ'_def, hrstar'_def]
      show (rho rstar).val < (rho z'.1).val
      rw [rho_val, rho_val]
      omega
    have hZ'own : Z'.2.val + 1 = (σ' Z'.1).val := by
      rw [hZ'_def, hσ'_def]
      simp only [rho_rho]
      exact hz'own1
    have hZ'low : (σ' Z'.1).val < cstar.val := by
      rw [hZ'_def, hσ'_def]
      simp only [rho_rho]
      exact hz'low
    have hZne : Z ≠ Z' := by
      intro h
      apply hne
      have h1 : rho z.1 = rho z'.1 := by simpa [hZ_def, hZ'_def] using congrArg Prod.fst h
      have h2 : z.2 = z'.2 := by simpa [hZ_def, hZ'_def] using congrArg Prod.snd h
      exact Prod.ext (rho_injective h1) h2
    have hZle : Z.1.val ≤ Z'.1.val := by
      rw [hZ_def, hZ'_def]
      show (rho z.1).val ≤ (rho z'.1).val
      rw [rho_val, rho_val]
      omega
    have hZsep : ¬ (∃ b : Point n, b ∈ B' ∧
        min Z.1.val Z'.1.val ≤ b.1.val ∧ b.1.val ≤ max Z.1.val Z'.1.val ∧
        min Z.2.val Z'.2.val ≤ b.2.val ∧ b.2.val ≤ max Z.2.val Z'.2.val) := by
      rintro ⟨b', hb', h1, h2, h3, h4⟩
      rw [hB'_def] at hb'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      apply hsep
      refine ⟨b, hb, ?_, ?_, ?_, ?_⟩
      · -- `min z.1 z'.1 ≤ b.1`
        simp only [hZ_def, hZ'_def, rho_val] at h2
        omega
      · -- `b.1 ≤ max z.1 z'.1`
        simp only [hZ_def, hZ'_def, rho_val] at h1
        omega
      · simp only [hZ_def, hZ'_def] at h3
        exact h3
      · simp only [hZ_def, hZ'_def] at h4
        exact h4
    have hcov := hW'cover Z Z' hZ1 hZcross hZ'1 hZ'own hZ'low hZne hZle hZsep
    rw [hW_def]
    rcases hcov with h | h
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Z, h, ?_⟩, ?_⟩
      · rw [hZ_def]
        simp only [rho_rho]
      · exact Or.inl ⟨hz1, s, hs, hzs, hzsc⟩
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Z', h, ?_⟩, ?_⟩
      · rw [hZ'_def]
        simp only [rho_rho]
      · exact Or.inr ⟨hz'1, hz'own1, hz'low⟩

/-- `Submission.FoolingSlackMeetCover.leftCover`, proved by transporting the accepted low-side
cover of `Submission.Obl.FoolingSlackMeet__coverBelow` across the vertical reflection. -/
theorem Submission.FoolingSlackMeetCover.leftCover :
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (σ : Fin n → Fin n) (rstar cstar : Fin n) (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r) → Function.Injective σ → cstar = σ rstar → (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∃ i : Fin L, row i = rstar) → (∃ j : Fin D, row2 j = rstar) → ∃ W : Finset (Imo2025P6.Point n), W.card + (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val))).card + (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val ∧ (σ (row i)).val < cstar.val)).card + (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val ∧ (σ (row2 j)).val < cstar.val)).card ≤ (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (σ r).val < cstar.val)).card ∧ (∀ z : Imo2025P6.Point n, z ∈ W → (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ (σ s).val < cstar.val) ∨ (z.1.val < rstar.val ∧ z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val))) ∧ (∀ z : Imo2025P6.Point n, (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ (σ s).val < cstar.val)) → ∀ z' : Imo2025P6.Point n, (z'.1.val < rstar.val ∧ z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < cstar.val) → z ≠ z' → z'.1.val ≤ z.1.val → ¬ (∃ b : Imo2025P6.Point n, b ∈ B ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → z ∈ W ∨ z' ∈ W) :=
  Submission.Obl.FoolingSlackMeetCover__leftCover.leftCover_aux
