-- Adapted from session x0334, branch o088/x0334 (PSP/Model.lean),
-- same LOT tree, shared partial proof of o124.
import Mathlib
import Submission.Obl.br3_rw_local_strip_abc_exclusion.Bins
import Submission.Obl.br3_rw_local_strip_abc_exclusion.Geometry

set_option autoImplicit false

/-!
# The ABC model of one projection strip

Fix a direction `w`, a coarse strip `j` of `x ↦ x₁ - w x₀` (mesh `r`) and a finite weighted set
`S` of points of the strip.  The model has
* `A` = the fine offsets of the strip (mesh `r` after rescaling the strip to `[0,1)`);
* `B` = the `r`-cells met by `S`, encoded in `ℕ`, at their (oriented) first coordinate, with
  the conditional `μ`-mass of `S` in the cell.
Projections in a direction `w'` within `r` of `w` are, up to a constant shift and two bins,
the ABC projections `p + λ v` with `λ = |w' - w| / r`.
-/

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

open Finset

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The `r`-cell of a point. -/
noncomputable def cellOf (r : ℝ) (x : E2) : Fin 2 → ℤ := fun i => ⌊x i / r⌋

/-- The fine offset index of a point in the coarse strip `j` of direction `w`. -/
noncomputable def pidx (r w : ℝ) (j : ℤ) (x : E2) : ℤ := ⌊(x 1 - w * x 0 - j * r) / r / r⌋

/-- The oriented position of a cell along a strip. -/
noncomputable def cpos (r : ℝ) (orient : Bool) (c : Fin 2 → ℤ) : ℝ :=
  if orient then 1 - (c 0 : ℝ) * r else (c 0 : ℝ) * r

/-- Positions of encoded cells. -/
noncomputable def tagPos (r : ℝ) (orient : Bool) (n : ℕ) : ℝ :=
  ((Encodable.decode (α := Fin 2 → ℤ) n).map (cpos r orient)).getD 0

/-- Conditional masses of encoded cells. -/
noncomputable def tagMass (r : ℝ) (μ : E2 → ℝ) (S : Finset E2) (n : ℕ) : ℝ :=
  ((Encodable.decode (α := Fin 2 → ℤ) n).map
    (fun c => (∑ x ∈ S.filter (fun x => cellOf r x = c), μ x) / ∑ x ∈ S, μ x)).getD 0

theorem tagPos_encode (r : ℝ) (orient : Bool) (c : Fin 2 → ℤ) :
    tagPos r orient (Encodable.encode c) = cpos r orient c := by
  simp [tagPos, Encodable.encodek]

theorem tagMass_encode (r : ℝ) (μ : E2 → ℝ) (S : Finset E2) (c : Fin 2 → ℤ) :
    tagMass r μ S (Encodable.encode c) =
      (∑ x ∈ S.filter (fun x => cellOf r x = c), μ x) / ∑ x ∈ S, μ x := by
  simp [tagMass, Encodable.encodek]

/-- The ABC point of a strip point. -/
noncomputable def abcPoint (r w : ℝ) (j : ℤ) (x : E2) : ℝ := (pidx r w j x : ℝ) * r

/-- The tagged pair of a strip point. -/
noncomputable def abcPair (r w : ℝ) (j : ℤ) (x : E2) : ℝ × ℕ :=
  (abcPoint r w j x, Encodable.encode (cellOf r x))

section strip

variable {r w : ℝ} {j : ℤ}

theorem pidx_nonneg (hr : 0 < r) {x : E2} (hx : ⌊(x 1 - w * x 0) / r⌋ = j) :
    0 ≤ pidx r w j x := by
  have h := (strip_offset_mem hr hx).1
  unfold pidx
  exact Int.floor_nonneg.mpr (div_nonneg h hr.le)

theorem abcPoint_mem (hr : 0 < r) {x : E2} (hx : ⌊(x 1 - w * x 0) / r⌋ = j) :
    abcPoint r w j x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := strip_offset_mem hr hx
  have hp := pidx_nonneg (w := w) hr hx
  unfold abcPoint
  refine ⟨mul_nonneg (by exact_mod_cast hp) hr.le, ?_⟩
  have hfl := Int.floor_le ((x 1 - w * x 0 - j * r) / r / r)
  have : (pidx r w j x : ℝ) * r ≤ (x 1 - w * x 0 - j * r) / r := by
    unfold pidx
    calc (⌊(x 1 - w * x 0 - j * r) / r / r⌋ : ℝ) * r ≤
        (x 1 - w * x 0 - j * r) / r / r * r := mul_le_mul_of_nonneg_right hfl hr.le
      _ = (x 1 - w * x 0 - j * r) / r := by field_simp
  linarith

theorem abcPoint_sep (hr : 0 < r) {x y : E2} (hne : abcPoint r w j x ≠ abcPoint r w j y) :
    r ≤ |abcPoint r w j x - abcPoint r w j y| := by
  unfold abcPoint at hne ⊢
  have hne' : pidx r w j x ≠ pidx r w j y := by
    intro h; exact hne (by rw [h])
  rw [← sub_mul, abs_mul, abs_of_pos hr]
  have : (1 : ℝ) ≤ |((pidx r w j x : ℝ) - pidx r w j y)| := by
    have h1 : (pidx r w j x - pidx r w j y : ℤ) ≠ 0 := sub_ne_zero.mpr hne'
    have h2 : (1 : ℤ) ≤ |pidx r w j x - pidx r w j y| := Int.one_le_abs h1
    exact_mod_cast h2
  nlinarith

/-- The fine offsets of a set are comparable to its fine projection bins (factor `3`). -/
theorem card_pidx_le (hr : 0 < r) (S : Finset E2) :
    ((S.image (pidx r w j)).card : ℝ) ≤
      3 * (S.image (fun x => ⌊(x 1 - w * x 0) / (r * r)⌋)).card := by
  have h := card_image_floor_le_of_close S
    (fun x => (x 1 - w * x 0 - j * r) / r / r) (fun x => (x 1 - w * x 0) / (r * r))
    (-(j : ℝ) / r) 0 (fun x _ => by
      have : (x 1 - w * x 0 - j * r) / r / r - ((x 1 - w * x 0) / (r * r) + -(j : ℝ) / r) = 0 := by
        field_simp; ring
      rw [this, abs_zero])
  simp only [Nat.ceil_zero, Nat.cast_zero, mul_zero, zero_add] at h
  exact h

theorem card_fine_le_pidx (hr : 0 < r) (S : Finset E2) :
    ((S.image (fun x => ⌊(x 1 - w * x 0) / (r * r)⌋)).card : ℝ) ≤
      3 * (S.image (pidx r w j)).card := by
  have h := card_image_floor_le_of_close S
    (fun x => (x 1 - w * x 0) / (r * r)) (fun x => (x 1 - w * x 0 - j * r) / r / r)
    ((j : ℝ) / r) 0 (fun x _ => by
      have : (x 1 - w * x 0) / (r * r) - ((x 1 - w * x 0 - j * r) / r / r + (j : ℝ) / r) = 0 := by
        field_simp; ring
      rw [this, abs_zero])
  simp only [Nat.ceil_zero, Nat.cast_zero, mul_zero, zero_add] at h
  exact h

theorem card_abcPoint_eq (hr : 0 < r) (S : Finset E2) :
    (S.image (abcPoint r w j)).card = (S.image (pidx r w j)).card := by
  have : S.image (abcPoint r w j) = (S.image (pidx r w j)).image (fun n : ℤ => (n : ℝ) * r) := by
    rw [Finset.image_image]; rfl
  rw [this, Finset.card_image_of_injective]
  intro m n hmn
  have := mul_right_cancel₀ hr.ne' hmn
  exact_mod_cast this

end strip

section tags

variable {r : ℝ}

theorem cpos_mem (hr : 0 < r) (orient : Bool) {x : E2} (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) :
    cpos r orient (cellOf r x) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ ⌊x 0 / r⌋ := Int.floor_nonneg.mpr (div_nonneg hx0 hr.le)
  have h2 : (⌊x 0 / r⌋ : ℝ) * r ≤ x 0 := by
    have := Int.floor_le (x 0 / r)
    calc (⌊x 0 / r⌋ : ℝ) * r ≤ x 0 / r * r := mul_le_mul_of_nonneg_right this hr.le
      _ = x 0 := by field_simp
  have h3 : (0 : ℝ) ≤ (⌊x 0 / r⌋ : ℝ) * r := mul_nonneg (by exact_mod_cast h1) hr.le
  unfold cpos cellOf
  cases orient <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
    constructor <;> linarith

theorem cpos_close (hr : 0 < r) (orient : Bool) (x : E2) :
    |cpos r orient (cellOf r x) - (if orient then 1 - x 0 else x 0)| ≤ r := by
  have h1 := Int.floor_le (x 0 / r)
  have h2 := Int.lt_floor_add_one (x 0 / r)
  have e1 : (⌊x 0 / r⌋ : ℝ) * r ≤ x 0 := by
    calc (⌊x 0 / r⌋ : ℝ) * r ≤ x 0 / r * r := mul_le_mul_of_nonneg_right h1 hr.le
      _ = x 0 := by field_simp
  have e2 : x 0 < (⌊x 0 / r⌋ : ℝ) * r + r := by
    have := mul_lt_mul_of_pos_right h2 hr
    have e : x 0 / r * r = x 0 := by field_simp
    nlinarith
  unfold cpos cellOf
  rw [abs_le]
  cases orient <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem tagMass_nonneg (μ : E2 → ℝ) (S : Finset E2) (hμ : ∀ x ∈ S, 0 ≤ μ x) (n : ℕ) :
    0 ≤ tagMass r μ S n := by
  unfold tagMass
  rcases Encodable.decode (α := Fin 2 → ℤ) n with _ | c
  · simp
  · simp only [Option.map_some, Option.getD_some]
    exact div_nonneg (Finset.sum_nonneg fun x hx => hμ x (Finset.mem_filter.mp hx).1)
      (Finset.sum_nonneg hμ)

/-- The encoded cell tags of a set. -/
noncomputable def cellTags (r : ℝ) (S : Finset E2) : Finset ℕ :=
  (S.image (cellOf r)).image Encodable.encode

theorem sum_tagMass (μ : E2 → ℝ) (S : Finset E2) (hS : (∑ x ∈ S, μ x) ≠ 0) :
    (∑ n ∈ cellTags r S, tagMass r μ S n) = 1 := by
  classical
  unfold cellTags
  rw [Finset.sum_image (fun c _ c' _ h => Encodable.encode_injective h)]
  simp only [tagMass_encode]
  rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to
    (fun x hx => Finset.mem_image_of_mem (cellOf r) hx), div_self hS]

theorem tagPos_mem (hr : 0 < r) (orient : Bool) (S : Finset E2)
    (hS : ∀ x ∈ S, 0 ≤ x 0 ∧ x 0 ≤ 1) {n : ℕ} (hn : n ∈ cellTags r S) :
    tagPos r orient n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cellTags at hn
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  rw [tagPos_encode]
  exact cpos_mem hr orient (hS x hx).1 (hS x hx).2

/-- Frostman transfer for the cell tags: tags within `R` of `z` carry at most the conditional
mass of the points within `R + r` of the oriented center. -/
theorem sum_tagMass_near_le (hr : 0 < r) (orient : Bool) (μ : E2 → ℝ) (S : Finset E2)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (z R : ℝ) :
    (∑ n ∈ (cellTags r S).filter (fun n => |tagPos r orient n - z| ≤ R), tagMass r μ S n) ≤
      (∑ x ∈ S.filter (fun x => |x 0 - (if orient then 1 - z else z)| ≤ R + r), μ x) /
        ∑ x ∈ S, μ x := by
  classical
  unfold cellTags
  rw [Finset.filter_image, Finset.sum_image (fun c _ c' _ h => Encodable.encode_injective h)]
  simp only [tagMass_encode, tagPos_encode]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg hμ)
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
      rw [Finset.mem_filter] at hc hxc
      rw [Finset.mem_filter]
      refine ⟨hxc.1, ?_⟩
      have h1 := cpos_close hr orient x
      have h2 := hc.2
      rw [← hxc.2] at h2
      rw [abs_le] at h1 h2 ⊢
      cases orient <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
        constructor <;> linarith
    · intro x hx _
      exact hμ x (Finset.mem_filter.mp hx).1
  · intro c _ c' _ hcc
    simp only [Function.onFun]
    exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hcc (h1.symm.trans h2)

end tags

section compare

variable {r w w' : ℝ} {j : ℤ}

/-- ABC projections of the strip model are, up to a constant shift, within two bins of the fine
projection bins in the direction `w'`. -/
theorem abc_projection_close (hr : 0 < r) (orient : Bool) {x : E2}
    (hor : if orient then w ≤ w' ∧ w' - w ≤ r else w' ≤ w ∧ w - w' ≤ r) :
    |(abcPoint r w j x + |w' - w| / r * cpos r orient (cellOf r x)) / r -
      ((x 1 - w' * x 0) / (r * r) + (-(j : ℝ) / r + (if orient then |w' - w| / r / r else 0)))|
      ≤ 2 := by
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℤ, F1 = ⌊(x 1 - w * x 0 - j * r) / r / r⌋ := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℤ, F2 = ⌊x 0 / r⌋ := ⟨_, rfl⟩
  have hU1 : (F1 : ℝ) ≤ (x 1 - w * x 0 - j * r) / r / r := hF1 ▸ Int.floor_le _
  have hU2 : (x 1 - w * x 0 - j * r) / r / r < (F1 : ℝ) + 1 := hF1 ▸ Int.lt_floor_add_one _
  have hc1 : (F2 : ℝ) ≤ x 0 / r := hF2 ▸ Int.floor_le _
  have hc2 : x 0 / r < (F2 : ℝ) + 1 := hF2 ▸ Int.lt_floor_add_one _
  have hA : abcPoint r w j x = (F1 : ℝ) * r := by rw [hF1]; rfl
  have hC : cpos r orient (cellOf r x) =
      if orient then 1 - (F2 : ℝ) * r else (F2 : ℝ) * r := by rw [hF2]; rfl
  rw [hA, hC]
  cases orient
  · simp only [Bool.false_eq_true, ↓reduceIte] at hor ⊢
    obtain ⟨hle, hd⟩ := hor
    have hlam : |w' - w| / r = (w - w') / r := by
      rw [abs_of_nonpos (show w' - w ≤ 0 by linarith)]; ring
    have hlam0 : 0 ≤ (w - w') / r := div_nonneg (by linarith) hr.le
    have hlam1 : (w - w') / r ≤ 1 := by rw [div_le_one hr]; exact hd
    rw [hlam]
    have key : ((F1 : ℝ) * r + (w - w') / r * ((F2 : ℝ) * r)) / r -
        ((x 1 - w' * x 0) / (r * r) + (-(j : ℝ) / r + 0)) =
        ((F1 : ℝ) - (x 1 - w * x 0 - j * r) / r / r) + (w - w') / r * ((F2 : ℝ) - x 0 / r) := by
      field_simp; ring
    rw [key, abs_le]
    constructor <;> nlinarith
  · simp only [↓reduceIte] at hor ⊢
    obtain ⟨hle, hd⟩ := hor
    have hlam : |w' - w| / r = (w' - w) / r := by rw [abs_of_nonneg (show 0 ≤ w' - w by linarith)]
    have hlam0 : 0 ≤ (w' - w) / r := div_nonneg (by linarith) hr.le
    have hlam1 : (w' - w) / r ≤ 1 := by rw [div_le_one hr]; exact hd
    rw [hlam]
    have key : ((F1 : ℝ) * r + (w' - w) / r * (1 - (F2 : ℝ) * r)) / r -
        ((x 1 - w' * x 0) / (r * r) + (-(j : ℝ) / r + (w' - w) / r / r)) =
        ((F1 : ℝ) - (x 1 - w * x 0 - j * r) / r / r) - (w' - w) / r * ((F2 : ℝ) - x 0 / r) := by
      field_simp; ring
    rw [key, abs_le]
    constructor <;> nlinarith

end compare

section density

variable {r w : ℝ} {j : ℤ}

/-- The ABC tagged relation of a set, sorted by cells: its tag mass is the sum over cells of
the cell mass times the number of fine offsets of the set in the cell. -/
theorem sum_abcPair_tagMass (μ : E2 → ℝ) (S Q : Finset E2) :
    (∑ p ∈ Q.image (abcPair r w j), tagMass r μ S p.2) =
      ∑ c ∈ Q.image (cellOf r), tagMass r μ S (Encodable.encode c) *
        ((Q.filter (fun x => cellOf r x = c)).image (abcPoint r w j)).card := by
  classical
  have hbu : Q.image (abcPair r w j) = (Q.image (cellOf r)).biUnion
      (fun c => (Q.filter (fun x => cellOf r x = c)).image (abcPair r w j)) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨cellOf r x, ⟨x, hx, rfl⟩, x, ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨c, -, x, ⟨hx, -⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hbu, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c _ => ?_
    have hsnd : ∀ p ∈ (Q.filter (fun x => cellOf r x = c)).image (abcPair r w j),
        tagMass r μ S p.2 = tagMass r μ S (Encodable.encode c) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      rw [(Finset.mem_filter.mp hx).2.symm]
      rfl
    rw [Finset.sum_congr rfl hsnd, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have : (Q.filter (fun x => cellOf r x = c)).image (abcPair r w j) =
        ((Q.filter (fun x => cellOf r x = c)).image (abcPoint r w j)).image
          (fun a => (a, Encodable.encode c)) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x hx => ?_
      simp only [Function.comp_apply, abcPair]
      rw [(Finset.mem_filter.mp hx).2]
    rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  · intro c _ c' _ hcc
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hp'
    have h2 := congrArg Prod.snd hxy
    simp only [abcPair] at h2
    have := Encodable.encode_injective h2
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at this
    exact hcc this.symm

end density

end Submission.Obl.br3_rw_local_strip_abc_exclusion
