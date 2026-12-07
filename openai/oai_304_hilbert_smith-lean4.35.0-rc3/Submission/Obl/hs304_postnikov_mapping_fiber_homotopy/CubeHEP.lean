import Mathlib

/-!
Original work from o029, session x0165, commits 8e0acde and dc89936.
The allowed pinned-source adaptation in BasepointPath retains its own attribution.

# A cube-cylinder retraction

Radial projection away from the point at height two retracts a cube cylinder
onto its bottom and vertical sides. This supplies homotopy extension with
arbitrary target spaces, without the disk-name conflicts of lean-pool.
-/

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

open scoped Topology unitInterval

namespace CubeHEP

noncomputable section

abbrev Cube (n : ℕ) := Fin n → unitInterval

/-- The maximum absolute centered cube coordinate. -/
def radius (n : ℕ) (u : Cube (n + 1)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |2 * (u i : ℝ) - 1|)

theorem le_radius (n : ℕ) (u : Cube (n + 1)) (i : Fin (n + 1)) :
    |2 * (u i : ℝ) - 1| ≤ radius n u := by
  unfold radius
  exact Finset.le_sup' (fun j => |2 * (u j : ℝ) - 1|) (Finset.mem_univ i)

theorem radius_nonneg (n : ℕ) (u : Cube (n + 1)) : 0 ≤ radius n u :=
  (abs_nonneg _).trans (le_radius n u 0)

theorem radius_le_one (n : ℕ) (u : Cube (n + 1)) : radius n u ≤ 1 := by
  apply Finset.sup'_le
  intro i hi
  rw [abs_le]
  constructor <;> linarith [(u i).property.1, (u i).property.2]

theorem radius_attained (n : ℕ) (u : Cube (n + 1)) :
    ∃ i : Fin (n + 1), |2 * (u i : ℝ) - 1| = radius n u := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => |2 * (u i : ℝ) - 1|)
  exact ⟨i, he.symm⟩

@[fun_prop] theorem continuous_radius (n : ℕ) : Continuous (radius n) := by
  apply Continuous.finset_sup'_apply
  intro i hi
  fun_prop

theorem radius_of_boundary (n : ℕ) (u : Cube (n + 1))
    (hu : u ∈ _root_.Cube.boundary (Fin (n + 1))) : radius n u = 1 := by
  apply le_antisymm (radius_le_one n u)
  obtain ⟨i, hi | hi⟩ := hu
  · have h := le_radius n u i
    rw [hi] at h
    norm_num at h
    exact h
  · have h := le_radius n u i
    rw [hi] at h
    norm_num at h
    exact h

/-- The scale factor for radial retraction from height two. -/
def denominator (n : ℕ) (u : unitInterval × Cube (n + 1)) : ℝ :=
  max (1 - (u.1 : ℝ) / 2) (radius n u.2)

theorem denominator_pos (n : ℕ) (u : unitInterval × Cube (n + 1)) :
    0 < denominator n u := by
  have h := le_max_left (1 - (u.1 : ℝ) / 2) (radius n u.2)
  change 0 < max (1 - (u.1 : ℝ) / 2) (radius n u.2)
  linarith [u.1.property.2]

theorem denominator_le_one (n : ℕ) (u : unitInterval × Cube (n + 1)) :
    denominator n u ≤ 1 := by
  apply max_le
  · linarith [u.1.property.1]
  · exact radius_le_one n u.2

theorem le_denominator (n : ℕ) (u : unitInterval × Cube (n + 1)) (i : Fin (n + 1)) :
    |2 * (u.2 i : ℝ) - 1| ≤ denominator n u :=
  (le_radius n u.2 i).trans (le_max_right _ _)

@[fun_prop] theorem continuous_denominator (n : ℕ) : Continuous (denominator n) := by
  unfold denominator
  fun_prop

/-- The retracted time coordinate. -/
def retractTime (n : ℕ) (u : unitInterval × Cube (n + 1)) : unitInterval :=
  ⟨((u.1 : ℝ) + 2 * denominator n u - 2) / denominator n u, by
    have hd := denominator_pos n u
    have hlo : 1 - (u.1 : ℝ) / 2 ≤ denominator n u := le_max_left _ _
    constructor
    · apply div_nonneg _ hd.le
      linarith
    · apply (div_le_one hd).mpr
      linarith [denominator_le_one n u, u.1.property.2]⟩

/-- The retracted spatial coordinates. -/
def retractCube (n : ℕ) (u : unitInterval × Cube (n + 1)) : Cube (n + 1) :=
  fun i => ⟨(1 + (2 * (u.2 i : ℝ) - 1) / denominator n u) / 2, by
    have hd := denominator_pos n u
    have habs := (abs_le.mp (le_denominator n u i))
    have hlo : -(1 : ℝ) ≤ (2 * (u.2 i : ℝ) - 1) / denominator n u :=
      (le_div_iff₀ hd).mpr (by linarith [habs.1])
    have hhi : (2 * (u.2 i : ℝ) - 1) / denominator n u ≤ 1 :=
      (div_le_iff₀ hd).mpr (by linarith [habs.2])
    constructor <;> linarith⟩

@[fun_prop] theorem continuous_retractTime (n : ℕ) : Continuous (retractTime n) := by
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).add
    (continuous_const.mul (continuous_denominator n)) |>.sub continuous_const).div
    (continuous_denominator n) (fun u => (denominator_pos n u).ne')

@[fun_prop] theorem continuous_retractCube (n : ℕ) : Continuous (retractCube n) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  change Continuous (fun u : unitInterval × Cube (n + 1) =>
    (1 + (2 * (u.2 i : ℝ) - 1) / denominator n u) / 2)
  exact (continuous_const.add
    ((continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_snd))).sub
      continuous_const |>.div (continuous_denominator n)
        (fun u => (denominator_pos n u).ne'))).div_const 2

/-- The bottom and the vertical sides of a cube cylinder. -/
abbrev BottomOrSide (n : ℕ) :=
  {u : unitInterval × Cube n // u.1 = 0 ∨ u.2 ∈ _root_.Cube.boundary (Fin n)}

theorem denominator_eq_one (n : ℕ) (u : BottomOrSide (n + 1)) :
    denominator n u.val = 1 := by
  rcases u.property with hu | hu
  · change max (1 - (u.val.1 : ℝ) / 2) (radius n u.val.2) = 1
    rw [hu]
    norm_num
    exact radius_le_one n u.val.2
  · unfold denominator
    rw [radius_of_boundary n u.val.2 hu]
    apply max_eq_right
    linarith [u.val.1.property.1]

theorem retractTime_fix (n : ℕ) (u : BottomOrSide (n + 1)) :
    retractTime n u.val = u.val.1 := by
  apply Subtype.ext
  change ((u.val.1 : ℝ) + 2 * denominator n u.val - 2) / denominator n u.val = u.val.1
  rw [denominator_eq_one n u]
  ring

theorem retractCube_fix (n : ℕ) (u : BottomOrSide (n + 1)) :
    retractCube n u.val = u.val.2 := by
  funext i
  apply Subtype.ext
  change (1 + (2 * (u.val.2 i : ℝ) - 1) / denominator n u.val) / 2 = u.val.2 i
  rw [denominator_eq_one n u]
  ring

theorem retract_mem (n : ℕ) (u : unitInterval × Cube (n + 1)) :
    (retractTime n u, retractCube n u) ∈
      {v : unitInterval × Cube (n + 1) | v.1 = 0 ∨ v.2 ∈ _root_.Cube.boundary (Fin (n + 1))} := by
  rcases le_total (radius n u.2) (1 - (u.1 : ℝ) / 2) with h | h
  · left
    apply Subtype.ext
    change ((u.1 : ℝ) + 2 * denominator n u - 2) / denominator n u = 0
    rw [show denominator n u = 1 - (u.1 : ℝ) / 2 from max_eq_left h]
    have hn : (u.1 : ℝ) + 2 * (1 - (u.1 : ℝ) / 2) - 2 = 0 := by ring
    rw [hn, zero_div]
  · right
    obtain ⟨i, hi⟩ := radius_attained n u.2
    have hd : denominator n u = radius n u.2 := max_eq_right h
    have hpos := denominator_pos n u
    have hab : |2 * (u.2 i : ℝ) - 1| = denominator n u := hi.trans hd.symm
    refine ⟨i, ?_⟩
    rcases le_total 0 (2 * (u.2 i : ℝ) - 1) with hp | hp
    · right
      apply Subtype.ext
      change (1 + (2 * (u.2 i : ℝ) - 1) / denominator n u) / 2 = 1
      rw [abs_of_nonneg hp] at hab
      rw [hab, div_self hpos.ne']
      norm_num
    · left
      apply Subtype.ext
      change (1 + (2 * (u.2 i : ℝ) - 1) / denominator n u) / 2 = 0
      rw [abs_of_nonpos hp] at hab
      have he : 2 * (u.2 i : ℝ) - 1 = -denominator n u := by linarith
      rw [he, neg_div, div_self hpos.ne']
      norm_num

/-- Retraction of a positive-dimensional cube cylinder onto its bottom and sides. -/
def retraction (n : ℕ) : C(unitInterval × Cube (n + 1), BottomOrSide (n + 1)) :=
  ⟨fun u => ⟨(retractTime n u, retractCube n u), retract_mem n u⟩,
    ((continuous_retractTime n).prodMk (continuous_retractCube n)).subtype_mk _⟩

@[simp] theorem retraction_fix (n : ℕ) (u : BottomOrSide (n + 1)) : retraction n u.val = u :=
  Subtype.ext (Prod.ext (retractTime_fix n u) (retractCube_fix n u))

/-- The boundary of a finite cube is closed. -/
theorem isClosed_boundary (n : ℕ) : IsClosed (_root_.Cube.boundary (Fin n)) := by
  rw [show _root_.Cube.boundary (Fin n) =
    ⋃ i : Fin n, {u : Cube n | u i = 0 ∨ u i = 1} by
      ext u
      simp only [_root_.Cube.boundary, Set.mem_ofPred_eq, Set.mem_iUnion]]
  apply isClosed_iUnion_of_finite
  intro i
  exact (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

local instance boundaryCompactSpace (n : ℕ) : CompactSpace (_root_.Cube.boundary (Fin n)) :=
  isCompact_iff_compactSpace.mp (isClosed_boundary n).isCompact

/-- The bottom and sides form a compact quotient of their two pieces. -/
def cylinderCover (n : ℕ) :
    C(Cube n ⊕ (unitInterval × (_root_.Cube.boundary (Fin n))), BottomOrSide n) :=
  ⟨Sum.elim (fun u => ⟨(0, u), Or.inl rfl⟩)
    (fun u => ⟨(u.1, u.2.val), Or.inr u.2.property⟩),
    continuous_sum_dom.mpr ⟨by fun_prop, by fun_prop⟩⟩

theorem cylinderCover_surjective (n : ℕ) : Function.Surjective (cylinderCover n) := by
  intro u
  rcases u.property with hu | hu
  · exact ⟨Sum.inl u.val.2, Subtype.ext (Prod.ext hu.symm rfl)⟩
  · exact ⟨Sum.inr (u.val.1, ⟨u.val.2, hu⟩), rfl⟩

theorem cylinderCover_isQuotientMap (n : ℕ) : Topology.IsQuotientMap (cylinderCover n) :=
  .of_surjective_continuous (cylinderCover_surjective n) (cylinderCover n).continuous

universe u
variable {X : Type u} [TopologicalSpace X]

/-- The two pieces agree on all identifications in the cylinder cover. -/
theorem pieces_compatible (n : ℕ) (f : C(Cube n, X))
    (h : C(unitInterval × (_root_.Cube.boundary (Fin n)), X))
    (h₀ : ∀ u, h (0, u) = f u.val) :
    ∀ a b, cylinderCover n a = cylinderCover n b → Sum.elim f h a = Sum.elim f h b := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg f (congrArg (fun w : BottomOrSide n => w.val.2) hab)
    | inr b =>
      have ht : (0 : unitInterval) = b.1 := congrArg (fun w : BottomOrSide n => w.val.1) hab
      have hx : a = b.2.val := congrArg (fun w : BottomOrSide n => w.val.2) hab
      change f a = h b
      exact (congrArg f hx).trans ((h₀ b.2).symm.trans
        (congrArg h (Prod.ext ht rfl)))
  | inr a =>
    cases b with
    | inl b =>
      have ht : a.1 = (0 : unitInterval) := congrArg (fun w : BottomOrSide n => w.val.1) hab
      have hx : a.2.val = b := congrArg (fun w : BottomOrSide n => w.val.2) hab
      change h a = f b
      have hp : a = (0, a.2) := Prod.ext ht rfl
      exact (congrArg h hp).trans ((h₀ a.2).trans (congrArg f hx))
    | inr b =>
      apply congrArg h
      exact Prod.ext (congrArg (fun w : BottomOrSide n => w.val.1) hab)
        (Subtype.ext (congrArg (fun w : BottomOrSide n => w.val.2) hab))

/-- Glue an initial map to a homotopy on the boundary of a cube. -/
def glue (n : ℕ) (f : C(Cube n, X))
    (h : C(unitInterval × (_root_.Cube.boundary (Fin n)), X))
    (h₀ : ∀ u, h (0, u) = f u.val) : C(BottomOrSide n, X) :=
  (cylinderCover_isQuotientMap n).lift
    ⟨Sum.elim f h, f.continuous.sumElim h.continuous⟩ (pieces_compatible n f h h₀)

theorem glue_bottom (n : ℕ) (f : C(Cube n, X))
    (h : C(unitInterval × (_root_.Cube.boundary (Fin n)), X))
    (h₀ : ∀ u, h (0, u) = f u.val) (u : Cube n) :
    glue n f h h₀ ⟨(0, u), Or.inl rfl⟩ = f u := by
  unfold glue
  exact ContinuousMap.congr_fun
    ((cylinderCover_isQuotientMap n).lift_comp
      (⟨Sum.elim f h, f.continuous.sumElim h.continuous⟩ :
        C(Cube n ⊕ (unitInterval × (_root_.Cube.boundary (Fin n))), X))
      (pieces_compatible n f h h₀)) (Sum.inl u)

theorem glue_side (n : ℕ) (f : C(Cube n, X))
    (h : C(unitInterval × (_root_.Cube.boundary (Fin n)), X))
    (h₀ : ∀ u, h (0, u) = f u.val) (t : unitInterval)
    (u : _root_.Cube.boundary (Fin n)) :
    glue n f h h₀ ⟨(t, u.val), Or.inr u.property⟩ = h (t, u) := by
  unfold glue
  exact ContinuousMap.congr_fun
    ((cylinderCover_isQuotientMap n).lift_comp
      (⟨Sum.elim f h, f.continuous.sumElim h.continuous⟩ :
        C(Cube n ⊕ (unitInterval × (_root_.Cube.boundary (Fin n))), X))
      (pieces_compatible n f h h₀)) (Sum.inr (t, u))

/-- The retraction also includes the zero-dimensional cube. -/
def cylinderRetraction : (n : ℕ) → C(unitInterval × Cube n, BottomOrSide n)
  | 0 => ⟨fun u => ⟨(0, u.2), Or.inl rfl⟩, by fun_prop⟩
  | n + 1 => retraction n

theorem cylinderRetraction_fix (n : ℕ) (u : BottomOrSide n) : cylinderRetraction n u.val = u := by
  cases n with
  | zero =>
    have ht : u.val.1 = 0 := u.property.resolve_right (by rintro ⟨i, hi⟩; exact Fin.elim0 i)
    exact Subtype.ext (Prod.ext ht.symm rfl)
  | succ n => exact retraction_fix n u

/-- Extend a boundary homotopy with a prescribed initial cube map. -/
def extension (n : ℕ) (f : C(Cube n, X))
    (h : C(unitInterval × (_root_.Cube.boundary (Fin n)), X))
    (h₀ : ∀ u, h (0, u) = f u.val) : C(unitInterval × Cube n, X) :=
  (glue n f h h₀).comp (cylinderRetraction n)

@[simp] theorem extension_initial (n : ℕ) (f : C(Cube n, X))
    (h : C(unitInterval × (_root_.Cube.boundary (Fin n)), X))
    (h₀ : ∀ u, h (0, u) = f u.val) (u : Cube n) : extension n f h h₀ (0, u) = f u :=
  (congrArg (glue n f h h₀) (cylinderRetraction_fix n ⟨(0, u), Or.inl rfl⟩)).trans
    (glue_bottom n f h h₀ u)

@[simp] theorem extension_boundary (n : ℕ) (f : C(Cube n, X))
    (h : C(unitInterval × (_root_.Cube.boundary (Fin n)), X))
    (h₀ : ∀ u, h (0, u) = f u.val) (t : unitInterval)
    (u : _root_.Cube.boundary (Fin n)) : extension n f h h₀ (t, u.val) = h (t, u) :=
  (congrArg (glue n f h h₀)
    (cylinderRetraction_fix n ⟨(t, u.val), Or.inr u.property⟩)).trans
      (glue_side n f h h₀ t u)

end

end CubeHEP

end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
