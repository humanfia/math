import Submission.Lib.PolyhedralPairs

-- Adapted from the mesh in o022, branch split/s012, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/MeshCells.lean.
-- The arrangement here is a single finite family of affine forms, specified directly.

open LeanEval.KnotTheory Set
noncomputable section
namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.CellTriangulation

/-- A finite arrangement containing both signs of each defining affine form. -/
structure Arrangement where
  forms : Finset (R3 →ᵃ[ℝ] ℝ)
  neg_mem : ∀ {φ}, φ ∈ forms → -φ ∈ forms

variable (T : Arrangement)

/-- Halfspace comparisons retained at a point of the closed cell. -/
def Dc (x : R3) : Set R3 := {y | ∀ φ ∈ T.forms, 0 ≤ φ x → 0 ≤ φ y}

/-- The relative open cell with the same signs as its basepoint. -/
def Cc (x : R3) : Set R3 := {y | ∀ φ ∈ T.forms, (0 ≤ φ y ↔ 0 ≤ φ x)}

def key (x : R3) : Finset (R3 →ᵃ[ℝ] ℝ) := T.forms.filter (fun φ => 0 ≤ φ x)

def rep (x : R3) : R3 := Classical.epsilon (fun y => key T y = key T x)

def B : Set R3 := range (rep T)

variable {T}

theorem self_mem_Dc (x : R3) : x ∈ Dc T x := fun _ _ h => h

theorem self_mem_Cc (x : R3) : x ∈ Cc T x := fun _ _ => Iff.rfl

theorem Cc_subset_Dc (x : R3) : Cc T x ⊆ Dc T x := fun _ hy φ hφ => (hy φ hφ).mpr

theorem Dc_subset_of_mem_Dc {x p : R3} (hp : p ∈ Dc T x) : Dc T p ⊆ Dc T x :=
  fun _ hy φ hφ hx => hy φ hφ (hp φ hφ hx)

theorem neg_apply_nonneg {φ : R3 →ᵃ[ℝ] ℝ} {x : R3} : 0 ≤ (-φ) x ↔ φ x ≤ 0 := neg_nonneg

theorem neg_mem_Arr {φ : R3 →ᵃ[ℝ] ℝ} (h : φ ∈ T.forms) : -φ ∈ T.forms := T.neg_mem h

theorem key_eq_iff {x y : R3} : key T y = key T x ↔ y ∈ Cc T x := by
  classical
  constructor
  · intro h φ hφ
    have hh : φ ∈ key T y ↔ φ ∈ key T x := h ▸ Iff.rfl
    simpa [key, hφ] using hh
  · intro h
    ext φ
    simp only [key, Finset.mem_filter]
    exact and_congr_right (h φ)

theorem rep_key (x : R3) : key T (rep T x) = key T x :=
  Classical.epsilon_spec (p := fun y => key T y = key T x) ⟨x, rfl⟩

theorem rep_mem_Cc (x : R3) : rep T x ∈ Cc T x := key_eq_iff.mp (rep_key x)

theorem rep_mem_B (x : R3) : rep T x ∈ B T := mem_range_self x

theorem Dc_eq_of_mem_Cc {x y : R3} (h : y ∈ Cc T x) : Dc T y = Dc T x := by
  ext z
  exact forall_congr' fun φ => forall_congr' fun hφ => imp_congr_left (h φ hφ)

theorem eq_of_mem_Cc_of_mem_Cc {x y z : R3} (hx : x ∈ B T) (hy : y ∈ B T)
    (hzx : z ∈ Cc T x) (hzy : z ∈ Cc T y) : x = y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hk : key T u = key T v :=
    (rep_key u).symm.trans ((key_eq_iff.mpr hzx).symm.trans ((key_eq_iff.mpr hzy).trans (rep_key v)))
  simp only [rep, hk]

theorem finite_B : (B T).Finite := by
  classical
  let chooseRep := fun k : Finset (R3 →ᵃ[ℝ] ℝ) => Classical.epsilon (fun y => key T y = k)
  apply (T.forms.powerset.finite_toSet.image chooseRep).subset
  rintro p ⟨x, rfl⟩
  exact ⟨key T x, Finset.mem_powerset.mpr (Finset.filter_subset ..), rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.affine_combo, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Cells.lean:277-282, lib 73afa41051ce.
/-- Evaluation of an affine functional on a convex combination of two points. -/
theorem affine_combo (φ : R3 →ᵃ[ℝ] ℝ) (m z : R3) (a : ℝ) :
    φ (a • m + (1 - a) • z) = a * φ m + (1 - a) * φ z := by
  have h := Convex.combo_affine_apply (f := φ) (x := m) (y := z) (a := a) (b := 1 - a)
    (by ring)
  simpa [smul_eq_mul] using h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.affine_ray, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Cells.lean:284-294, lib 73afa41051ce.
/-- Evaluation of an affine functional along a ray. -/
theorem affine_ray (φ : R3 →ᵃ[ℝ] ℝ) (b z : R3) (μ : ℝ) :
    φ (b + μ • (z - b)) = φ b + μ * (φ z - φ b) := by
  have h : b + μ • (z - b) = (1 - μ) • b + μ • z := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have h2 := Convex.combo_affine_apply (f := φ) (x := b) (y := z) (a := 1 - μ) (b := μ)
    (by ring)
  rw [h, h2]
  simp only [smul_eq_mul]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.combo_mem_Cc, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Cells.lean:296-314, lib 73afa41051ce.
/-- A point of the open cell, combined with positive weight with a point of the closed cell,
stays in the open cell. -/
theorem combo_mem_Cc {x m z : R3} (hm : m ∈ Cc T x) (hz : z ∈ Dc T x) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) : a • m + (1 - a) • z ∈ Cc T x := by
  intro φ hφ
  rw [affine_combo]
  by_cases hφx : 0 ≤ φ x
  · simp only [hφx, iff_true]
    have h1 : 0 ≤ φ m := (hm φ hφ).2 hφx
    have h2 : 0 ≤ φ z := hz φ hφ hφx
    have h3 : 0 ≤ 1 - a := by linarith
    positivity
  · simp only [hφx, iff_false, not_le]
    have h1 : φ m < 0 := not_le.1 (fun h => hφx ((hm φ hφ).1 h))
    have h2 : φ z ≤ 0 := by
      have := hz (-φ) (neg_mem_Arr hφ) (neg_apply_nonneg.2 (le_of_lt (not_le.1 hφx)))
      exact neg_apply_nonneg.1 this
    have h3 : 0 ≤ 1 - a := by linarith
    nlinarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.Dc_convex, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Cells.lean:316-322, lib 73afa41051ce.
theorem Dc_convex (x : R3) : Convex ℝ (Dc T x) := by
  intro y hy z hz a b ha hb hab φ hφ hφx
  rw [Convex.combo_affine_apply hab]
  simp only [smul_eq_mul]
  have h1 := hy φ hφ hφx
  have h2 := hz φ hφ hφx
  positivity

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.exit_point, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Cells.lean:324-393, lib 73afa41051ce.
/-- The ray from a point `b` of an open cell through another point `z` of it leaves the closed
cell at a point outside the open cell. -/
theorem exit_point {x b z : R3} (hbdd : Bornology.IsBounded (Dc T x)) (hb : b ∈ Cc T x)
    (hz : z ∈ Cc T x) (hne : z ≠ b) :
    ∃ μ : ℝ, 1 ≤ μ ∧ b + μ • (z - b) ∈ Dc T x ∧ b + μ • (z - b) ∉ Cc T x := by
  classical
  set F : Set (R3 →ᵃ[ℝ] ℝ) := {φ | φ ∈ T.forms ∧ 0 ≤ φ x ∧ φ z < φ b} with hF
  have hFfin : F.Finite := T.forms.finite_toSet.subset (fun φ hφ => hφ.1)
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hray : ∀ μ : ℝ, 0 ≤ μ → b + μ • (z - b) ∈ Dc T x := by
      intro μ hμ φ hφ hφx
      have hnot : ¬ φ z < φ b := by
        intro hlt
        have : φ ∈ F := ⟨hφ, hφx, hlt⟩
        rw [hempty] at this
        exact this
      rw [affine_ray]
      have h1 : 0 ≤ φ b := (hb φ hφ).2 hφx
      have h2 : 0 ≤ φ z - φ b := by linarith [not_lt.1 hnot]
      positivity
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall b).1 hbdd
    have hzb : 0 < ‖z - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set μ : ℝ := (|R| + 1) / ‖z - b‖ with hμ
    have hμ0 : 0 ≤ μ := by positivity
    have hmem := hR (hray μ hμ0)
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have : ‖b + μ • (z - b) - b‖ = |R| + 1 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ0, hμ]
      field_simp
    rw [this] at hmem
    linarith [le_abs_self R]
  obtain ⟨φ₀, hφ₀F, hmin⟩ := hFfin.toFinset.exists_min_image
    (fun φ => φ b / (φ b - φ z)) (by simpa using hFne)
  rw [Set.Finite.mem_toFinset] at hφ₀F
  obtain ⟨hφ₀A, hφ₀x, hφ₀lt⟩ := hφ₀F
  have hφ₀b : 0 ≤ φ₀ b := (hb φ₀ hφ₀A).2 hφ₀x
  have hφ₀z : 0 ≤ φ₀ z := (hz φ₀ hφ₀A).2 hφ₀x
  have hden : 0 < φ₀ b - φ₀ z := by linarith
  set μ : ℝ := φ₀ b / (φ₀ b - φ₀ z) with hμ
  have hμ1 : 1 ≤ μ := by
    rw [hμ, le_div_iff₀ hden]
    linarith
  refine ⟨μ, hμ1, ?_, ?_⟩
  · intro φ hφ hφx
    rw [affine_ray]
    have h1 : 0 ≤ φ b := (hb φ hφ).2 hφx
    by_cases hlt : φ z < φ b
    · have hle : μ ≤ φ b / (φ b - φ z) :=
        hmin φ (by rw [Set.Finite.mem_toFinset]; exact ⟨hφ, hφx, hlt⟩)
      have hd : 0 < φ b - φ z := by linarith
      have : μ * (φ b - φ z) ≤ φ b := by
        rwa [le_div_iff₀ hd] at hle
      nlinarith
    · have h2 : 0 ≤ φ z - φ b := by linarith [not_lt.1 hlt]
      have h3 : 0 ≤ μ := by linarith
      positivity
  · intro hmem
    have hval : φ₀ (b + μ • (z - b)) = 0 := by
      rw [affine_ray, hμ]
      field_simp
      ring
    have h1 := (hmem (-φ₀) (neg_mem_Arr hφ₀A)).1 (by simp [hval])
    have h2 := (hb (-φ₀) (neg_mem_Arr hφ₀A)).2 h1
    rw [neg_apply_nonneg] at h2
    linarith

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.CellTriangulation
