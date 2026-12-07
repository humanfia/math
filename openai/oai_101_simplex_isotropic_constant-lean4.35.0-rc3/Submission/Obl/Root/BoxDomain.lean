import Submission.Obl.Root.BoxHomotopy

/-! Geometry of the continuation cylinder and quantitative smooth approximation. -/

open Set MeasureTheory Metric
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.BoxHomotopy

variable {n : ℕ}

def cube (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  Icc (fun _ => -r) (fun _ => r)

def cylinderLower (n : ℕ) (r : ℝ) : Fin (n+1) → ℝ := Fin.cons 0 (fun _ => -r)
def cylinderUpper (n : ℕ) (r : ℝ) : Fin (n+1) → ℝ := Fin.cons 1 (fun _ => r)
def cylinder (n : ℕ) (r : ℝ) : Set (Fin (n+1) → ℝ) :=
  Icc (cylinderLower n r) (cylinderUpper n r)

theorem mem_cube_iff {r : ℝ} (hr : 0 ≤ r) {x : Fin n → ℝ} :
    x ∈ cube n r ↔ ‖x‖ ≤ r := by
  constructor
  · intro hx
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  · intro hx
    have h := (pi_norm_le_iff_of_nonneg hr).mp hx
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

theorem cylinderLower_le_upper {r : ℝ} (hr : 0 ≤ r) :
    cylinderLower n r ≤ cylinderUpper n r :=
  Fin.cons_le_cons.mpr ⟨zero_le_one, fun _ => neg_le_self hr⟩

theorem mem_cylinder_iff {r : ℝ} {z : Fin (n+1) → ℝ} :
    z ∈ cylinder n r ↔ z 0 ∈ Icc (0 : ℝ) 1 ∧ Fin.tail z ∈ cube n r := by
  constructor
  · intro hz
    exact ⟨⟨hz.1 0, hz.2 0⟩, ⟨fun i => hz.1 i.succ, fun i => hz.2 i.succ⟩⟩
  · rintro ⟨ht, hx⟩
    constructor
    · intro i
      exact Fin.cases ht.1 (fun j => hx.1 j) i
    · intro i
      exact Fin.cases ht.2 (fun j => hx.2 j) i

theorem cons_mem_cylinder {r t : ℝ} {x : Fin n → ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ cube n r) :
    Fin.cons (α := fun _ : Fin (n+1) => ℝ) t x ∈ cylinder n r := by
  exact mem_cylinder_iff.mpr ⟨ht, hx⟩

theorem face_mem_cylinder {r : ℝ} {i : Fin (n+1)} {c : ℝ} {x : Fin n → ℝ}
    (hc : c ∈ Icc (cylinderLower n r i) (cylinderUpper n r i))
    (hx : x ∈ Icc ((cylinderLower n r) ∘ i.succAbove)
      ((cylinderUpper n r) ∘ i.succAbove)) : i.insertNth (α := fun _ : Fin (n+1) => ℝ) c x ∈ cylinder n r :=
  ⟨Fin.le_insertNth_iff.mpr ⟨hc.1, hx.1⟩,
    Fin.insertNth_le_iff.mpr ⟨hc.2, hx.2⟩⟩

theorem side_face_tail_norm {r : ℝ} (hr : 0 ≤ r) {i : Fin (n+1)} (hi : i ≠ 0)
    {c : ℝ} {x : Fin n → ℝ}
    (hc : c ∈ Icc (cylinderLower n r i) (cylinderUpper n r i)) (hcr : |c| = r)
    (hx : x ∈ Icc ((cylinderLower n r) ∘ i.succAbove)
      ((cylinderUpper n r) ∘ i.succAbove)) : ‖Fin.tail (i.insertNth (α := fun _ : Fin (n+1) => ℝ) c x)‖ = r := by
  apply le_antisymm
  · exact (mem_cube_iff hr).mp ((mem_cylinder_iff.mp (face_mem_cylinder hc hx)).2)
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have h := norm_le_pi_norm (Fin.tail (j.succ.insertNth (α := fun _ : Fin (n+1) => ℝ) c x)) j
    simpa only [Fin.tail_def, Fin.insertNth_apply_same, Real.norm_eq_abs, hcr] using h

/-- A continuous map has a smooth approximation uniformly close on any compact set. -/
theorem exists_smooth_approx_on_compact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : Continuous f) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  have hu : UniformContinuousOn f (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  obtain ⟨g, hgc, hg⟩ := hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min zero_lt_one hδ)
  refine ⟨g, hgc, fun x hx => ?_⟩
  rw [← dist_eq_norm]
  apply (hg x (ε/2) ?_).trans_lt (half_lt_self hε)
  intro y hy
  have hy' : dist y x < 1 ∧ dist y x < δ := by
    simpa only [mem_ball, lt_min_iff] using hy
  exact (hclose y (mem_cthickening_of_dist_le y x 1 K hx hy'.1.le)
    x (self_subset_cthickening K hx) hy'.2).le

end Submission.Obl.Root.BoxHomotopy
