import Mathlib
import Submission.Obl.hs304_integral_em_odd_existence.Cells.Attach
import Submission.Obl.hs304_integral_em_odd_existence.Cells.LipschitzApprox

/-!
# Pushing low-dimensional maps off attached cells

Let `Attach φ` be `X` with `(k+1)`-balls attached. A map `g : P → Attach φ` from a compact
metric space of Hausdorff dimension `< k + 1` is homotopic, relative to any set that `g` maps
into `X`, to a map into `X`.

Proof: inside each cell we replace the cell coordinates of `g` (near the centre) by a Lipschitz
approximation, translated so that it misses the centre; a radial bump function interpolates
with `g` near the boundary of the cell. The new map misses a small ball around the centre of
every cell, so the radial deformation of each punctured cell onto its boundary sphere pushes
it into `X`.
-/

namespace Submission.Obl.hs304_integral_em_odd_existence

open scoped unitInterval Topology
open Submission.Lib.HS304LocalInterfaces

noncomputable section

/-- The ambient Euclidean space of `Ball k`. -/
abbrev Eu (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

theorem norm_ball_le {k : ℕ} (b : Ball k) : ‖(b : Eu k)‖ ≤ 1 := by
  have := b.2
  rwa [Metric.mem_closedBall, dist_zero_right] at this

theorem one_le_max_norm {k : ℕ} (v : Eu k) : (1 : ℝ) ≤ max 1 ‖v‖ := le_max_left _ _

/-- The radial retraction onto the closed unit ball. -/
def ballProj (k : ℕ) : C(Eu k, Ball k) :=
  ⟨fun v => ⟨(max 1 ‖v‖)⁻¹ • v, by
      have h1 : (0 : ℝ) < max 1 ‖v‖ := lt_of_lt_of_le one_pos (one_le_max_norm v)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos h1, inv_mul_le_iff₀ h1, mul_one]
      exact le_max_right _ _⟩,
    by
      apply Continuous.subtype_mk
      exact (Continuous.inv₀ (continuous_const.max continuous_norm)
        (fun v => (lt_of_lt_of_le one_pos (one_le_max_norm v)).ne')).smul continuous_id⟩

theorem ballProj_of_norm_le {k : ℕ} {v : Eu k} (hv : ‖v‖ ≤ 1) :
    ((ballProj k v : Ball k) : Eu k) = v := by
  simp [ballProj, max_eq_left hv]

theorem ballProj_coe {k : ℕ} (b : Ball k) : ballProj k (b : Eu k) = b :=
  Subtype.ext (ballProj_of_norm_le (norm_ball_le b))

namespace Attach

attribute [local simp] sphereToBall_coe sphereToBall_ballToSphere norm_sphereToBall desc_ι desc_cell
  descI_ι descI_cell

variable {X : Type*} [TopologicalSpace X] {A : Type*} {k : ℕ} (φ : A → C(Sphere k, X))

/-! ### Radius and coordinate functions -/

/-- Radius of a point in its cell (`1` on `X`). -/
def rad : C(Attach φ, ℝ) :=
  desc φ (ContinuousMap.const X 1) (fun _ => ⟨fun b => ‖(b : Eu k)‖, by fun_prop⟩)
    (fun a z => by simp)

theorem rad_ι (x : X) : rad φ (ι φ x) = 1 := rfl

theorem rad_cell (a : A) (b : Ball k) : rad φ (cell φ a b) = ‖(b : Eu k)‖ := rfl

attribute [local simp] rad_ι rad_cell

open Classical in
/-- Radius in the `a`-th cell, `1` outside it. -/
def cellRad (a : A) : C(Attach φ, ℝ) :=
  desc φ (ContinuousMap.const X 1)
    (fun a' => if a' = a then ⟨fun b => ‖(b : Eu k)‖, by fun_prop⟩ else ContinuousMap.const _ 1)
    (fun a' z => by split_ifs <;> simp)

theorem cellRad_ι (a : A) (x : X) : cellRad φ a (ι φ x) = 1 := rfl

attribute [local simp] cellRad_ι

theorem cellRad_cell_self (a : A) (b : Ball k) : cellRad φ a (cell φ a b) = ‖(b : Eu k)‖ := by
  simp [cellRad]

theorem cellRad_cell_of_ne {a a' : A} (h : a' ≠ a) (b : Ball k) :
    cellRad φ a (cell φ a' b) = 1 := by
  simp [cellRad, h]

theorem eq_cell_of_cellRad_lt_one {a : A} {q : Attach φ} (hq : cellRad φ a q < 1) :
    ∃ b : Ball k, ‖(b : Eu k)‖ < 1 ∧ q = cell φ a b := by
  rcases point_cases φ q with ⟨x, rfl⟩ | ⟨a', b, hb, rfl⟩
  · simp at hq
  · by_cases h : a' = a
    · subst h; exact ⟨b, hb, rfl⟩
    · rw [cellRad_cell_of_ne φ h] at hq; exact absurd hq (lt_irrefl 1)

theorem rad_eq_cellRad {a : A} {q : Attach φ} (hq : cellRad φ a q < 1) :
    rad φ q = cellRad φ a q := by
  obtain ⟨b, -, rfl⟩ := eq_cell_of_cellRad_lt_one φ hq
  rw [rad_cell, cellRad_cell_self]

theorem eq_of_cellRad_lt_one {a a' : A} {q : Attach φ} (h : cellRad φ a q < 1)
    (h' : cellRad φ a' q < 1) : a = a' := by
  obtain ⟨b, hb, rfl⟩ := eq_cell_of_cellRad_lt_one φ h
  by_contra hne
  rw [cellRad_cell_of_ne φ hne] at h'
  exact lt_irrefl 1 h'

theorem cellRad_eq_of_rad_ge {q : Attach φ} {r : ℝ} (hr : r ≤ 1) (hq : r ≤ rad φ q) (a : A) :
    r ≤ cellRad φ a q := by
  by_cases h : cellRad φ a q < 1
  · rw [← rad_eq_cellRad φ h]; exact hq
  · push Not at h; linarith

/-- `1` on the ball of radius `7/8`, `0` on the unit sphere. -/
def coordCutoff (r : ℝ) : ℝ := min 1 (8 * (1 - r))

theorem continuous_coordCutoff : Continuous coordCutoff := by
  unfold coordCutoff; fun_prop

open Classical in
/-- Coordinates in the `a`-th cell, cut off near the boundary sphere; `0` outside the cell. -/
def cellCoord (a : A) : C(Attach φ, Eu k) :=
  desc φ 0
    (fun a' => if a' = a then
        ⟨fun b => coordCutoff ‖(b : Eu k)‖ • (b : Eu k),
          (continuous_coordCutoff.comp (by fun_prop)).smul (by fun_prop)⟩
      else 0)
    (fun a' z => by split_ifs <;> simp [coordCutoff])

theorem cellCoord_cell_self (a : A) (b : Ball k) (hb : ‖(b : Eu k)‖ ≤ 7 / 8) :
    cellCoord φ a (cell φ a b) = b := by
  have : coordCutoff ‖(b : Eu k)‖ = 1 := by
    unfold coordCutoff; apply min_eq_left; linarith
  simp [cellCoord, this]

/-- Inversion of the cell coordinates near the centre of a cell. -/
theorem cell_cellCoord {a : A} {q : Attach φ} (hq : cellRad φ a q ≤ 7 / 8) :
    cell φ a (ballProj k (cellCoord φ a q)) = q ∧ ‖cellCoord φ a q‖ = cellRad φ a q := by
  obtain ⟨b, hb, rfl⟩ := eq_cell_of_cellRad_lt_one φ (lt_of_le_of_lt hq (by norm_num))
  rw [cellRad_cell_self] at hq
  rw [cellCoord_cell_self φ a b hq, ballProj_coe, cellRad_cell_self]
  exact ⟨rfl, rfl⟩

/-! ### The radial deformation -/

/-- Radial expansion of the ball away from a small ball of radius `δ` around the centre. -/
def radialScale {δ : ℝ} (hδ : 0 < δ) : C(I × Ball k, Ball k) :=
  (ballProj k).comp ⟨fun p => (1 - (p.1 : ℝ) + (p.1 : ℝ) / max ‖(p.2 : Eu k)‖ δ) • (p.2 : Eu k),
    by
      have hden : ∀ p : I × Ball k, max ‖(p.2 : Eu k)‖ δ ≠ 0 := fun p =>
        (lt_of_lt_of_le hδ (le_max_right _ _)).ne'
      have h1 : Continuous fun p : I × Ball k => ((p.1 : I) : ℝ) := by fun_prop
      have h2 : Continuous fun p : I × Ball k => max ‖((p.2 : Ball k) : Eu k)‖ δ := by fun_prop
      exact ((continuous_const.sub h1).add (h1.div h2 hden)).smul (by fun_prop)⟩

theorem radialScale_apply {δ : ℝ} (hδ : 0 < δ) (t : I) (b : Ball k) :
    ((radialScale hδ (t, b) : Ball k) : Eu k) =
      ((ballProj k ((1 - (t : ℝ) + (t : ℝ) / max ‖(b : Eu k)‖ δ) • (b : Eu k)) : Ball k) : Eu k) :=
  rfl

theorem radialScale_zero {δ : ℝ} (hδ : 0 < δ) (b : Ball k) : radialScale hδ (0, b) = b := by
  apply Subtype.ext
  rw [radialScale_apply]
  simp only [Set.Icc.coe_zero, sub_zero, zero_div, add_zero, one_smul]
  exact ballProj_of_norm_le (norm_ball_le b)

theorem radialScale_of_norm_eq_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : I) (b : Ball k)
    (hb : ‖(b : Eu k)‖ = 1) : radialScale hδ (t, b) = b := by
  apply Subtype.ext
  rw [radialScale_apply, hb, max_eq_left hδ1, div_one, sub_add_cancel, one_smul]
  exact ballProj_of_norm_le (norm_ball_le b)

theorem norm_radialScale_one {δ : ℝ} (hδ : 0 < δ) (b : Ball k) (hb : δ ≤ ‖(b : Eu k)‖) :
    ‖((radialScale hδ (1, b) : Ball k) : Eu k)‖ = 1 := by
  have hpos : 0 < ‖(b : Eu k)‖ := lt_of_lt_of_le hδ hb
  have hv : ‖(1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) / max ‖(b : Eu k)‖ δ) • (b : Eu k)‖ = 1 := by
    rw [max_eq_left hb]
    simp only [Set.Icc.coe_one, sub_self, zero_add, norm_smul, norm_div, norm_one,
      Real.norm_eq_abs, abs_of_pos hpos]
    field_simp
  rw [radialScale_apply, ballProj_of_norm_le hv.le, hv]

/-- The radial deformation of `Attach φ`, expanding each cell away from a ball of radius `δ a`
around its centre. -/
def radialDeformation (δ : A → ℝ) (hδ : ∀ a, 0 < δ a) (hδ1 : ∀ a, δ a ≤ 1) :
    C(I × Attach φ, Attach φ) :=
  descI φ ((ι φ).comp ContinuousMap.snd) (fun a => (cell φ a).comp (radialScale (hδ a)))
    (fun a t z => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.snd_apply]
      rw [radialScale_of_norm_eq_one (hδ a) (hδ1 a) t _ (norm_sphereToBall k z), cell_sphere])

theorem radialDeformation_ι (δ : A → ℝ) (hδ : ∀ a, 0 < δ a) (hδ1 : ∀ a, δ a ≤ 1)
    (t : I) (x : X) : radialDeformation φ δ hδ hδ1 (t, ι φ x) = ι φ x := rfl

theorem radialDeformation_cell (δ : A → ℝ) (hδ : ∀ a, 0 < δ a) (hδ1 : ∀ a, δ a ≤ 1)
    (t : I) (a : A) (b : Ball k) :
    radialDeformation φ δ hδ hδ1 (t, cell φ a b) = cell φ a (radialScale (hδ a) (t, b)) := rfl

theorem radialDeformation_zero (δ : A → ℝ) (hδ : ∀ a, 0 < δ a) (hδ1 : ∀ a, δ a ≤ 1)
    (q : Attach φ) : radialDeformation φ δ hδ hδ1 (0, q) = q := by
  rcases point_cases φ q with ⟨x, rfl⟩ | ⟨a, b, -, rfl⟩
  · rfl
  · rw [radialDeformation_cell, radialScale_zero]

theorem radialDeformation_one_mem (δ : A → ℝ) (hδ : ∀ a, 0 < δ a) (hδ1 : ∀ a, δ a ≤ 1)
    (q : Attach φ)
    (hq : ∀ a (b : Ball k), ‖(b : Eu k)‖ < 1 → q = cell φ a b → δ a ≤ ‖(b : Eu k)‖) :
    radialDeformation φ δ hδ hδ1 (1, q) ∈ Set.range (ι φ) := by
  rcases point_cases φ q with ⟨x, rfl⟩ | ⟨a, b, hb, rfl⟩
  · exact ⟨x, rfl⟩
  · rw [radialDeformation_cell,
      cell_of_norm_eq_one φ a _ (norm_radialScale_one (hδ a) b (hq a b hb rfl))]
    exact ⟨_, rfl⟩

/-! ### The push-off -/

/-- `1` for `r ≤ 1/2`, `0` for `r ≥ 5/8`. -/
def bump (r : ℝ) : ℝ := max 0 (min 1 (5 - 8 * r))

theorem continuous_bump : Continuous bump := by unfold bump; fun_prop

theorem bump_nonneg (r : ℝ) : 0 ≤ bump r := le_max_left _ _

theorem bump_le_one (r : ℝ) : bump r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem bump_eq_one {r : ℝ} (hr : r ≤ 1 / 2) : bump r = 1 := by
  unfold bump
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem bump_eq_zero {r : ℝ} (hr : 5 / 8 ≤ r) : bump r = 0 := by
  unfold bump
  apply max_eq_left
  exact le_trans (min_le_right _ _) (by linarith)

theorem lt_of_bump_pos {r : ℝ} (h : 0 < bump r) : r < 5 / 8 := by
  by_contra h'
  push Not at h'
  rw [bump_eq_zero h'] at h
  exact lt_irrefl 0 h

section PushOff

variable {P : Type*} [MetricSpace P] [CompactSpace P] (g : C(P, Attach φ))

/-- Approximation data for the push-off inside the `a`-th cell: a Lipschitz approximation `ψ`
of the cell coordinates of `g`, and a point `pt` near the centre at distance `≥ δ` from the
range of `ψ`. -/
structure CellApprox (a : A) where
  /-- the Lipschitz approximation -/
  ψ : P → Eu k
  /-- its Lipschitz constant -/
  K : NNReal
  lip : LipschitzWith K ψ
  close : ∀ p, dist (ψ p) (cellCoord φ a (g p)) < 1 / 8
  /-- a point near the centre missed by `ψ` -/
  pt : Eu k
  pt_norm : ‖pt‖ < 1 / 8
  /-- how far `ψ` stays from `pt` -/
  gap : ℝ
  gap_pos : 0 < gap
  gap_le : gap ≤ 1 / 4
  far : ∀ p, gap ≤ dist (ψ p) pt

theorem nonempty_cellApprox (hP : dimH (Set.univ : Set P) < (k + 1 : ℕ)) (a : A) :
    Nonempty (CellApprox φ g a) := by
  obtain ⟨K, ψ, hψ, hclose⟩ :=
    exists_lipschitz_approx ((cellCoord φ a).comp g) (ε := 1 / 8) (by norm_num)
  obtain ⟨u, hu, hnot⟩ := exists_mem_open_not_mem_range hψ hP
    (U := Metric.ball (0 : Eu k) (1 / 8)) Metric.isOpen_ball ⟨0, by simp⟩
  have hcl : IsClosed (Set.range ψ) := (isCompact_range hψ.continuous).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl u hnot
  refine ⟨{
      ψ := ψ
      K := K
      lip := hψ
      close := hclose
      pt := u
      pt_norm := ?_
      gap := min ε (1 / 4)
      gap_pos := lt_min hε (by norm_num)
      gap_le := min_le_right _ _
      far := ?_ }⟩
  · rw [Metric.mem_ball, dist_zero_right] at hu
    exact hu
  · intro p
    by_contra hlt
    push Not at hlt
    have : ψ p ∈ Metric.ball u ε := by
      rw [Metric.mem_ball]
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    exact hball this ⟨p, rfl⟩

variable (D : ∀ a, CellApprox φ g a)

/-- The interpolated cell coordinates. -/
def vec (a : A) (p : P) (t : ℝ) : Eu k :=
  cellCoord φ a (g p) +
    (t * bump (rad φ (g p))) • ((D a).ψ p - (D a).pt - cellCoord φ a (g p))

theorem continuous_vec (a : A) : Continuous fun q : I × P => vec φ g D a q.2 q.1 := by
  have hc : Continuous fun q : I × P => cellCoord φ a (g q.2) :=
    (cellCoord φ a).continuous.comp (g.continuous.comp continuous_snd)
  have hr : Continuous fun q : I × P => bump (rad φ (g q.2)) :=
    continuous_bump.comp ((rad φ).continuous.comp (g.continuous.comp continuous_snd))
  have hψ : Continuous fun q : I × P => (D a).ψ q.2 :=
    (D a).lip.continuous.comp continuous_snd
  have ht : Continuous fun q : I × P => ((q.1 : I) : ℝ) := by fun_prop
  exact hc.add ((ht.mul hr).smul ((hψ.sub continuous_const).sub hc))

theorem norm_sub_pt_sub_lt (a : A) (p : P) :
    ‖(D a).ψ p - (D a).pt - cellCoord φ a (g p)‖ < 1 / 4 := by
  have h1 := (D a).close p
  have h2 := (D a).pt_norm
  rw [dist_eq_norm] at h1
  calc ‖(D a).ψ p - (D a).pt - cellCoord φ a (g p)‖
      = ‖((D a).ψ p - cellCoord φ a (g p)) - (D a).pt‖ := by congr 1; abel
    _ ≤ ‖(D a).ψ p - cellCoord φ a (g p)‖ + ‖(D a).pt‖ := norm_sub_le _ _
    _ < 1 / 8 + 1 / 8 := add_lt_add h1 h2
    _ = 1 / 4 := by norm_num

theorem norm_vec_lt {a : A} {p : P} (ha : cellRad φ a (g p) < 7 / 8) (t : I) :
    ‖vec φ g D a p t‖ < 7 / 8 := by
  have hn : ‖cellCoord φ a (g p)‖ = rad φ (g p) := by
    rw [(cell_cellCoord φ ha.le).2, rad_eq_cellRad φ (lt_trans ha (by norm_num))]
  have hr : rad φ (g p) < 7 / 8 := by
    rwa [rad_eq_cellRad φ (lt_trans ha (by norm_num))]
  have hw := norm_sub_pt_sub_lt φ g D a p
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hb0 := bump_nonneg (rad φ (g p))
  have hb1 := bump_le_one (rad φ (g p))
  have hle : ‖vec φ g D a p t‖ ≤ rad φ (g p) + (t * bump (rad φ (g p))) * (1 / 4) := by
    unfold vec
    calc _ ≤ ‖cellCoord φ a (g p)‖ +
          ‖(t * bump (rad φ (g p))) • ((D a).ψ p - (D a).pt - cellCoord φ a (g p))‖ :=
          norm_add_le _ _
      _ = rad φ (g p) + (t * bump (rad φ (g p))) *
          ‖(D a).ψ p - (D a).pt - cellCoord φ a (g p)‖ := by
          rw [hn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hb0)]
      _ ≤ rad φ (g p) + (t * bump (rad φ (g p))) * (1 / 4) := by
          gcongr
  rcases (bump_nonneg (rad φ (g p))).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_mul, add_zero] at hle
    linarith
  · have h58 := lt_of_bump_pos hpos
    have : (t : ℝ) * bump (rad φ (g p)) ≤ 1 := by nlinarith
    nlinarith

theorem le_norm_vec_one {a : A} {p : P} (ha : cellRad φ a (g p) < 7 / 8) :
    (D a).gap ≤ ‖vec φ g D a p 1‖ := by
  have hn : ‖cellCoord φ a (g p)‖ = rad φ (g p) := by
    rw [(cell_cellCoord φ ha.le).2, rad_eq_cellRad φ (lt_trans ha (by norm_num))]
  by_cases hr : rad φ (g p) ≤ 1 / 2
  · have hv : vec φ g D a p 1 = (D a).ψ p - (D a).pt := by
      simp only [vec, one_mul, bump_eq_one hr, one_smul]
      abel
    rw [hv, ← dist_eq_norm]
    exact (D a).far p
  · push Not at hr
    have hw := norm_sub_pt_sub_lt φ g D a p
    have hb1 := bump_le_one (rad φ (g p))
    have hb0 := bump_nonneg (rad φ (g p))
    have hge : rad φ (g p) - 1 / 4 ≤ ‖vec φ g D a p 1‖ := by
      have := norm_sub_norm_le (cellCoord φ a (g p))
        (-(((1 : ℝ) * bump (rad φ (g p))) • ((D a).ψ p - (D a).pt - cellCoord φ a (g p))))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, one_mul,
        abs_of_nonneg hb0, hn] at this
      unfold vec
      simp only [one_mul]
      have h3 : bump (rad φ (g p)) * ‖(D a).ψ p - (D a).pt - cellCoord φ a (g p)‖ ≤ 1 / 4 := by
        calc _ ≤ 1 * (1 / 4) := mul_le_mul hb1 hw.le (norm_nonneg _) zero_le_one
          _ = 1 / 4 := one_mul _
      linarith
    have := (D a).gap_le
    linarith

open Classical in
/-- The approximating homotopy. -/
def homFun (q : I × P) : Attach φ :=
  if h : ∃ a, cellRad φ a (g q.2) < 7 / 8 then
    cell φ h.choose (ballProj k (vec φ g D h.choose q.2 q.1))
  else g q.2

theorem homFun_eq_of_cellRad {a : A} {q : I × P} (ha : cellRad φ a (g q.2) < 7 / 8) :
    homFun φ g D q = cell φ a (ballProj k (vec φ g D a q.2 q.1)) := by
  have h : ∃ a, cellRad φ a (g q.2) < 7 / 8 := ⟨a, ha⟩
  have hc : h.choose = a :=
    eq_of_cellRad_lt_one φ (lt_trans h.choose_spec (by norm_num)) (lt_trans ha (by norm_num))
  unfold homFun
  rw [dite_eq_left h, hc]

theorem homFun_eq_of_not {q : I × P} (h : ¬ ∃ a, cellRad φ a (g q.2) < 7 / 8) :
    homFun φ g D q = g q.2 := by
  unfold homFun
  rw [dite_eq_right h]

theorem homFun_eq_self_of_rad {q : I × P} (hr : 5 / 8 ≤ rad φ (g q.2)) :
    homFun φ g D q = g q.2 := by
  by_cases h : ∃ a, cellRad φ a (g q.2) < 7 / 8
  · obtain ⟨a, ha⟩ := h
    rw [homFun_eq_of_cellRad φ g D ha]
    have hb : bump (rad φ (g q.2)) = 0 := bump_eq_zero hr
    simp only [vec, hb, mul_zero, zero_smul, add_zero]
    exact (cell_cellCoord φ ha.le).1
  · exact homFun_eq_of_not φ g D h

theorem homFun_zero (p : P) : homFun φ g D (0, p) = g p := by
  by_cases h : ∃ a, cellRad φ a (g p) < 7 / 8
  · obtain ⟨a, ha⟩ := h
    rw [homFun_eq_of_cellRad φ g D (q := (0, p)) ha]
    simp only [vec, Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
    exact (cell_cellCoord φ ha.le).1
  · exact homFun_eq_of_not φ g D h

theorem continuous_homFun : Continuous (homFun φ g D) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, p₀⟩
  by_cases h : ∃ a, cellRad φ a (g p₀) < 7 / 8
  · obtain ⟨a, ha⟩ := h
    have hopen : IsOpen {q : I × P | cellRad φ a (g q.2) < 7 / 8} :=
      isOpen_lt ((cellRad φ a).continuous.comp (g.continuous.comp continuous_snd))
        continuous_const
    have hev : homFun φ g D =ᶠ[𝓝 (t₀, p₀)]
        fun q => cell φ a (ballProj k (vec φ g D a q.2 q.1)) := by
      filter_upwards [hopen.mem_nhds ha] with q hq
      exact homFun_eq_of_cellRad φ g D hq
    refine ContinuousAt.congr ?_ hev.symm
    exact ((cell φ a).continuous.comp
      ((ballProj k).continuous.comp (continuous_vec φ g D a))).continuousAt
  · push Not at h
    have hr : 5 / 8 < rad φ (g p₀) := by
      rcases point_cases φ (g p₀) with ⟨x, hx⟩ | ⟨a, b, hb, hab⟩
      · rw [hx, rad_ι]; norm_num
      · have := h a
        rw [hab, cellRad_cell_self] at this
        rw [hab, rad_cell]; linarith
    have hopen : IsOpen {q : I × P | 5 / 8 < rad φ (g q.2)} :=
      isOpen_lt continuous_const ((rad φ).continuous.comp (g.continuous.comp continuous_snd))
    have hev : homFun φ g D =ᶠ[𝓝 (t₀, p₀)] fun q => g q.2 := by
      filter_upwards [hopen.mem_nhds hr] with q hq
      exact homFun_eq_self_of_rad φ g D hq.le
    exact ContinuousAt.congr (g.continuous.comp continuous_snd).continuousAt hev.symm

/-- The end of the approximating homotopy. -/
def pushedMap : C(P, Attach φ) :=
  ⟨fun p => homFun φ g D (1, p),
    (continuous_homFun φ g D).comp (continuous_const.prodMk continuous_id)⟩

theorem pushedMap_far (p : P) (a : A) (b : Ball k) (hb : ‖(b : Eu k)‖ < 1)
    (h : pushedMap φ g D p = cell φ a b) : (D a).gap ≤ ‖(b : Eu k)‖ := by
  by_cases hc : ∃ a', cellRad φ a' (g p) < 7 / 8
  · obtain ⟨a', ha'⟩ := hc
    have h1 : pushedMap φ g D p = cell φ a' (ballProj k (vec φ g D a' p 1)) :=
      homFun_eq_of_cellRad φ g D (q := (1, p)) ha'
    have hv := norm_vec_lt φ g D ha' 1
    have hproj : ((ballProj k (vec φ g D a' p ((1 : I) : ℝ)) : Ball k) : Eu k) =
        vec φ g D a' p ((1 : I) : ℝ) := ballProj_of_norm_le (by linarith)
    have hlt : ‖((ballProj k (vec φ g D a' p ((1 : I) : ℝ)) : Ball k) : Eu k)‖ < 1 := by
      rw [hproj]; linarith
    obtain ⟨rfl, hbb⟩ := cell_eq_cell_of_lt φ a' a _ b hlt (h1.symm.trans h)
    rw [← hbb, hproj]
    exact le_norm_vec_one φ g D ha'
  · have h1 : pushedMap φ g D p = g p := homFun_eq_of_not φ g D (q := (1, p)) hc
    push Not at hc
    have := hc a
    rw [← h1, h, cellRad_cell_self] at this
    have := (D a).gap_le
    linarith

/-- The approximating homotopy, fixed where `g` lies in `X`. -/
def approxHomotopy (Z : Set P) (hZ : ∀ z ∈ Z, g z ∈ Set.range (ι φ)) :
    ContinuousMap.HomotopyRel g (pushedMap φ g D) Z where
  toFun := homFun φ g D
  continuous_toFun := continuous_homFun φ g D
  map_zero_left := homFun_zero φ g D
  map_one_left := fun _ => rfl
  prop' := by
    intro t p hp
    obtain ⟨x, hx⟩ := hZ p hp
    have : 5 / 8 ≤ rad φ (g p) := by rw [← hx, rad_ι]; norm_num
    exact homFun_eq_self_of_rad φ g D (q := (t, p)) this

end PushOff

/-- **Push-off lemma.** A map into `Attach φ` from a compact metric space of Hausdorff
dimension `< k + 1` is homotopic, relative to any set that it maps into `X`, to a map into
`X`. -/
theorem pushOff {P : Type*} [MetricSpace P] [CompactSpace P]
    (hP : dimH (Set.univ : Set P) < (k + 1 : ℕ)) (g : C(P, Attach φ)) (Z : Set P)
    (hZ : ∀ z ∈ Z, g z ∈ Set.range (ι φ)) :
    ∃ g' : C(P, X), g.HomotopicRel ((ι φ).comp g') Z := by
  classical
  let D : ∀ a, CellApprox φ g a := fun a => (nonempty_cellApprox φ g hP a).some
  let δ : A → ℝ := fun a => (D a).gap
  have hδ : ∀ a, 0 < δ a := fun a => (D a).gap_pos
  have hδ1 : ∀ a, δ a ≤ 1 := fun a => le_trans (D a).gap_le (by norm_num)
  let R := radialDeformation φ δ hδ hδ1
  let g₁ := pushedMap φ g D
  have hg₂ : ∀ p, R (1, g₁ p) ∈ Set.range (ι φ) := fun p =>
    radialDeformation_one_mem φ δ hδ hδ1 _ (fun a b hb h => pushedMap_far φ g D p a b hb h)
  choose f hf using hg₂
  have hfc : Continuous f := by
    rw [(isClosedEmbedding_ι φ).isInducing.continuous_iff]
    have : (ι φ) ∘ f = fun p => R (1, g₁ p) := funext hf
    rw [this]
    exact R.continuous.comp (continuous_const.prodMk g₁.continuous)
  refine ⟨⟨f, hfc⟩, ?_⟩
  have hfix : ∀ p ∈ Z, g₁ p = g p := fun p hp =>
    (approxHomotopy φ g D Z hZ).eq_snd 1 hp ▸ ((approxHomotopy φ g D Z hZ).eq_fst 1 hp)
  let H₂ : ContinuousMap.HomotopyRel g₁ ((ι φ).comp ⟨f, hfc⟩) Z :=
    { toFun := fun q => R (q.1, g₁ q.2)
      continuous_toFun :=
        R.continuous.comp (continuous_fst.prodMk (g₁.continuous.comp continuous_snd))
      map_zero_left := fun p => radialDeformation_zero φ δ hδ hδ1 _
      map_one_left := fun p => (hf p).symm
      prop' := by
        intro t p hp
        change R (t, g₁ p) = g₁ p
        obtain ⟨x, hx⟩ := hZ p hp
        rw [hfix p hp, ← hx]
        exact radialDeformation_ι φ δ hδ hδ1 t x }
  exact ⟨(approxHomotopy φ g D Z hZ).trans H₂⟩

end Attach

end

end Submission.Obl.hs304_integral_em_odd_existence
