-- Adapted from this LOT tree, obligation o150, session x0547, commit 54d5076d91ccd9bd1f7e7f2830e68536f547de98
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cell/LocalPrepared.lean
-- The shared grid/query/candidate geometry is adapted here; position columns
-- are divided by two to match the literal 64C/128C transport buffer widths.

import Submission.Obl.br3_forced_root_gap_rate_improvement.ExtendedLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.PreparedMass
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteMenu
import Submission.Lib.BR3PacketPreparation.BufferedGrid

/-!
# The prepared isotropic cut in local coordinates (paper, Section 11)

All objects live at the root of one local packet system (the local system of one
geometric localizer of a cut, in its own coordinates; root time `1/2`).

* coarse cells: a translated four-coordinate grid of mesh `width` on velocity and
  root position (atoms) or root-referred position (sites);
* the query of a site: its coarse cell, its time box and the `ρ₀` cell of its
  box-referred position;
* the candidates of a query in a subclass: its atoms in the same coarse cell whose
  transported position at the box centre is within `Rc` of the query cell.

On sites buffered by the grid shift (lib `exists_buffered_grid`), every atom of a
class which is neither far in transported position nor separated in velocity is a
candidate; this is exactly the input of the candidate truncation.
-/

open MeasureTheory
open scoped BigOperators

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

namespace LocalStrip

open scoped Classical

open Submission.Obl.br3_packet_preliminary_rate
open Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem

/-- A point of the plane from its two coordinates. -/
noncomputable def mk2 (a b : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] theorem mk2_zero (a b : ℝ) : mk2 a b 0 = a := by simp [mk2]
@[simp] theorem mk2_one (a b : ℝ) : mk2 a b 1 = b := by simp [mk2]

/-- Four real coordinates of a velocity and a position. -/
noncomputable def coords4 (v x : E2) : Fin 4 → ℝ := ![v 0, v 1, x 0 / 2, x 1 / 2]

/-- The translated grid label (lib `exists_buffered_grid` convention), with a coordinate
offset `off` (local coordinates plus offset are absolute coordinates). -/
noncomputable def gridLabel (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → ℤ :=
  fun i => ⌊(x i + off i) / width - (j : ℕ) / (16 : ℝ)⌋

/-- The coarse cell of a root atom. -/
noncomputable def atomCell (S : PacketSystem) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (i : Fin S.n) : Fin 4 → ℤ :=
  gridLabel width j off (coords4 (S.V i) (S.X i))

/-- The position of a site referred back to the root time `1/2` along its velocity. -/
noncomputable def rootRef (S : PacketSystem) (O : Fin S.m) : E2 :=
  S.Y O - (S.c O - 1 / 2) • S.W O

/-- The coarse cell of a site. -/
noncomputable def siteCell (S : PacketSystem) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (O : Fin S.m) : Fin 4 → ℤ :=
  gridLabel width j off (coords4 (S.W O) (rootRef S O))

/-- Query labels: coarse cell, time box, root-scale cell of the box-referred position. -/
abbrev Query := (Fin 4 → ℤ) × ℤ × (ℤ × ℤ)

/-- The query of a site. -/
noncomputable def query (S : PacketSystem) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (O : Fin S.m) : Query :=
  (siteCell S width j off O, S.box (S.c O), (⌊S.refPos O 0 / S.ρ0⌋, ⌊S.refPos O 1 / S.ρ0⌋))

/-- The velocity centre of a coarse label. -/
noncomputable def cellPatch (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ) (P : Fin 4 → ℤ) : E2 :=
  mk2 (width * ((P 0 : ℝ) + (j : ℕ) / 16 + 1 / 2) - off 0)
    (width * ((P 1 : ℝ) + (j : ℕ) / 16 + 1 / 2) - off 1)

/-- The two coordinates of the centre of a root-scale position cell. -/
noncomputable def cellCoord (ρ : ℝ) (q : ℤ × ℤ) (k : Fin 2) : ℝ :=
  ρ * ((if k = 0 then q.1 else q.2 : ℤ) + 1 / 2)

/-- The candidates of a query in a subclass `F`. -/
noncomputable def candidates (S : PacketSystem) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (Rc : ℝ) (F : Finset (Fin S.n)) (q : Query) : Finset (Fin S.n) := by
  classical
  exact F.filter (fun i => atomCell S width j off i = q.1 ∧
    ∀ k : Fin 2, |(S.X i + (S.boxCenter q.2.1 - 1 / 2) • S.V i) k - cellCoord S.ρ0 q.2.2 k| ≤ Rc)

/-- A grid label locates each coordinate within half a mesh of the cell centre. -/
theorem abs_sub_gridCentre_le {width : ℝ} (hw : 0 < width) (j : Fin 16) (off : Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (i : Fin 4) :
    |x i - (width * ((gridLabel width j off x i : ℝ) + (j : ℕ) / 16 + 1 / 2) - off i)| ≤
      width / 2 := by
  have h1 := Int.floor_le ((x i + off i) / width - (j : ℕ) / (16 : ℝ))
  have h2 := Int.lt_floor_add_one ((x i + off i) / width - (j : ℕ) / (16 : ℝ))
  simp only [gridLabel]
  set f : ℝ := (⌊(x i + off i) / width - (j : ℕ) / (16 : ℝ)⌋ : ℝ)
  have hx1 : width * (f + (j : ℕ) / 16) ≤ x i + off i := by
    have := mul_le_mul_of_nonneg_left h1 hw.le
    rw [mul_sub, mul_div_cancel₀ _ hw.ne'] at this
    nlinarith
  have hx2 : x i + off i < width * (f + (j : ℕ) / 16 + 1) := by
    have := mul_lt_mul_of_pos_left h2 hw
    rw [mul_sub, mul_div_cancel₀ _ hw.ne'] at this
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- A coordinate within half a mesh in both coordinates is within one mesh in norm. -/
theorem norm_sub_mk2_le {v : E2} {a b r : ℝ} (ha : |v 0 - a| ≤ r) (hb : |v 1 - b| ≤ r) :
    ‖v - mk2 a b‖ ≤ 2 * r := by
  have h := Submission.Obl.br3_packet_preliminary_rate.norm_le_abs_add_abs
    (v - mk2 a b)
  simp only [PiLp.sub_apply, mk2_zero, mk2_one] at h
  linarith

/-- Every site velocity is within one mesh of the patch of its coarse cell. -/
theorem norm_W_sub_cellPatch_le (S : PacketSystem) {width : ℝ} (hw : 0 < width) (j : Fin 16)
    (off : Fin 4 → ℝ) (O : Fin S.m) :
    ‖S.W O - cellPatch width j off (siteCell S width j off O)‖ ≤ width := by
  have h0 := abs_sub_gridCentre_le hw j off (coords4 (S.W O) (rootRef S O)) 0
  have h1 := abs_sub_gridCentre_le hw j off (coords4 (S.W O) (rootRef S O)) 1
  have := norm_sub_mk2_le (v := S.W O) h0 h1
  simp only [cellPatch, siteCell] at this ⊢
  linarith

/-- Every atom velocity is within one mesh of the patch of its coarse cell. -/
theorem norm_V_sub_cellPatch_le (S : PacketSystem) {width : ℝ} (hw : 0 < width) (j : Fin 16)
    (off : Fin 4 → ℝ) (i : Fin S.n) :
    ‖S.V i - cellPatch width j off (atomCell S width j off i)‖ ≤ width := by
  have h0 := abs_sub_gridCentre_le hw j off (coords4 (S.V i) (S.X i)) 0
  have h1 := abs_sub_gridCentre_le hw j off (coords4 (S.V i) (S.X i)) 1
  have := norm_sub_mk2_le (v := S.V i) h0 h1
  simp only [cellPatch, atomCell] at this ⊢
  linarith

/-- The four coordinate differences are bounded by the two norm differences. -/
theorem abs_coords4_sub_le (v x v' x' : E2) (r : ℝ) (hv : ‖v - v'‖ ≤ r) (hx : ‖x - x'‖ ≤ r)
    (k : Fin 4) : |coords4 v x k - coords4 v' x' k| ≤ r := by
  have hv0 := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm (v - v') 0).trans hv
  have hv1 := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm (v - v') 1).trans hv
  have hx0 := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm (x - x') 0).trans hx
  have hx1 := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm (x - x') 1).trans hx
  simp only [PiLp.sub_apply] at hv0 hv1 hx0 hx1
  fin_cases k
  · exact hv0
  · exact hv1
  · change |x 0 / 2 - x' 0 / 2| ≤ r
    rw [← sub_div, abs_div]
    norm_num
    have hr := (abs_nonneg _).trans hx0
    linarith
  · change |x 1 / 2 - x' 1 / 2| ≤ r
    rw [← sub_div, abs_div]
    norm_num
    have hr := (abs_nonneg _).trans hx1
    linarith

/-- On a buffered site, every atom near it in both columns lies in the site's coarse cell. -/
theorem atomCell_eq_siteCell_of_buffered (S : PacketSystem) {width : ℝ} (j : Fin 16)
    (off : Fin 4 → ℝ) (O : Fin S.m) (i : Fin S.n)
    (hgrid : ∀ y : Fin 4 → ℝ,
      (∀ k, |y k - (coords4 (S.W O) (rootRef S O) k + off k)| ≤ width / 64) →
      ∀ k, ⌊(coords4 (S.W O) (rootRef S O) k + off k) / width - (j : ℕ) / (16 : ℝ)⌋ =
        ⌊y k / width - (j : ℕ) / (16 : ℝ)⌋)
    (hv : ‖S.V i - S.W O‖ ≤ width / 64) (hx : ‖S.X i - rootRef S O‖ ≤ width / 64) :
    atomCell S width j off i = siteCell S width j off O := by
  funext k
  exact (hgrid (fun k => coords4 (S.V i) (S.X i) k + off k)
    (fun k => by
      have := abs_coords4_sub_le _ _ _ _ _ hv hx k
      simpa only [add_sub_add_right_eq_sub] using this) k).symm

/-- **Buffered candidates.** On a buffered site, every atom of a subclass which is not a
candidate of the site's query is either far in transported position or has velocity
support disjoint from the site. -/
theorem noncandidate_far_or_separated {B : ClassBounds} {S : PacketSystem}
    (hS : S.InClass B) {width T₀ R' : ℝ} (j : Fin 16) (off : Fin 4 → ℝ) (O : Fin S.m)
    (F : Finset (Fin S.n))
    (hgrid : ∀ y : Fin 4 → ℝ,
      (∀ k, |y k - (coords4 (S.W O) (rootRef S O) k + off k)| ≤ width / 64) →
      ∀ k, ⌊(coords4 (S.W O) (rootRef S O) k + off k) / width - (j : ℕ) / (16 : ℝ)⌋ =
        ⌊y k / width - (j : ℕ) / (16 : ℝ)⌋)
    (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') (hwidth : 64 * ((2 * R' + 1) * S.ρt) ≤ width)
    (hρ : S.ρ0 ≤ S.ρt) (hT₀ρ : T₀ * S.ρ0 ≤ S.ρt) :
    ∀ i ∈ F, i ∉ candidates S width j off ((T₀ + 2 * R' + 1) * S.ρ0) F (query S width j off O) →
      T₀ * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ ∨
        B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖ := by
  classical
  intro i hiF hinot
  by_contra hcon
  push Not at hcon
  obtain ⟨hd, hvel⟩ := hcon
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hc := (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
  have hc' : |S.c O - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  -- velocity proximity
  have hVW : ‖S.V i - S.W O‖ ≤ 2 * R' * S.ρt := by
    rw [norm_sub_rev]
    calc ‖S.W O - S.V i‖ ≤ B.R * (S.ρ0 + S.ρt) := hvel
      _ ≤ R' * (S.ρ0 + S.ρt) := mul_le_mul_of_nonneg_right hR' (by positivity)
      _ ≤ R' * (2 * S.ρt) := mul_le_mul_of_nonneg_left (by linarith) hR'0
      _ = 2 * R' * S.ρt := by ring
  -- root-referred position proximity
  have hdecomp : S.X i - rootRef S O =
      -(S.Y O - S.X i - (S.c O - 1 / 2) • S.V i) + (S.c O - 1 / 2) • (S.W O - S.V i) := by
    unfold rootRef; module
  have hXr : ‖S.X i - rootRef S O‖ ≤ T₀ * S.ρ0 + R' * S.ρt := by
    rw [hdecomp]
    have h1 : ‖-(S.Y O - S.X i - (S.c O - 1 / 2) • S.V i) + (S.c O - 1 / 2) • (S.W O - S.V i)‖
        ≤ ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ + |S.c O - 1 / 2| * ‖S.W O - S.V i‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
    have h2 : |S.c O - 1 / 2| * ‖S.W O - S.V i‖ ≤ (1 / 2) * (2 * R' * S.ρt) := by
      rw [norm_sub_rev]
      exact mul_le_mul hc' hVW (norm_nonneg _) (by norm_num)
    linarith
  have hwv : 2 * R' * S.ρt ≤ width / 64 := by nlinarith
  have hwx : T₀ * S.ρ0 + R' * S.ρt ≤ width / 64 := by nlinarith
  have hcell : atomCell S width j off i = siteCell S width j off O :=
    atomCell_eq_siteCell_of_buffered S j off O i hgrid (hVW.trans hwv) (hXr.trans hwx)
  -- the transported position at the box centre is near the query cell
  have hbox := abs_sub_boxCenter_le hS hc
  have hdecomp2 : S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i - S.refPos O =
      -(S.Y O - S.X i - (S.c O - 1 / 2) • S.V i) +
        (S.boxCenter (S.box (S.c O)) - S.c O) • (S.V i - S.W O) := by
    unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos; module
  have hratio : (S.ρ0 / S.ρt) ^ 2 * S.ρt ≤ S.ρ0 := by
    have hq : (S.ρ0 / S.ρt) ^ 2 * S.ρt = S.ρ0 * (S.ρ0 / S.ρt) := by
      field_simp
    rw [hq]
    have : S.ρ0 / S.ρt ≤ 1 := (div_le_one hρt).mpr hρ
    nlinarith
  have htrans : ‖S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i - S.refPos O‖ ≤
      T₀ * S.ρ0 + 2 * R' * S.ρ0 := by
    rw [hdecomp2]
    have h1 : ‖-(S.Y O - S.X i - (S.c O - 1 / 2) • S.V i) +
        (S.boxCenter (S.box (S.c O)) - S.c O) • (S.V i - S.W O)‖ ≤
        ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ +
          |S.boxCenter (S.box (S.c O)) - S.c O| * ‖S.V i - S.W O‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
    have hb' : |S.boxCenter (S.box (S.c O)) - S.c O| ≤ (S.ρ0 / S.ρt) ^ 2 := by
      rw [abs_sub_comm]; exact hbox
    have h2 : |S.boxCenter (S.box (S.c O)) - S.c O| * ‖S.V i - S.W O‖ ≤
        (S.ρ0 / S.ρt) ^ 2 * (2 * R' * S.ρt) :=
      mul_le_mul hb' hVW (norm_nonneg _) (by positivity)
    have h3 : (S.ρ0 / S.ρt) ^ 2 * (2 * R' * S.ρt) ≤ 2 * R' * S.ρ0 := by
      have := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ 2 * R')
      nlinarith
    linarith
  apply hinot
  unfold candidates
  refine Finset.mem_filter.mpr ⟨hiF, hcell, ?_⟩
  intro k
  have hcoord := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm _ k).trans htrans
  simp only [PiLp.sub_apply] at hcoord
  have hfl : |S.refPos O k - cellCoord S.ρ0 (query S width j off O).2.2 k| ≤ S.ρ0 / 2 := by
    have h1 := Int.floor_le (S.refPos O k / S.ρ0)
    have h2 := Int.lt_floor_add_one (S.refPos O k / S.ρ0)
    have hq : cellCoord S.ρ0 (query S width j off O).2.2 k =
        S.ρ0 * ((⌊S.refPos O k / S.ρ0⌋ : ℝ) + 1 / 2) := by
      unfold cellCoord query
      fin_cases k <;> simp
    rw [hq]
    have e1 : S.ρ0 * (S.refPos O k / S.ρ0) = S.refPos O k := by field_simp
    rw [abs_le]
    constructor <;> nlinarith
  have hsplit : (S.X i + (S.boxCenter (query S width j off O).2.1 - 1 / 2) • S.V i) k -
      cellCoord S.ρ0 (query S width j off O).2.2 k =
      ((S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i) k - S.refPos O k) +
        (S.refPos O k - cellCoord S.ρ0 (query S width j off O).2.2 k) := by
    simp only [query]; ring
  rw [hsplit]
  calc _ ≤ |(S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i) k - S.refPos O k| +
        |S.refPos O k - cellCoord S.ρ0 (query S width j off O).2.2 k| := abs_add_le _ _
    _ ≤ (T₀ * S.ρ0 + 2 * R' * S.ρ0) + S.ρ0 / 2 := add_le_add hcoord hfl
    _ ≤ (T₀ + 2 * R' + 1) * S.ρ0 := by nlinarith

/-- The literal buffer property for the local translated grid. -/
def Buffered (S : PacketSystem) (width : ℝ) (j : Fin 16)
    (off : Fin 4 → ℝ) (O : Fin S.m) : Prop :=
  ∀ y : Fin 4 → ℝ,
    (∀ k, |y k - (coords4 (S.W O) (rootRef S O) k + off k)| ≤ width / 64) →
    ∀ k, ⌊(coords4 (S.W O) (rootRef S O) k + off k) / width - (j : ℕ) / (16 : ℝ)⌋ =
      ⌊y k / width - (j : ℕ) / (16 : ℝ)⌋

/-- Choose one actual grid shift on the FULL current sample law, before
any coefficient subclass or contributing atom is selected. Absolute
coordinate offsets are fixed in advance and may depend on the localizer. -/
theorem exists_buffered_event {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {Ω : Type*} [Fintype Ω] (p : ExtendedLaw S D Ω)
    {width : ℝ} (hw : 0 < width) (off : Fin 4 → ℝ) :
    ∃ (j : Fin 16) (A : Finset Ω), (3 / 4 : ℝ) ≤ p.eventMass (fun ω => ω ∈ A) ∧
      ∀ ω ∈ A, Buffered S width j off (p.site ω) := by
  classical
  obtain ⟨j, A, hA, hbuf⟩ := Submission.Lib.BR3PacketPreparation.exists_buffered_grid
    p.probability p.nonneg (fun _ => width) (fun _ => hw)
    (fun ω i => coords4 (S.W (p.site ω)) (rootRef S (p.site ω)) i + off i)
  refine ⟨j, A, ?_, ?_⟩
  · rw [p.total, mul_one] at hA
    simpa only [ExtendedLaw.eventMass, Finset.sum_filter,
      Finset.sum_ite_mem, Finset.univ_inter] using hA
  · intro ω hω
    exact hbuf ω hω

end LocalStrip

end Submission.Obl.br3_forced_root_gap_rate_improvement
