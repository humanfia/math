import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.CandidateTruncation
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.PreparedCellMass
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

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate

/-- A point of the plane from its two coordinates. -/
noncomputable def mk2 (a b : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] theorem mk2_zero (a b : ℝ) : mk2 a b 0 = a := by simp [mk2]
@[simp] theorem mk2_one (a b : ℝ) : mk2 a b 1 = b := by simp [mk2]

/-- Four real coordinates of a velocity and a position. -/
def coords4 (v x : E2) : Fin 4 → ℝ := ![v 0, v 1, x 0, x 1]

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
  · exact hx0
  · exact hx1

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

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketPreparation

/-- **The local prepared package (cell case).** For one local packet system, a class
`F₀` in one coefficient mass bin, its prepared subclass by coarse cell and two-coordinate
fine bin, and the query/candidate structure:

* the candidate masses on every query fiber are at most `C |cand| m` (Bessel);
* the one-site candidate mass is at most `C 2^(b+1) (ρ₀/ρ_t)^2 |cand| m` (cell coherence);
* on every buffered site above twice the far-atom tail, the subclass mass is at most
  four times the candidate mass (candidate truncation).

The constants depend only on the class bounds, the radius `R'` and the tail order `k`. -/
theorem exists_local_prepared_bounds (hH : MovingCoherence) (B : ClassBounds) (hB : B.Valid)
    (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') (k : ℕ) :
    ∃ C H : ℝ, 1 ≤ C ∧ 0 ≤ H ∧ ∀ S : PacketSystem, S.InClass B → 2 ≤ S.lam →
      (∀ i, ∀ v, S.η i v ≠ 0 → ‖v‖ ≤ 4) →
      ∀ (U : E2 →ₗᵢ[ℝ] E2) (j : Fin 16) (off : Fin 4 → ℝ) (offv : Fin 2 → ℝ)
        (F₀ : Finset (Fin S.n)) (a b : ℕ) (T₀ m : ℝ),
      0 ≤ m → 2 ≤ T₀ → T₀ * S.ρ0 ≤ S.ρt →
      (∀ i ∈ F₀, ‖S.co i‖ ^ 2 ≤ m) →
      let width := 64 * ((2 * R' + 1) * S.ρt)
      let F := FiberSubdivision.subclass 2 F₀ (atomCell S width j off) (cellBin S U offv) a b
      let cand := candidates S width j off ((T₀ + 2 * R' + 1) * S.ρ0) F
      let mc := fun O => ‖S.pairing O (S.superpos (cand (query S width j off O)) S.co)‖ ^ 2
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query S width j off O = q), mc O) ≤
        C * ((cand q).card : ℝ) * m) ∧
      (∀ O, mc O ≤ 4 * C * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) ^ 2 *
        ((cand (query S width j off O)).card : ℝ) * m) ∧
      (∀ O, (∀ y : Fin 4 → ℝ,
          (∀ k, |y k - (coords4 (S.W O) (rootRef S O) k + off k)| ≤ width / 64) →
          ∀ k, ⌊(coords4 (S.W O) (rootRef S O) k + off k) / width - (j : ℕ) / (16 : ℝ)⌋ =
            ⌊y k / width - (j : ℕ) / (16 : ℝ)⌋) →
        2 * (H * T₀ ^ (-((k : ℝ) + 1)) * Real.sqrt (∑ i, ‖S.co i‖ ^ 2)) ≤
          ‖S.pairing O (S.superpos F S.co)‖ →
        ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤ 4 * mc O) := by
  classical
  obtain ⟨C, hC, hmass⟩ := exists_prepared_cell_mass_bounds hH B hB (64 * (2 * R' + 1))
    (by positivity)
  obtain ⟨H, hH0, htail⟩ := exists_far_atoms_pairing_le B hB k
  refine ⟨C, H, hC, hH0, ?_⟩
  intro S hS hlam h4 U j off offv F₀ a b T₀ m hm hT₀ hT₀ρ hco
  dsimp only
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have ht0 : 0 ≤ S.t := (hB.2.1.trans_le hS.2.2.2.2.2.1).le
  have hρ : S.ρ0 ≤ S.ρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS ht0
  set width := 64 * ((2 * R' + 1) * S.ρt) with hwidth
  have hw : 0 < width := by positivity
  set F := FiberSubdivision.subclass 2 F₀ (atomCell S width j off) (cellBin S U offv) a b
    with hF
  set Rc := (T₀ + 2 * R' + 1) * S.ρ0 with hRc
  have hm' := hmass S hS (Fin 4 → ℤ) (atomCell S width j off) U offv F₀ a b Query
    (query S width j off) (fun q => q.1) (candidates S width j off Rc F)
    (fun q => cellPatch width j off q.1)
    (fun q => q.2.1) m hm hco
    (fun q i hi => by
      unfold candidates at hi
      have hi' := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi'.1, hi'.2.1⟩)
    (fun O => ⟨rfl, by
      have := norm_W_sub_cellPatch_le S hw j off O
      simp only [query]
      calc _ ≤ width := this
        _ = 64 * (2 * R' + 1) * S.ρt := by rw [hwidth]; ring⟩)
    (fun q i hi => by
      unfold candidates at hi
      have hi' := (Finset.mem_filter.mp hi).2.1
      have := norm_V_sub_cellPatch_le S hw j off i
      rw [hi'] at this
      calc _ ≤ width := this
        _ = 64 * (2 * R' + 1) * S.ρt := by rw [hwidth]; ring)
  obtain ⟨hagg, hpt⟩ := hm'
  refine ⟨hagg, hpt, ?_⟩
  intro O hgrid hfloor
  have hrest := noncandidate_far_or_separated hS j off O F hgrid hR' hR'0
    (le_of_eq hwidth.symm) hρ hT₀ρ
  apply class_mass_le_four_candidates hS O F
    (candidates S width j off Rc F (query S width j off O)) T₀
    (H * T₀ ^ (-((k : ℝ) + 1)) * Real.sqrt (∑ i, ‖S.co i‖ ^ 2))
  · intro i hi
    unfold candidates at hi
    exact (Finset.mem_filter.mp hi).1
  · exact hrest
  · exact htail S hS hlam h4 O _ T₀ hT₀
  · exact hfloor

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
