/- Adapted from: here:o289
   Session x1051, checked commits 45170c911 and b7d45ad82.
   Source: Submission/Obl/k4_profile_adapted_potential_completion/.
   Only the geometric atlas upgrade is exported; no completion theorem is assumed. -/
import Submission.Lib.K4PotentialAtlasUpgrade.Parents
/-! Canonical strip refinement of the actual potential atlas. The
physical potential and original parent labels are retained exactly. -/

noncomputable section

namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentAtlasRefinement

open Set MeasureTheory
open Quadratic
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open scoped ENNReal RealInnerProductSpace

section Actual

variable {W m Mp Dp Mf Df q : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σ gain α e : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Geometry N Mp Dp B E)
    {a : AtlasData p} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s gain Mf Df q α e H)

def label (d : StripRefinement (Fin a.n)) (i : Fin (Fintype.card d.Label)) : d.Label :=
  (Fintype.equivFin d.Label).symm i

open Classical in
def refinementAtlas (d : StripRefinement (Fin a.n)) (β κ : ℝ) : AtlasData p :=
  let par := CoherentNativeAtlas.parent hp ha
  let eqv := Fintype.equivFin d.Label
  { level := a.level
    gain := β
    n := Fintype.card d.Label
    original := fun i => a.original (label d i).1
    center := fun i => d.center par (label d i)
    velocity := fun i => d.velocity par (label d i)
    frame := fun i => d.frame par κ (label d i)
    assigned := fun i => d.assignment par (label d i)
    counted := fun i => d.incidence par (label d i)
    potential := fun i => a.potential (label d i).1
    lists := fun w o =>
      (Finset.univ.filter (fun b : d.Label => (par b.1).world = w ∧
        ∃ z ∈ d.incidence par b, obs (B w) (delta N L) z = o)).map eqv.toEmbedding }

include hp ha in
theorem refinement_assignment_subset (d : StripRefinement (Fin a.n)) (β κ : ℝ)
    (i : Fin (Fintype.card d.Label)) :
    (refinementAtlas hp ha d β κ).assigned i ⊆ a.assigned (label d i).1 :=
  d.assignment_subset (CoherentNativeAtlas.parent hp ha) _

include hp ha in
theorem refinement_counted_subset (d : StripRefinement (Fin a.n)) (β κ : ℝ)
    (i : Fin (Fintype.card d.Label)) :
    (refinementAtlas hp ha d β κ).counted i ⊆ a.counted (label d i).1 :=
  d.incidence_subset (CoherentNativeAtlas.parent hp ha) _

include hp ha in
theorem refinement_known (d : StripRefinement (Fin a.n)) (β κ : ℝ)
    (i : Fin (Fintype.card d.Label)) {z : Incidence}
    (hz : z ∈ (refinementAtlas hp ha d β κ).counted i) :
    i ∈ (refinementAtlas hp ha d β κ).lists
      (p.world ((refinementAtlas hp ha d β κ).original i))
      (obs (B (p.world ((refinementAtlas hp ha d β κ).original i))) (delta N L) z) := by
  classical
  apply Finset.mem_map.mpr
  refine ⟨label d i, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, rfl, z, hz, rfl⟩
  · exact (Fintype.equivFin d.Label).apply_symm_apply i

include hp ha in
/-- The physical fit error has exactly its OLD value: reframing changes
neither the potential, the original test, nor the original whole clock. -/
theorem refinement_own_fit (d : StripRefinement (Fin a.n)) (β κ : ℝ)
    (i : Fin (Fintype.card d.Label)) (l : Trajectory)
    (hl : l ∈ (refinementAtlas hp ha d β κ).assigned i) (t : ℝ)
    (ht : t ∈ Icc ((p.bin (a.original (label d i).1) : ℝ) / (2 : ℝ) ^ p.T a.level)
      (((p.bin (a.original (label d i).1) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level)) :
    |(MvPolynomial.eval (point l t) (p.test (a.original (label d i).1)) -
        MvPolynomial.eval (point l t ∘ Fin.castSucc)
          ((refinementAtlas hp ha d β κ).potential i)) - a.ownIntercept (label d i).1 l| ≤
      N ^ α * delta N (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) := by
  have hf := (ha.2.2.2.2.2.2.2.2.1 (label d i).1).2.2.2.2.2.2.2.2 l
    (refinement_assignment_subset hp ha d β κ i hl) t ht
  simpa only [refinementAtlas, AtlasData.ownIntercept, Function.comp_def] using hf

include hp ha in
theorem refinement_disjoint (d : StripRefinement (Fin a.n)) (β κ : ℝ)
    (i j : Fin (Fintype.card d.Label)) (hne : i ≠ j)
    (hw : p.world ((refinementAtlas hp ha d β κ).original i) =
      p.world ((refinementAtlas hp ha d β κ).original j))
    (ht : p.bin ((refinementAtlas hp ha d β κ).original i) =
      p.bin ((refinementAtlas hp ha d β κ).original j)) :
    Disjoint ((refinementAtlas hp ha d β κ).assigned i)
      ((refinementAtlas hp ha d β κ).assigned j) := by
  apply d.assignment_disjoint (CoherentNativeAtlas.parent hp ha)
    (CoherentNativeAtlas.parent_disjoint hp ha)
  · intro hij
    exact hne ((Fintype.equivFin d.Label).symm.injective hij)
  · exact hw
  · exact Fin.ext ht

include hp ha in
theorem refinement_list_bound (d : StripRefinement (Fin a.n)) (β κ : ℝ)
    (hr : 0 < d.radius) (w : Fin W) (o : Ob) :
    ((refinementAtlas hp ha d β κ).lists w o).card ≤
      (a.lists w o).card * (d.count * (2 * d.normalBudget + 1)) := by
  have hh := d.observation_multiplicity (CoherentNativeAtlas.parent hp ha)
    (CoherentNativeAtlas.parent_valid hp ha) hr a.lists
    (CoherentNativeAtlas.parent_known hp ha) w o
  have ho : Submission.Lib.K4XInterface.gobs (B w) (δ N L) = obs (B w) (delta N L) := rfl
  rw [ho] at hh
  simpa only [refinementAtlas, Finset.card_map] using hh

include hp ha in
theorem refinement_potential_degree (d : StripRefinement (Fin a.n)) (β κ : ℝ)
    (i : Fin (Fintype.card d.Label)) :
    ((refinementAtlas hp ha d β κ).potential i).totalDegree ≤ q :=
  (ha.2.2.2.2.2.2.2.2.1 (label d i).1).2.2.2.2.2.2.1

include hp ha in
theorem refinement_potential_coeff (d : StripRefinement (Fin a.n)) (β κ : ℝ)
    (i : Fin (Fintype.card d.Label)) (x : Fin 3 →₀ ℕ) :
    |((refinementAtlas hp ha d β κ).potential i).coeff x| ≤ N ^ Mf :=
  (ha.2.2.2.2.2.2.2.2.1 (label d i).1).2.2.2.2.2.2.2.1 x

include hp ha in
/-- Every new label has the SAME new gain and the SAME determinant
window. The accepted exact determinant identity carries the arithmetic. -/
theorem refinement_determinant_window (d : StripRefinement (Fin a.n))
    (κ : ℝ) (hN : 1 < N) (hL : L ≠ 0) (hκ : 0 < κ) (hr : 0 < d.radius)
    (he : ∀ v j, ‖d.tangent v j‖ = 1) (hn : ∀ v j, ‖d.normal v j‖ = 1)
    (hen : ∀ v j, inner ℝ (d.tangent v j) (d.normal v j) = 0)
    (i : Fin (Fintype.card d.Label)) :
    let β := a.gain + Submission.Lib.K4PotentialStripAtlas.DeterminantWindow.gain N
      (κ * (1 + d.normalBudget) * d.radius) / L
    N ^ (-(p.nw a.level + β * L + α)) ≤
        |((refinementAtlas hp ha d β κ).frame i).det| * (4 : ℝ) ^ p.T a.level ∧
      |((refinementAtlas hp ha d β κ).frame i).det| * (4 : ℝ) ^ p.T a.level ≤
        N ^ (-(p.nw a.level + β * L)) := by
  have hh := d.determinant_window (CoherentNativeAtlas.parent hp ha) hN hL hκ hr he hn hen
    (fun v => ⟨(ha.2.2.2.2.2.2.2.2.1 v).2.2.2.2.1,
      (ha.2.2.2.2.2.2.2.2.1 v).2.2.2.2.2.1⟩) (label d i)
  exact hh

include hp ha in
/-- Reindexing changes neither the original law nor any world weight.
The exact weighted incidence identity also holds after restricting to H. -/
theorem refinement_mass_identity (d : StripRefinement (Fin a.n)) (β : ℝ)
    (hr : 0 < d.radius) (hn : ∀ v j, ‖d.normal v j‖ = 1)
    (hbins : N ^ α ≤ (d.bins : ℝ) * d.radius) (hH : ∀ w, MeasurableSet (H w)) :
    (∑ i : Fin (Fintype.card d.Label),
      ENNReal.ofReal (ω (p.world ((refinementAtlas hp ha d β (N ^ α)).original i))) *
        ((ν (p.world ((refinementAtlas hp ha d β (N ^ α)).original i))).prod volume)
          ((refinementAtlas hp ha d β (N ^ α)).counted i ∩
            H (p.world ((refinementAtlas hp ha d β (N ^ α)).original i)))) =
      ∑ v : Fin a.n, ENNReal.ofReal (ω (p.world (a.original v))) *
        ((ν (p.world (a.original v))).prod volume)
          (d.coveredIncidences (CoherentNativeAtlas.parent hp ha) v ∩ H (p.world (a.original v))) := by
  let par := CoherentNativeAtlas.parent hp ha
  have hh := d.sum_weighted_incidence par (CoherentNativeAtlas.parent_valid hp ha)
    hr hn hbins ω (fun w => ((ν w).prod volume).restrict (H w))
  have hrestrict (w : Fin W) (S : Set Incidence) :
      (((ν w).prod volume).restrict (H w)) S = ((ν w).prod volume) (S ∩ H w) :=
    Measure.restrict_apply' (hH w)
  simp only [hrestrict] at hh
  dsimp only [refinementAtlas]
  calc
    _ = ∑ b : d.Label, ENNReal.ofReal (ω (par b.1).world) *
        ((ν (par b.1).world).prod volume) (d.incidence par b ∩ H (par b.1).world) :=
      Fintype.sum_equiv (Fintype.equivFin d.Label).symm _ _ (fun _ => rfl)
    _ = _ := hh

include hp ha in
/-- Genuine new charts, with their actual terminal lists. All physical
data bounds come from the accepted strip-refinement bounds; the extra
premises here are scalar format and slack inequalities. -/
theorem refinement_chart (d : StripRefinement (Fin a.n)) (β α' : ℝ) {Mf' : ℕ}
    (hN : 1 ≤ N) (hM : Mf ≤ Mf') (hκ : 1 ≤ N ^ α) (hκκ : N ^ α ≤ N ^ α')
    (hκ' : 4 ≤ N ^ α') (hB : ∀ w, 0 ≤ B w) (hr : 0 < d.radius)
    (he : ∀ v j, ‖d.tangent v j‖ = 1) (hn : ∀ v j, ‖d.normal v j‖ = 1)
    (hen : ∀ v j, inner ℝ (d.tangent v j) (d.normal v j) = 0)
    (Hfmt Hoff : ℝ) (hH : 1 ≤ Hfmt) (hHoff : 1 ≤ Hoff)
    (hclock : (2 : ℝ) ^ p.T a.level ≤ Hfmt) (hformat : N ^ Mf ≤ Hfmt)
    (hoffset : ∀ v j, (d.bins : ℝ) * d.radius + 2 * |d.offset v j| ≤ Hoff)
    (hcenter : 4 * Hfmt ^ 2 * Hoff ≤ N ^ Mf')
    (hframe : N ^ Mf * (2 * (N ^ α + (1 + (d.normalBudget : ℝ)) * d.radius +
      (N ^ α)⁻¹ + ((1 + (d.normalBudget : ℝ)) * d.radius)⁻¹)) ≤ N ^ Mf')
    (hsize : N ^ α * (2 * (N ^ α + (1 + (d.normalBudget : ℝ)) * d.radius)) ≤ N ^ α')
    (hfmt : 2 * N ^ Mf + 2 * (d.count : ℝ) + 2 ≤ N ^ Mf')
    (i : Fin (Fintype.card d.Label)) :
    Chart N Mf' (max Df 1) (N ^ α') (p.T a.level)
      (p.bin ((refinementAtlas hp ha d β (N ^ α)).original i) : ℝ) (p.r a.level)
      (B (p.world ((refinementAtlas hp ha d β (N ^ α)).original i)))
      (E (p.world ((refinementAtlas hp ha d β (N ^ α)).original i)))
      ((refinementAtlas hp ha d β (N ^ α)).center i)
      ((refinementAtlas hp ha d β (N ^ α)).velocity i)
      ((refinementAtlas hp ha d β (N ^ α)).frame i)
      (p.test ((refinementAtlas hp ha d β (N ^ α)).original i))
      ((refinementAtlas hp ha d β (N ^ α)).assigned i)
      ((refinementAtlas hp ha d β (N ^ α)).counted i)
      (∀ z ∈ (refinementAtlas hp ha d β (N ^ α)).counted i,
        i ∈ (refinementAtlas hp ha d β (N ^ α)).lists
          (p.world ((refinementAtlas hp ha d β (N ^ α)).original i))
          (obs (B (p.world ((refinementAtlas hp ha d β (N ^ α)).original i))) (delta N L) z)) := by
  let par := CoherentNativeAtlas.parent hp ha
  have hκpos : 0 < N ^ α := zero_lt_one.trans_le hκ
  have hdata (b : d.Label) := d.physical_data_bounds par
    (CoherentNativeAtlas.parent_valid hp ha) hH hHoff hκpos hr hclock hformat he hn hen hoffset b
  have hvalid := d.valid par (CoherentNativeAtlas.parent_valid hp ha) hN hM hκ hκκ hκ'
    hB hr he hn hen hfmt (fun b => ⟨(hdata b).1.trans hcenter,
      (hdata b).2.1.trans hframe,
      (hdata b).2.2.trans (div_le_div_of_nonneg_right hsize (by positivity))⟩) (label d i)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := hvalid
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun z hz => refinement_known hp ha d β (N ^ α) i hz⟩

end Actual

end Submission.Lib.K4PotentialAtlasUpgrade.CoherentAtlasRefinement
