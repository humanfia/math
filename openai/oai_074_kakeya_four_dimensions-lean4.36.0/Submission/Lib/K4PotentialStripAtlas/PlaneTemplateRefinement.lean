/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/PlaneTemplateRefinement.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.Narrowing.TemplateParents
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMass
import Submission.Lib.K4PotentialStripAtlas.CoarsePlaneAssignments
import Submission.Lib.K4PotentialStripAtlas.FiniteSlopePalette

namespace Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory
open Submission.Lib.K4ChartLifting Submission.Lib.K4XInterface
open Narrowing
open scoped BigOperators RealInnerProductSpace

noncomputable section

def nativeFrame {W T : ℕ} (p : StripParent W T) : Frame where
  t₀ := p.start
  q := ((2 : ℝ) ^ T)⁻¹
  c := p.center
  u := p.velocity
  D := p.frame

def decode (codes : Finset (ℤ × ℤ)) (i : Fin codes.card) : ℤ × ℤ := codes.equivFin.symm i

theorem decode_injective (codes : Finset (ℤ × ℤ)) : Function.Injective (decode codes) := by
  intro i j hij
  exact codes.equivFin.symm.injective (Subtype.ext hij)

def templateSet {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)) (b : α) (i : Fin codes.card) : Set Line :=
  (p b).trajectories ∩ CoarsePlaneAssignments.assignment (nativeFrame (p b)) (P b) q slope (ε b) K (decode codes i)

def parent {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)) :
    α × Fin codes.card → StripParent W T :=
  templateParent p (templateSet p P q slope ε K codes)

/-- Every template parent has exactly ONE velocity strip, so priority among
velocity strips cannot replace its genuine whole-row certificate. -/
def refinement {α : Type} (K B : ℝ) (codes : Finset (ℤ × ℤ)) (bins : ℕ) :
    StripRefinement (α × Fin codes.card) where
  count := 1
  bins := bins
  normalBudget := ⌈1 + B⌉₊
  radius := K⁻¹
  normal := fun a _ => CoarsePlaneAssignments.normal K (decode codes a.2)
  tangent := fun a _ => CoarsePlaneAssignments.tangent K (decode codes a.2)
  offset := fun a _ => CoarsePlaneAssignments.offset K (decode codes a.2)

theorem templateSet_measurable {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → MvPolynomial (Fin 3) ℝ) (q : ℕ) (hP : ∀ b, (P b).totalDegree ≤ q)
    (slope : Fin m → ℝ) (ε : α → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (hA : ∀ b, MeasurableSet (p b).trajectories) (b : α) (i : Fin codes.card) :
    MeasurableSet (templateSet p P q slope ε K codes b i) :=
  (hA b).inter (CoarsePlaneAssignments.measurableSet_assignment _ _ _ (hP b) _ _ _ _)

theorem templateSet_format {α : Type} {W T m M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event}
    (p : α → StripParent W T) (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (P : α → MvPolynomial (Fin 3) ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hP : ∀ b, (P b).totalDegree ≤ q) (slope : Fin m → ℝ) (ε : α → ℝ)
    (K : ℝ) (codes : Finset (ℤ × ℤ)) (b : α) (i : Fin codes.card) (copy : ℕ) :
    gfmt 6 (N ^ M + (m : ℝ) * (2 * ((q : ℝ) + 1) ^ 2 + 2)) (max D q)
      {z | (copy, z) ∈ templateSet p P q slope ε K codes b i} := by
  exact gfmt_inter ((hold b).2.2.2.2.2.2.2.2.1 copy).1
    (CoarsePlaneAssignments.assignment_format _ _ q hq (hP b) _ _ _ _ copy)

theorem parent_valid {α : Type} {W T m M M' D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event}
    (p : α → StripParent W T) (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (P : α → MvPolynomial (Fin 3) ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hP : ∀ b, (P b).totalDegree ≤ q) (slope : Fin m → ℝ) (ε : α → ℝ)
    (K : ℝ) (codes : Finset (ℤ × ℤ)) (hN : 1 ≤ N) (hM : M ≤ M') (hκ : 0 < κ)
    (hB : ∀ w, 0 ≤ B w)
    (hbudget : N ^ M + (codes.card : ℝ) *
      (N ^ M + (m : ℝ) * (2 * ((q : ℝ) + 1) ^ 2 + 2)) ≤ N ^ M')
    (a : α × Fin codes.card) :
    (parent p P q slope ε K codes a).Valid N M' (max D q) κ depth B E := by
  have hh := templateParent_valid p (templateSet p P q slope ε K codes) hold hN hM hκ hB
    (fun _ _ => inter_subset_left)
    (templateSet_measurable p P q hP slope ε K codes (fun b => (hold b).2.2.2.2.2.2.1))
    (templateSet_format p hold P q hq hP slope ε K codes) hbudget a
  simpa only [parent, max_assoc, max_self, max_eq_right (le_max_left D q)] using hh

/-- Every incidence of a plane-certified template is in its advertised
strip. The only enlargement is the explicit rounding budget ceil(1+B). -/
theorem coveredIncidences_eq {α : Type} {W T m : ℕ}
    (p : α → StripParent W T) (P : α → MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (slope : Fin m → ℝ) (ε : α → ℝ) (K B : ℝ) (codes : Finset (ℤ × ℤ)) (bins : ℕ)
    (hK : 0 < K) (hB : 0 ≤ B)
    (hvel : ∀ b l, l ∈ (p b).trajectories → |((nativeFrame (p b)).normTraj l).2 3| ≤ B)
    (a : α × Fin codes.card) :
    (refinement K B codes bins).coveredIncidences (parent p P q slope ε K codes) a =
      (parent p P q slope ε K codes a).incidences := by
  apply inter_eq_left.mpr
  intro x hx
  have hline : x.1 ∈ (p a.1).trajectories ∧
      x.1 ∈ CoarsePlaneAssignments.assignment (nativeFrame (p a.1)) (P a.1) q slope (ε a.1) K (decode codes a.2) :=
    hx.2.1
  have hstrip := CoarsePlaneAssignments.assignment_strip (nativeFrame (p a.1)) (P a.1) q slope
    (ε a.1) K B (decode codes a.2) hK hB hline.2 (hvel a.1 x.1 hline.1)
  apply mem_iUnion.mpr
  refine ⟨⟨0, by change 0 < 1; omega⟩, ?_⟩
  change |inner ℝ (Narrowing.packetVelocity _ _ _ x.1) _ - _| ≤ _
  have hround := Nat.le_ceil (1 + B)
  exact hstrip.trans (by
    change (1 + B) / K ≤ (⌈1 + B⌉₊ : ℝ) * K⁻¹
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hround (inv_nonneg.mpr hK.le))

end

end Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement
