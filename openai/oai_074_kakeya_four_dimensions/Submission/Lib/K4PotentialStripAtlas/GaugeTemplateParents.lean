/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/GaugeTemplateParents.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.SwapParent
import Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement

namespace Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing CoordinateGauges
open Submission.Lib.K4ChartLifting Submission.Lib.K4XInterface
open scoped BigOperators RealInnerProductSpace

noncomputable section

def gauge {W T : ℕ} (p : StripParent W T) (i : Fin 2) : StripParent W T :=
  if i = 0 then p else swapParent p

theorem gauge_valid {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event} {p : StripParent W T}
    (h : p.Valid N M D κ depth B E) (i : Fin 2) :
    (gauge p i).Valid N M D κ depth B E := by
  by_cases hi : i = 0
  · simpa only [gauge, if_pos hi] using h
  · simpa only [gauge, if_neg hi] using swapParent_valid h

def split (codes : Finset (ℤ × ℤ)) (i : Fin (2 * codes.card)) : Fin 2 × Fin codes.card :=
  finProdFinEquiv.symm i

def templateSet {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (b : α) (i : Fin (2 * codes.card)) : Set Line :=
  (p b).trajectories ∩ CoarsePlaneAssignments.assignment
    (PlaneTemplateRefinement.nativeFrame (gauge (p b) (split codes i).1))
    (P b (split codes i).1) q slope (ε b (split codes i).1) K
    (PlaneTemplateRefinement.decode codes (split codes i).2)

/-- Priority runs over both gauges together, so assigned whole trajectories
are disjoint even when both coordinate gauges certify the same line. -/
def parent {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (a : α × Fin (2 * codes.card)) : StripParent W T :=
  gauge (templateParent p (templateSet p P q slope ε K codes) a) (split codes a.2).1

theorem parent_world {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (a : α × Fin (2 * codes.card)) :
    (parent p P q slope ε K codes a).world = (p a.1).world := by
  unfold parent gauge
  split_ifs <;> rfl

theorem parent_trajectories {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (a : α × Fin (2 * codes.card)) :
    (parent p P q slope ε K codes a).trajectories =
      (templateParent p (templateSet p P q slope ε K codes) a).trajectories := by
  unfold parent gauge
  split_ifs <;> rfl

theorem parent_incidences {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (a : α × Fin (2 * codes.card)) :
    (parent p P q slope ε K codes a).incidences =
      (templateParent p (templateSet p P q slope ε K codes) a).incidences := by
  unfold parent gauge
  split_ifs <;> rfl

theorem parent_nativeFrame {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (a : α × Fin (2 * codes.card)) :
    PlaneTemplateRefinement.nativeFrame (parent p P q slope ε K codes a) =
      PlaneTemplateRefinement.nativeFrame (gauge (p a.1) (split codes a.2).1) := by
  unfold parent gauge
  split_ifs <;> rfl

theorem templateSet_measurable {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (hA : ∀ b, MeasurableSet (p b).trajectories) (b : α) (i : Fin (2 * codes.card)) :
    MeasurableSet (templateSet p P q slope ε K codes b i) :=
  (hA b).inter (CoarsePlaneAssignments.measurableSet_assignment _ _ _ (hP b _) _ _ _ _)

theorem templateSet_format {α : Type} {W T m M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event}
    (p : α → StripParent W T) (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (b : α) (i : Fin (2 * codes.card)) (copy : ℕ) :
    gfmt 6 (N ^ M + (m : ℝ) * (2 * ((q : ℝ) + 1) ^ 2 + 2)) (max D q)
      {z | (copy, z) ∈ templateSet p P q slope ε K codes b i} :=
  gfmt_inter ((hold b).2.2.2.2.2.2.2.2.1 copy).1
    (CoarsePlaneAssignments.assignment_format _ _ q hq (hP b _) _ _ _ _ copy)

theorem parent_valid {α : Type} {W T m M M' D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event}
    (p : α → StripParent W T) (hold : ∀ b, (p b).Valid N M D κ depth B E)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (hN : 1 ≤ N) (hM : M ≤ M') (hκ : 0 < κ) (hB : ∀ w, 0 ≤ B w)
    (hbudget : N ^ M + (2 * codes.card : ℝ) *
      (N ^ M + (m : ℝ) * (2 * ((q : ℝ) + 1) ^ 2 + 2)) ≤ N ^ M')
    (a : α × Fin (2 * codes.card)) :
    (parent p P q slope ε K codes a).Valid N M' (max D q) κ depth B E := by
  have hh := templateParent_valid p (templateSet p P q slope ε K codes) hold hN hM hκ hB
    (fun _ _ => inter_subset_left)
    (templateSet_measurable p P q hP slope ε K codes (fun b => (hold b).2.2.2.2.2.2.1))
    (templateSet_format p hold P q hq hP slope ε K codes) (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbudget) a
  have hh' : (templateParent p (templateSet p P q slope ε K codes) a).Valid N M' (max D q) κ depth B E := by
    simpa only [max_assoc, max_self, max_eq_right (le_max_left D q)] using hh
  exact gauge_valid hh' _

theorem parent_disjoint {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (hdisj : ∀ b b', b ≠ b' → (p b).world = (p b').world →
      (p b).timeIndex = (p b').timeIndex → Disjoint (p b).trajectories (p b').trajectories)
    {a a' : α × Fin (2 * codes.card)} (hne : a ≠ a')
    (hw : (p a.1).world = (p a'.1).world) (ht : (p a.1).timeIndex = (p a'.1).timeIndex) :
    Disjoint (parent p P q slope ε K codes a).trajectories
      (parent p P q slope ε K codes a').trajectories := by
  rw [parent_trajectories, parent_trajectories]
  exact templateParent_disjoint p (templateSet p P q slope ε K codes)
    (fun _ _ => inter_subset_left) hdisj hne hw ht

/-- Both gauges together retain exactly the original mass of the covered
whole trajectories. A gauge choice introduces no mass or denominator loss. -/
theorem sum_parent_measure {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (hA : ∀ b, MeasurableSet (p b).trajectories)
    (hF : ∀ b, MeasurableSet (p b).incidences) (μ : Measure Event) (b : α) :
    (∑ i, μ (parent p P q slope ε K codes (b, i)).incidences) =
      μ ((p b).incidences ∩ Prod.fst ⁻¹' (⋃ i, templateSet p P q slope ε K codes b i)) := by
  simp only [parent_incidences]
  exact sum_templateParent_incidence_measure p (templateSet p P q slope ε K codes)
    (templateSet_measurable p P q hP slope ε K codes hA) hF μ b

def refinement {α : Type} (K U : ℝ) (codes : Finset (ℤ × ℤ)) (bins : ℕ) :
    StripRefinement (α × Fin (2 * codes.card)) where
  count := 1
  bins := bins
  normalBudget := ⌈1 + U⌉₊
  radius := K⁻¹
  normal := fun a _ => CoarsePlaneAssignments.normal K
    (PlaneTemplateRefinement.decode codes (split codes a.2).2)
  tangent := fun a _ => CoarsePlaneAssignments.tangent K
    (PlaneTemplateRefinement.decode codes (split codes a.2).2)
  offset := fun a _ => CoarsePlaneAssignments.offset K
    (PlaneTemplateRefinement.decode codes (split codes a.2).2)

/-- Every retained two-gauge template incidence is in its one advertised
velocity strip, before the midpoint assignment. -/
theorem coveredIncidences_eq {α : Type} {W T m : ℕ}
    (p : α → StripParent W T) (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : α → Fin 2 → ℝ)
    (K U : ℝ) (codes : Finset (ℤ × ℤ)) (bins : ℕ) (hK : 0 < K) (hU : 0 ≤ U)
    (hvel : ∀ b i l, l ∈ (p b).trajectories →
      |((PlaneTemplateRefinement.nativeFrame (gauge (p b) i)).normTraj l).2 3| ≤ U)
    (a : α × Fin (2 * codes.card)) :
    (refinement K U codes bins).coveredIncidences (parent p P q slope ε K codes) a =
      (parent p P q slope ε K codes a).incidences := by
  apply inter_eq_left.mpr
  intro x hx
  have hx' := hx
  rw [parent_incidences] at hx'
  have hline : x.1 ∈ (p a.1).trajectories ∧
      x.1 ∈ CoarsePlaneAssignments.assignment
        (PlaneTemplateRefinement.nativeFrame (gauge (p a.1) (split codes a.2).1))
        (P a.1 (split codes a.2).1) q slope (ε a.1 (split codes a.2).1) K
        (PlaneTemplateRefinement.decode codes (split codes a.2).2) := hx'.2.1
  have hstrip := CoarsePlaneAssignments.assignment_strip
    (PlaneTemplateRefinement.nativeFrame (gauge (p a.1) (split codes a.2).1))
    (P a.1 (split codes a.2).1) q slope (ε a.1 (split codes a.2).1) K U
    (PlaneTemplateRefinement.decode codes (split codes a.2).2)
    hK hU hline.2 (hvel a.1 _ x.1 hline.1)
  have he := congrArg (fun F : Frame => packetVelocity F.q F.D F.u x.1)
    (parent_nativeFrame p P q slope ε K codes a)
  apply mem_iUnion.mpr
  refine ⟨⟨0, by change 0 < 1; omega⟩, ?_⟩
  change |inner ℝ (packetVelocity (((2 : ℝ) ^ T)⁻¹)
    (parent p P q slope ε K codes a).frame (parent p P q slope ε K codes a).velocity x.1)
    (CoarsePlaneAssignments.normal K (PlaneTemplateRefinement.decode codes (split codes a.2).2)) -
    CoarsePlaneAssignments.offset K (PlaneTemplateRefinement.decode codes (split codes a.2).2)| ≤ _
  change packetVelocity (((2 : ℝ) ^ T)⁻¹) (parent p P q slope ε K codes a).frame
    (parent p P q slope ε K codes a).velocity x.1 = _ at he
  rw [he]
  exact hstrip.trans (by
    change (1 + U) / K ≤ (⌈1 + U⌉₊ : ℝ) * K⁻¹
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil (1 + U)) (inv_nonneg.mpr hK.le))

end

end Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
