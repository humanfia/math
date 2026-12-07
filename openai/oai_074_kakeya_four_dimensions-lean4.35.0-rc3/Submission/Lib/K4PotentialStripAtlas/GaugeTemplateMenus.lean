/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/GaugeTemplateMenus.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
import Submission.Lib.K4PotentialStripAtlas.TemplateNearbyMenus

namespace Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing CoordinateGauges
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

open Classical in
def packedMenu {c : ℕ} (menu : Fin 2 → Finset (Fin c)) : Finset (Fin (2 * c)) :=
  (Finset.univ.sigma menu).image (fun a => finProdFinEquiv (a.1, a.2))

theorem mem_packedMenu {c : ℕ} (menu : Fin 2 → Finset (Fin c)) (i : Fin (2 * c)) :
    i ∈ packedMenu menu ↔ (finProdFinEquiv.symm i).2 ∈ menu (finProdFinEquiv.symm i).1 := by
  classical
  constructor
  · intro hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    simpa only [Equiv.symm_apply_apply] using (Finset.mem_sigma.mp ha).2
  · intro hi
    apply Finset.mem_image.mpr
    refine ⟨⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
    exact finProdFinEquiv.apply_symm_apply i

theorem packedMenu_card {c Q : ℕ} (menu : Fin 2 → Finset (Fin c))
    (h : ∀ i, (menu i).card ≤ Q) : (packedMenu menu).card ≤ 2 * Q := by
  classical
  apply Finset.card_image_le.trans
  simp only [Finset.card_sigma]
  calc
    _ ≤ ∑ _i : Fin 2, Q := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

open Classical in
def parentMenu {α : Type} [DecidableEq α] {W T m : ℕ}
    (p : α → StripParent W T) (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : α → Fin 2 → ℝ) (K : ℝ)
    (codes : Finset (ℤ × ℤ)) (S : Set Event) (oldList : Finset α) :
    Finset (α × Fin (2 * codes.card)) :=
  (oldList.sigma (fun b => packedMenu (fun i => PlaneTemplateRefinement.nearbyPlanes
    (fun b => gauge (p b) i) (fun b => P b i) q slope (fun b => ε b i) K codes S b))).image
      (fun a => (a.1, a.2))

/-- Both coordinate gauges together cost at most twice the actual local
plane bound. The original finite parent list is the only other factor. -/
theorem parentMenu_card {α : Type} [DecidableEq α] {W T m Q : ℕ}
    (p : α → StripParent W T) (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : α → Fin 2 → ℝ) (K : ℝ)
    (codes : Finset (ℤ × ℤ)) (S : Set Event) (oldList : Finset α)
    (hplanes : ∀ b ∈ oldList, ∀ i : Fin 2,
      (PlaneTemplateRefinement.nearbyPlanes (fun b => gauge (p b) i)
        (fun b => P b i) q slope (fun b => ε b i) K codes S b).card ≤ Q) :
    (parentMenu p P q slope ε K codes S oldList).card ≤ oldList.card * (2 * Q) := by
  classical
  apply Finset.card_image_le.trans
  simp only [Finset.card_sigma]
  calc
    _ ≤ ∑ _b ∈ oldList, 2 * Q := Finset.sum_le_sum (fun b hb => packedMenu_card _ (hplanes b hb))
    _ = _ := by simp

/-- Every actual incidence meeting S predicts its two-gauge plane parent
from the original old-parent menu. This applies to an observation fiber or
an entire original fine packet. -/
theorem mem_parentMenu {α : Type} [DecidableEq α] {W T m : ℕ}
    (p : α → StripParent W T) (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : α → Fin 2 → ℝ) (K : ℝ)
    (codes : Finset (ℤ × ℤ)) (S : Set Event) (oldList : Finset α)
    (hknown : ∀ b x, x ∈ (p b).incidences ∩ S → b ∈ oldList)
    (a : α × Fin (2 * codes.card)) (x : Event)
    (hx : x ∈ (parent p P q slope ε K codes a).incidences ∩ S) :
    a ∈ parentMenu p P q slope ε K codes S oldList := by
  classical
  have hx' := hx.1
  rw [parent_incidences] at hx'
  have hb := hknown a.1 x ⟨hx'.1, hx.2⟩
  apply Finset.mem_image.mpr
  refine ⟨⟨a.1, a.2⟩, Finset.mem_sigma.mpr ⟨hb, ?_⟩, rfl⟩
  apply (mem_packedMenu _ a.2).mpr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, x, ?_, hx'.2.1.2⟩
  change x ∈ (gauge (p a.1) (split codes a.2).1).incidences ∩ S
  unfold gauge
  split_ifs <;> exact ⟨hx'.1, hx.2⟩

end

end Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
