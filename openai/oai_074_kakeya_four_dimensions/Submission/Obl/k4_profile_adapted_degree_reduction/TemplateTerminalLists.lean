import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Lib.K4PotentialStripAtlas.NativeChartBounds
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMultiplicity

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4ChartLifting Submission.Lib.K4XInterface

noncomputable section

open Classical in
/-- The terminal list records the actual incidences of each two-gauge plane
parent, retaining the original world and observation. -/
def templateTerminalList {α : Type} [Fintype α] {W T m : ℕ}
    (p : α → StripParent W T) (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : α → Fin 2 → ℝ) (K : ℝ)
    (codes : Finset (ℤ × ℤ)) (B : Fin W → ℝ) (aL : ℝ)
    (w : Fin W) (o : EuclideanSpace ℝ (Fin 3) × ℤ) :
    Finset (α × Fin (2 * codes.card)) :=
  Finset.univ.filter fun a =>
    (GaugeTemplateParents.parent p P q slope ε K codes a).world = w ∧
      ∃ x ∈ (GaugeTemplateParents.parent p P q slope ε K codes a).incidences,
        gobs (B w) aL x = o

/-- Only the original listed label at the actual incidence is needed to
locate its plane parent in the finite global menu. -/
theorem mem_template_menu_of_original {α : Type} [DecidableEq α] {W T m : ℕ}
    (p : α → StripParent W T) (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : α → Fin 2 → ℝ) (K : ℝ)
    (codes : Finset (ℤ × ℤ)) (S : Set Ev) (oldList : Finset α)
    (a : α × Fin (2 * codes.card)) (x : Ev)
    (hb : a.1 ∈ oldList)
    (hx : x ∈ (GaugeTemplateParents.parent p P q slope ε K codes a).incidences ∩ S) :
    a ∈ GaugeTemplateParents.parentMenu p P q slope ε K codes S oldList := by
  classical
  have hx' := hx.1
  rw [GaugeTemplateParents.parent_incidences] at hx'
  apply Finset.mem_image.mpr
  refine ⟨⟨a.1, a.2⟩, Finset.mem_sigma.mpr ⟨hb, ?_⟩, rfl⟩
  apply (GaugeTemplateParents.mem_packedMenu _ a.2).mpr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, x, ?_, hx'.2.1.2⟩
  change x ∈ (GaugeTemplateParents.gauge (p a.1)
    (GaugeTemplateParents.split codes a.2).1).incidences ∩ S
  unfold GaugeTemplateParents.gauge
  split_ifs <;> exact ⟨hx'.1, hx.2⟩

/-- Nonflatness bounds every actual terminal list globally. No occupied base
cell count or velocity palette enters the list size. -/
theorem template_terminal_list_card (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α] {W T m M D : ℕ}
      {N κ depth aL : ℝ} {B : Fin W → ℝ} {E : Fin W → Set Ev}
      (p : α → StripParent W T), (∀ b, (p b).Valid N M D κ depth B E) →
      1 ≤ κ → ∀ (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ),
      (∀ b i, (P b i).totalDegree ≤ q) →
      ∀ (slope : Fin m → ℝ), (∀ i, |slope i| ≤ 1) →
      ∀ (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)),
      1 ≤ K → 4 * κ ≤ K → (∀ b i, 0 ≤ ε b i) →
      (∀ b i, C * K ^ (2 * q * (q + 1)) * (1 + 2 * κ) ^ (2 * q * (q + 1)) *
        ε b i < coeffL1 (PlaneTailTransport.higherPart (P b i))) →
      ∀ (oldList : Fin W → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset α),
      (∀ b x, x ∈ (p b).incidences →
        b ∈ oldList (p b).world (gobs (B (p b).world) aL x)) →
      ∀ w o, (templateTerminalList p P q slope ε K codes B aL w o).card ≤
        (oldList w o).card * (18 * q) := by
  obtain ⟨C, hC, hmenu⟩ := GaugeTemplateParents.global_parentMenu_card_of_valid q hq
  refine ⟨C, hC, ?_⟩
  intro α inst W T m M D N κ depth aL B E p hp hκ P hP slope hslope ε K codes
    hK hκK hε hlarge oldList hknown w o
  classical
  let S : Set Ev := {x | gobs (B w) aL x = o}
  apply le_trans (Finset.card_le_card ?_)
    (hmenu p hp hκ P hP slope hslope ε K codes S (oldList w o) hK hκK
      (fun b _ i => hε b i) (fun b _ i => hlarge b i))
  intro a ha
  obtain ⟨hw, x, hx, ho⟩ := (Finset.mem_filter.mp ha).2
  have hw' : (p a.1).world = w := by
    simpa only [GaugeTemplateParents.parent_world] using hw
  have hinc := hx
  rw [GaugeTemplateParents.parent_incidences] at hinc
  have hb := hknown a.1 x hinc.1
  have ho' : gobs (B (p a.1).world) aL x = o := by simpa only [hw'] using ho
  rw [ho', hw'] at hb
  exact mem_template_menu_of_original p P q slope ε K codes S (oldList w o) a x hb ⟨hx, ho⟩

/-- Empty original sources never contribute a terminal plane label.  Thus
nonflatness is needed only on labels that carry actual incidences, as after
masking a selected large-tail subatlas. -/
theorem template_terminal_list_card_of_nonempty (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α] {W T m M D : ℕ}
      {N κ depth aL : ℝ} {B : Fin W → ℝ} {E : Fin W → Set Ev}
      (p : α → StripParent W T), (∀ b, (p b).Valid N M D κ depth B E) →
      1 ≤ κ → ∀ (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ),
      (∀ b i, (P b i).totalDegree ≤ q) →
      ∀ (slope : Fin m → ℝ), (∀ i, |slope i| ≤ 1) →
      ∀ (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)),
      1 ≤ K → 4 * κ ≤ K → (∀ b i, 0 ≤ ε b i) →
      (∀ b, (p b).incidences.Nonempty → ∀ i,
        C * K ^ (2 * q * (q + 1)) * (1 + 2 * κ) ^ (2 * q * (q + 1)) *
          ε b i < coeffL1 (PlaneTailTransport.higherPart (P b i))) →
      ∀ (oldList : Fin W → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset α),
      (∀ b x, x ∈ (p b).incidences →
        b ∈ oldList (p b).world (gobs (B (p b).world) aL x)) →
      ∀ w o, (templateTerminalList p P q slope ε K codes B aL w o).card ≤
        (oldList w o).card * (18 * q) := by
  obtain ⟨C, hC, hmenu⟩ := GaugeTemplateParents.global_parentMenu_card_of_valid q hq
  refine ⟨C, hC, ?_⟩
  intro α inst W T m M D N κ depth aL B E p hp hκ P hP slope hslope ε K codes
    hK hκK hε hlarge oldList hknown w o
  classical
  let S : Set Ev := {x | gobs (B w) aL x = o}
  let active := (oldList w o).filter fun b => (p b).incidences.Nonempty
  apply le_trans (Finset.card_le_card ?_)
    ((hmenu p hp hκ P hP slope hslope ε K codes S active hK hκK
      (fun b _ i => hε b i)
      (fun b hb i => hlarge b (Finset.mem_filter.mp hb).2 i)).trans
        (Nat.mul_le_mul_right (18 * q) (Finset.card_filter_le _ _)))
  intro a ha
  obtain ⟨hw, x, hx, ho⟩ := (Finset.mem_filter.mp ha).2
  have hw' : (p a.1).world = w := by
    simpa only [GaugeTemplateParents.parent_world] using hw
  have hinc := hx
  rw [GaugeTemplateParents.parent_incidences] at hinc
  have hb := hknown a.1 x hinc.1
  have ho' : gobs (B (p a.1).world) aL x = o := by simpa only [hw'] using ho
  rw [ho', hw'] at hb
  have hactive : a.1 ∈ active := Finset.mem_filter.mpr ⟨hb, x, hinc.1⟩
  exact mem_template_menu_of_original p P q slope ε K codes S active a x hactive ⟨hx, ho⟩

open Classical in
/-- Midpoint refinement multiplies the preceding actual plane list by its
explicit bounded local list. The ambient number of midpoint bins is free. -/
theorem refined_template_terminal_list_card
    {α : Type} [Fintype α] {W T m M D : ℕ}
    {N κ depth aL K : ℝ} {B : Fin W → ℝ} {E : Fin W → Set Ev}
    (p : α → StripParent W T) (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : α → Fin 2 → ℝ)
    (codes : Finset (ℤ × ℤ)) (bins : ℕ)
    (hp : ∀ a, (GaugeTemplateParents.parent p P q slope ε K codes a).Valid
      N M D κ depth B E)
    (hK : 0 < K)
    (oldList : Fin W → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset α)
    (hlist : ∀ w o,
      (templateTerminalList p P q slope ε K codes B aL w o).card ≤
        (oldList w o).card * (18 * q)) (w : Fin W)
    (o : EuclideanSpace ℝ (Fin 3) × ℤ) :
    (Finset.univ.filter (fun a : (GaugeTemplateParents.refinement
        (α := α) K (2 * κ) codes bins).Label =>
      (GaugeTemplateParents.parent p P q slope ε K codes a.1).world = w ∧
      ∃ x ∈ (GaugeTemplateParents.refinement K (2 * κ) codes bins).incidence
        (GaugeTemplateParents.parent p P q slope ε K codes) a, gobs (B w) aL x = o)).card ≤
      (oldList w o).card * (18 * q) * (2 * ⌈1 + 2 * κ⌉₊ + 1) := by
  classical
  let pt := GaugeTemplateParents.parent p P q slope ε K codes
  let ref := GaugeTemplateParents.refinement (α := α) K (2 * κ) codes bins
  have hknown (a) (x : Ev) (hx : x ∈ (pt a).incidences) :
      a ∈ templateTerminalList p P q slope ε K codes B aL (pt a).world
        (gobs (B (pt a).world) aL x) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, x, hx, rfl⟩
  have hh := ref.observation_multiplicity pt hp (inv_pos.mpr hK)
    (templateTerminalList p P q slope ε K codes B aL) hknown w o
  apply hh.trans
  simpa only [ref, GaugeTemplateParents.refinement, one_mul] using
    Nat.mul_le_mul_right (2 * ⌈1 + 2 * κ⌉₊ + 1) (hlist w o)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
