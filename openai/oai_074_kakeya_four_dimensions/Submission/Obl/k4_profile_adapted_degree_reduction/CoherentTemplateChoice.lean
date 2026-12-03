import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateTerminalLists
import Submission.Obl.k4_profile_adapted_degree_reduction.BoundedMenuSelection

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.Narrowing

noncomputable section

open Classical in
def activeTemplateMenu {ι : Type} [Fintype ι] {W T n : ℕ}
    (p : ι → StripParent W T) (P : ι → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin n → ℝ) (ε : ι → Fin 2 → ℝ) (K : ℝ)
    (codes : Finset (ℤ × ℤ)) (S : ι → Set Ev) (b : ι) : Finset (Fin (2*codes.card)) :=
  Finset.univ.filter fun i =>
    ((GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b).Nonempty

/-- There are only `18q` active GLOBAL plane labels per fragment, even
before restricting to an observation or an original deep packet. -/
theorem active_template_menu_card (q : ℕ) (hq : 2 ≤ q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {ι : Type} [Fintype ι] {W T n M D : ℕ}
      {N κ depth : ℝ} {B : Fin W → ℝ} {E : Fin W → Set Ev}
      (p : ι → StripParent W T), (∀ b, (p b).Valid N M D κ depth B E) →
      1 ≤ κ → ∀ (P : ι → Fin 2 → MvPolynomial (Fin 3) ℝ),
      (∀ b i, (P b i).totalDegree ≤ q) →
      ∀ (slope : Fin n → ℝ), (∀ i, |slope i| ≤ 1) →
      ∀ (ε : ι → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)) (S : ι → Set Ev),
      1 ≤ K → 4*κ ≤ K → (∀ b i, 0 ≤ ε b i) →
      (∀ b, (p b).incidences.Nonempty → ∀ i,
        C₀*K^(2*q*(q+1))*(1+2*κ)^(2*q*(q+1))*ε b i <
          Submission.Lib.K4ChartLifting.coeffL1 (PlaneTailTransport.higherPart (P b i))) →
      ∀ b, (activeTemplateMenu p P q slope ε K codes S b).card ≤ 18*q := by
  obtain ⟨C₀,hC₀,hMenu⟩ := GaugeTemplateParents.global_parentMenu_card_of_valid q hq
  refine ⟨C₀,hC₀,?_⟩
  intro ι _ W T n M D N κ depth B E p hp hκ P hP slope hslope ε K codes S hK hκK hε hlarge b
  classical
  by_cases hb : (p b).incidences.Nonempty
  · have hbound := hMenu p hp hκ P hP slope hslope ε K codes (S b) {b} hK hκK
      (fun b' _ i => hε b' i)
      (fun b' hb' i => by simpa only [Finset.mem_singleton.mp hb'] using hlarge b hb i)
    have hinj : Function.Injective (fun i : Fin (2*codes.card) => (b,i)) :=
      fun _ _ h => congrArg Prod.snd h
    calc
      _ = ((activeTemplateMenu p P q slope ε K codes S b).image (fun i => (b,i))).card := by
        rw [Finset.card_image_of_injective _ hinj]
      _ ≤ (GaugeTemplateParents.parentMenu p P q slope ε K codes (S b) {b}).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
        exact mem_template_menu_of_original p P q slope ε K codes (S b) {b} (b,i) x
          (by simp) hx
      _ ≤ 18*q := by simpa only [Finset.card_singleton, one_mul] using hbound
  · have hempty : activeTemplateMenu p P q slope ε K codes S b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hi).2
      have hxold := hx.1
      rw [GaugeTemplateParents.parent_incidences] at hxold
      exact hb ⟨x,hxold.1⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- One actual template per fragment retains a fixed fraction of its whole
original covered mass; empty fragments cost nothing. -/
theorem choose_one_template_per_fragment {ι : Type} [Fintype ι] {W T n : ℕ}
    (p : ι → StripParent W T) (P : ι → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin n → ℝ) (ε : ι → Fin 2 → ℝ) (K : ℝ)
    (codes : Finset (ℤ × ℤ)) (S : ι → Set Ev) (μ : ι → Measure Ev)
    (hcard : ∀ b, (activeTemplateMenu p P q slope ε K codes S b).card ≤ 18*q) :
    ∃ select : ι → Option (Fin (2*codes.card)),
      ∀ b, (∑ i, μ b ((GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b)) ≤
        (18*q : ℕ)*μ b ((select b).elim ∅
          (fun i => (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b)) := by
  classical
  obtain ⟨select,hselect⟩ := exists_optional_bounded_menu_selection
    (activeTemplateMenu p P q slope ε K codes S)
    (fun b i => μ b ((GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b))
    (18*q) hcard (fun b i hi => by
      have hh : ¬((GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b).Nonempty := by
        simpa only [activeTemplateMenu, Finset.mem_filter, Finset.mem_univ, true_and] using hi
      rw [Set.not_nonempty_iff_eq_empty.mp hh, measure_empty])
  refine ⟨select,fun b => ?_⟩
  have hh := hselect b
  cases hs : select b with
  | none => simpa only [hs, Option.elim_none, measure_empty, mul_zero] using hh
  | some i => simpa only [hs, Option.elim_some] using hh

end
end Submission.Obl.k4_profile_adapted_degree_reduction
