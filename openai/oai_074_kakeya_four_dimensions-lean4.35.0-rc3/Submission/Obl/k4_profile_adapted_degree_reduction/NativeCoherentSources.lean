import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentTemplateGeometry
import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateWidthPowers
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeTemplateLists

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open scoped RealInnerProductSpace

noncomputable section

def globalTemplateMenuConstant (q : ℕ) (hq : 2 ≤ q) : ℝ :=
  Classical.choose (active_template_menu_card q hq)

theorem globalTemplateMenuConstant_pos (q : ℕ) (hq : 2 ≤ q) :
    0 < globalTemplateMenuConstant q hq :=
  (Classical.choose_spec (active_template_menu_card q hq)).1

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The nonflat potential controls a GLOBAL active template menu for every
actual original fragment, independently of all observation lists. -/
theorem AtlasData.Valid.native_active_template_menu_card
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) {n : ℕ} (hn : 0 < n)
    {K : ℝ} (hK : 1 ≤ K) (hK4 : 4*Nk^α ≤ K)
    (ε : Fin d.C₂ → ℝ) (hε : ∀ b, 0 ≤ ε b)
    (hlarge : ∀ b, (d.F₂ b).Nonempty →
      globalTemplateMenuConstant q hq*K^(2*q*(q+1))*(1+2*Nk^α)^(2*q*(q+1))*ε b <
        d.higherMass T j b) (S : Fin d.C₂ → Set Ev) :
    ∀ b, (activeTemplateMenu (d.stripParent T γ j R hj) (d.nativePotential T j)
      q (FiniteSlopePalette.slope n) (fun b _ => ε b) K
      (FiniteSlopePalette.codeRange K (2*Nk^α)) S b).card ≤ 18*q := by
  have hdeg : ∀ b i, (d.nativePotential T j b i).totalDegree ≤ q := by
    intro b i
    exact (NormalizedPotentialTests.normPotential_degree _ _).trans
      ((hd.2.2.2.2.2.2.2.2.1 b).2.2.2.2.2.2.1)
  apply (Classical.choose_spec (active_template_menu_card q hq)).2
    (d.stripParent T γ j R hj) (hd.stripParent_valid hj) (Real.one_le_rpow hN hα)
    (d.nativePotential T j) hdeg (FiniteSlopePalette.slope n)
    (FiniteSlopePalette.slope_abs_le_one hn) (fun b _ => ε b) K
    (FiniteSlopePalette.codeRange K (2*Nk^α)) S hK hK4 (fun b _ => hε b)
  intro b hb i
  rw [d.higherMass_gauge T j b i]
  exact hlarge b hb

/-- An actual nonflat two-gauge template cover yields ONE coherent unit strip
per fragment, measured inside the SAME original terminal residual. -/
theorem AtlasData.Valid.coherent_sources_of_template_mass
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) {n : ℕ} (hn : 0 < n)
    {K : ℝ} (hK : 1 ≤ K) (hK4 : 4*Nk^α ≤ K)
    (ε : Fin d.C₂ → ℝ) (hε : ∀ b, 0 ≤ ε b)
    (hlarge : ∀ b, (d.F₂ b).Nonempty →
      globalTemplateMenuConstant q hq*K^(2*q*(q+1))*(1+2*Nk^α)^(2*q*(q+1))*ε b <
        d.higherMass T j b) (hH : ∀ w, MeasurableSet (H w))
    {floor : ENNReal}
    (hmass : floor ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * ∑ i,
      ((ν (γ (d.Χ b))).prod volume)
        ((GaugeTemplateParents.parent (d.stripParent T γ j R hj)
          (d.nativePotential T j) q (FiniteSlopePalette.slope n) (fun b _ => ε b)
          K (FiniteSlopePalette.codeRange K (2*Nk^α)) (b,i)).incidences ∩ H (γ (d.Χ b)))) :
    ∃ (V : Fin d.C₂ → Set Ev) (normal : Fin d.C₂ → P2) (offset : Fin d.C₂ → ℝ),
      (∀ b, MeasurableSet (V b)) ∧ (∀ b, V b ⊆ d.F₂ b ∩ H (γ (d.Χ b))) ∧
      (∀ b, ‖normal b‖ = 1) ∧
      (∀ b x, x ∈ V b →
        |inner ℝ (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) x.1)
          (normal b)-offset b| ≤ (1+2*Nk^α)/K) ∧
      floor ≤ (18*q : ℕ)*∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
        ((ν (γ (d.Χ b))).prod volume) (V b) := by
  classical
  let p := d.stripParent T γ j R hj
  let P := d.nativePotential T j
  let codes := FiniteSlopePalette.codeRange K (2*Nk^α)
  have hp := hd.stripParent_valid hj
  have hP : ∀ b i, (P b i).totalDegree ≤ q := by
    intro b i
    exact (NormalizedPotentialTests.normPotential_degree _ _).trans
      ((hd.2.2.2.2.2.2.2.2.1 b).2.2.2.2.2.2.1)
  have hcard := hd.native_active_template_menu_card hq hN hα hj hn hK hK4 ε hε hlarge
    (fun b => H (γ (d.Χ b)))
  obtain ⟨V,normal,offset,hVm,hVF,hnorm,hstrip,hselect⟩ := exists_coherent_template_sources
    p P q (FiniteSlopePalette.slope n) (fun b _ => ε b) K (2*Nk^α) codes
    (fun b => H (γ (d.Χ b))) (fun b => (ν (γ (d.Χ b))).prod volume)
    (zero_lt_one.trans_le hK) (by positivity)
    (fun b i l hl => hd.native_gauge_velocity_bound hj (Real.one_le_rpow hN hα) b i l hl)
    (fun b => hH _) (gauge_template_incidence_measurable p P q hP _ _ K codes
      (fun b => (hp b).2.2.2.2.2.2.1) (fun b => (hp b).2.2.2.2.2.2.2.1)) hcard
  refine ⟨V,normal,offset,hVm,hVF,hnorm,hstrip,hmass.trans ?_⟩
  calc
    _ ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * ((18*q : ℕ)*
        ((ν (γ (d.Χ b))).prod volume) (V b)) :=
      Finset.sum_le_sum (fun b _ => mul_le_mul' le_rfl (hselect b))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
