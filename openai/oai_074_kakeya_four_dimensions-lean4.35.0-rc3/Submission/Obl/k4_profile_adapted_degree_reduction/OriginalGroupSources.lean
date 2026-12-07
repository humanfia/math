import Submission.Obl.k4_profile_adapted_degree_reduction.GeneralPreparation
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowStateCertificates
import Submission.Lib.K4PotentialGroupSources.FiniteInterceptFamily

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialGroupSources

noncomputable section

open Classical in
/-- Actual parent/intercept lists read from the original terminal observation. -/
def AtlasData.groupList {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (R : Fin C → Po) (γ : Fin C → Fin W)
    (B : Fin W → ℝ) (aL width : ℝ) (G : Finset ℤ) (w : Fin W) (o : Ob) :
    Finset (Fin d.C₂ × G) :=
  OwnInterceptMenus.labelMenu Prod.fst (fun i => (i.2 : ℤ)) (d.lst₂ w o)
    (fun a => R (d.Χ a)) d.P₂ (fun a => B (γ (d.Χ a))) (fun _ => aL) (fun _ => width) o

/-- The true intercept group of one selected atlas label. -/
def AtlasData.groupSource {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (R : Fin C → Po) (γ : Fin C → Fin W)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (keep : Fin d.C₂ → Prop) (H : Fin W → Set Ev) (width : ℝ)
    (G : Finset ℤ) (a : Fin d.C₂ × G) : Set Ev :=
  OriginalInterceptGroups.familySource (d.stripParent T γ j R hj) d.P₂ (fun _ => width)
    (d.selectedEvents keep γ H) Prod.fst (fun i : Fin d.C₂ × G => (i.2 : ℤ)) a

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The literal atlas fit, at its own original left endpoint. -/
theorem AtlasData.Valid.own_intercept_fit
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂)
    (l : Ln) (hl : l ∈ d.A₂ b) (t : ℝ)
    (ht : t ∈ Icc (d.stripParent T γ j R hj b).start
      ((d.stripParent T γ j R hj b).start + ((2 : ℝ)^T d.i)⁻¹)) :
    |MvPolynomial.eval (Submission.Lib.K4PotentialPlaneMenus.point l t) (R (d.Χ b)) -
      MvPolynomial.eval (fun a : Fin 3 => Submission.Lib.K4PotentialPlaneMenus.point l t a.castSucc) (d.P₂ b) -
      OwnInterceptMenus.intercept (R (d.Χ b)) (d.P₂ b) (d.stripParent T γ j R hj b).start l| ≤
        d.originalFitError Nk r T α e := by
  rw [d.stripParent_end T γ j R hj b] at ht
  exact (hd.2.2.2.2.2.2.2.2.1 b).2.2.2.2.2.2.2.2 l hl t ht

/-- A finite common catalogue exists without charging its size. -/
theorem AtlasData.Valid.exists_group_catalogue
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) {width : ℝ} (hw : 0 < width) :
    ∃ G : Finset ℤ, ∀ a p, p ∈ d.F₂ a →
      OriginalInterceptGroups.code (d.stripParent T γ j R hj a) (d.P₂ a) width p ∈ G :=
  OriginalInterceptGroups.exists_common_catalogue (d.stripParent T γ j R hj)
    (fun a => hd.stripParent hN hB hj a) d.P₂ (fun _ => width) (fun _ => hw)

/-- Actual selected group sources are measurable under the unchanged law. -/
theorem AtlasData.Valid.groupSource_measurable
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    (width : ℝ) (G : Finset ℤ) (a : Fin d.C₂ × G) :
    MeasurableSet (d.groupSource T j R γ hj keep H width G a) :=
  (hd.selectedEvents_measurable keep hH a.1).inter
    (OriginalInterceptGroups.measurableSet_source _ _ _ _
      (hd.2.2.2.2.2.2.2.2.1 a.1).2.1.2.2.2.2.2.2.2.1)

/-- Only three group codes are possible for each original terminal label. -/
theorem AtlasData.groupList_card {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (R : Fin C → Po) (γ : Fin C → Fin W)
    (B : Fin W → ℝ) (aL width : ℝ) (G : Finset ℤ) (w : Fin W) (o : Ob) :
    (d.groupList T j R γ B aL width G w o).card ≤ 3 * (d.lst₂ w o).card :=
  OwnInterceptMenus.labelMenu_card Prod.fst (fun i : Fin d.C₂ × G => (i.2 : ℤ))
    (OriginalInterceptGroups.canonical_key_injective G) _ _ _ _ _ _ o

/-- Group prediction is manufactured from the actual whole-block own fit and
the actual chart derivative bounds. -/
theorem AtlasData.Valid.groupSource_known
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (keep : Fin d.C₂ → Prop) {width : ℝ} (hw : 0 < width)
    (hsmall : δ Nk L ≤ δ Nk (r d.i))
    (hbudget : d.originalFitError Nk r T α e + 2 * Nk^α * δ Nk L ≤ width)
    (G : Finset ℤ) (a : Fin d.C₂ × G) (p : Ev)
    (hp : p ∈ d.groupSource T j R γ hj keep H width G a) :
    a ∈ d.groupList T j R γ B (δ Nk L) width G (γ (d.Χ a.1))
      (obs (B (γ (d.Χ a.1))) (δ Nk L) p) := by
  have hold : ∀ b, (d.stripParent T γ j R hj b).Valid Nk Mf Df (Nk^α) (r d.i) B E :=
    fun b => hd.stripParent hN (fun w => (hB w).le) hj b
  apply OwnInterceptMenus.mem_labelMenu Prod.fst (fun i : Fin d.C₂ × G => (i.2 : ℤ))
    (d.lst₂ (γ (d.Χ a.1)) (obs (B (γ (d.Χ a.1))) (δ Nk L) p))
    (fun b => R (d.Χ b)) d.P₂ (fun b => B (γ (d.Χ b))) (fun _ => δ Nk L) (fun _ => width) _ a
  · exact (hd.2.2.2.2.2.2.2.2.1 a.1).2.1.2.2.2.2.2.2.2.2.2.2.2 p hp.2.1
  · have hh := OwnInterceptMenus.code_mem_menu_of_valid
      (d.stripParent T γ j R hj a.1) (hold a.1) (d.P₂ a.1)
      (Real.rpow_nonneg (by linarith) _) (hB _) (by dsimp [δ]; positivity)
      hsmall hw hbudget (hd.own_intercept_fit hj a.1) p hp.2.1
    change OriginalInterceptGroups.code (d.stripParent T γ j R hj a.1) (d.P₂ a.1) width p ∈ _ at hh
    rwa [hp.2.2] at hh

/-- Splitting all selected sources into their genuine own-intercept groups
preserves their entire original weighted mass. -/
theorem AtlasData.Valid.groupSource_mass
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    (width : ℝ) (G : Finset ℤ)
    (hG : ∀ a p, p ∈ d.F₂ a →
      OriginalInterceptGroups.code (d.stripParent T γ j R hj a) (d.P₂ a) width p ∈ G) :
    (∑ a : Fin d.C₂ × G, ENNReal.ofReal (ω (γ (d.Χ a.1))) *
      originalLaw ν E (γ (d.Χ a.1)) (d.groupSource T j R γ hj keep H width G a)) =
        (d.mask keep).mass ω ν γ H := by
  have hh := OriginalInterceptGroups.canonical_family_mass
    (d.stripParent T γ j R hj) d.P₂ (fun _ => width) (d.selectedEvents keep γ H)
    (hd.selectedEvents_measurable keep hH)
    (fun a => (hd.2.2.2.2.2.2.2.2.1 a).2.1.2.2.2.2.2.2.2.1) G hG
    (originalLaw ν E) (fun w => ENNReal.ofReal (ω w))
  apply hh.trans
  rw [← hd.selectedEvents_mass keep hH]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  apply inter_eq_left.mpr
  exact fun p hp => hp.2.1

end
end Submission.Obl.k4_profile_adapted_degree_reduction
