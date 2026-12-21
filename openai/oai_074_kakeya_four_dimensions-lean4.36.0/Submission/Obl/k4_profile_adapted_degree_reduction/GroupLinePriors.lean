import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGroupSources
import Submission.Obl.k4_profile_adapted_degree_reduction.StripWidth
import Submission.Obl.k4_clean_cover_graph_atlas.EntryBudgets

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialGroupSources

noncomputable section

/-- Genuine fine intercept groups partition WHOLE original assigned lines. -/
def AtlasData.groupLines {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (R : Fin C → Po) (γ : Fin C → Fin W)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (width : ℝ) (G : Finset ℤ)
    (a : Fin d.C₂ × G) : Set Ln :=
  d.A₂ a.1 ∩ (fun l => OriginalInterceptGroups.code (d.stripParent T γ j R hj a.1)
    (d.P₂ a.1) width (l,0)) ⁻¹' {(a.2 : ℤ)}

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

theorem AtlasData.Valid.groupLines_measurable
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (width : ℝ) (G : Finset ℤ) (a : Fin d.C₂ × G) :
    MeasurableSet (d.groupLines T j R γ hj width G a) := by
  have hA := (hd.stripParent_valid hj a.1).2.2.2.2.2.2.1
  exact hA.inter ((measurableSet_singleton _).preimage
    ((OriginalInterceptGroups.measurable_code (d.stripParent T γ j R hj a.1)
      (d.P₂ a.1) width).comp (measurable_id.prodMk measurable_const)))

/-- Every actual group incidence lies on its assigned original finegroup line. -/
theorem AtlasData.Valid.groupSource_subset_groupLines
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (keep : Fin d.C₂ → Prop)
    (width : ℝ) (G : Finset ℤ) (a : Fin d.C₂ × G) :
    d.groupSource T j R γ hj keep H width G a ⊆
      Prod.fst ⁻¹' d.groupLines T j R γ hj width G a := by
  intro x hx
  have hline := ((hd.stripParent_valid hj a.1).2.2.2.2.2.2.2.2.2.2.1 x hx.2.1).2.1
  exact ⟨hline,hx.2.2⟩

/-- No original prior is charged twice at one original world/time, even
when there are arbitrarily many fine intercept groups. -/
theorem AtlasData.Valid.groupLines_disjoint
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (width : ℝ) (G : Finset ℤ)
    {a a' : Fin d.C₂ × G} (hne : a ≠ a')
    (hw : γ (d.Χ a.1) = γ (d.Χ a'.1)) (ht : j (d.Χ a.1) = j (d.Χ a'.1)) :
    Disjoint (d.groupLines T j R γ hj width G a) (d.groupLines T j R γ hj width G a') := by
  apply disjoint_left.mpr
  intro l hl hl'
  by_cases ha : a.1 = a'.1
  · have hc := hl.2
    change OriginalInterceptGroups.code (d.stripParent T γ j R hj a.1)
      (d.P₂ a.1) width (l,0) = (a.2 : ℤ) at hc
    rw [ha] at hc
    have hg : a.2 = a'.2 := Subtype.ext (hc.symm.trans hl'.2)
    exact hne (Prod.ext ha hg)
  · exact disjoint_left.mp (hd.2.2.2.2.2.2.1 a.1 a'.1 ha hw ht) hl.1 hl'.1

/-- The TOTAL original group prior, multiplied by its unchanged block
length and original world weights, is at most one. -/
theorem AtlasData.Valid.normalized_group_prior_budget
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (width : ℝ) (G : Finset ℤ)
    (hprob : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hωsum : ∑ w, ω w = 1) :
    (∑ a : Fin d.C₂ × G, ENNReal.ofReal (ω (γ (d.Χ a.1))) *
      (ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹)*
        ν (γ (d.Χ a.1)) (d.groupLines T j R γ hj width G a))) ≤ 1 := by
  have hh := Submission.Obl.k4_clean_cover_graph_atlas.normalized_assignment_budget
    (J := 2^T d.i) (by positivity) ν ω (fun a : Fin d.C₂ × G => γ (d.Χ a.1))
    (fun a => (⟨j (d.Χ a.1),hj a.1⟩ : Fin (2^T d.i)))
    (d.groupLines T j R γ hj width G) hprob hω hωsum
    (hd.groupLines_measurable hj width G)
    (fun _ _ hne hw ht => hd.groupLines_disjoint hj width G hne hw (congrArg Fin.val ht))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh

end
end Submission.Obl.k4_profile_adapted_degree_reduction
