import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasData
import Submission.Lib.K4XInterface.Charts
import Submission.Lib.K4XInterface.Formats

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory MvPolynomial

noncomputable section

/-- Remove selected labels by emptying their assignments. Keeping the original
index type lets all terminal and deeper-packet menus retain their exact labels. -/
def AtlasData.mask {W C : ℕ} (d : AtlasData W C) (keep : Fin d.C₂ → Prop) : AtlasData W C := by
  classical
  exact {d with
    A₂ := fun b => if keep b then d.A₂ b else ∅
    F₂ := fun b => if keep b then d.F₂ b else ∅
    P₂ := fun b => if keep b then d.P₂ b else 0}

/-- Original weighted mass, including intersection with the original residual. -/
def AtlasData.mass {W C : ℕ} (d : AtlasData W C) (ω : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (γ : Fin C → Fin W) (H : Fin W → Set Ev) : ENNReal :=
  ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
    ((ν (γ (d.Χ b))).prod volume) (d.F₂ b ∩ H (γ (d.Χ b)))

theorem AtlasData.mask_lines_subset {W C : ℕ} (d : AtlasData W C)
    (keep : Fin d.C₂ → Prop) (b : Fin d.C₂) : (d.mask keep).A₂ b ⊆ d.A₂ b := by
  classical
  by_cases hb : keep b <;> simp [AtlasData.mask, hb]

theorem AtlasData.mask_events_subset {W C : ℕ} (d : AtlasData W C)
    (keep : Fin d.C₂ → Prop) (b : Fin d.C₂) : (d.mask keep).F₂ b ⊆ d.F₂ b := by
  classical
  by_cases hb : keep b <;> simp [AtlasData.mask, hb]

open Classical in
theorem AtlasData.mass_mask {W C : ℕ} (d : AtlasData W C) (keep : Fin d.C₂ → Prop)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Ln) (γ : Fin C → Fin W)
    (H : Fin W → Set Ev) :
    (d.mask keep).mass ω ν γ H = ∑ b, if keep b then
      ENNReal.ofReal (ω (γ (d.Χ b))) *
        ((ν (γ (d.Χ b))).prod volume) (d.F₂ b ∩ H (γ (d.Χ b))) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hk : keep b <;> simp [AtlasData.mask, hk]

/-- A two-way split accounts for the entire original mass, without any change
of original laws or normalization by a selected source. -/
theorem AtlasData.mass_mask_add_compl {W C : ℕ} (d : AtlasData W C)
    (keep : Fin d.C₂ → Prop) (ω : Fin W → ℝ) (ν : Fin W → Measure Ln)
    (γ : Fin C → Fin W) (H : Fin W → Set Ev) :
    (d.mask keep).mass ω ν γ H + (d.mask (fun b => ¬ keep b)).mass ω ν γ H =
      d.mass ω ν γ H := by
  classical
  rw [mass_mask, mass_mask, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hk : keep b <;> simp [hk]

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Any label selection retaining the stated original floor is again an atlas.
Its formats, polynomial tests, parent map and list functions are unchanged. -/
theorem AtlasData.Valid.mask
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 ≤ Nk) (keep : Fin d.C₂ → Prop)
    (hmass : ENNReal.ofReal (Nk ^ (-α) * κ⁻¹ / 16) ≤ (d.mask keep).mass ω ν γ H) :
    (d.mask keep).Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e
      C lev γ j R A F H := by
  classical
  rcases hd with ⟨hi, hslo, hshi, hβ, hβ', hcount, hdisj, hlst, hcharts, hdeeper, _⟩
  refine ⟨hi, hslo, hshi, hβ, hβ', hcount, ?_, hlst, ?_, ?_, hmass⟩
  · intro b b' hne hw hj
    exact (hdisj b b' hne hw hj).mono (d.mask_lines_subset keep b) (d.mask_lines_subset keep b')
  · intro b
    by_cases hk : keep b
    · convert hcharts b using 1 <;> simp only [AtlasData.mask, ite_eq_left hk] <;> tauto
    · rcases hcharts b with ⟨hlev, hchart, _, _, hlo, hhi, _, _, _⟩
      have hformat (n : ℕ) : Submission.Lib.K4XInterface.gfmt n (Nk ^ Mf) Df ∅ := by
        simpa using Submission.Lib.K4XInterface.gfmt_compl
          (Submission.Lib.K4XInterface.gfmt_univ n _ (pow_nonneg hN _) Df)
      have hchart' : ch Nk Mf Df (Nk ^ α) (T d.i) (j (d.Χ b)) (r d.i)
          (B (γ (d.Χ b))) (E (γ (d.Χ b))) (d.c₂ b) (d.u₂ b) (d.Q₂ b)
          (R (d.Χ b)) ∅ ∅ True := by
        apply Submission.Lib.K4XInterface.gchart_restrict hchart
          (Set.empty_subset _) (Set.empty_subset _)
          (by intro p hp; exact hp.elim) MeasurableSet.empty MeasurableSet.empty
          (fun _ => ⟨by simpa using hformat 6, by simpa using hformat 7⟩) True.intro
      have hchart'' : ch Nk Mf Df (Nk ^ α) (T d.i) (j (d.Χ b)) (r d.i)
          (B (γ (d.Χ b))) (E (γ (d.Χ b))) (d.c₂ b) (d.u₂ b) (d.Q₂ b)
          (R (d.Χ b)) ∅ ∅
          (∀ p ∈ (∅ : Set Ev), b ∈ d.lst₂ (γ (d.Χ b)) (obs (B (γ (d.Χ b))) (δ Nk L) p)) := by
        rcases hchart' with ⟨a, b1, c, d1, e1, f1, g1, h1, i1, j1, k1, _⟩
        exact ⟨a, b1, c, d1, e1, f1, g1, h1, i1, j1, k1, by simp⟩
      simp only [AtlasData.mask, ite_eq_right hk]
      refine ⟨hlev, hchart'', Set.empty_subset _, Set.empty_subset _, hlo, hhi, ?_, ?_, ?_⟩
      · simp
      · intro a
        simpa using pow_nonneg hN Mf
      · intro l hl
        exact hl.elim
  · intro b hib hsep
    apply le_trans ?_ (hdeeper b hib hsep)
    apply Nat.cast_le.mpr
    apply Set.ncard_mono
    rintro a ⟨hw, p, hp, hpF⟩
    exact ⟨hw, p, d.mask_events_subset keep a hp, hpF⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
