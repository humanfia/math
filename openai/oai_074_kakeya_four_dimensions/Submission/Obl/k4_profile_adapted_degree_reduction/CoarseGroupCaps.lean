import Submission.Obl.k4_profile_adapted_degree_reduction.PotentialWindowCaps
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupLinePriors
import Submission.Obl.k4_physical_parent_potential_candidates.PhysicalGroup

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialGroupSources

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- A literal coarse group has the moving-potential window on EVERY
assigned line for its WHOLE original block. -/
theorem AtlasData.Valid.coarse_group_whole_block_fit
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) {width : ℝ} (hw : 0 < width)
    (G : Finset ℤ) (a : Fin d.C₂ × G) (l : Ln)
    (hl : l ∈ d.groupLines T j R γ hj width G a) (t : ℝ)
    (ht : t ∈ Icc ((j (d.Χ a.1) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a.1) : ℝ)+1)/(2 : ℝ)^T d.i)) :
    |eval (x l t) (R (d.Χ a.1)) - eval (fun i => x l t i.castSucc) (d.P₂ a.1) -
      (a.2 : ℤ)*width| ≤ d.originalFitError Nk r T α e+width := by
  have hfit := hd.own_intercept_fit hj a.1 l hl.1 t
    (by rw [d.stripParent_end]; exact ht)
  have hcode : ⌊OwnInterceptMenus.intercept (R (d.Χ a.1)) (d.P₂ a.1)
      (d.stripParent T γ j R hj a.1).start l/width⌋ = (a.2 : ℤ) := hl.2
  have hbin := Submission.Obl.k4_physical_parent_potential_candidates.physical_intercept_bin_window
    (I := OwnInterceptMenus.intercept (R (d.Χ a.1)) (d.P₂ a.1)
      (d.stripParent T γ j R hj a.1).start l) (a := 1) (w := width) one_pos hw
    (by simpa only [div_one] using hcode)
  simp only [Submission.Obl.k4_physical_parent_potential_candidates.physicalGroupCenter,mul_one,one_mul] at hbin
  have htriangle := abs_add_le
    (eval (x l t) (R (d.Χ a.1))-eval (fun i => x l t i.castSucc) (d.P₂ a.1)-
      OwnInterceptMenus.intercept (R (d.Χ a.1)) (d.P₂ a.1) (d.stripParent T γ j R hj a.1).start l)
    (OwnInterceptMenus.intercept (R (d.Χ a.1)) (d.P₂ a.1) (d.stripParent T γ j R hj a.1).start l-
      (a.2 : ℤ)*width)
  have he : eval (x l t) (R (d.Χ a.1))-eval (fun i => x l t i.castSucc) (d.P₂ a.1)-
      (a.2 : ℤ)*width =
      (eval (x l t) (R (d.Χ a.1))-eval (fun i => x l t i.castSucc) (d.P₂ a.1)-
        OwnInterceptMenus.intercept (R (d.Χ a.1)) (d.P₂ a.1) (d.stripParent T γ j R hj a.1).start l)+
      (OwnInterceptMenus.intercept (R (d.Χ a.1)) (d.P₂ a.1) (d.stripParent T γ j R hj a.1).start l-
        (a.2 : ℤ)*width) := by ring
  rw [he]
  exact htriangle.trans (add_le_add (by simpa only [x,Submission.Lib.K4PotentialPlaneMenus.point] using hfit) hbin)

/-- The actual coarse-query cap of an original coarse group, with no
ambient coefficient bound and no prior normalization premise. -/
theorem AtlasData.Valid.coarse_group_native_cap
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 < Nk) (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    {width queryWidth slack : ℝ} (hw : 0 < width) (ha : 0 < queryWidth)
    (hslack : Nk^α ≤ slack) (hbudget : d.originalFitError Nk r T α e+width ≤ slack*queryWidth)
    (G : Finset ℤ) (a : Fin d.C₂ × G) (hB : 0 < B (γ (d.Χ a.1)))
    (density : Ob → ENNReal) (hden : Measurable density)
    (hmap : (originalLaw ν E (γ (d.Χ a.1))).map (obs (B (γ (d.Χ a.1))) queryWidth) =
      (volume.prod Measure.count).withDensity density)
    (Source : Set Ev) (hsource : Source ⊆ d.groupSource T j R γ hj (fun _ => True) H width G a)
    (M : ENNReal) (hcut : ∀ p ∈ Source, density (obs (B (γ (d.Χ a.1))) queryWidth p) ≤ M) :
    ((originalLaw ν E (γ (d.Χ a.1))).restrict Source).map (d.nativeBasePoint T j a.1) ≤
      ((M*ENNReal.ofReal (16*(1+slack^2)))*
        ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a.1)|)) • volume := by
  apply hd.potential_window_native_cap hN a.1 hB ha hslack density hden hmap
    Source (fun p hp => (hsource hp).2.1) M hcut ((a.2 : ℤ)*width)
  intro p hp
  have hline := hd.groupSource_subset_groupLines hj (fun _ => True) width G a (hsource hp)
  have ht := ((hd.stripParent_valid hj a.1).2.2.2.2.2.2.2.2.2.2.1 p (hsource hp).2.1).2.2.1
  have hf := hd.coarse_group_whole_block_fit hj hw G a p.1 hline p.2
    ht
  have hb : (fun i : Fin 3 => Submission.Lib.K4NativeNormalProjection.physicalBase p i) =
      (fun i : Fin 3 => x p.1 p.2 i.castSucc) := by
    funext i
    fin_cases i <;> rfl
  rw [hb]
  exact hf.trans hbudget


end
end Submission.Obl.k4_profile_adapted_degree_reduction
