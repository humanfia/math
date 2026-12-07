import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalBasePacketMenus
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalRootBranchPruning

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section

/-- Bounded ORIGINAL packet menus on the existing native base partition,
uniformly for every later fixed potential window. -/
def AtlasData.OriginalPacketMenusAt {W C : ℕ} (d : AtlasData W C)
    (Nk α κ queryDepth aL mesh : ℝ) (T : ℕ → ℕ) (lev : Fin C → ℕ)
    (j : Fin C → ℕ) (γ : Fin C → Fin W) (R : Fin C → Po) (B : Fin W → ℝ)
    (F : Fin C → Set Ev) (iFine : ℕ) (bad : Fin W → Set Ev) : Prop :=
  ∀ (a : Fin d.C₂) (Source : Set Ev) (center : ℝ), Source ⊆ d.F₂ a →
    (∀ p ∈ Source, |eval (graphPoint p.1 p.2) (R (d.Χ a))-
      eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-center| ≤
        (Nk^α+3)*δ Nk queryDepth) →
    ∃ menus : (Fin 3 → ℤ) → Finset (Fin C),
      (∀ code, ((menus code).card : ℝ) ≤ (16*(1+(2*Nk^α+(Nk^α+3)+2)^2))*(⌈κ⌉₊ : ℝ)) ∧
      ∀ b : Fin C, lev b = iFine → γ b = γ (d.Χ a) →
        ∀ p ∈ Source ∩ F b, p ∉ bad (γ (d.Χ a)) →
          b ∈ menus (d.nativeCell T j γ B aL mesh a p)

/-- Every surviving contacted ORIGINAL sign branch carries a floor
against the full unchanged duration-times-line prior. -/
def OriginalBranchFloorsAt {W C : ℕ}
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev) (T : ℕ → ℕ)
    (lev : Fin C → ℕ) (γ : Fin C → Fin W) (R : Fin C → Po)
    (A : Fin C → Set Ln) (F : Fin C → Set Ev) (iFine : ℕ)
    (threshold : ENNReal) (bad : Fin W → Set Ev) : Prop :=
  ∀ b : Fin C, lev b = iFine → ∀ sign : Bool, ∀ p ∈ F b ∩ originalSignBranch (R b) sign,
    p ∉ bad (γ b) → threshold*(ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ b) (A b)) ≤
      originalLaw ν E (γ b) (F b ∩ originalSignBranch (R b) sign)

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- The actual packet-list and full-branch-floor cleanup can be made
before any source/window selection at arbitrarily small total original
mass cost. Both facts hold for the same final world exception. -/
theorem AtlasData.Valid.original_packet_preparation
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hprob : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hωsum : ∑ w,ω w = 1)
    (hj : ∀ a, j (d.Χ a) < 2^T d.i)
    (iFine : ℕ) (hr : 0 ≤ r iFine) (queryDepth : ℝ) (hrQuery : r iFine ≤ queryDepth)
    (aL : ℝ) {loss : ℝ} (hloss : 0 < loss) :
    ∃ bad : Fin W → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,ENNReal.ofReal (ω w)*originalLaw ν E w (bad w)) ≤ ENNReal.ofReal loss ∧
      OriginalBranchFloorsAt ν E T lev γ R A F iFine (ENNReal.ofReal (loss/4)) bad ∧
      ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
        d.OriginalPacketMenusAt Nk α κ queryDepth aL mesh T lev j γ R B F iFine bad := by
  have hωcap w : ω w ≤ 1 := by
    calc
      _ ≤ ∑ w,ω w := Finset.single_le_sum (fun w _ => hω w) (Finset.mem_univ w)
      _ = _ := hωsum
  obtain ⟨badMenu,hmMenu,hMenuMass,meshMax,hmMax,hMenus⟩ :=
    hd.original_base_packet_menus hpath hN hB hα hωcap hj iFine hr queryDepth hrQuery
      (windowSlack := Nk^α+3) (by positivity) (loss := ENNReal.ofReal (loss/2))
      (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨badRoot,hmRoot,hRootMass,hFloors⟩ := original_root_branch_reference_cut
    hpath hprob hω hωsum iFine (ENNReal.ofReal (loss/4))
  let bad w := badMenu w ∪ badRoot w
  have hbudget : (∑ w,ENNReal.ofReal (ω w)*originalLaw ν E w (bad w)) ≤ ENNReal.ofReal loss := by
    calc
      _ ≤ ∑ w,ENNReal.ofReal (ω w)*
          (originalLaw ν E w (badMenu w)+originalLaw ν E w (badRoot w)) :=
        Finset.sum_le_sum (fun w _ => mul_le_mul' le_rfl (measure_union_le _ _))
      _ = _+_ := by simp only [mul_add,Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (loss/2)+2*ENNReal.ofReal (loss/4) := add_le_add hMenuMass hRootMass
      _ = ENNReal.ofReal loss := by
        rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  refine ⟨bad,fun w => (hmMenu w).union (hmRoot w),hbudget,?_,meshMax,hmMax,?_⟩
  · intro b hb sign p hp hn
    exact hFloors b hb sign p hp (fun h => hn (Or.inr h))
  · intro mesh hm hsmall a Source center hSource hfit
    obtain ⟨menus,hcard,hknown⟩ := hMenus mesh hm hsmall a Source center hSource hfit
    refine ⟨menus,hcard,?_⟩
    intro b hb hw p hp hn
    simpa only [d.nativeCell_eq_baseLineCode] using
      hknown b hb hw p hp (fun h => hn (Or.inl h))

end
end Submission.Obl.k4_profile_adapted_degree_reduction
