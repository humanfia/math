import Submission.Obl.Clifford__roundDescent.Even

/-! # Descent through both squared lengths

Average over a reflection just before taking the corresponding square.
This way no symmetry condition is needed on an extension to negative
values of the first squared length. -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile
open Submission.Obl.Clifford__roundDescent
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__angularPerturbation.Double

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def ins (p : ℝ × ℝ × ℝ) : Half.SpaceTime := (p.1,![p.2.1,p.2.2,0,0])
def out (p : Half.SpaceTime) : ℝ × ℝ × ℝ := (p.1,p.2 0,p.2 1)

theorem ins_smooth : ContDiff ℝ ∞ ins := by
  refine contDiff_fst.prodMk (contDiff_pi.mpr ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem out_smooth : ContDiff ℝ ∞ out := by delta out; fun_prop

theorem one (F : ℝ × ℝ × ℝ → E) (hf : ContDiff ℝ ∞ F) :
    ∃ D : ℝ × ℝ × ℝ → E, ContDiff ℝ ∞ D ∧
       ∀ a b t : ℝ, D (a^2,b,t) = (2:ℝ)⁻¹ • (F (a,b,t) + F (-a,b,t)) := by
  let f := fun p : Half.SpaceTime =>
    (2:ℝ)⁻¹ • (F (out p) + F (out (-p.1,p.2)))
  have h : ContDiff ℝ ∞ f :=
    ((hf.comp out_smooth).add (hf.comp (out_smooth.comp
      (contDiff_fst.neg.prodMk contDiff_snd)))).const_smul _
  have he : Half.Even f := by
    intro y r
    simp only [f,out,neg_neg,add_comm]
  obtain ⟨g,hg,heq⟩ := Half.extend (Half.smooth_desc h he)
  refine ⟨g ∘ ins,hg.comp ins_smooth,fun a b t => ?_⟩
  have hm : ins (a^2,b,t) ∈ Half.future 0 := ⟨sq_nonneg a,mem_univ _⟩
  rw [Function.comp_apply,heq hm,Half.descend,ins,Real.sqrt_sq_eq_abs]
  rcases le_total 0 a with h'|h'
  · rw [abs_of_nonneg h']
    rfl
  · rw [abs_of_nonpos h']
    exact he ![b,t,0,0] a

theorem descend (F : ℝ × ℝ × ℝ → E) (hf : ContDiff ℝ ∞ F) :
    ∃ D : ℝ × ℝ × ℝ → E, ContDiff ℝ ∞ D ∧ ∀ a b t : ℝ,
      D (a^2,b^2,t) = (4:ℝ)⁻¹ •
        (F (a,b,t) + F (-a,b,t) + F (a,-b,t) + F (-a,-b,t)) := by
  let turn (p : ℝ × ℝ × ℝ) := (p.2.1,p.1,p.2.2)
  have hs : ContDiff ℝ ∞ turn := by unfold turn; fun_prop
  obtain ⟨U,hu,he⟩ := one F hf
  obtain ⟨D,hd,he'⟩ := one (U ∘ turn) (hu.comp hs)
  refine ⟨D ∘ turn,hd.comp hs,fun a b t => ?_⟩
  change D (b^2,a^2,t) = _
  rw [he']
  simp only [Function.comp_apply,turn,he]
  module

end Submission.Obl.Clifford__angularPerturbation.Double
