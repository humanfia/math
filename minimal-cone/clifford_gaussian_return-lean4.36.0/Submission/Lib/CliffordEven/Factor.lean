import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordEven.Square

/-! # Signed variations through the three invariants on the unit section

An ambient signed variation, restricted to the normalized section, is a smooth
function of the two squared block lengths and the axial coordinate, by Whitney's
factorization applied in each block. Passing to total squared radius, axial
coordinate and difference of squared block lengths and projecting onto the sign
character gives the representation used by CliffordAngularProfile.solution. -/

open CliffordGaussianReturn Submission.Lib
open Submission.Lib.CliffordGraph Submission.Lib.CliffordReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordPolynomial (embed)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordEven
abbrev Triple := ℝ × ℝ × ℝ

/-- Allow the signs of the radial coordinates to be arbitrary even outside the ball. -/
theorem reduce_axis (F : Triple → ℝ) (hf : ContDiff ℝ ∞ F) :
    ∃ W : Triple → ℝ, ContDiff ℝ ∞ W ∧
      ∀ a b t : ℝ, W (a^2,b,t) = (F (a,b,t) + F (-a,b,t))/2 := by
  let E : Triple → ℝ := fun p => (F p + F (-p.1,p.2))/2
  have hE : ContDiff ℝ ∞ E := by dsimp [E]; fun_prop
  have he (a b t : ℝ) : E (-a,b,t) = E (a,b,t) := by simp [E,add_comm]
  obtain ⟨W,hW,h⟩ := Seeley.evenFactorization E hE he
  exact ⟨W,hW,fun a b t => (h a b t).symm⟩

def axes (p : Triple) : X := ![p.1,0,p.2.1,0,p.2.2]
theorem axes_smooth : ContDiff ℝ ∞ axes := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [axes] <;> fun_prop

theorem section_smooth {V : Profile} (hV : Variation V) : ContDiff ℝ ∞ (V ∘ embed) := by
  have he : ContDiff ℝ ∞ embed := by
    delta embed
    simp_rw [dot_q]
    delta q A B
    fun_prop
  apply hV.1.comp_contDiff he
  intro x h
  have hx : x = 0 := congrArg Prod.fst h
  have hs : 1 - dot x x = 0 := congrArg Prod.snd h
  simp [hx,dot] at hs

theorem on_axes {V : Profile} (hV : Variation V) (x : X) (hx : dot x x ≤ 1)
    (a b : ℝ) (ha : a^2 = A x) (hb : b^2 = B x) :
    V (embed (axes (a,b,x 4))) = V (embed x) := by
  have he : dot (axes (a,b,x 4)) (axes (a,b,x 4)) = dot x x := by
    simp only [dot_q,q]
    have hA : A (axes (a,b,x 4)) = A x := by simpa [axes,A] using ha
    have hB : B (axes (a,b,x 4)) = B x := by simpa [axes,B] using hb
    rw [hA,hB]
    rfl
  delta embed
  rw [he]
  apply hV.2.2.1 _ _ _ (sub_nonneg.mpr hx)
  exact ⟨by simpa [axes,A] using ha, by simpa [axes,B] using hb, rfl⟩

/-- Apply even factorization twice, averaging only the coordinate being squared. -/
theorem block_factor (V : Profile) (hV : Variation V) :
    ∃ W : Triple → ℝ, ContDiff ℝ ∞ W ∧
      ∀ x : X, dot x x ≤ 1 → W (A x,B x,x 4) = V (embed x) := by
  obtain ⟨F,hF,hf⟩ := reduce_axis ((V ∘ embed) ∘ axes) ((section_smooth hV).comp axes_smooth)
  obtain ⟨G,hG,hg⟩ := reduce_axis (fun z => F (z.2.1,z.1,z.2.2)) (by fun_prop)
  refine ⟨fun z => G (z.2.1,z.1,z.2.2),by fun_prop,fun x hx => ?_⟩
  have hc (b : ℝ) (hb : b^2 = B x) : F (A x,b,x 4) = V (embed x) := by
    have ha := Real.sq_sqrt (A_nonneg x)
    have h := hf (Real.sqrt (A x)) b (x 4)
    simp only [Function.comp_apply,ha,on_axes hV x hx _ _ ha hb,
      on_axes hV x hx _ _ ((neg_sq _).trans ha) hb] at h
    linarith
  have hb := Real.sq_sqrt (B_nonneg x)
  have h := hg (Real.sqrt (B x)) (A x) (x 4)
  rw [hb,hc _ hb,hc _ ((neg_sq _).trans hb)] at h
  linarith

/-- Project onto the required sign character after passing to the three invariants. -/
theorem signed_factor (V : Profile) (hV : Variation V) :
    ∃ C : Triple → ℝ, ContDiff ℝ ∞ C ∧ (∀ r t q, C (r,-t,-q) = -C (r,t,q)) ∧
      ∀ x : X, dot x x ≤ 1 → V (embed x) = C (dot x x,x 4,L x) := by
  obtain ⟨W,hW,hw⟩ := block_factor V hV
  let F : Triple → ℝ := fun z => W ((z.1-z.2.1^2+z.2.2)/2,(z.1-z.2.1^2-z.2.2)/2,z.2.1)
  have hf : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  have he (x : X) (hx : dot x x ≤ 1) : F (dot x x,x 4,L x) = V (embed x) := by
    dsimp only [F]
    rw [dot_q,show (q x + x 4^2 - x 4^2 + L x)/2 = A x by delta L q; ring,
        show (q x + x 4^2 - x 4^2 - L x)/2 = B x by delta L q; ring,hw x hx]
  refine ⟨fun z => (F z - F (z.1,-z.2.1,-z.2.2))/2, by fun_prop, ?_, ?_⟩
  · intro r t q
    simp only [neg_neg]
    ring
  intro x hx
  have hdot : dot (swap x) (swap x) = dot x x := by
    rw [dot_q,dot_q]
    change B x + A x + (-x 4)^2 = A x + B x + x 4^2
    ring
  have h := he (swap x) (hdot.trans_le hx)
  have hl : L (swap x) = -L x := neg_sub (A x) (B x) |>.symm
  have ht : swap x 4 = -x 4 := rfl
  rw [hdot,hl,ht,embed,hdot,hV.2.2.2 _ _ (sub_nonneg.mpr hx)] at h
  dsimp only
  rw [he x hx,h,embed]
  ring

end Submission.Lib.CliffordEven
