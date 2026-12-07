import Submission.Obl.Piccirillo__traceOfKirbyReductions.SheetClocks
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Metric Filter LeanEval.KnotTheory
open Submission.Obl.Piccirillo__projectVertexStep (RegularParameter)
open scoped Topology ContDiff unitInterval

noncomputable section

theorem SmoothSides.comp_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ × ℝ → E} (h : SmoothSides p)
    (g : E → F) (sg : ∀ t s : ℝ, ContDiffAt ℝ 1 g (p (t,s))) : SmoothSides (g ∘ p) := by
  intro t s
  obtain ⟨l,r,cl,cr,eq⟩ := h t s
  have at0 := mem_of_mem_nhds eq
  have sl := sg t s
  refine ⟨g ∘ l,g ∘ r,(at0.1 le_rfl ▸ sl).comp _ cl,(at0.2 le_rfl ▸ sl).comp _ cr,?_⟩
  exact eq.mono fun z hz => ⟨fun le => congrArg g (hz.1 le),fun le => congrArg g (hz.2 le)⟩

/-- A smooth immersion preserves the local lower chord estimates of a curve.
A different inverse chart may be used around each parameter. -/
theorem LowerChords.map_immersion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [FiniteDimensional ℝ F]
    {p : ℝ → E} (h : LowerChords p) (cp : Continuous p) (g : E → F)
    (sg : ∀ s, ContDiffAt ℝ ∞ g (p s)) (rg : ∀ s, Injective (fderiv ℝ g (p s))) :
    LowerChords (g ∘ p) := by
  apply h.of_domination
  intro s
  obtain ⟨L,sl,eq⟩ := Submission.Lib.TraceGluing.local_left_inverse (sg s) (rg s)
  have c := (sg s).continuousAt.comp cp.continuousAt
  obtain ⟨k,V,hV,lip⟩ := (sl.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  have good : ∀ᶠ x in 𝓝 s, L (g (p x)) = p x ∧ g (p x) ∈ V :=
    inter_mem (cp.continuousAt.preimage_mem_nhds eq) (c.preimage_mem_nhds hV)
  obtain ⟨r,hr,B⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨r,hr,k,k.coe_nonneg,fun x hx y hy => ?_⟩
  calc
    dist (p x) (p y) = dist (L (g (p x))) (L (g (p y))) := congrArg₂ dist (B hx).1.symm (B hy).1.symm
    _ ≤ (k:ℝ)*dist (g (p x)) (g (p y)) := lip.dist_le_mul _ (B hx).2 _ (B hy).2

theorem regular_parameter_of_knot (J : Knot) : RegularParameter J.curve := by
  have linear : LowerChords (id : ℝ → ℝ) := by
    exact fun s => ⟨1,zero_lt_one,1,zero_lt_one,fun x _ y _ le => by
      simp only [one_mul,id_eq,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le),le_refl]⟩
  have lo : LowerChords J.curve := linear.map_immersion continuous_id J.curve (fun _ => J.smooth.contDiffAt)
    (fun s x y eq => by simpa only [id_eq,fderiv_eq_smul_deriv,smul_left_inj (J.immersion s)] using eq)
  let F (p : ℝ × ℝ) := J.curve p.2
  have sf : ContDiff ℝ 1 F := (J.smooth.of_le (by simp)).comp contDiff_snd
  have sides : SmoothSides F := fun _ _ =>
    ⟨F,F,sf.contDiffAt,sf.contDiffAt,Eventually.of_forall fun _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
  exact sides.regular 0 lo J.smooth.continuous J.periodic J.injOn

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
