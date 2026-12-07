-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/KnotCircleData.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FramedKnotMotion

/-! Changing the boundary parameter of a descended disk to the smooth knot
parameter preserves unit winding. Smoothness of the real angular correction
follows from that of its exponential. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Lib.SmoothNormalDisks (circleRotation circleRotation_smooth smooth_logarithm_germ)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary (zpow_log_eq_zero)
open scoped ContDiff

theorem knot_circle_model (K : Knot) :
    ∃ g : C(Circle,R3), Injective g ∧ ∀ x : ℝ, g (Circle.exp x) = K.curve x := by
  let f (z : Circle) := K.curve (z:ℂ).arg
  have per : Function.Periodic K.curve (2*Real.pi) := K.periodic
  have atExp (x : ℝ) : f (Circle.exp x) = K.curve x := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp x))
    exact (congrArg K.curve hm).trans (per.int_mul m x)
  have quotient := Circle.isCoveringMap_exp.isOpenMap.isQuotientMap Circle.exp.continuous Circle.exp_surjective
  have cf : Continuous f := quotient.continuous_iff.mpr (by
    rw [show f ∘ Circle.exp = K.curve from funext atExp]
    exact K.smooth.continuous)
  have reps (z : Circle) : ∃ x ∈ Ico 0 (2*Real.pi), Circle.exp x = z := by
    have whole : Circle.exp '' Icc 0 (2*Real.pi) = univ := by
      simpa using (Circle.periodic_exp.image_Icc (by positivity) 0).trans Circle.exp_surjective.range_eq
    obtain ⟨x,hx,rfl⟩ := (show z ∈ Circle.exp '' Icc 0 (2*Real.pi) from whole.symm ▸ mem_univ _)
    rcases hx.2.eq_or_lt with he|he
    · exact ⟨0,⟨le_rfl,by positivity⟩,by rw [he,Circle.exp_two_pi,Circle.exp_zero]⟩
    · exact ⟨x,⟨hx.1,he⟩,rfl⟩
  refine ⟨⟨f,cf⟩,?_,atExp⟩
  intro z w h
  obtain ⟨x,hx,rfl⟩ := reps z
  obtain ⟨y,hy,rfl⟩ := reps w
  exact congrArg Circle.exp (K.injOn hx hy ((atExp x).symm.trans (h.trans (atExp y))))

theorem circle_reparam_of_range {X : Type*} [TopologicalSpace X] [T2Space X]
    (f g : C(Circle,X)) (hf : Injective f) (hg : Injective g) (same : range f = range g) :
    ∃ e : Circle ≃ₜ Circle, ∀ z, g (e z) = f z := by
  let F := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let G := (g.continuous.isClosedEmbedding hg).isEmbedding.toHomeomorph
  let e := F.trans ((Homeomorph.setCongr same).trans G.symm)
  exact ⟨e,fun z => congrArg Subtype.val (G.apply_symm_apply (Homeomorph.setCongr same (F z)))⟩

theorem circle_homeo_unit_log (e : Circle ≃ₜ Circle) :
    ∃ (j : ℤˣ) (R : C(Circle,ℝ)), ∀ z, e z = z^(j:ℤ)*Circle.exp (R z) := by
  let u : C(Circle,Circle) := ⟨e,e.continuous⟩
  obtain ⟨n,R,eq⟩ := circle_power_log u
  rcases primitive_angular_degree u (.const _ 1) (fun _ => zero_lt_one)
      (fun _ _ h => e.injective (congrArg (fun p : Circle × ℝ => p.1) h)) R eq with zero | ⟨k,rfl⟩
  · subst n
    have bad : (1:ℤ) = 0 := by
      apply zpow_log_eq_zero 1 ⟨fun z => R (e.symm z),R.continuous.comp e.symm.continuous⟩
      intro z
      simpa [u] using (eq (e.symm z)).symm
    omega
  · exact ⟨k,R,eq⟩

theorem unit_log_reparam (u : C(Circle,Circle)) (k : ℤˣ) (L : C(Circle,ℝ))
    (hu : ∀ z, u z = z^(k:ℤ)*Circle.exp (L z)) (e : Circle ≃ₜ Circle) :
    ∃ (n : ℤˣ) (B : C(Circle,ℝ)), ∀ z, u (e z) = z^(n:ℤ)*Circle.exp (B z) := by
  obtain ⟨j,R,hj⟩ := circle_homeo_unit_log e
  refine ⟨j*k,⟨fun z => (k:ℤ)*R z + L (e z),by fun_prop⟩,fun z => ?_⟩
  change u (e z) = z ^ ((j:ℤ)*(k:ℤ)) * Circle.exp ((k:ℤ)*R z + L (e z))
  rw [hu,show (e z) ^ (k:ℤ) = (z^(j:ℤ)*Circle.exp (R z)) ^ (k:ℤ) from congrArg (· ^ (k:ℤ)) (hj z),
    mul_zpow,zpow_mul,Circle.exp_add,Circle.exp_intCast_mul,mul_assoc]

theorem smooth_angular_log (u : C(Circle,Circle)) (k : ℤˣ) (L : C(Circle,ℝ))
    (hu : ∀ z, u z = z^(k:ℤ)*Circle.exp (L z))
    (smooth : ContDiff ℝ ∞ (fun x : ℝ => (u (Circle.exp x):ℂ))) :
    ContDiff ℝ ∞ (fun x : ℝ => L (Circle.exp x)) := by
  let a (x : ℝ) := ((k:ℤ):ℝ)*x
  let m (x : ℝ) := L (Circle.exp x)
  let D (x : ℝ) := (m x : ℂ) * Complex.I
  let U (x : ℝ) := (u (Circle.exp x):ℂ) * circleRotation (-a x)
  have cs : ContDiff ℝ ∞ U := smooth.mul (circleRotation_smooth.comp (contDiff_const.mul contDiff_id).neg)
  have cd : Continuous D := (Complex.continuous_ofReal.comp (L.continuous.comp Circle.exp.continuous)).mul continuous_const
  have he (x : ℝ) : Complex.exp (D x) = U x := by
    have angle := hu (Circle.exp x)
    rw [← Circle.exp_intCast_mul] at angle
    change ((Circle.exp (m x):Circle):ℂ) = (u (Circle.exp x):ℂ) * ((Circle.exp (-a x):Circle):ℂ)
    rw [← Circle.coe_mul,angle,Circle.exp_neg]
    apply congrArg (fun z : Circle => (z:ℂ))
    change Circle.exp (m x) = (Circle.exp (a x)*Circle.exp (m x))*(Circle.exp (a x))⁻¹
    simp
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have d := smooth_logarithm_germ (x := x) cs.contDiffAt cd.continuousAt (Filter.Eventually.of_forall he)
  have im := Complex.imCLM.contDiff.contDiffAt.comp x d
  simpa only [D,Function.comp_def,Complex.imCLM_apply,Complex.mul_I_im,Complex.ofReal_re] using im

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
