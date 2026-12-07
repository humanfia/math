import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CompactPrimitive

/-! Relative primitives in degrees one and two on a time-height square. -/

namespace Submission.Obl.Surgery__movingMeridianMoment.RelativePage

open Set
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive CompactPrimitive
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Set X} {k : ℕ}

abbrev square (U : Set X) := band (band U)
abbrev ambient (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := square (univ : Set X)

structure Primitive (a : Form (ℝ × ℝ × X) (k+1)) (U : Set X) where
  form : Form (ℝ × ℝ × X) k
  regular : Regular form (ambient X)
  deriv : EqOn (extDeriv form) a (ambient X)
  faces : ZeroFaces form univ
  away : EqOn form 0 (square U)

private theorem end_zero {b : Form (ℝ × X) 1} (hb : Regular b (band univ))
    (hc : Closed b (band univ))
    (hf : ∀ c : ℝ, c = 0 ∨ c = 1 → EqOn (trace c b) 0 univ)
    (hU : U.Nonempty) (hg : EqOn b 0 (band U)) : EqOn (endIntegral b) 0 univ := by
  have hs := regular_endIntegral hb
  have hd := closed_endIntegral hb hc (hf 0 (.inl rfl)) (hf 1 (.inr rfl))
  obtain ⟨x₀,h₀⟩ := hU
  have he (x : X) : endIntegral b x = endIntegral b x₀ :=
    isOpen_univ.is_const_of_fderiv_eq_zero isPreconnected_univ
      (fun y hy ↦ ((hs y hy).differentiableAt (by simp)).differentiableWithinAt)
      (fun y hy ↦ fderiv_zero_of_extDeriv_zero (hd y hy)) trivial trivial
  exact fun x _ ↦ (he x).trans (endIntegral_zero hg h₀)

theorem one {a : Form (ℝ × ℝ × X) 1} (ha : Regular a (ambient X))
    (hc : Closed a (ambient X)) (hf : ZeroFaces a univ) (hg : EqOn a 0 (square U)) :
    Nonempty (Primitive a U) := by
  let A := integrate a
  have htop := closed_endIntegral ha hc (hf.first 0 (.inl rfl)) (hf.first 1 (.inr rfl))
  have hs := regular_endIntegral ha
  have hf₀ := endIntegral_face ha hf 0 (.inl rfl)
  have he (z : ℝ × X) (hz : z ∈ band univ) : endIntegral a z = endIntegral a (0,z.2) := by
    apply (convex_Icc (0 : ℝ) 1 |>.prod (convex_univ : Convex ℝ (univ : Set X))).is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ ((hs _ hy).differentiableAt (by simp)).differentiableWithinAt) _ hz ⟨by simp,trivial⟩
    intro y hy
    change fderivWithin ℝ (endIntegral a) (band univ) y = 0
    rw [((hs _ hy).differentiableAt (by simp)).fderivWithin (uniqueDiff_band uniqueDiffOn_univ y hy)]
    exact fderiv_zero_of_extDeriv_zero (htop _ hy)
  refine ⟨⟨A,regular_integrate ha,extDeriv_integrate ha hc (hf.first 0 (.inl rfl)),⟨?_,?_⟩,?_⟩⟩
  · rintro _ (rfl | rfl)
    · exact bottom_integrate ha (hf.first 0 (.inl rfl))
    · intro z hz
      change endIntegral a z = 0
      rw [he z hz]
      ext v
      have h := congrArg (fun f : X [⋀^Fin 0]→L[ℝ] ℝ ↦ f (fun i ↦ Fin.elim0 i)) (hf₀ (x := z.2) trivial)
      change endIntegral a (0,z.2) _ = 0 at h
      exact (congrArg (endIntegral a (0,z.2)) (Subsingleton.elim _ _)).trans h
  · intro c h
    have hI : c ∈ Icc (0:ℝ) 1 := by rcases h with rfl | rfl <;> simp
    exact integrate_on_face (f := Prod.mk c) (S := univ) (T := band univ) (contDiff_const.prodMk contDiff_id) (fun _ hx ↦ ⟨hI,hx⟩) ha (hf.second c h)
  · exact fun z hz ↦ integrate_zero hz.1 fun _ ht ↦ hg ⟨ht,hz.2⟩

theorem two {a : Form (ℝ × ℝ × X) 2} (ha : Regular a (ambient X))
    (hc : Closed a (ambient X)) (hf : ZeroFaces a univ) (hg : EqOn a 0 (square U))
    (hU : IsOpen U) (hne : U.Nonempty) : Nonempty (Primitive a U) := by
  let b := endIntegral a
  have hb : Regular b (band univ) := regular_endIntegral ha
  have hbc : Closed b (band univ) := closed_endIntegral ha hc (hf.first 0 (.inl rfl)) (hf.first 1 (.inr rfl))
  have hbf (c : ℝ) (h : c = 0 ∨ c = 1) : EqOn (trace c b) 0 univ := endIntegral_face ha hf c h
  have hbu : EqOn b 0 (band U) := endIntegral_zero hg
  let Q := integrate b
  have hQ : Regular Q (band univ) := regular_integrate hb
  have hd : EqOn (extDeriv Q) b (band univ) := extDeriv_integrate hb hbc (hbf 0 (.inl rfl))
  have hQf (c : ℝ) (h : c = 0 ∨ c = 1) : EqOn (trace c Q) 0 univ := by
    rcases h with rfl | rfl
    · exact bottom_integrate hb (hbf 0 (.inl rfl))
    · exact end_zero hb hbc hbf hne hbu
  refine ⟨⟨relative a Q,regular_relative ha hQ, extDeriv_relative ha hQ hc (hf.first 0 (.inl rfl)),
    ⟨?_,?_⟩,?_⟩⟩
  · rintro _ (rfl | rfl)
    · exact bottom_relative ha hQ (hf.first 0 (.inl rfl))
    · exact top_relative hQ hd
  · intro c h
    have hI : c ∈ Icc (0:ℝ) 1 := by rcases h with rfl | rfl <;> simp
    exact relative_on_face (f := Prod.mk c) (S := univ) (T := band univ) uniqueDiffOn_univ (contDiff_const.prodMk contDiff_id)
      (fun _ hx ↦ ⟨hI,hx⟩) ha hQ (hf.second c h) (hQf c h)
  · exact relative_zero (uniqueDiff_band hU.uniqueDiffOn) (fun z hz ↦ hQ z ⟨hz.1,trivial⟩)
      (fun z hz ↦ integrate_zero hz.1 fun _ ht ↦ hbu ⟨ht,hz.2⟩) hg

end
end Submission.Obl.Surgery__movingMeridianMoment.RelativePage
