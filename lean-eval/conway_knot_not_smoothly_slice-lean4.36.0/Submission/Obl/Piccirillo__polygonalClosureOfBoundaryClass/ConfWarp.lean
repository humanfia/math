import Submission.Obl.Piccirillo__wordOfGeometricBraid.PathComparison
import Submission.Lib.DiskMeridians

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function Lib.DiskMeridians
open scoped Real unitInterval
noncomputable section

/-- Apply a continuous family of injections to the points of a continuous
family of unordered configurations. -/
def mapConfigurations {A : Type*} [TopologicalSpace A] {n : ℕ}
    (K : C(A,Conf n)) (f : A → ℂ → ℂ) (hf : Continuous f.uncurry)
    (hi : ∀ a, Injective (f a)) : C(A, Conf n) where
  toFun a := ⟨(K a).val.map (f a) (by fun_prop),
    ⟨(K a).property.some.trans (Equiv.Set.imageOfInjOn _ _ (hi a).injOn)⟩⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp K.continuous).compacts_map' hf) _

/-- Rotate by a positive quarter-turn, rescale its two axes, and translate
the real axis to the signed radius of the current page. -/
def warp (c r s : ℝ) (z : ℂ) : ℂ :=
  let v := Complex.exp ((Real.pi/2*s:ℝ)*Complex.I) * z
  ⟨((1-s)+s*r/50)*v.re + s*(r-2), ((1-s)+s*c)*v.im⟩

theorem warp_continuous (c : ℝ) : Continuous (fun p : (ℝ × ℝ) × ℂ => warp c p.1.1 p.1.2 p.2) := by
  have mk {A : Type} [TopologicalSpace A] {a b : A → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun x => (⟨a x,b x⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  unfold warp
  apply mk <;> fun_prop

theorem warp_zero (c r : ℝ) (z : ℂ) : warp c r 0 z = z := by simp [warp]

theorem warp_one (c r : ℝ) (z : ℂ) : warp c r 1 z = ⟨r*(1-z.im/50)-2,c*z.re⟩ := by
  rw [warp]
  simp only [mul_one,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add,
    sub_self]
  congr 1
  ring

theorem warp_injective {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (s : I) :
    Injective (warp c r s) := by
  have pos {a : ℝ} (ha : 0 < a) : 0 < (1-s.val)+s.val*a := by
    rcases s.2.2.eq_or_lt with h|h
    · rw [h]; simpa
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg s.2.1 ha.le)
  have p₁ : 0 < (1-s.val)+s.val*r/50 := by
    rw [mul_div_assoc]; exact pos (div_pos hr (by norm_num))
  have p₂ := pos hc
  intro x y h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  dsimp [warp] at hre him
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (Complex.ext
    (mul_left_cancel₀ p₁.ne' (add_right_cancel hre)) (mul_left_cancel₀ p₂.ne' him))

/-- Read a square whose two side paths coincide as a change of marking. -/
theorem loopValue_of_square {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x x) (q : Path y y) (a : Path x y) (F : C(I × I,X))
    (hp : ∀ t, F (0,t) = p t) (hq : ∀ t, F (1,t) = q t)
    (hs : ∀ t, F (t,0) = a t) (ht : ∀ t, F (t,1) = a t) :
    loopValue ((a.trans q).trans a.symm) = loopValue p := by
  have h := Piccirillo__wordOfGeometricBraid.square_sides p q a a F hp hq hs ht
  apply congrArg (fun v => (FundamentalGroup.fromPath v)⁻¹)
  change ((Path.Homotopic.Quotient.mk a).trans (.mk q)).trans
    (Path.Homotopic.Quotient.mk a).symm = _
  rw [← h,Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
