import Submission.P2M.Context_ec55bc3c381246de8e5a4b82a4d4130e
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Topology.Bases
                                                 
                                                             
                                           
                             

open Set Filter Topology TopologicalSpace

theorem _root_.P2M_Sol_a717ece9c6604e00a67c0ca5b0161ff1.solution {M : Type*} [TopologicalSpace M] [SeparableSpace M]
    (t f : M → ℂ) (ht : Continuous t)
    (htn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, t y = t x)
    (hfn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    {c : ℂ | ∃ x, ∀ᶠ y in 𝓝 x,
      Complex.exp (c * t y) * f y = Complex.exp (c * t x) * f x}.Countable ∧
    ∃ c : ℂ, ∀ x, ¬ ∀ᶠ y in 𝓝 x,
      Complex.exp (c * t y) * f y = Complex.exp (c * t x) * f x := by
  classical
  let F : ℂ → M → ℂ := fun c x => Complex.exp (c * t x) * f x
  let B : ℂ → Set M := fun c => {x | ∀ᶠ y in 𝓝 x, F c y = F c x}
  let C : Set ℂ := {c | (B c).Nonempty}
  have hBo (c : ℂ) : IsOpen (B c) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp hx
    refine mem_of_superset (hVo.mem_nhds hxV) ?_
    intro y hy
    filter_upwards [hVo.mem_nhds hy] with w hw
    exact (hV hw).trans (hV hy).symm
  have hdis : C.PairwiseDisjoint B := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro x hxa hxb
    have hfx : f x ≠ 0 := by
      intro hx
      apply hfn x
      filter_upwards [hxa] with y hy
      have he : Complex.exp (a * t y) * f y = 0 := by simpa [F, hx] using hy
      exact (mul_eq_zero.mp he).resolve_left (Complex.exp_ne_zero _)
    let z := (a - b) * t x
    let hd := Complex.hasStrictDerivAt_exp z
    let g := hd.localInverse Complex.exp (Complex.exp z) z (Complex.exp_ne_zero z)
    have hli : ∀ᶠ u in 𝓝 z, g (Complex.exp u) = u :=
      hd.eventually_left_inverse (Complex.exp_ne_zero z)
    have hliy : ∀ᶠ y in 𝓝 x,
        g (Complex.exp ((a - b) * t y)) = (a - b) * t y :=
      (continuous_const.mul ht).continuousAt.eventually hli
    apply htn x
    filter_upwards [hxa, hxb, hliy] with y hya hyb hyi
    have hfy : f y ≠ 0 := by
      intro hy
      have he : 0 = Complex.exp (a * t x) * f x := by simpa [F, hy] using hya
      exact (mul_ne_zero (Complex.exp_ne_zero _) hfx) he.symm
    have he := congrArg₂ (fun u v : ℂ => u / v) hya hyb
    dsimp only [F] at he
    rw [mul_div_mul_right _ _ hfy, mul_div_mul_right _ _ hfx] at he
    have hexp : Complex.exp ((a - b) * t y) = Complex.exp ((a - b) * t x) := by
      simpa only [sub_mul, Complex.exp_sub] using he
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    exact hyi.symm.trans ((congrArg g hexp).trans hliy.self_of_nhds)
  have hCc : C.Countable := hdis.countable_of_isOpen (fun c _ => hBo c) (fun _ h => h)
  refine ⟨hCc, ?_⟩
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem C).mp (by
    intro h
    exact not_countable_complex (h ▸ hCc))
  exact ⟨c, fun x hx => hc ⟨x, hx⟩⟩

