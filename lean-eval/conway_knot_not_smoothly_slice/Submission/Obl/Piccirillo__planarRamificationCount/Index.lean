import Mathlib

namespace Submission.Obl.Piccirillo__planarRamificationCount

open Complex Metric Set Filter Function
open scoped Topology

noncomputable section

/-- The quotient on the indicated set is represented by a nonvanishing field on the plane.
The multiplicative formulation also works at common zeros. -/
def SameIndex (s : Set ℂ) (f g : ℂ → ℂ) : Prop :=
  ∃ h : C(ℂ, ℂ), (∀ z, h z ≠ 0) ∧ ∀ z ∈ s, f z = h z * g z

namespace SameIndex

variable {s t : Set ℂ} {f g k f' g' : ℂ → ℂ}

theorem of_eqOn (h : EqOn f g s) : SameIndex s f g :=
  ⟨1, fun _ => one_ne_zero, fun z hz => by simpa using h hz⟩

theorem refl (s : Set ℂ) (f : ℂ → ℂ) : SameIndex s f f := of_eqOn (fun _ _ => rfl)

theorem mono (h : SameIndex s f g) (ht : t ⊆ s) : SameIndex t f g := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨u, hu, fun z hz => he z (ht hz)⟩

theorem trans (h : SameIndex s f g) (h' : SameIndex s g k) : SameIndex s f k := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, he'⟩ := h'
  exact ⟨u*v, fun z => mul_ne_zero (hu z) (hv z), fun z hz => by
    rw [he z hz, he' z hz, ContinuousMap.mul_apply, mul_assoc]⟩

theorem symm (h : SameIndex s f g) : SameIndex s g f := by
  obtain ⟨u, hu, he⟩ := h
  refine ⟨⟨_, u.continuous.inv₀ hu⟩, fun z => inv_ne_zero (hu z), fun z hz => ?_⟩
  change _ = (u z)⁻¹ * _
  rw [he z hz, inv_mul_cancel_left₀ (hu z)]

theorem mul (h : SameIndex s f g) (h' : SameIndex s f' g') :
    SameIndex s (fun z => f z * f' z) (fun z => g z * g' z) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, he'⟩ := h'
  exact ⟨u*v, fun z => mul_ne_zero (hu z) (hv z), fun z hz => by
    change f z * f' z = (u z * v z) * _
    rw [he z hz, he' z hz]; ring⟩

theorem zpow (h : SameIndex s f g) (m : ℤ) :
    SameIndex s (fun z => f z ^ m) (fun z => g z ^ m) := by
  obtain ⟨u, hu, he⟩ := h
  refine ⟨⟨_, u.continuous.zpow₀ m (fun z => Or.inl (hu z))⟩,
    fun z => zpow_ne_zero _ (hu z), fun z hz => ?_⟩
  change f z ^ m = u z ^ m * g z ^ m
  rw [he z hz, mul_zpow]

theorem prod {ι : Type*} (a : Finset ι) {F G : ι → ℂ → ℂ}
    (h : ∀ i ∈ a, SameIndex s (F i) (G i)) :
    SameIndex s (fun z => ∏ i ∈ a, F i z) (fun z => ∏ i ∈ a, G i z) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using refl s (fun _ => 1)
  | @insert i a hi ih =>
    simpa [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Extend the quotient after extending a continuous logarithm by Tietze's theorem. -/
theorem of_log (hs : IsClosed s) {L : ℂ → ℂ} (hL : ContinuousOn L s)
    (he : ∀ z ∈ s, f z = (L z).exp * g z) : SameIndex s f g := by
  let l : C(s, ℂ) := ⟨s.domRestrict L, hL.domRestrict⟩
  obtain ⟨u, hu⟩ := l.exists_restrict_eq hs
  refine ⟨⟨_, continuous_exp.comp u.continuous⟩, fun z => exp_ne_zero (u z), fun z hz => ?_⟩
  have eq : u z = L z := congrArg (fun v : C(s, ℂ) => v ⟨z,hz⟩) hu
  exact (he z hz).trans (by change _ = (u z).exp * _; rw [eq])

/-- If the quotient lies in an open disk missing zero, it extends without vanishing. -/
theorem of_ball (hs : IsClosed s) (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hg₀ : ∀ z ∈ s, g z ≠ 0) {b : ℂ} (hb : b ≠ 0)
    (hh : ∀ z ∈ s, ‖f z / g z - b‖ < ‖b‖) : SameIndex s f g := by
  let B := ball (0 : ℂ) ‖b‖
  let : TietzeExtension B := Metric.instTietzeExtensionBall (𝕜 := ℝ) (norm_pos_iff.mpr hb)
  let q : C(s, B) := ⟨_, (((hf.div hg hg₀).sub (g := fun _ => b) continuousOn_const).domRestrict).subtype_mk
    (fun x => show f x / g x - b ∈ B from by simpa [B] using hh x x.2)⟩
  obtain ⟨u, hu⟩ := q.exists_restrict_eq hs
  refine ⟨⟨fun z => (u z : ℂ) + b, (continuous_subtype_val.comp u.continuous).add continuous_const⟩,
    fun z => ?_, fun z hz => ?_⟩
  · have h : ‖(u z : ℂ)‖ < ‖b‖ := mem_ball_zero_iff.mp (u z).2
    intro e
    have he : (u z : ℂ) = -b := eq_neg_of_add_eq_zero_left e
    simp [he] at h
  · have he : (u z : ℂ) = f z / g z - b :=
      congrArg (fun v : C(s, B) => (v ⟨z,hz⟩ : ℂ)) hu
    change _ = ((u z : ℂ) + b) * _
    rw [he, sub_add_cancel, div_mul_cancel₀ _ (hg₀ z hz)]

/-- A field transverse to the tangent of a circle has the same index as its radius vector. -/
theorem of_re_ne (hs : IsClosed s) (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hg₀ : ∀ z ∈ s, g z ≠ 0) (ht : ∀ z ∈ s, (f z / g z).re ≠ 0) : SameIndex s f g := by
  let q := fun z => (f z / g z) * I
  have hq : ContinuousOn q s := (hf.div hg hg₀).mul continuousOn_const
  have hn (z : ℂ) (hz : z ∈ s) : (q z).im ≠ 0 := by simpa [q] using ht z hz
  apply of_log hs ((hq.clog (fun z hz => mem_slitPlane_iff.mpr (Or.inr (hn z hz)))).sub
    (g := fun _ => log I) continuousOn_const)
  intro z hz
  have hn' : q z ≠ 0 := fun e => hn z hz (by simp [e])
  change f z = exp (log (q z) - log I) * g z
  rw [exp_sub, exp_log hn', exp_log I_ne_zero]
  simp [q, I_ne_zero, hg₀ z hz]

/-- A field nonzero on a closed disk admits a nonvanishing extension to the plane. -/
theorem of_disk {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall c r)) (h₀ : ∀ z ∈ closedBall c r, f z ≠ 0) :
    SameIndex (closedBall c r) f (fun _ => 1) := by
  let D := closedBall c r
  let : TietzeExtension D := Metric.instTietzeExtensionClosedBall ℝ c hr
  obtain ⟨u, hu⟩ := (ContinuousMap.id D).exists_restrict_eq isClosed_closedBall
  let v : C(D, ℂ) := ⟨D.domRestrict f, hf.domRestrict⟩
  exact ⟨v.comp u, fun z => h₀ _ (u z).2, fun z hz => by
    have eq : u z = (⟨z,hz⟩ : D) := congrArg (fun v : C(D, D) => v ⟨z,hz⟩) hu
    change f z = f (u z) * 1
    rw [eq, mul_one]⟩

/-- Uniqueness of the exponent on the unit circle, by lifting its exponential parametrization. -/
theorem power_unique {m n : ℤ}
    (h : SameIndex (sphere 0 1) (fun z => z ^ m) (fun z => z ^ n)) : m = n := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨L, hL, hEL⟩ := exists_continuousOn_eqOn_exp_comp
    (U := (univ : Set ℂ)) (by let := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty; unfold IsSimplyConnected; infer_instance) isOpen_univ
    u.continuous.continuousOn (by simpa using hu)
  let z := fun t : ℝ => exp ((t : ℂ)*I)
  have hlog (x : ℂ) : exp (L x) = u x := hEL (mem_univ x)
  let l := fun t : ℝ => L (z t) - (m : ℂ)*(t*I) + (n : ℂ)*(t*I)
  have hl : Continuous l := by
    have hc := continuousOn_univ.mp hL
    dsimp [l, z]; fun_prop
  have hel (t : ℝ) : exp (l t) = 1 := by
    have hz : z t ∈ sphere 0 1 := by simp [z, norm_exp_ofReal_mul_I]
    have ht := he (z t) hz
    rw [← div_eq_iff (zpow_ne_zero n (exp_ne_zero _))] at ht
    simp only [l, exp_add, exp_sub, hlog, exp_int_mul, ← ht]
    change (z t ^ m / z t ^ n) / z t ^ m * z t ^ n = 1
    have hnon : z t ≠ 0 := exp_ne_zero _
    field_simp
  have hc := isCoveringMap_exp.const_of_comp hl
    (fun t v => Subtype.ext ((hel t).trans (hel v).symm)) (2*Real.pi) 0
  simp [l, z, exp_two_pi_mul_I] at hc
  have hn : ((n : ℂ) - m) * (2 * ↑Real.pi * I) = 0 := by linear_combination hc
  have hnm := (mul_eq_zero.mp hn).resolve_right (by simp [Real.pi_ne_zero])
  exact_mod_cast (sub_eq_zero.mp hnm).symm

end SameIndex

end
end Submission.Obl.Piccirillo__planarRamificationCount
