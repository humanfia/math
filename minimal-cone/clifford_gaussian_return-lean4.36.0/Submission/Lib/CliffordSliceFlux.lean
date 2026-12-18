import Submission.Lib.CliffordSlice

/-! # Comparison by a flux on an angular slice

The primitive of the moment is recentered and divided by z³(1−z²).
This permits ordinary continuous functions in the test even for fluxes
with apparently singular coefficients at the endpoints.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSlice

set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSliceFlux

variable {a b : ℝ} {J T : ℝ → ℝ}

private theorem noninc (hab : a < b) (hc : ContinuousOn T (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivWithinAt T d (Ici x) x ∧ d ≤ 0) :
    AntitoneOn T (Icc a b) := by
  have aux (x y : ℝ) (hx : a < x) (hy : y ≤ b) (hxy : x ≤ y) : T y ≤ T x := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary
      (hc.mono (Icc_subset_Icc hx.le hy)) (B := fun _ => T x) (B' := fun _ => 0)
      le_rfl continuousOn_const
      (fun z _ => (hasDerivAt_const z (T x)).hasDerivWithinAt) _ (right_mem_Icc.mpr hxy)
    intro z hz r hr
    obtain ⟨d, td, dn⟩ := hd z ⟨hx.trans_le hz.1,hz.2.trans_le hy⟩
    exact td.liminf_right_slope_le (dn.trans_lt hr)
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with eq|lt
  · subst x
    obtain eq|lt := hxy.eq_or_lt
    · exact eq ▸ le_rfl
    have ht : Tendsto T (𝓝[>] a) (𝓝 (T a)) :=
      (hc a (left_mem_Icc.mpr hab.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self))
    exact ge_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsGT lt)
      fun z hz => aux z y hz.1 hy.2 hz.2.le)
  · exact aux x y lt hy.2 hxy

/-- Integrate a right derivative upper bound, including the equality case.
No continuity of the derivative or one-sided derivatives at the ends are needed. -/
theorem compare (hab : a < b) (hj : ContinuousOn J (Icc a b)) (ht : ContinuousOn T (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivWithinAt T d (Ici x) x ∧ d ≤ J x) :
    T b - T a ≤ ∫ x in Ioo a b, J x ∧
    ((∫ x in Ioo a b, J x) = T b - T a → ∀ x ∈ Ioo a b,
      ∀ d, HasDerivWithinAt T d (Ici x) x → J x = d) := by
  let P := fun x => ∫ y in a..x, J y
  have pc : ContinuousOn P (Icc a b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (hj.intervalIntegrable_of_Icc hab.le (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le hab.le] at hp
  have pd (x) (hx : x ∈ Ioo a b) : HasDerivAt P (J x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hj.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((hj.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hj.continuousAt (Icc_mem_nhds hx.1 hx.2))
  let S := fun x => T x - P x
  have h : AntitoneOn S (Icc a b) := by
    refine noninc hab (ht.sub pc) ?_
    intro x hx
    obtain ⟨d,h1,h2⟩ := hd x hx
    exact ⟨_,h1.sub (pd x hx).hasDerivWithinAt,sub_nonpos.mpr h2⟩
  have ea : S a = T a := by simp [S,P]
  have eb : S b = T b - ∫ x in Ioo a b, J x := by
    dsimp [S,P]
    rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo]
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  constructor
  · linarith only [ea,eb,h ha hb hab.le]
  intro he x hx d td
  have eqs (y : ℝ) (hy : y ∈ Icc a b) : S y = T a := by
    linarith only [he,ea,eb,h ha hy hy.1,h hy hb hy.2]
  have sc : HasDerivAt S 0 x := by
    refine (hasDerivAt_const x (T a)).congr_of_eventuallyEq ?_
    exact eventually_of_mem (Icc_mem_nhds hx.1 hx.2) eqs
  have hs : HasDerivWithinAt S (d - J x) (Ici x) x := td.sub (pd x hx).hasDerivWithinAt
  have hzero := (hs.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
    (sc.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x))
  exact (sub_eq_zero.mp hzero).symm

/-- Angular derivative of the recentered primitive y. Multiplication
by z(1−z²) clears the denominator in the open interval. -/
def speed (r z x y m : ℝ) : ℝ :=
  let k := 1/8 + 2*r*(1-r)
  ((3*(1-k)+9*k*z^6)*x - 3*m - (3-5*z^2)*y) / (z*(1-z^2))

/-- A primitive of the moment divided by the natural endpoint factors
extends continuously to both faces. The scalar equation for y is used
only in the interior. -/
theorem primitive (r : ℝ) {v : ℝ → ℝ} (hv : Continuous v) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 1) ∧
      ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt y (speed r z (v z) (y z) (moment r v)) z := by
  let m := moment r v
  let k := 1/8 + 2*r*(1-r)
  let f := fun z => (∫ t in (0:ℝ)..z, kernel r t * v t) - z^3*m
  let g := fun z : ℝ => z^3*(1-z^2)
  let p := fun z => (3*(1-k)+9*k*z^6)*v z - 3*m
  let q := fun z : ℝ => 3-5*z^2
  have ht : Continuous (fun t => kernel r t * v t) := by
    delta kernel
    fun_prop
  have hf (z : ℝ) : HasDerivAt f (z^2*p z) z := by
    have h := intervalIntegral.integral_hasDerivAt_right (ht.intervalIntegrable 0 z)
      (ht.stronglyMeasurableAtFilter volume _) ht.continuousAt
    apply (h.sub (((hasDerivAt_id' z).pow 3).mul_const m)).congr_deriv
    dsimp only [p,k,kernel]
    ring
  have hg (z : ℝ) : HasDerivAt g (z^2*q z) z := by
    have hz := hasDerivAt_id' z
    apply ((hz.pow 3).mul ((hasDerivAt_const z (1:ℝ)).sub (hz.pow 2))).congr_deriv
    dsimp only [q, Pi.pow_apply, Pi.sub_apply]
    ring
  let y := fun z => if z = 0 ∨ z = 1 then p z / q z else f z / g z
  have haux (x : ℝ) (hx : x = 0 ∨ x = 1) : ContinuousAt y x := by
    have hp : Continuous p := by dsimp [p]; fun_prop
    have hq : Continuous q := by dsimp [q]; fun_prop
    have nq : q x ≠ 0 := by rcases hx with rfl|rfl <;> norm_num [q]
    have ef : f x = 0 := by
      rcases hx with rfl|rfl
      · simp [f]
      · dsimp [f,m,moment]
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        ring
    have eg : g x = 0 := by rcases hx with rfl|rfl <;> norm_num [g]
    have n0 : ∀ᶠ z in 𝓝[≠] x, z ≠ 0 := by
      rcases hx with rfl|rfl
      · exact self_mem_nhdsWithin
      · exact ((continuousAt_id (x := (1:ℝ))).eventually_ne one_ne_zero).filter_mono nhdsWithin_le_nhds
    have n1 : ∀ᶠ z in 𝓝[≠] x, z ≠ 1 := by
      rcases hx with rfl|rfl
      · exact ((continuousAt_id (x := (0:ℝ))).eventually_ne zero_ne_one).filter_mono nhdsWithin_le_nhds
      · exact self_mem_nhdsWithin
    have hd : Tendsto (fun z => z^2*p z / (z^2*q z)) (𝓝[≠] x) (𝓝 (p x / q x)) := by
      refine ((hp.continuousAt.div hq.continuousAt nq).continuousWithinAt
        (s := {x}ᶜ)).tendsto.congr' ?_
      filter_upwards [n0] with z hz
      exact (mul_div_mul_left _ _ (pow_ne_zero 2 hz)).symm
    have hh : ∀ᶠ z in 𝓝[≠] x, z^2*q z ≠ 0 := by
      filter_upwards [n0,(hq.continuousAt.eventually_ne nq).filter_mono
        (nhdsWithin_le_nhds (s := {x}ᶜ))] with z hz hz'
      exact mul_ne_zero (pow_ne_zero 2 hz) hz'
    have ff := (hf x).continuousAt.continuousWithinAt (s := {x}ᶜ) |>.tendsto
    have gg := (hg x).continuousAt.continuousWithinAt (s := {x}ᶜ) |>.tendsto
    rw [ef] at ff
    rw [eg] at gg
    rw [continuousAt_iff_punctured_nhds,show y x = p x / q x from ite_eq_left hx]
    refine (HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hf)
      (Eventually.of_forall hg) hh ff gg hd).congr' ?_
    filter_upwards [n0,n1] with z hz hz'
    exact (ite_eq_right (not_or.mpr ⟨hz,hz'⟩)).symm
  have hy (z) (hz : z ∈ Ioo (0:ℝ) 1) :
      HasDerivAt y (speed r z (v z) (y z) m) z := by
    have pos : 0 < z := hz.1
    have pos' : 0 < 1-z^2 := sub_pos.mpr (pow_lt_one₀ pos.le hz.2 (by decide))
    have ne : g z ≠ 0 := (mul_pos (pow_pos pos 3) pos').ne'
    have he : y =ᶠ[𝓝 z] fun t => f t / g t := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht'
      exact ite_eq_right (not_or.mpr ⟨ht'.1.ne',ht'.2.ne⟩)
    apply (((hf z).fun_div (hg z) ne).congr_of_eventuallyEq he).congr_deriv
    rw [he.eq_of_nhds]
    change (z^2*p z * g z - f z * (z^2*q z)) / g z ^ 2 =
      (p z - q z * (f z / g z)) / (z*(1-z^2))
    dsimp only [g]
    field_simp
  refine ⟨y,?_,hy⟩
  intro x hx
  by_cases h : x = 0 ∨ x = 1
  · exact (haux x h).continuousWithinAt
  · exact (hy x ⟨lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp h).1),
      lt_of_le_of_ne hx.2 (not_or.mp h).2⟩).continuousAt.continuousWithinAt

/-- A test at fixed r. Here x,y,m are the value, scaled primitive and
moment. The derivative D takes the angular derivative p of x as a last
argument. The radial derivative n is independent. The pointwise estimates
are scalar inequalities on these five inputs. -/
structure Test (A : Function2) (r g d : ℝ)
    (U : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  cont : ∀ m : ℝ, ContinuousOn (fun s : ℝ × ℝ × ℝ => U s.1 s.2.1 s.2.2 m)
    (Icc (0:ℝ) 1 ×ˢ univ)
  left : ∀ x y m : ℝ, U 0 x y m ≤ 0
  right : ∀ x y m : ℝ, (2*r*(1-r)*d + (4-r/(1-r))*g) * m^2 ≤ U 1 x y m
  chain : ∀ z ∈ Ioo (0:ℝ) 1, ∀ (v y : ℝ → ℝ) (m p : ℝ),
    HasDerivAt v p z → HasDerivAt y (speed r z (v z) (y z) m) z →
    HasDerivWithinAt (fun t => U t (v t) (y t) m) (D z (v z) (y z) m p) (Ici z) z
  estimate : ∀ z ∈ Ioo (0:ℝ) 1, ∀ x y m p n : ℝ,
    let q := hess (base A (r,z)) (0,x,n,p) (0,x,n,p) -
      2*g*m * (kernel r z * n + rate r z * x)
    D z x y m p ≤ q ∧ (q = D z x y m p → x = 0)

variable {A : Function2} {r g d : ℝ} {U : ℝ → ℝ → ℝ → ℝ → ℝ}
    {D : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}

/-- Verification of a pointwise test yields the estimate used by
CliffordSlice.Certificate, including its strictness clause. -/
theorem Test.bound (h : Test A r g d U D) (ha : Triangle.Data A) (hr : r ∈ Icc (0:ℝ) 1)
    (v n : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hn : Continuous n) :
    lower r g d v n ≤ slice A r v n ∧
    (slice A r v n = lower r g d v n → ∀ z ∈ Ioo (0:ℝ) 1, v z = 0) := by
  let m := moment r v
  obtain ⟨y,hy,dy⟩ := primitive r hv.continuous
  let T := fun z => U z (v z) (y z) m
  have ht : ContinuousOn T (Icc 0 1) := by
    exact (h.cont m).comp
      (continuousOn_id.prodMk (hv.continuous.continuousOn.prodMk hy))
      (fun z hz => ⟨hz,mem_univ _⟩)
  have td (z) (hz : z ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt T (D z (v z) (y z) m (deriv v z)) (Ici z) z :=
    h.chain z hz v y m _ (hv.differentiable (by simp) z).hasDerivAt (dy z hz)
  let X := fun z => ((0, v z, n z, deriv v z) : Space)
  let H := fun z => hess (base A (r,z)) (X z) (X z)
  let W := fun z => kernel r z * n z + rate r z * v z
  let J := fun z => H z - 2*g*m * W z
  have hc := hv.continuous
  have hx : Continuous X := by
    have hdc := hv.continuous_deriv (by simp)
    dsimp only [X]
    fun_prop
  have hh : ContinuousOn H (Icc 0 1) := by
    intro z hz
    have hp : (r,z) ∈ closedStrip := ⟨hr,(neg_nonpos.mpr zero_le_one).trans hz.1,hz.2⟩
    have sm1 : ContDiffAt ℝ ∞ (fderiv ℝ lag) (base A (r,z)) :=
      (lag_smooth (mass_pos ha hp)).fderiv_right (by simp)
    have sm : ContDiffAt ℝ ∞ hess (base A (r,z)) := sm1.fderiv_right (by simp)
    have cb : Continuous (fun t => base A (r,t)) :=
      (base_cont ha).comp (continuous_const.prodMk continuous_id)
    exact (((sm.continuousAt.comp (f := fun t => base A (r,t)) (x := z) cb.continuousAt)
      |>.clm_apply hx.continuousAt).clm_apply
      hx.continuousAt).continuousWithinAt
  have hw : Continuous W := by
    dsimp only [W]
    delta kernel rate
    fun_prop
  have hj : ContinuousOn J (Icc 0 1) :=
    hh.sub (continuousOn_const.mul hw.continuousOn)
  have hd : ∀ z ∈ Ioo (0:ℝ) 1, ∃ s, HasDerivWithinAt T s (Ici z) z ∧ s ≤ J z := by
    intro z hz
    exact ⟨_,td z hz,(h.estimate z hz (v z) (y z) m (deriv v z) (n z)).1⟩
  obtain ⟨hle,heq⟩ := compare zero_lt_one hj ht hd
  have ej : (∫ z in Ioo (0:ℝ) 1, J z) = slice A r v n - 2*g*m * transport r v n := by
    dsimp only [J]
    rw [integral_sub,integral_const_mul]
    · rfl
    · exact (hh.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · exact (((continuous_const (y := 2*g*m)).mul hw).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h0 : T 0 ≤ 0 := h.left _ _ _
  have h1 : (2*r*(1-r)*d + (4-r/(1-r))*g) * m^2 ≤ T 1 := h.right _ _ _
  change (2*r*(1-r)*d + (4-r/(1-r))*g) * m^2 + 2*g*m * transport r v n ≤ _ ∧ _
  constructor
  · linarith only [h0,h1,hle,ej]
  intro he z hz
  apply (h.estimate z hz (v z) (y z) m (deriv v z) (n z)).2
  refine heq ?_ z hz _ (td z hz)
  change slice A r v n = (2*r*(1-r)*d + (4-r/(1-r))*g) * m^2 +
    2*g*m * transport r v n at he
  linarith only [he,h0,h1,hle,ej]

end Submission.Lib.CliffordSliceFlux
