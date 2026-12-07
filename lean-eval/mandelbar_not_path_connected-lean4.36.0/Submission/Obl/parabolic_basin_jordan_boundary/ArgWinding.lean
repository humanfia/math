import Submission.Port.RealIrreducible
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Argument change along paths

For a continuous nonvanishing `f : ℝ → ℂ` on `[a, b]`, `argChange f a b = L b - L a` for any
continuous logarithm `L` of `f` on `[a, b]` (lifts exist through the covering `exp`). Basic
calculus: products, interval additivity, values in the slit plane, and the winding-number
properties of `t ↦ γ t - y` for a closed path `γ` (local constancy in `y`, constancy on
preconnected sets avoiding `γ`, vanishing far away).
-/

namespace Submission.Obl.parabolic_basin_jordan_boundary

open Set Metric Complex Filter Topology
open scoped ComplexConjugate Real

noncomputable section

/-- A function which is locally constant along a preconnected set is constant on it. -/
theorem eq_of_eventually_eq_of_isPreconnected {X Y : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {F : X → Y} (hF : ∀ x ∈ S, ∀ᶠ x' in 𝓝[S] x, F x' = F x)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : F x = F y := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hloc : IsLocallyConstant (fun p : S => F p) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    exact (eventually_nhds_subtype_iff S p (fun x => F x = F p)).mpr (hF p p.2)
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- `L` is a continuous logarithm of `f` on `s`. -/
def IsLogOn {X : Type*} [TopologicalSpace X] (f L : X → ℂ) (s : Set X) : Prop :=
  ContinuousOn L s ∧ ∀ t ∈ s, exp (L t) = f t

theorem IsLogOn.mono {X : Type*} [TopologicalSpace X] {f L : X → ℂ} {s t : Set X}
    (h : IsLogOn f L s) (hts : t ⊆ s) : IsLogOn f L t :=
  ⟨h.1.mono hts, fun x hx => h.2 x (hts hx)⟩

theorem IsLogOn.congr {X : Type*} [TopologicalSpace X] {f g L : X → ℂ} {s : Set X}
    (h : IsLogOn f L s) (hfg : EqOn f g s) : IsLogOn g L s :=
  ⟨h.1, fun x hx => (h.2 x hx).trans (hfg hx)⟩

theorem IsLogOn.mul {X : Type*} [TopologicalSpace X] {f g L K : X → ℂ} {s : Set X}
    (hL : IsLogOn f L s) (hK : IsLogOn g K s) :
    IsLogOn (fun t => f t * g t) (fun t => L t + K t) s :=
  ⟨hL.1.add hK.1, fun t ht => by rw [exp_add, hL.2 t ht, hK.2 t ht]⟩

/-- Continuous logarithms exist on compact intervals. -/
theorem exists_isLogOn_Icc {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ L : ℝ → ℂ, IsLogOn f L (Icc a b) := by
  let F : C(ℝ, ℂ) := ⟨fun t => f (projIcc a b hab t),
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc a b hab t).2)⟩
  have hF : ∀ t, F t ≠ 0 := fun t => h0 _ (projIcc a b hab t).2
  obtain ⟨L, hL, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (0 : ℝ)) (e₀ := Complex.log (F 0)) (Complex.exp_log (hF 0)) (fun t ↦ hF t)
  refine ⟨L, L.continuous.continuousOn, fun t ht => ?_⟩
  have h := congrFun hL.2 t
  simp only [Function.comp_apply] at h
  rw [h]
  show f (projIcc a b hab t) = f t
  rw [projIcc_of_mem hab ht]

/-- Continuous logarithms exist on the closed unit disc. -/
theorem exists_isLogOn_closedBall {q : ℂ → ℂ} (hq : ContinuousOn q (closedBall (0:ℂ) 1))
    (h0 : ∀ z ∈ closedBall (0:ℂ) 1, q z ≠ 0) :
    ∃ Q : ℂ → ℂ, IsLogOn q Q (closedBall (0:ℂ) 1) := by
  have hpos : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_of_lt_of_le one_pos (le_max_left _ _)
  let ρ : ℂ → ℂ := fun z => z / ((max 1 ‖z‖ : ℝ) : ℂ)
  have hρc : Continuous ρ := by
    refine continuous_id.div (continuous_ofReal.comp (continuous_const.max continuous_norm)) ?_
    intro z
    exact_mod_cast (hpos z).ne'
  have hρm : ∀ z, ρ z ∈ closedBall (0:ℂ) 1 := by
    intro z
    rw [mem_closedBall_zero_iff]
    simp only [ρ, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (hpos z)]
    rw [div_le_one (hpos z)]
    exact le_max_right _ _
  have hρid : ∀ z ∈ closedBall (0:ℂ) 1, ρ z = z := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    simp only [ρ, max_eq_left hz, ofReal_one, div_one]
  let F : C(ℂ, ℂ) := ⟨fun z => q (ρ z), hq.comp_continuous hρc hρm⟩
  have hF : ∀ z, F z ≠ 0 := fun z => h0 _ (hρm z)
  obtain ⟨L, hL, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (0 : ℂ)) (e₀ := Complex.log (F 0)) (Complex.exp_log (hF 0)) (fun t ↦ hF t)
  refine ⟨L, L.continuous.continuousOn, fun z hz => ?_⟩
  have h := congrFun hL.2 z
  simp only [Function.comp_apply] at h
  rw [h]
  show q (ρ z) = q z
  rw [hρid z hz]

theorem eq_zero_of_exp_eq_one_of_norm_lt {z : ℂ} (h : exp z = 1) (hz : ‖z‖ < 2 * π) :
    z = 0 := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.mp h
  have hnorm : ‖(n : ℂ) * (2 * π * I)‖ = |(n : ℝ)| * (2 * π) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
  rw [hnorm] at hz
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [Real.pi_pos]
  have h2 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp this
  simp [h2]

/-- Two continuous logarithms on a preconnected set have the same increments. -/
theorem IsLogOn.sub_eq {f L K : ℝ → ℂ} {s : Set ℝ} (hs : IsPreconnected s)
    (hL : IsLogOn f L s) (hK : IsLogOn f K s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    L b - L a = K b - K a := by
  have hD : ∀ t ∈ s, ∀ᶠ t' in 𝓝[s] t, L t' - K t' = L t - K t := by
    intro t ht
    have hc : ContinuousWithinAt (fun t => L t - K t) s t := (hL.1 t ht).sub (hK.1 t ht)
    have hev : ∀ᶠ t' in 𝓝[s] t, dist (L t' - K t') (L t - K t) < 2 * π :=
      Metric.tendsto_nhds.mp hc (2 * π) (by positivity)
    filter_upwards [hev, self_mem_nhdsWithin] with t' ht' hts
    have hexp : ∀ r ∈ s, exp (L r - K r) = 1 := by
      intro r hr
      rw [exp_sub, show exp (L r) = exp (K r) from (hL.2 r hr).trans (hK.2 r hr).symm,
        div_self (exp_ne_zero _)]
    have he : exp ((L t' - K t') - (L t - K t)) = 1 := by
      rw [exp_sub, hexp t' hts, hexp t ht, div_one]
    have hz := eq_zero_of_exp_eq_one_of_norm_lt he (by rwa [← dist_eq_norm])
    exact sub_eq_zero.mp hz
  have := eq_of_eventually_eq_of_isPreconnected hs (F := fun t => L t - K t) hD ha hb
  linear_combination -this

/-- The change of a continuous argument of `f` along `[a, b]` (`0` if `f` has no continuous
logarithm there). -/
def argChange (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  open Classical in
  if h : ∃ L : ℝ → ℂ, IsLogOn f L (Icc a b) then h.choose b - h.choose a else 0

theorem argChange_eq {f L : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hL : IsLogOn f L (Icc a b)) :
    argChange f a b = L b - L a := by
  have h : ∃ L : ℝ → ℂ, IsLogOn f L (Icc a b) := ⟨L, hL⟩
  rw [argChange, dite_eq_left h]
  exact IsLogOn.sub_eq isPreconnected_Icc h.choose_spec hL ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩

theorem argChange_congr {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h : EqOn f g (Icc a b)) :
    argChange f a b = argChange g a b := by
  by_cases hex : ∃ L, IsLogOn f L (Icc a b)
  · obtain ⟨L, hL⟩ := hex
    rw [argChange_eq hab hL, argChange_eq hab (hL.congr h)]
  · have hex' : ¬ ∃ L, IsLogOn g L (Icc a b) := fun ⟨L, hL⟩ => hex ⟨L, hL.congr h.symm⟩
    rw [argChange, dite_eq_right hex, argChange, dite_eq_right hex']

theorem argChange_mul {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ t ∈ Icc a b, f t ≠ 0)
    (hg : ContinuousOn g (Icc a b)) (hg0 : ∀ t ∈ Icc a b, g t ≠ 0) :
    argChange (fun t => f t * g t) a b = argChange f a b + argChange g a b := by
  obtain ⟨L, hL⟩ := exists_isLogOn_Icc hab hf hf0
  obtain ⟨K, hK⟩ := exists_isLogOn_Icc hab hg hg0
  rw [argChange_eq hab hL, argChange_eq hab hK, argChange_eq hab (hL.mul hK)]
  ring

theorem argChange_exp {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    argChange (fun t => exp (g t)) a b = g b - g a :=
  argChange_eq hab ⟨hg, fun _ _ => rfl⟩

theorem argChange_const (c : ℂ) {a b : ℝ} (hab : a ≤ b) : argChange (fun _ => c) a b = 0 := by
  by_cases hc : c = 0
  · subst hc
    rw [argChange, dite_eq_right]
    rintro ⟨L, hL⟩
    exact exp_ne_zero _ (hL.2 a ⟨le_rfl, hab⟩)
  · rw [argChange_eq hab (L := fun _ => log c) ⟨continuousOn_const, fun _ _ => exp_log hc⟩]
    ring

theorem argChange_add_interval {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) (h0 : ∀ t ∈ Icc a c, f t ≠ 0) :
    argChange f a c = argChange f a b + argChange f b c := by
  obtain ⟨L, hL⟩ := exists_isLogOn_Icc (hab.trans hbc) hf h0
  rw [argChange_eq (hab.trans hbc) hL, argChange_eq hab (hL.mono (Icc_subset_Icc_right hbc)),
    argChange_eq hbc (hL.mono (Icc_subset_Icc_left hab))]
  ring

/-- A function with values in the slit plane has the principal logarithm as a lift. -/
theorem argChange_of_mapsTo_slitPlane {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hs : ∀ t ∈ Icc a b, f t ∈ slitPlane) :
    argChange f a b = log (f b) - log (f a) :=
  argChange_eq hab ⟨hf.clog hs, fun t ht => exp_log (slitPlane_ne_zero (hs t ht))⟩

/-- If `f * c` lies in the slit plane for a constant `c`, the argument change of `f` is read off
from the principal logarithm of `f * c`. -/
theorem argChange_eq_log_sub_of_mul_mem_slitPlane {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {c : ℂ} (hs : ∀ t ∈ Icc a b, f t * c ∈ slitPlane) :
    argChange f a b = log (f b * c) - log (f a * c) := by
  have hc : c ≠ 0 := by
    intro h
    have := hs a ⟨le_rfl, hab⟩
    rw [h, mul_zero] at this
    exact slitPlane_ne_zero this rfl
  have hf0 : ∀ t ∈ Icc a b, f t ≠ 0 := fun t ht h => by
    have := hs t ht
    rw [h, zero_mul] at this
    exact slitPlane_ne_zero this rfl
  have h := argChange_mul (g := fun _ => c) hab hf hf0 continuousOn_const (fun _ _ => hc)
  rw [argChange_const c hab, add_zero] at h
  rw [← h]
  exact argChange_of_mapsTo_slitPlane hab (hf.mul continuousOn_const) hs

/-- Composition with a continuous logarithm on a set containing the path. -/
theorem argChange_comp_of_isLogOn {X : Type*} [TopologicalSpace X] {q Q : X → ℂ} {s : Set X}
    (hQ : IsLogOn q Q s) {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hγs : MapsTo γ (Icc a b) s) :
    argChange (fun t => q (γ t)) a b = Q (γ b) - Q (γ a) :=
  argChange_eq hab ⟨hQ.1.comp hγ hγs, fun _ ht => hQ.2 _ (hγs ht)⟩

/-- **Local constancy of the winding number.** -/
theorem argChange_sub_eventually_eq {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b) {y : ℂ}
    (hy : ∀ t ∈ Icc a b, γ t ≠ y) :
    ∀ᶠ y' in 𝓝 y, argChange (fun t => γ t - y') a b = argChange (fun t => γ t - y) a b := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (hγ.sub continuousOn_const).norm
  have hε : 0 < ‖γ t₀ - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (hy t₀ ht₀))
  filter_upwards [ball_mem_nhds y hε] with y' hy'
  have hne : ∀ t ∈ Icc a b, γ t - y ≠ 0 := fun t ht => sub_ne_zero.2 (hy t ht)
  have hratio : ∀ t ∈ Icc a b, (γ t - y') / (γ t - y) ∈ slitPlane := by
    intro t ht
    have h1 : (γ t - y') / (γ t - y) = 1 + (y - y') / (γ t - y) := by
      field_simp [hne t ht]
      ring
    rw [h1]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne t ht))]
    calc ‖y - y'‖ = dist y' y := by rw [dist_eq_norm, norm_sub_rev]
      _ < ‖γ t₀ - y‖ := hy'
      _ ≤ ‖γ t - y‖ := hmin ht
  have hcont : ContinuousOn (fun t => (γ t - y') / (γ t - y)) (Icc a b) :=
    (hγ.sub continuousOn_const).div (hγ.sub continuousOn_const) hne
  calc argChange (fun t => γ t - y') a b
      = argChange (fun t => (γ t - y) * ((γ t - y') / (γ t - y))) a b := by
        apply argChange_congr hab
        intro t ht
        simp only
        field_simp [hne t ht]
    _ = argChange (fun t => γ t - y) a b + argChange (fun t => (γ t - y') / (γ t - y)) a b :=
        argChange_mul hab (hγ.sub continuousOn_const) hne hcont
          (fun t ht => slitPlane_ne_zero (hratio t ht))
    _ = argChange (fun t => γ t - y) a b := by
        rw [argChange_of_mapsTo_slitPlane hab hcont hratio, hclosed, sub_self, add_zero]

/-- The winding number of a closed path is constant on preconnected sets avoiding it. -/
theorem argChange_sub_eq_of_isPreconnected {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b) {S : Set ℂ} (hS : IsPreconnected S)
    (hSγ : ∀ y ∈ S, ∀ t ∈ Icc a b, γ t ≠ y) {y y' : ℂ} (hy : y ∈ S) (hy' : y' ∈ S) :
    argChange (fun t => γ t - y) a b = argChange (fun t => γ t - y') a b :=
  eq_of_eventually_eq_of_isPreconnected hS (F := fun y => argChange (fun t => γ t - y) a b)
    (fun z hz => nhdsWithin_le_nhds (argChange_sub_eventually_eq hab hγ hclosed (hSγ z hz)))
    hy hy'

/-- The winding number of a closed path around a far away point vanishes. -/
theorem argChange_sub_eq_zero_of_norm_lt {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b) {y : ℂ}
    (hy : ∀ t ∈ Icc a b, ‖γ t‖ < ‖y‖) : argChange (fun t => γ t - y) a b = 0 := by
  have hy0 : y ≠ 0 := by
    intro h
    have := hy a ⟨le_rfl, hab⟩
    rw [h, norm_zero] at this
    exact (norm_nonneg _).not_gt this
  have hmem : ∀ t ∈ Icc a b, 1 + -(γ t / y) ∈ slitPlane := fun t ht =>
    mem_slitPlane_of_norm_lt_one (by
      rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hy0)]
      exact hy t ht)
  have hcont : ContinuousOn (fun t => 1 + -(γ t / y)) (Icc a b) :=
    continuousOn_const.add (hγ.div_const y).neg
  calc argChange (fun t => γ t - y) a b
      = argChange (fun t => (1 + -(γ t / y)) * (-y)) a b := by
        apply argChange_congr hab
        intro t _
        simp only
        field_simp
        ring
    _ = argChange (fun t => 1 + -(γ t / y)) a b + argChange (fun _ => -y) a b :=
        argChange_mul hab hcont (fun t ht => slitPlane_ne_zero (hmem t ht)) continuousOn_const
          (fun _ _ => neg_ne_zero.2 hy0)
    _ = 0 := by
        rw [argChange_of_mapsTo_slitPlane hab hcont hmem, argChange_const _ hab, hclosed]
        ring

/-- The circle `θ ↦ u e^{iθ}`, run once, winds once around every point of the open unit disc. -/
theorem argChange_circle {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ < 1) (a : ℝ) :
    argChange (fun θ : ℝ => u * exp (θ * I) - w) a (a + 2 * π) = 2 * π * I := by
  have hab : a ≤ a + 2 * π := by linarith [Real.pi_pos]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have huu : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hsmall : ∀ θ : ℝ, ‖w * conj u * exp (-(θ * I))‖ < 1 := by
    intro θ
    have : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, norm_mul, Complex.norm_conj, hu, this, norm_exp_ofReal_mul_I]
    simpa using hw
  have hmem : ∀ θ ∈ Icc a (a + 2 * π), 1 + -(w * conj u * exp (-((θ : ℂ) * I))) ∈ slitPlane :=
    fun θ _ => mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hsmall θ)
  have hcont1 : ContinuousOn (fun θ : ℝ => log u + θ * I) (Icc a (a + 2 * π)) := by fun_prop
  have hcont2 : ContinuousOn (fun θ : ℝ => 1 + -(w * conj u * exp (-((θ : ℂ) * I))))
      (Icc a (a + 2 * π)) := by fun_prop
  calc argChange (fun θ : ℝ => u * exp (θ * I) - w) a (a + 2 * π)
      = argChange (fun θ : ℝ => exp (log u + θ * I) *
          (1 + -(w * conj u * exp (-((θ : ℂ) * I))))) a (a + 2 * π) := by
        apply argChange_congr hab
        intro θ _
        simp only
        rw [exp_add, exp_log hu0]
        have h2 : exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I)) = 1 := by
          rw [← exp_add, add_neg_cancel, exp_zero]
        linear_combination (w * exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I))) * huu + w * h2
    _ = argChange (fun θ : ℝ => exp (log u + θ * I)) a (a + 2 * π) +
          argChange (fun θ : ℝ => 1 + -(w * conj u * exp (-((θ : ℂ) * I)))) a (a + 2 * π) :=
        argChange_mul hab (by fun_prop) (fun _ _ => exp_ne_zero _) hcont2
          (fun θ hθ => slitPlane_ne_zero (hmem θ hθ))
    _ = 2 * π * I := by
        rw [argChange_exp hab hcont1, argChange_of_mapsTo_slitPlane hab hcont2 hmem]
        have hper : exp (-((((a + 2 * π : ℝ)) : ℂ) * I)) = exp (-((a : ℂ) * I)) := by
          have : -((((a + 2 * π : ℝ)) : ℂ) * I) = -((a : ℂ) * I) - 2 * π * I := by
            push_cast; ring
          rw [this, exp_sub, Complex.exp_two_pi_mul_I, div_one]
        rw [hper]
        push_cast
        ring

end

end Submission.Obl.parabolic_basin_jordan_boundary
