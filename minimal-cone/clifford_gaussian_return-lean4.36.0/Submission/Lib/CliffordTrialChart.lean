import Submission.Lib.CliffordJetTransport
import Submission.Lib.CliffordThinTrial

/-! # Changing radial parameter for a Gaussian trial

The parameter s satisfies r/(1-r) = (5/32)s(1+3s/2)²/(1-s). The quotient
s/r is regular at zero. Both coordinates of the physical triangle are
rescaled by its reciprocal, so polynomials in s and y² have smooth
representatives at the tip.
-/

open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordStripTrial (JBound)
open Submission.Lib.CliffordThinTrial (collar)
open Submission.Lib.CliffordStripDrive (Amplitude speedSq)
open Submission.Lib.CliffordSupport.Quadratic (scalar)
open Submission.Lib.CliffordStripSeed (raw)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTrialChart

/-- The smooth form of s/r. -/
def K (s : ℝ) : ℝ := s + 32*(1-s)/(5*(1+3*s/2)^2)

def w (s : ℝ) : ℝ := 1 + 9*s/2 - 3*s^2

/-- Map (s,y) to (r,q). -/
def X (p : Plane) : Plane := (p.1 / K p.1, p.2 / K p.1)

/-- In square coordinates x = z², the substitution y = sz gives y² = s²x. -/
def pull (U : Plane → ℝ) (p : Plane) : ℝ := U (p.1,p.1^2*p.2)

/-- Only the formula on the closed band is prescribed. -/
structure Model (U a : Plane → ℝ) : Prop where
  amplitude : Amplitude a
  value : ∀ p ∈ band, a (X p) = Real.sqrt (K p.1) * U (p.1,p.2^2)

/-- A local inverse differential suffices at each point of the collar. -/
def Charts : Prop :=
  ∀ x ∈ collar, ∃ p ∈ interior band, X p = x ∧ ContDiffAt ℝ ∞ X p ∧
    ∃ Y : Plane → Plane →L[ℝ] Plane, ContDiffAt ℝ ∞ Y p ∧
      (∀ᶠ z in 𝓝 p, (fderiv ℝ X z).comp (Y z) = ContinuousLinearMap.id ℝ Plane) ∧
      JBound 8 (13/2) 2000 Y p

/-- The scalar equation after removing the radial square roots and clearing
the cubic denominators. -/
def numerator (a : Plane → ℝ) (p : Plane) : ℝ :=
  (w p.1 * (1 + (X p).1 * a (X p)^2))^3 * scalar 0 a (X p) / Real.sqrt (K p.1)

/-- The factor that turns the cleared numerator into normalized curvature. -/
def weight (a : Plane → ℝ) (p : Plane) : ℝ :=
  Real.sqrt (K p.1) /
    (w p.1 * (1 + (X p).1 * a (X p)^2) * Real.sqrt (speedSq 0 a (X p)))^3

variable {p : Plane}

theorem range_band (hp : p ∈ band) :
    -(13/100000) ≤ p.1 ∧ p.1 ≤ 1 + 6/100000 :=
  ⟨by linarith [hp.1, abs_nonneg p.2],hp.2⟩

theorem w_pos (hp : p ∈ band) : 0 < w p.1 := by
  obtain ⟨h₁,h₂⟩ := range_band hp
  delta w
  nlinarith

theorem K_pos (hp : p ∈ band) : 0 < K p.1 := by
  obtain ⟨h₁,h₂⟩ := range_band hp
  have hd : 0 < 1+3*p.1/2 := by linarith
  delta K
  rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ (by positivity)]
  by_cases h : 0 ≤ p.1
  · have ha : 1 ≤ (1+3*p.1/2)^2 := by nlinarith
    nlinarith
  · have ha : (1+3*p.1/2)^2 ≤ 1 := by nlinarith
    nlinarith

theorem X_smooth (hp : p ∈ band) : ContDiffAt ℝ ∞ X p := by
  have hw : 1+3*p.1/2 ≠ 0 := by linarith [(range_band hp).1]
  have hk : ContDiffAt ℝ ∞ (fun z : Plane => K z.1) p := by
    delta K
    fun_prop (disch := positivity)
  exact (contDiffAt_fst.div hk (K_pos hp).ne').prodMk
    (contDiffAt_snd.div hk (K_pos hp).ne')

theorem K_upper (hp : p ∈ band) : K p.1 < 13/2 := by
  obtain ⟨h₁,h₂⟩ := range_band hp
  have hd : 999/1000 < 1 + 3*p.1/2 := by linarith
  have h₃ : (999/1000)^2 ≤ (1 + 3*p.1/2)^2 :=
    pow_le_pow_left₀ (by norm_num) hd.le 2
  delta K
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 13/2-p.1 by linarith)]

theorem in_band (p : Plane) (h₁ : |p.2| < p.1 + 13/100000) (h₂ : p.1 < 1+6/100000) :
    p ∈ interior band := by
  apply mem_interior_iff_mem_nhds.mpr
  have ht : IsOpen {z : Plane | |z.2| < z.1+13/100000 ∧ z.1 < 1+6/100000} :=
    (isOpen_lt continuous_snd.abs (continuous_fst.add continuous_const)).inter
      (isOpen_lt continuous_fst continuous_const)
  filter_upwards [ht.mem_nhds (show p ∈ _ from ⟨h₁,h₂⟩)] with q hq
  exact ⟨hq.1.le,hq.2.le⟩

/-- The *interior* of the rescaled band covers the entire open collar,
so pointwise identities on the band suffice to evaluate derivatives. -/
theorem cover {x : Plane} (hx : x ∈ collar) :
    ∃ p ∈ interior band, X p = x := by
  have hq : |x.2| < x.1 + 1/50000 := hx.1
  have hr : x.1 < 1+1/50000 := hx.2
  have hm (s : ℝ) (hs : s ∈ Icc (-(13/100000)) (1+6/100000)) : (s,(0:ℝ)) ∈ band :=
    ⟨by change |(0:ℝ)| ≤ _; rw [abs_zero]; dsimp; linarith [hs.1],hs.2⟩
  have hc : ContinuousOn (fun s => s / K s) (Icc (-(13/100000)) (1+6/100000)) := by
    intro s hs
    have h : ContinuousAt (fun z : ℝ => (X (z,(0:ℝ))).1) s :=
      ((X_smooth (hm s hs)).continuousAt.comp (x := s) (f := fun t : ℝ => (t,(0:ℝ)))
        (continuousAt_id.prodMk continuousAt_const)).fst
    exact h.continuousWithinAt
  have hl : -1/50000 < x.1 := by linarith [hq,abs_nonneg x.2]
  have ht : x.1 ∈ Ioo ((-(13/100000)) / K (-(13/100000))) ((1+6/100000)/K (1+6/100000)) :=
    ⟨lt_trans (by norm_num [K]) hl,lt_trans hr (by norm_num [K])⟩
  have hsub := intermediate_value_Ioo (f := fun s : ℝ => s / K s)
    (by norm_num : -(13/100000:ℝ) ≤ 1+6/100000) hc
  obtain ⟨s,hs,he⟩ := hsub (a := x.1) ht
  have hk : 0 < K s := K_pos (p := (s,0)) (hm s (Ioo_subset_Icc_self hs))
  have hu : K s < 13/2 := K_upper (p := (s,0)) (hm s (Ioo_subset_Icc_self hs))
  change s / K s = x.1 at he
  refine ⟨(s,x.2*K s),in_band (s,x.2*K s) ?_ hs.2, ?_⟩
  · change |x.2*K s| < s + 13/100000
    rw [abs_mul, abs_of_pos hk]
    linarith only [hu, mul_lt_mul_of_pos_right hq hk, (div_eq_iff hk.ne').mp he]
  · apply Prod.ext
    · exact he
    · exact mul_div_cancel_right₀ x.2 hk.ne'

theorem raw_eq {a : Plane → ℝ} (hp : p ∈ band)
    (hh : 0 < 1 + (X p).1 * a (X p)^2) :
    raw a (0,X p) = numerator a p * weight a p := by
  have hk := Real.sqrt_pos.mpr (K_pos hp)
  have hw := w_pos hp
  change scalar 0 a (X p) / (Real.sqrt (speedSq 0 a (X p)))^3 = _
  delta numerator weight
  rw [mul_pow _ (Real.sqrt _),div_mul_div_comm,← mul_assoc,
    div_mul_eq_div_div]
  field_simp

end Submission.Lib.CliffordTrialChart
