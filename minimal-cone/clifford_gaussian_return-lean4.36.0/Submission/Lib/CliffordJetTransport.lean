import Submission.Lib.CliffordEllipse
import Submission.Lib.CliffordGraph.Motion
import Submission.Lib.CliffordStripTrial.Bounds

/-! # From a residual on a triangle to eight derivatives in physical coordinates

The real collar need only satisfy separate one-sided bounds in the two
triangle variables. Its cost in the complex gauge is computed before taking
Cauchy estimates. Multiplication by a normalizing factor and passage to
physical coordinates then use bounds for real jets only.
-/

open Set Filter Metric
open scoped Topology ContDiff
open Submission.Lib.CliffordEllipse.Ellipse
open Submission.Lib.CliffordStripTrial (JBound pull_bound)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJetTransport

/-- A collar in the coordinates (s,y) with y = s z. -/
def band : Set Plane := {p | |p.2| ≤ p.1 + 13/100000 ∧ p.1 ≤ 1 + 6/100000}

theorem gauge_band {p : Plane} (hp : p ∈ band) :
    gauge (emb p) ≤ 1 + 26/100000 := by
  obtain ⟨s,y⟩ := p
  obtain ⟨hy,hs⟩ : |y| ≤ s + 13/100000 ∧ s ≤ 1 + 6/100000 := hp
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  change ‖1-(s:ℂ)‖ + ‖((s:ℂ)+y)/2‖ + ‖((s:ℂ)-y)/2‖ ≤ _
  norm_cast
  simp only [norm_div,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem band_ball {p : Plane} (hp : p ∈ band) {j : ℕ} (hj : j ≤ 8) :
    closedBall (emb p) (j * (1/110000)) ⊆ tube (3/100) := by
  intro z hz
  let v := z - emb p
  have h : ‖v‖ ≤ 8/110000 := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have h' : (j:ℝ) ≤ 8 := by exact_mod_cast hj
    exact hz.trans (by linarith)
  have h₁ := (norm_fst_le v).trans h
  have h₂ := (norm_snd_le v).trans h
  have hs : Real.sqrt (‖v.1‖^2 + ‖v.2‖^2) ≤ 12/110000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2]
  have h₃ := gauge_change (emb p) v
  rw [show emb p + v = z from add_sub_cancel ..] at h₃
  change gauge z ≤ Real.cosh (3/100)
  linarith only [h₃,h₁,hs,gauge_band hp,cosh_lower (show (0:ℝ) ≤ 3/100 by norm_num)]

variable {P : Space → ℂ} {ε N L : ℝ} {p : Plane}

/-- Interpolate only up to 0.03, independent of the outer tube chosen for
the polynomial growth estimate. -/
theorem band_jets (hp : p ∈ band) (hL : 3/100 ≤ L) (he : 0 < ε) (hN : 0 ≤ N)
    (hd : ∀ z ∈ tube L, ContDiffAt ℂ ∞ P z)
    (h : OnTriangle P ε) (hM : ∀ z ∈ tube L, ‖P z‖ ≤ ε * Real.exp (N*L)) :
    ContDiffAt ℝ ∞ (restrict P) p ∧
    JBound 8 (ε * Real.exp (N*(3/100))) 110000 (restrict P) p := by
  have ht : (0:ℝ) ≤ 3/100 := by norm_num
  have hm : tube (3/100) ⊆ tube L := fun z hz =>
    le_trans hz (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ht,abs_of_nonneg (ht.trans hL)]; exact hL))
  have hd₀ := hd _ (hm (band_ball hp (j := 0) (by decide) (mem_closedBall_self (by positivity))))
  refine ⟨Complex.reCLM.contDiff.contDiffAt.comp p
    ((hd₀.restrict_scalars ℝ).comp p emb.contDiff.contDiffAt),?_⟩
  intro j hj
  refine (jet_restrict hd₀ j).trans ?_
  have hb (z : Space) (hz : z ∈ closedBall (emb p) (j * (1/110000))) :
      ‖P z‖ ≤ ε * Real.exp (N*(3/100)) :=
    interpolate (by linarith) he hN
      (fun w hw => ((hd w hw).differentiableAt (by simp)).differentiableWithinAt)
      h hM ht hL (band_ball hp hj hz)
  refine (cauchy j (by norm_num : (0:ℝ) < 1/110000)
    (fun z hz => hd _ (hm (band_ball hp hj hz))) hb).trans_eq ?_
  rw [one_div,inv_pow,div_inv_eq_mul]

variable {X : Plane → Plane} {Y : Plane → Plane →L[ℝ] Plane}
  {f W : Plane → ℝ} {A B R S : ℝ}

/-- Change variables for a smooth germ. The derivative of X needs to be
inverted only near the point where the estimate is applied. -/
theorem local_pull {n : ℕ}
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hXY : ∀ᶠ z in 𝓝 p, (fderiv ℝ X z).comp (Y z) = ContinuousLinearMap.id ℝ Plane)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hf : ∀ᶠ z in 𝓝 (X p), ContDiffAt ℝ ∞ f z)
    (h : JBound n A L (f ∘ X) p) (hy : JBound n B R Y p) :
    JBound n A (B*(L+n*R)) f (X p) := by
  obtain ⟨g,hg,he⟩ := Submission.Lib.CliffordGraph.smooth_germ hf
  have hs : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ X y := by
    filter_upwards [(hX.of_le (m := 1) (by simp)).eventually (by simp)] with y hy'
    exact hy'.differentiableAt (by simp)
  have hh := h.congr (he.comp_tendsto hX.continuousAt)
  refine JBound.congr (f := g) ?_ he.symm
  intro i hi
  refine (pull_bound (n := i) hX hY hXY hs ha hb hl hr hg
    (fun j hj => hh j (hj.trans hi)) (fun j hj => hy j (hj.trans hi))).trans ?_
  gcongr

/-- A real residual estimate plus a second, coarse estimate on a complex
tube controls the physical jets. X maps (s,y) to physical coordinates,
Y is its inverse differential, and W is the normalization factor. -/
theorem transport (hp : p ∈ band) (hL : 3/100 ≤ L) (he : 0 < ε) (hN : 0 ≤ N)
    (hd : ∀ z ∈ tube L, ContDiffAt ℂ ∞ P z)
    (h : OnTriangle P ε) (hM : ∀ z ∈ tube L, ‖P z‖ ≤ ε * Real.exp (N*L))
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hXY : ∀ᶠ z in 𝓝 p, (fderiv ℝ X z).comp (Y z) = ContinuousLinearMap.id ℝ Plane)
    (hy : JBound 8 B R Y p)
    (hW : ContDiffAt ℝ ∞ W p) (hw : JBound 8 A S W p)
    (hf : ∀ᶠ z in 𝓝 (X p), ContDiffAt ℝ ∞ f z)
    (heq : f ∘ X =ᶠ[𝓝 p] fun z => restrict P z * W z)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R) (hs : 0 ≤ S)
    (hval : ε * Real.exp (N*(3/100)) * A ≤ 1/10^37)
    (hrate : B * (110000 + S + 8*R) ≤ 1000000) :
    JBound 8 (1/10^37) 1000000 f (X p) := by
  obtain ⟨hP,hj⟩ := band_jets hp hL he hN hd h hM
  have hm := (JBound.mul hP hW hj hw).congr heq.symm
  have hu := local_pull hX hY hXY (by positivity) hb (by positivity) hr hf hm hy
  intro j hle
  refine (hu j hle).trans ?_
  rw [Nat.cast_ofNat]
  gcongr

theorem constants :
    2/10^46 * Real.exp (500*(3/100)) * 140 ≤ 1/10^37 ∧
    (6.5:ℝ) * (110000 + 27000 + 8*2000) ≤ 1000000 := by
  refine ⟨?_,by norm_num⟩
  rw [show (500:ℝ)*(3/100) = (↑(15:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 15
  linarith only [h]

end Submission.Lib.CliffordJetTransport
