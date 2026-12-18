import Submission.Obl.Clifford__triangleScaleInterpolation.Flat
import Submission.Obl.Clifford__triangleScaleInterpolation.Squares

/-! Interpolate the rapidly decaying errors by a series of translated and
rescaled smooth functions. The same cutoff localizes all four coordinates. -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordStripTrials Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__roundDescent

namespace Submission.Obl.Clifford__triangleScaleInterpolation

def template (d : Field) (p : ℝ × Triple) : ℝ :=
  Borel.spatialCutoff 1 p * d (project p.2)

theorem smooth_template {d : Field} (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (template d) :=
  (Borel.spatialCutoff_contDiff 1).mul (hd.comp (smooth_project.comp contDiff_snd))

variable {D : ℕ → Field}

/-- On the support of the cutoff, use the chain rule on a fixed compact set.
Outside, all the derivatives of the template vanish. -/
theorem template_bound (hD : Rapid D) (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p, ‖iteratedFDeriv ℝ j (den i ^ (n+1) • template (D i)) p‖ ≤ C := by
  let K := closedBall (0 : ℝ × Triple) 3
  have hK : IsCompact K := isCompact_closedBall _ _
  have hu := UJ.fixed ℕ j hK (p := fun p => project p.2)
    fun _ _ => (smooth_project.comp contDiff_snd).contDiffAt
  have hc := UJ.fixed ℕ j hK (p := Borel.spatialCutoff 1)
    fun _ _ => (Borel.spatialCutoff_contDiff 1).contDiffAt
  have hj : UJ K j (fun i => den i ^ (n+1) • template (D i)) := by
    apply (hc.mul (hu.comp (hD n j) (fun _ p _ => project_mem p.2))).congr
    intro i p _
    filter_upwards with x
    simp only [template, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨C,hC,hb⟩ := hj.bound j le_rfl
  refine ⟨C,hC,fun i p => ?_⟩
  by_cases hp : p ∈ K
  · exact hb i p hp
  have hz : den i ^ (n+1) • template (D i) =ᶠ[𝓝 p] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with x hx
    have hx' : (1:ℕ) + (2:ℝ) ≤ ‖x‖ := by
      change x ∉ closedBall (0 : ℝ × Triple) 3 at hx
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      norm_num
      linarith
    simp [template, Borel.spatialCutoff_zero 1 hx']
  rw [(hz.iteratedFDeriv ℝ j).self_of_nhds]
  simpa using hC

/-- Inverse width of the bump about the reciprocal sample. -/
def rate (i : ℕ) : ℝ := 8 * den i ^ 2

theorem rate_ge (i : ℕ) : 1 ≤ rate i := by
  unfold rate
  nlinarith [den_ge i]

def term (D : ℕ → Field) (i : ℕ) (p : ℝ × Triple) : ℝ :=
  (template (D i) ∘ Borel.timeScale (rate i)) (p + (-node i,0))

theorem smooth_term (hs : ∀ i, ContDiff ℝ ∞ (D i)) (i : ℕ) : ContDiff ℝ ∞ (term D i) :=
  ((smooth_template (hs i)).comp (Borel.timeScale (X := Triple) (rate i)).contDiff).comp
    (contDiff_id.add contDiff_const)

/-- A derivative of order j costs at most the inverse width to power j.
Using the flat bound at order 2j+2 leaves a summable inverse square. -/
theorem term_bound (hs : ∀ i, ContDiff ℝ ∞ (D i)) (hD : Rapid D) (j : ℕ) :
    ∃ C : ℝ, ∀ i p, ‖iteratedFDeriv ℝ j (term D i) p‖ ≤ C * (den i ^ 2)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := template_bound hD (2*j+1) j
  refine ⟨C * 8 ^ j, fun i p => ?_⟩
  have hd := den_pos i
  have ht := smooth_template (hs i)
  let L := Borel.timeScale (X := Triple) (rate i)
  let q := p + (-node i, (0 : Triple))
  have h := hb i (L q)
  rw [iteratedFDeriv_const_smul_apply (ht.of_le (by simp)).contDiffAt, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ den i ^ (2*j+1+1))] at h
  have h' : ‖iteratedFDeriv ℝ j (template (D i)) (L q)‖ ≤ C / den i ^ (2*j+2) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h)
  change ‖iteratedFDeriv ℝ j (fun x => (template (D i) ∘ L) (x + (-node i,0))) p‖ ≤ _
  rw [iteratedFDeriv_comp_add_right, L.iteratedFDeriv_comp_right ht _ (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  change ‖iteratedFDeriv ℝ j (template (D i)) (L q)‖ * (∏ _ : Fin j, ‖L‖) ≤ _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ C / den i ^ (2*j+2) * rate i ^ j :=
      mul_le_mul h' (pow_le_pow_left₀ (norm_nonneg L) (Borel.norm_timeScale_le (rate_ge i)) j)
        (by positivity) (by positivity)
    _ = _ := by
      rw [rate, mul_pow, pow_add, pow_mul]
      field_simp

theorem smooth_series (hs : ∀ i, ContDiff ℝ ∞ (D i)) (hD : Rapid D) :
    ContDiff ℝ ∞ (fun p => ∑' i, term D i p) := by
  choose C hC using term_bound hs hD
  have hu : Summable (fun i => (den i ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one, den] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  exact contDiff_tsum (N := ⊤) (smooth_term hs) (fun j _ => hu.mul_left (C j))
    (fun j i p _ => hC j i p)

/-- Other nodes are outside the support, measured in the rescaled coordinate. -/
theorem separated {i k : ℕ} (hne : i ≠ k) : 3 ≤ |rate i * (node k - node i)| := by
  have hi := den_pos i
  have hk := den_pos k
  rw [show rate i * (node k - node i) = 8 * den i * (den i - den k) / den k by
    unfold rate node
    field_simp,
    abs_div, abs_of_pos hk, le_div_iff₀ hk]
  have ha := den_ge i
  rcases lt_or_gt_of_ne hne with h | h
  · have hd : den i + 1 ≤ den k := by
      unfold den
      exact_mod_cast (show i+1+1 ≤ k+1 by omega)
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)]
  · have hd : den k + 1 ≤ den i := by
      unfold den
      exact_mod_cast (show k+1+1 ≤ i+1 by omega)
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_nonneg hi.le (sub_nonneg.mpr hd)]

theorem term_apply (D : ℕ → Field) (i : ℕ) (t : ℝ) (u : Triple) :
    term D i (t,u) = Borel.spatialCutoff 1 (rate i * (t - node i),u) * D i (project u) := by
  simp [term, Borel.timeScale_apply, template, sub_eq_add_neg]

theorem term_zero (D : ℕ → Field) (i : ℕ) {t : ℝ} (h : 3 ≤ |rate i * (t - node i)|)
    (u : Triple) : term D i (t,u) = 0 := by
  rw [term_apply, Borel.spatialCutoff_zero 1, zero_mul]
  rw [Prod.norm_def, Real.norm_eq_abs]
  apply le_max_of_le_left
  norm_num only [Nat.cast_one, show (1:ℝ)+2=3 by norm_num]
  exact h

theorem series_zero (D : ℕ → Field) (u : Triple) : ∑' i, term D i (0,u) = 0 := by
  have hz (i : ℕ) : term D i (0,u) = 0 := by
    apply term_zero
    have hi := den_pos i
    rw [show rate i * (0 - node i) = -(8 * den i) by
      unfold rate node
      field_simp
      ring, abs_neg, abs_of_pos (by positivity)]
    linarith [den_ge i]
  simp [hz]

theorem series_node (D : ℕ → Field) (k : ℕ) (u : Triple) (hu : ‖u‖ ≤ 1) :
    ∑' i, term D i (node k,u) = D k (project u) := by
  have hut : ‖((0:ℝ),u)‖ < (↑(1:ℕ):ℝ) + 1 := by
    rw [Prod.norm_def, norm_zero, Nat.cast_one]
    exact max_lt (by norm_num) (by linarith)
  rw [tsum_eq_single k (fun i hi => term_zero D i (separated hi) u), term_apply,
    sub_self, mul_zero, (Borel.spatialCutoff_eventually_one 1 hut).self_of_nhds, one_mul]

theorem correction (hs : ∀ i, ContDiff ℝ ∞ (D i)) (hD : Rapid D) :
    ∃ g : ℝ × Plane → ℝ, ContDiff ℝ ∞ g ∧ EqOn (fun z => g (0,z)) 0 domain ∧
      ∀ i, EqOn (fun z => g (node i,z)) (D i) domain := by
  obtain ⟨g,hg,he⟩ := descend (smooth_series hs hD)
  exact ⟨g, hg, he 0 0 (fun u _ => series_zero D u), fun i => he _ _ (series_node D i)⟩

end Submission.Obl.Clifford__triangleScaleInterpolation
