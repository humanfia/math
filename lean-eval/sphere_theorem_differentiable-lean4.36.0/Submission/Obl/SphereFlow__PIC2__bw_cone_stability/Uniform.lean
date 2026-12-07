import Submission.Obl.SphereFlow__PIC2__bw_cone_stability.Shift

open scoped BigOperators Topology

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_stability

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (Tensor Alg round scal)
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_deform_algebra
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (PIC test IsFrame Frame)
open Set Filter

noncomputable section

variable {n : ℕ}

def States (α β M : ℝ) (p : ℝ → ℝ) : Set (ℝ × Tensor n) :=
  (Icc α β ×ˢ {S | PIC S ∧ scal S ≤ M}) ∩ {z | Pinch (p z.1) z.2}

lemma compact_states (hn : 4 ≤ n) (α β M : ℝ) {p : ℝ → ℝ} (hp : Continuous p) :
    IsCompact (States (n := n) α β M p) := by
  apply (isCompact_Icc.prod (compact_scalar_section hn M)).inter_right
  simp only [Pinch, Set.ofPred_forall]
  apply isClosed_iInter
  intro v
  apply isClosed_le <;> simp only [ric, scal] <;> fun_prop

lemma eventually_pic (hn : 4 ≤ n) {a b p : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hsign : ∀ s : ℝ, 0 < s → 0 ≤ a s ∧ 0 ≤ b s ∧ 0 ≤ p s ∧ p s < 1)
    {α β M : ℝ} (hα : 0 < α) (hK : IsCompact (States (n := n) α β M p)) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ States (n := n) α β M p,
      PIC (shift a b h z) := by
  let F : Set (Frame n × (ℝ × ℝ)) :=
    {e | IsFrame e} ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hF : IsCompact F :=
    (SphereFlow__PIC2__strict_pic2_margin.isCompact_frames n).prod
      (isCompact_Icc.prod isCompact_Icc)
  have hevent : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ w ∈ States (n := n) α β M p ×ˢ F,
      0 < test (shift a b h w.1) w.2.1 w.2.2.1 w.2.2.2 := by
    apply (hK.prod hF).eventually_forall_of_forall_eventually
    intro w hw
    have hpos : 0 < w.1.1 := lt_of_lt_of_le hα hw.1.1.1.1
    have hs := hsign w.1.1 hpos
    have hc : ContinuousAt (fun q : ℝ × ((ℝ × Tensor n) × (Frame n × (ℝ × ℝ))) =>
        test (shift a b q.1 q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2) (0, w) := by
      have ht := continuousAt_shift hn ha hb hs.1 hs.2.1 w.1.2
      have ht' : ContinuousAt
          (fun q : ℝ × ((ℝ × Tensor n) × (Frame n × (ℝ × ℝ))) =>
            shift a b q.1 q.2.1) (0, w) :=
        ht.comp (x := (0, w)) (f := fun q => (q.1, q.2.1)) (by fun_prop)
      apply (SphereFlow__PIC2__strict_pic2_margin.continuous_test n).continuousAt.comp
        (x := (0, w)) (f := fun q => ((shift a b q.1 q.2.1, q.2.2.1), q.2.2.2))
      exact (ht'.prodMk (by fun_prop)).prodMk (by fun_prop)
    apply hc.eventually (Ioi_mem_nhds ?_)
    exact shift_zero_pic_positive hn a b hs.1 hs.2.1 hw.1.1.2.1
      hw.2.1 hw.2.2.1 hw.2.2.2
  filter_upwards [hevent] with h hh
  intro z hz
  refine ⟨shift_alg a b h z.1 hz.1.2.1.1, ?_⟩
  intro e he x y hx hy
  exact (hh (z, (e, (x, y))) ⟨hz, he, hx, hy⟩).le

lemma eventually_pinch (hn : 4 ≤ n) {a b p : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hp : Continuous p)
    (hsign : ∀ s : ℝ, 0 < s → 0 ≤ a s ∧ 0 ≤ b s ∧ 0 ≤ p s ∧ p s < 1)
    {α β M : ℝ} (hα : 0 < α) (hK : IsCompact (States (n := n) α β M p)) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ States (n := n) α β M p,
      Pinch (p (z.1 + h)) (shift a b h z) := by
  let U : Set (Fin n → ℝ) := {v | (∑ i, v i * v i) = 1}
  have hU : IsCompact U := SphereFlow__PIC2__bw_active_constraints_euler.compact_unitVec n
  have hevent : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ w ∈ States (n := n) α β M p ×ˢ U,
      0 < gap (p (w.1.1 + h)) (shift a b h w.1) w.2 := by
    apply (hK.prod hU).eventually_forall_of_forall_eventually
    intro w hw
    have hpos : 0 < w.1.1 := lt_of_lt_of_le hα hw.1.1.1.1
    have hs := hsign w.1.1 hpos
    have hc : ContinuousAt (fun q : ℝ × ((ℝ × Tensor n) × (Fin n → ℝ)) =>
        gap (p (q.2.1.1 + q.1)) (shift a b q.1 q.2.1) q.2.2) (0, w) := by
      have ht := continuousAt_shift hn ha hb hs.1 hs.2.1 w.1.2
      have ht' : ContinuousAt
          (fun q : ℝ × ((ℝ × Tensor n) × (Fin n → ℝ)) => shift a b q.1 q.2.1) (0, w) :=
        ht.comp (x := (0, w)) (f := fun q => (q.1, q.2.1)) (by fun_prop)
      have hg : Continuous (fun q : (ℝ × Tensor n) × (Fin n → ℝ) =>
          gap q.1.1 q.1.2 q.2) := by
        unfold gap ric scal
        fun_prop
      apply hg.continuousAt.comp (x := (0, w))
        (f := fun q => ((p (q.2.1.1 + q.1), shift a b q.1 q.2.1), q.2.2))
      refine ContinuousAt.prodMk (ContinuousAt.prodMk ?_ ht') ?_ <;> fun_prop
    apply hc.eventually (Ioi_mem_nhds ?_)
    simpa only [add_zero] using
      shift_zero_gap_positive hn a b hs.1 hs.2.1 hs.2.2.2 hw.1.2 hw.2
  filter_upwards [hevent] with h hh
  intro z hz
  apply pinch_of_unit
  intro v hv
  exact (hh (z, v) ⟨hz, hv⟩).le

lemma uniform_shift (hn : 4 ≤ n) {a b p : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hp : Continuous p)
    (hsign : ∀ s : ℝ, 0 < s → 0 ≤ a s ∧ 0 ≤ b s ∧ 0 ≤ p s ∧ p s < 1)
    {α β : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ z ∈ States (n := n) α β M p,
      PIC (shift a b η z) ∧ Pinch (p (z.1 + η)) (shift a b η z) := by
  have hK := compact_states hn α β M hp
  have he : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ States (n := n) α β M p,
      PIC (shift a b h z) ∧ Pinch (p (z.1 + h)) (shift a b h z) := by
    filter_upwards [eventually_pic hn ha hb hsign hα hK,
      eventually_pinch hn ha hb hp hsign hα hK] with h hpic hpin z hz
    exact ⟨hpic z hz, hpin z hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min ε 1 / 2, by positivity, ?_, ?_⟩
  · have := min_le_right ε (1 : ℝ)
    linarith
  · apply hball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by positivity : 0 < min ε 1 / 2)]
    have := min_le_left ε (1 : ℝ)
    linarith [lt_min hε (by norm_num : (0 : ℝ) < 1)]

end
end Submission.Obl.SphereFlow__PIC2__bw_cone_stability

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_stability

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (Tensor round scal)
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_deform_algebra

lemma stability {n : ℕ} (hn : 4 ≤ n) :
    ∀ a b p : ℝ → ℝ, Continuous a → Continuous b → Continuous p →
      (∀ s : ℝ, 0 < s → 0 ≤ a s ∧ 0 ≤ b s ∧ 0 ≤ p s ∧ p s < 1) →
      ∀ α β : ℝ, 0 < α → α ≤ β → ∀ N : ℝ, 0 < N →
      ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s ∈ Set.Icc α β, ∀ R : Tensor n,
        R + round n ∈ Cone (a s) (b s) (p s) → scal R ≤ N →
        R + (2 : ℝ) • round n ∈ Cone (a (s + η)) (b (s + η)) (p (s + η)) := by
  intro a b p ha hb hp hsign α β hα hαβ N hN
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨η, hη, hη1, hshift⟩ := uniform_shift hn ha hb hp hsign hα (β := β) (N + scal (round n))
  refine ⟨η, hη, hη1, ?_⟩
  intro s hs R hR hNbound
  obtain ⟨S, hS, hpin, hdeform⟩ := hR
  have hs0 : 0 < s := lt_of_lt_of_le hα hs.1
  have hsig := hsign s hs0
  have hS0 := (scalar_bounds hn hS).1
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hscale : scal (R + round n) = (1 + 2 * ((n : ℝ) - 1) * a s) * scal S := by
    rw [hdeform, scal_deformation hn0]
  have hSbound : scal S ≤ N + scal (round n) := by
    rw [scal_add] at hscale
    have hcoef : 0 ≤ 2 * ((n : ℝ) - 1) * a s :=
      mul_nonneg (by linarith) hsig.1
    nlinarith [mul_nonneg hcoef hS0]
  have hz : (s, S) ∈ States α β (N + scal (round n)) p := ⟨⟨hs, hS, hSbound⟩, hpin⟩
  obtain ⟨hpic', hpin'⟩ := hshift (s, S) hz
  refine ⟨shift a b η (s, S), hpic', hpin', ?_⟩
  have hsig' := hsign (s + η) (by linarith)
  obtain ⟨hk, hu⟩ := denom_pos hn hsig'.1 hsig'.2.1
  rw [shift, deformation_inverse _ _ hn0 hu.ne' hk.ne', ← hdeform]
  simp only [two_smul]
  abel

end Submission.Obl.SphereFlow__PIC2__bw_cone_stability
