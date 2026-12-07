import Submission.Obl.Piccirillo__existsZeroFraming.Transport

namespace Submission.Obl.Piccirillo__existsZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Set Filter Function Quaternion
open scoped Topology ContDiff Real

noncomputable section

theorem EndFrame.mix_cone_ne {d t a b : ℍ} (h : EndFrame d t a b)
    {u : ℝ} (hu : u ∈ Icc 0 1) {r w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hpos : 0 < r + w) :
    r • spin (u • a + (1-u) • b) d + w • (t*(a*star b)) ≠ 0 := by
  intro e
  rw [h.spin_mix, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul] at e
  have he := h.independent (w := 0) (by simpa only [zero_smul,add_zero] using e)
  have hprod : 0 ≤ r * (2*u*(1-u)) := by
    have := sub_nonneg.mpr hu.2
    have := hu.1
    positivity
  have hw0 : w = 0 := by linarith [he.2.1]
  have hr' : 0 < r := by linarith
  have hz : u = 0 ∨ 1-u = 0 := by
    have := he.2.1
    simp [hw0,hr'.ne'] at this
    tauto
  rcases hz with h₁ | h₁
  · simpa [h₁,hr'.ne', normSq_ne_zero.mpr h.b_ne] using he.1
  · have hu1 : u = 1 := by linarith
    simpa [hu1,hr'.ne', normSq_ne_zero.mpr h.a_ne] using he.1

abbrev BoxSpace := ℝ × Plane

def mix (a b : Plane → ℍ) (z : BoxSpace) := z.1 • a z.2 + (1-z.1) • b z.2

def bubble (z : BoxSpace) : ℝ := z.2.1*(π-z.2.1)*z.1*(1-z.1)

theorem bubble_smooth : ContDiff ℝ ∞ bubble := by unfold bubble; fun_prop

theorem mix_smooth {a b : Plane → ℍ} (ha : Strip a) (hb : Strip b)
    (z : BoxSpace) (hs : z.2.1 ∈ Icc 0 π) : ContDiffAt ℝ ∞ (mix a b) z := by
  have h₁ := (ha.smooth _ hs z.2.2).comp (f := Prod.snd (α := ℝ)) z contDiffAt_snd
  have h₂ := (hb.smooth _ hs z.2.2).comp (f := Prod.snd (α := ℝ)) z contDiffAt_snd
  exact (contDiffAt_fst.smul h₁).add ((contDiffAt_const.sub contDiffAt_fst).smul h₂)

/-- Remove all interior zeros without changing any boundary value. The three
real parameters have lower dimension than the quaternion perturbation space. -/
theorem perturb_mix {a b : Plane → ℍ} (ha : Strip a) (hb : Strip b) :
    ∃ B : ℍ, ∀ z : BoxSpace, z.2.1 ∈ Icc 0 π → bubble z ≠ 0 →
      mix a b z + bubble z • B ≠ 0 := by
  let S := {z : BoxSpace | z.2.1 ∈ Icc 0 π ∧ bubble z ≠ 0}
  let bad (z : BoxSpace) := (bubble z)⁻¹ • (-mix a b z)
  have hd : DifferentiableOn ℝ bad S := by
    intro z hz
    exact (((bubble_smooth.contDiffAt.inv hz.2).smul (mix_smooth ha hb z hz.1).neg).differentiableAt
      (by simp)).differentiableWithinAt
  have hdim : dimH S < Module.finrank ℝ ℍ := by
    apply (dimH_mono (subset_univ S)).trans_lt
    rw [Real.dimH_univ_eq_finrank, Quaternion.finrank_eq_four]
    norm_num [Module.finrank_prod,BoxSpace,Plane]
  obtain ⟨B,hB⟩ := (hd.dense_compl_image_of_dimH_lt_finrank hdim).nonempty
  refine ⟨B,fun z hs hz e => hB ⟨z, ⟨hs,hz⟩,?_⟩⟩
  have he : bubble z • B = -(mix a b z) := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact e
  rw [show bad z = (bubble z)⁻¹ • (-mix a b z) from rfl, ← he, inv_smul_smul₀ hz]

structure ChordLifts (J : Knot) where
  a : Plane → ℍ
  b : Plane → ℍ
  upper_strip : Strip a
  lower_strip : Strip b
  upper_finish : ∀ t, a (π,t) = 1
  lower_finish : ∀ t, b (π,t) = 1
  upper : ∀ s ∈ Icc 0 π, ∀ t, a (s,t) ≠ 0 ∧
    a (s,t)*secDir J 1 (π,t) = secDir J 1 (s,t)*a (s,t)
  lower : ∀ s ∈ Icc 0 π, ∀ t, b (s,t) ≠ 0 ∧
    b (s,t)*secDir J 1 (π,t) = secDir J (-1) (s,t)*b (s,t)

theorem lifts_exist (J : Knot) : Nonempty (ChordLifts J) := by
  obtain ⟨a,ha,hπ,ha'⟩ := strip_lift (secDir_strip J (e := 1) (by norm_num))
    (fun s hs t => secDir_square J (by norm_num) hs t)
  obtain ⟨b,hb,hπ',hb'⟩ := strip_lift (secDir_strip J (e := -1) (by norm_num))
    (fun s hs t => secDir_square J (by norm_num) hs t)
  exact ⟨⟨a,b,ha,hb,hπ,hπ',ha',by simpa only [secDir_finish] using hb'⟩⟩

namespace ChordLifts

variable {J : Knot} (L : ChordLifts J)

def axis (t : ℝ) := L.a (0,t)*star (L.b (0,t))
def normal (t : ℝ) := secDir J 1 (0,t) * L.axis t

theorem endFrame (t : ℝ) : EndFrame (secDir J 1 (π,t)) (secDir J 1 (0,t)) (L.a (0,t)) (L.b (0,t)) := by
  have h₀ : (0:ℝ) ∈ Icc 0 π := ⟨le_rfl,Real.pi_pos.le⟩
  obtain ⟨ha,ua⟩ := L.upper 0 h₀ t
  obtain ⟨hb,ub⟩ := L.lower 0 h₀ t
  exact ⟨secDir_pure ..,secDir_pure ..,by
    have hn := unitQ_norm (chord_ne J (e := 1) (by norm_num) h₀ t)
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero),
    ha,hb,ua,(secDir_opposite J t) ▸ ub⟩

def liftAt (B : ℍ) (z : BoxSpace) := mix L.a L.b z + bubble z • B

theorem lift_ne : ∃ B : ℍ, ∀ z : BoxSpace, z.1 ∈ Icc 0 1 → z.2.1 ∈ Icc 0 π → L.liftAt B z ≠ 0 := by
  obtain ⟨B,hB⟩ := perturb_mix L.upper_strip L.lower_strip
  refine ⟨B,?_⟩
  rintro ⟨h,s,t⟩ hh hs
  by_cases hz : bubble (h,s,t) = 0
  · simp only [liftAt,hz,zero_smul,add_zero]
    change s*(π-s)*h*(1-h) = 0 at hz
    rcases mul_eq_zero.mp hz with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · rcases mul_eq_zero.mp hz with rfl | hz
        · intro eq
          have e := (L.endFrame t).mix_cone_ne hh (r := 1) (w := 0) (by norm_num) le_rfl (by norm_num)
          change h • L.a (0,t) + (1-h) • L.b (0,t) = 0 at eq
          simp [eq,spin] at e
        · have es : s = π := by linarith
          simp [es,mix,L.upper_finish,L.lower_finish,← add_smul]
      · simp [hz,mix,(L.lower s hs t).1]
    · have eh : h = 1 := by linarith
      simp [eh,mix,(L.upper s hs t).1]
  · exact hB _ hs hz

def amplitude (a : Plane → ℍ) (J : Knot) (e : ℝ) (p : Plane) : ℝ :=
  ‖chord J e p‖ / normSq (a p)

def scaleAt (z : BoxSpace) : ℝ :=
  z.1 * amplitude L.a J 1 z.2 + (1-z.1)*amplitude L.b J (-1) z.2

def field (B : ℍ) (z : BoxSpace) :=
  L.scaleAt z • spin (L.liftAt B z) (secDir J 1 (π,z.2.2))

theorem scale_pos {z : BoxSpace} (hh : z.1 ∈ Icc 0 1) (hs : z.2.1 ∈ Icc 0 π) : 0 < L.scaleAt z := by
  have p {e : ℝ} (he : |e| = 1) {f : Plane → ℍ} (hf : f z.2 ≠ 0) : 0 < amplitude f J e z.2 :=
    div_pos (norm_pos_iff.mpr (chord_ne J he hs _)) (lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hf).symm)
  have h₁ := p (e := 1) (by norm_num) (L.upper _ hs z.2.2).1
  have h₂ := p (e := -1) (by norm_num) (L.lower _ hs z.2.2).1
  by_cases hz : z.1 = 0
  · simpa [scaleAt,hz] using h₂
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hh.1 (Ne.symm hz)) h₁)
      (mul_nonneg (sub_nonneg.mpr hh.2) h₂.le)

theorem field_pure (B : ℍ) (z : BoxSpace) : (L.field B z).re = 0 := by
  simp [field,spin_pure (secDir_pure ..)]

theorem field_ne {B : ℍ} {z : BoxSpace} (hh : z.1 ∈ Icc 0 1) (hs : z.2.1 ∈ Icc 0 π)
    (hB : L.liftAt B z ≠ 0) : L.field B z ≠ 0 := by
  apply smul_ne_zero (L.scale_pos hh hs).ne'
  apply spin_ne_zero _ hB
  exact norm_ne_zero_iff.mp ((unitQ_norm (chord_ne J (e := 1) (by norm_num) (s := π)
    ⟨Real.pi_pos.le,le_rfl⟩ z.2.2)).trans_ne one_ne_zero)

private theorem scaled_direction {f : Plane → ℍ} {e : ℝ} (he : |e| = 1) {s t : ℝ} (hs : s ∈ Icc 0 π)
    (hf : f (s,t) ≠ 0) (ha : f (s,t)*secDir J 1 (π,t) = secDir J e (s,t)*f (s,t)) :
    amplitude f J e (s,t) • spin (f (s,t)) (secDir J 1 (π,t)) = chord J e (s,t) := by
  have hn := norm_ne_zero_iff.mpr (chord_ne J he hs t)
  rw [spin_eq ha, secDir, unitQ,smul_smul,smul_smul]
  simp [amplitude,div_mul_cancel₀ _ (normSq_ne_zero.mpr hf),hn]

theorem field_top (B : ℍ) {s : ℝ} (hs : s ∈ Icc 0 π) (t : ℝ) :
    L.field B (1,s,t) = chord J 1 (s,t) := by
  simpa [field,scaleAt,liftAt,bubble,mix] using
    scaled_direction (by norm_num : |(1:ℝ)|=1) hs (L.upper s hs t).1 (L.upper s hs t).2

theorem field_bottom (B : ℍ) {s : ℝ} (hs : s ∈ Icc 0 π) (t : ℝ) :
    L.field B (0,s,t) = chord J (-1) (s,t) := by
  simpa [field,scaleAt,liftAt,bubble,mix] using
    scaled_direction (by norm_num : |(-1:ℝ)|=1) hs (L.lower s hs t).1 (L.lower s hs t).2

theorem field_far (B : ℍ) (h t : ℝ) : L.field B (h,π,t) = L.field B (1,π,t) := by
  simp only [field,scaleAt,liftAt,bubble,mix, amplitude, chord_finish, L.upper_finish,L.lower_finish,
    sub_self,mul_zero,zero_mul,zero_smul,add_zero, ← add_smul, ← add_mul,add_sub_cancel]

theorem field_seam {h r w : ℝ} (hh : h ∈ Icc 0 1) (hr : 0 ≤ r) (hw : 0 ≤ w) (hpos : 0 < r+w)
    (B : ℍ) (t : ℝ) : r • L.field B (h,0,t) + w • L.normal t ≠ 0 := by
  have hp := L.scale_pos (z := (h,0,t)) hh ⟨le_rfl,Real.pi_pos.le⟩
  have hsum : 0 < r * L.scaleAt (h,0,t) + w := by
    rcases hr.eq_or_lt with hr | hr
    · linarith [show r * L.scaleAt (h,0,t) = 0 by rw [← hr,zero_mul]]
    · linarith [mul_pos hr hp]
  simpa only [field,liftAt,bubble,zero_mul,zero_smul,add_zero,mix,normal,axis,smul_smul] using
    (L.endFrame t).mix_cone_ne hh (mul_nonneg hr hp.le) hw hsum

end ChordLifts

end
end Submission.Obl.Piccirillo__existsZeroFraming
