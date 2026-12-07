import Submission.Obl.qsec_clean_polygon_geometry.Polygon


open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant

namespace Submission.Obl.qsec_clean_polygon_geometry

noncomputable def phase (t : ℝ) : ℝ := t - (⌊t / period⌋ : ℝ) * period
noncomputable def curve (r : ℝ → Space) (δ a b t : ℝ) : Space := piece r δ a b (phase t)

lemma phase_eq_fract (t : ℝ) : phase t = Int.fract (t / period) * period := by
  simp only [phase, Int.fract, sub_mul, div_mul_cancel₀ _ period_pos.ne']

lemma phase_eq_mod (t : ℝ) : phase t = toIcoMod period_pos 0 t := by
  rw [toIcoMod_eq_fract_mul, phase_eq_fract]

lemma phase_mem (t : ℝ) : phase t ∈ Set.Ico (0 : ℝ) period := by
  rw [phase_eq_mod]
  simpa using toIcoMod_mem_Ico period_pos 0 t

lemma phase_self {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) period) : phase t = t := by
  rw [phase_eq_mod, toIcoMod_eq_self]
  simpa using ht

lemma phase_periodic : Function.Periodic phase period := by
  intro t
  simp only [phase_eq_fract, add_div, div_self period_pos.ne', Int.fract_add_one]

lemma curve_periodic (r : ℝ → Space) (δ a b : ℝ) : Function.Periodic (curve r δ a b) period := by
  intro t
  exact congrArg (piece r δ a b) (phase_periodic t)

lemma curve_eq_piece {r : ℝ → Space} {δ a b t : ℝ} (hδ : 0 < δ)
    (hw : 2 * δ ≤ b - a) (hwT : b - a < period) (ht : t ∈ Set.Icc 0 period) :
    curve r δ a b t = piece r δ a b t := by
  rcases ht.2.eq_or_lt with heq | hlt
  · subst t
    have hp := curve_periodic r δ a b 0
    simp only [zero_add] at hp
    rw [hp, curve, phase_self ⟨le_rfl, period_pos⟩,
      piece_zero hδ, piece_period hδ hw hwT]
  · simp only [curve, phase_self ⟨ht.1, hlt⟩]

lemma continuous_piece {S : Type*} [TopologicalSpace S] {r : ℝ → Space}
    (hr : Continuous r) {δ : ℝ} (hδ : 0 < δ) {a b : S → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hw : ∀ s, 2 * δ ≤ b s - a s) (hwT : ∀ s, b s - a s < period) :
    Continuous (fun p : ℝ × S => piece r δ (a p.2) (b p.2) p.1) := by
  have ha' : Continuous (fun p : ℝ × S => a p.2) := ha.comp continuous_snd
  have hb' : Continuous (fun p : ℝ × S => b p.2) := hb.comp continuous_snd
  have hd : Continuous (fun p : ℝ × S => b p.2 - a p.2) := hb'.sub ha'
  have h₀ : Continuous (fun p : ℝ × S => chord r (a p.2) (a p.2 + δ) (p.1 / δ)) := by
    unfold chord
    exact (hr.comp ha').add ((continuous_fst.div_const δ).smul
      ((hr.comp (ha'.add_const δ)).sub (hr.comp ha')))
  have h₁ : Continuous (fun p : ℝ × S => r (a p.2 + p.1)) := hr.comp (ha'.add continuous_fst)
  have h₂ : Continuous (fun p : ℝ × S => chord r (b p.2 - δ) (b p.2)
      ((p.1 - (b p.2 - a p.2 - δ)) / δ)) := by
    unfold chord
    exact (hr.comp (hb'.sub continuous_const)).add (((continuous_fst.sub (hd.sub (continuous_const (y := δ)))).div_const δ).smul
      ((hr.comp hb').sub (hr.comp (hb'.sub continuous_const))))
  have h₃ : Continuous (fun p : ℝ × S => chord r (b p.2) (a p.2)
      ((p.1 - (b p.2 - a p.2)) / (period - (b p.2 - a p.2)))) := by
    unfold chord
    exact (hr.comp hb').add (((continuous_fst.sub hd).div
      (continuous_const.sub hd) (fun p => (sub_pos.mpr (hwT p.2)).ne')).smul
      ((hr.comp ha').sub (hr.comp hb')))
  have h₂₃ := h₂.if_le h₃ continuous_fst hd (fun p hp => by
    simp only [hp, sub_self, zero_div, chord_zero,
      show b p.2 - a p.2 - (b p.2 - a p.2 - δ) = δ by ring,
      div_self hδ.ne', chord_one])
  have h₁₂₃ := h₁.if_le h₂₃ continuous_fst (hd.sub (continuous_const (y := δ))) (fun p hp => by
    change p.1 = b p.2 - a p.2 - δ at hp
    have hle : p.1 ≤ b p.2 - a p.2 := by linarith
    simp only [hp] at hle ⊢
    simp only [hle, ite_true, sub_self, zero_div, chord_zero]
    congr 1; ring)
  exact h₀.if_le h₁₂₃ continuous_fst (continuous_const (y := δ)) (fun p hp => by
    have hle : p.1 ≤ b p.2 - a p.2 - δ := by linarith [hw p.2]
    simp only [hp] at hle ⊢
    simp only [hle, ite_true, div_self hδ.ne', chord_one])

lemma continuous_curve {S : Type*} [TopologicalSpace S] {r : ℝ → Space}
    (hr : Continuous r) {δ : ℝ} (hδ : 0 < δ) {a b : S → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hw : ∀ s, 2 * δ ≤ b s - a s) (hwT : ∀ s, b s - a s < period) :
    Continuous (fun p : ℝ × S => curve r δ (a p.2) (b p.2) p.1) := by
  have hc := continuous_piece hr hδ ha hb hw hwT
  have hc' : Continuous (fun p : (ℝ × S) × ℝ =>
      piece r δ (a p.1.2) (b p.1.2) (p.2 * period)) :=
    hc.comp ((continuous_snd.mul_const period).prodMk (continuous_snd.comp continuous_fst))
  have h := ContinuousOn.comp_fract
    (f := fun (p : ℝ × S) (u : ℝ) => piece r δ (a p.2) (b p.2) (u * period))
    hc'.continuousOn
    (s := fun p : ℝ × S => p.1 / period) (continuous_fst.div_const period)
    (fun p => by simp only [zero_mul, one_mul, piece_zero hδ, piece_period hδ (hw p.2) (hwT p.2)])
  simpa only [curve, phase_eq_fract] using h

set_option maxHeartbeats 1600000 in
lemma continuousOn_curve {r : ℝ → Space} (hr : Continuous r) {δ : ℝ} (hδ : 0 < δ)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * δ ≤ b s - a s)
    (hwT : ∀ s ∈ Set.Icc (0 : ℝ) 1, b s - a s < period) :
    ContinuousOn (fun p : ℝ × ℝ => curve r δ (a p.2) (b p.2) p.1)
      {p | p.2 ∈ Set.Icc (0 : ℝ) 1} := by
  have h := continuous_curve hr hδ (ha.comp continuous_subtype_val) (hb.comp continuous_subtype_val)
    (fun s : Set.Icc (0 : ℝ) 1 => hw s s.property) (fun s => hwT s s.property)
  rw [continuousOn_iff_continuous_domRestrict]
  have hm : Continuous (fun p : {p : ℝ × ℝ // p.2 ∈ Set.Icc (0 : ℝ) 1} =>
      ((p.1.1, ⟨p.1.2, p.2⟩) : ℝ × Set.Icc (0 : ℝ) 1)) :=
    continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk (fun p => p.property))
  exact (h.comp hm).congr (fun p => rfl)

end Submission.Obl.qsec_clean_polygon_geometry
