import Submission.Obl.qsec_clean_polygon_geometry.ShortChords

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open scoped RealInnerProductSpace

namespace Submission.Obl.qsec_clean_polygon_geometry

noncomputable def arc (r : ℝ → Space) (δ a b q : ℝ) : Space :=
  if q ≤ δ then chord r a (a + δ) (q / δ)
  else if q ≤ b - a - δ then r (a + q)
  else chord r (b - δ) b ((q - (b - a - δ)) / δ)

noncomputable def piece (r : ℝ → Space) (δ a b q : ℝ) : Space :=
  if q ≤ δ then chord r a (a + δ) (q / δ)
  else if q ≤ b - a - δ then r (a + q)
  else if q ≤ b - a then chord r (b - δ) b ((q - (b - a - δ)) / δ)
  else chord r b a ((q - (b - a)) / (period - (b - a)))

lemma piece_eq_arc {r : ℝ → Space} {δ a b q : ℝ} (hq : q ≤ b - a) :
    piece r δ a b q = arc r δ a b q := by
  simp only [piece, arc, hq, ite_true]

lemma piece_eq_long {r : ℝ → Space} {δ a b q : ℝ} (hδ : 0 < δ)
    (hw : 2 * δ ≤ b - a) (hq : b - a ≤ q) :
    piece r δ a b q = chord r b a ((q - (b - a)) / (period - (b - a))) := by
  rcases hq.eq_or_lt with heq | hlt
  · subst q
    have h₁ : ¬b - a ≤ δ := by linarith
    have h₂ : ¬b - a ≤ b - a - δ := by linarith
    simp [piece, h₁, h₂, chord, hδ.ne', show b - a - (b - a - δ) = δ by ring]
  · simp [piece, show ¬q ≤ δ by linarith, show ¬q ≤ b - a - δ by linarith,
      show ¬q ≤ b - a by linarith]

lemma chord_injective {r : ℝ → Space} {a b : ℝ} (hne : r a ≠ r b) :
    Function.Injective (chord r a b) := by
  intro θ η h
  exact smul_left_injective ℝ (sub_ne_zero.mpr hne.symm) (add_left_cancel h)

lemma div_mem_unit {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxd : x ≤ δ) :
    x / δ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hx hδ.le, (div_le_one hδ).mpr hxd⟩

lemma arc_injOn {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ a b : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hδsep : 4 * C.M * δ < C.κ * C.lam)
    (hw : 2 * δ ≤ b - a) (hwT : b - a < period) :
    Set.InjOn (arc r δ a b) (Set.Icc 0 (b - a)) := by
  have hδT : δ < period := by linarith
  have hne₁ := Knot.apply_ne_of_lt hr (show a < a + δ by linarith) (by linarith : a + δ < a + period)
  have hne₂ := Knot.apply_ne_of_lt hr (show b - δ < b by linarith) (by linarith : b < b - δ + period)
  intro x hx y hy heq
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx heq.symm (le_of_not_ge hxy)).symm
  by_cases hx₁ : x ≤ δ
  · by_cases hy₁ : y ≤ δ
    · simp only [arc, hx₁, hy₁, ite_true] at heq
      exact (div_left_inj' hδ.ne').mp (chord_injective hne₁ heq)
    · by_cases hy₂ : y ≤ b - a - δ
      · simp only [arc, hx₁, hy₁, hy₂, ite_true, ite_false] at heq
        have hh := short_chords_ordered hr C hδ hδlam hδsep
          (a := a) (b := a + δ) (c := a + y) (d := a + y)
          (θ := x / δ) (η := 0) (by linarith) (by linarith) le_rfl
          (by linarith [hy.2]) (by linarith) (by linarith)
          (div_mem_unit hδ hx.1 hx₁) (by simp)
          (by simpa only [chord_same] using heq)
        have hmul : x / δ * δ = x := div_mul_cancel₀ x hδ.ne'
        simp only [add_sub_cancel_left, sub_self, mul_zero, add_zero] at hh
        linarith
      · simp only [arc, hx₁, hy₁, hy₂, ite_true, ite_false] at heq
        have hh := short_chords_ordered hr C hδ hδlam hδsep
          (a := a) (b := a + δ) (c := b - δ) (d := b)
          (θ := x / δ) (η := (y - (b - a - δ)) / δ)
          (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (div_mem_unit hδ hx.1 hx₁)
          (div_mem_unit hδ (by linarith) (by linarith [hy.2])) heq
        have hm₁ : x / δ * δ = x := div_mul_cancel₀ x hδ.ne'
        have hm₂ := div_mul_cancel₀ (y - (b - a - δ)) hδ.ne'
        rw [show a + δ - a = δ by ring, show b - (b - δ) = δ by ring] at hh
        linarith
  · have hy₁ : ¬ y ≤ δ := by linarith
    by_cases hx₂ : x ≤ b - a - δ
    · by_cases hy₂ : y ≤ b - a - δ
      · simp only [arc, hx₁, hy₁, hx₂, hy₂, ite_true, ite_false] at heq
        have hh := Knot.eq_of_apply_eq hr heq (by rw [abs_lt]; constructor <;> linarith [hx.1, hy.2])
        linarith
      · simp only [arc, hx₁, hy₁, hx₂, hy₂, ite_true, ite_false] at heq
        have hh := short_chords_ordered hr C hδ hδlam hδsep
          (a := a + x) (b := a + x) (c := b - δ) (d := b)
          (θ := 0) (η := (y - (b - a - δ)) / δ)
          le_rfl (by linarith) (by linarith) (by linarith [hx.1])
          (by linarith) (by linarith) (by simp)
          (div_mem_unit hδ (by linarith) (by linarith [hy.2]))
          (by simpa only [chord_same] using heq)
        have hm₂ := div_mul_cancel₀ (y - (b - a - δ)) hδ.ne'
        rw [show b - (b - δ) = δ by ring] at hh
        simp only [zero_mul, add_zero] at hh
        linarith
    · have hy₂ : ¬ y ≤ b - a - δ := by linarith
      simp only [arc, hx₁, hy₁, hx₂, hy₂, ite_false] at heq
      have hh := (div_left_inj' hδ.ne').mp (chord_injective hne₂ heq)
      linarith

lemma short_endpoints_avoid {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ a b : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hδsep : 4 * C.M * δ < C.κ * C.lam)
    (hw : 2 * δ ≤ b - a) (hwT : b - a < period) :
    r b ∉ segment ℝ (r a) (r (a + δ)) ∧
    r a ∉ segment ℝ (r (b - δ)) (r b) := by
  constructor
  · rw [segment_eq_image']
    rintro ⟨θ, hθ, heq⟩
    have hh := short_chords_ordered hr C hδ hδlam hδsep
      (a := a) (b := a + δ) (c := b) (d := b) (θ := θ) (η := 0)
      (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
      hθ (by simp) (by simpa only [chord, sub_self, smul_zero, add_zero] using heq)
    simp only [add_sub_cancel_left, zero_mul, add_zero] at hh
    nlinarith [hθ.2]
  · rw [segment_eq_image']
    rintro ⟨θ, hθ, heq⟩
    have hh := short_chords_ordered hr C hδ hδlam hδsep
      (a := a) (b := a) (c := b - δ) (d := b) (θ := 0) (η := θ)
      le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by simp) hθ (by simpa only [chord, sub_self, smul_zero, add_zero] using heq.symm)
    simp only [zero_mul, add_zero] at hh
    rw [show b - (b - δ) = δ by ring] at hh
    nlinarith [hθ.1]

lemma no_positive_ray {p z q : Space} (hq : q ∉ segment ℝ p z)
    (hz : z ∉ openSegment ℝ p q) {u : ℝ} (hu : 0 < u) :
    q - p ≠ u • (z - p) := by
  intro heq
  by_cases hu₁ : u ≤ 1
  · apply hq
    rw [segment_eq_image']
    exact ⟨u, ⟨hu.le, hu₁⟩, by dsimp; rw [← heq]; abel⟩
  · apply hz
    rw [openSegment_eq_image']
    refine ⟨u⁻¹, ⟨inv_pos.mpr hu, (inv_lt_one₀ hu).mpr (by linarith)⟩, ?_⟩
    dsimp
    rw [heq, inv_smul_smul₀ hu.ne']
    abel

lemma rays_disjoint {p z q : Space} (hpq : p ≠ q)
    (hray : ∀ u : ℝ, 0 < u → q - p ≠ u • (z - p))
    {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 < η) :
    p + θ • (z - p) ≠ p + η • (q - p) := by
  intro heq
  have hs := add_left_cancel heq
  rcases hθ.eq_or_lt with hθ | hθ
  · rw [← hθ, zero_smul] at hs
    have hq : q - p = 0 := (smul_eq_zero.mp hs.symm).resolve_left hη.ne'
    exact hpq (sub_eq_zero.mp hq).symm
  · apply hray (θ / η) (div_pos hθ hη)
    calc
      q - p = η⁻¹ • (η • (q - p)) := (inv_smul_smul₀ hη.ne' _).symm
      _ = (θ / η) • (z - p) := by rw [← hs, smul_smul]; congr 1; ring

lemma bottom_noncollinear {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ a b : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hδsep : 4 * C.M * δ < C.κ * C.lam)
    (hw : b - a = 2 * δ) (hwT : b - a < period)
    (hclean : r (a + δ) ∉ openSegment ℝ (r a) (r b)) :
    ¬ Collinear ℝ ({r a, r (a + δ), r b} : Set Space) := by
  have havoid := short_endpoints_avoid hr C hδ hδlam hδsep hw.ge hwT
  have hab : a + δ = b - δ := by linarith
  have hn₁ := Knot.apply_ne_of_lt hr (show a < a + δ by linarith) (by linarith : a + δ < a + period)
  have hn₂ := Knot.apply_ne_of_lt hr (show a + δ < b by linarith) (by linarith : b < a + δ + period)
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact hclean (mem_openSegment_of_ne_left_right hn₁ hn₂.symm h.mem_segment)
  · exact havoid.1 (by simpa only [segment_symm] using h.mem_segment)
  · apply havoid.2
    rw [← hab, segment_symm]
    exact h.mem_segment

lemma arc_avoids_openSegment {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ a b : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hδsep : 4 * C.M * δ < C.κ * C.lam)
    (hw : 2 * δ ≤ b - a) (hwT : b - a < period)
    (hclean : ∀ m ∈ Set.Icc (a + δ) (b - δ), r m ∉ openSegment ℝ (r a) (r b))
    {q : ℝ} (hq : q ∈ Set.Icc 0 (b - a)) :
    arc r δ a b q ∉ openSegment ℝ (r a) (r b) := by
  have havoid := short_endpoints_avoid hr C hδ hδlam hδsep hw hwT
  have hab := Knot.apply_ne_of_lt hr (show a < b by linarith) (by linarith : b < a + period)
  by_cases hq₁ : q ≤ δ
  · simp only [arc, hq₁, ite_true]
    rw [openSegment_eq_image']
    rintro ⟨η, hη, heq⟩
    exact rays_disjoint hab
      (fun u hu => no_positive_ray havoid.1 (hclean (a + δ) ⟨le_rfl, by linarith⟩) hu)
      (div_nonneg hq.1 hδ.le) hη.1 heq.symm
  · by_cases hq₂ : q ≤ b - a - δ
    · simp only [arc, hq₁, hq₂, ite_false, ite_true]
      exact hclean (a + q) ⟨by linarith, by linarith⟩
    · simp only [arc, hq₁, hq₂, ite_false]
      rw [openSegment_symm, openSegment_eq_image']
      rintro ⟨η, hη, heq⟩
      have hav : r a ∉ segment ℝ (r b) (r (b - δ)) := by
        simpa only [segment_symm] using havoid.2
      have hcl : r (b - δ) ∉ openSegment ℝ (r b) (r a) := by
        rw [openSegment_symm]
        exact hclean (b - δ) ⟨by linarith, le_rfl⟩
      have hcoeff := (div_mem_unit hδ (by linarith : 0 ≤ q - (b - a - δ))
        (by linarith [hq.2] : q - (b - a - δ) ≤ δ)).2
      apply rays_disjoint hab.symm (fun u hu => no_positive_ray hav hcl hu)
        (sub_nonneg.mpr hcoeff) hη.1
      calc
        r b + (1 - (q - (b - a - δ)) / δ) • (r (b - δ) - r b) =
            chord r (b - δ) b ((q - (b - a - δ)) / δ) := by
          simp only [chord, sub_smul, one_smul, smul_sub]; abel
        _ = r b + η • (r a - r b) := heq.symm

lemma piece_injOn {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ a b : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hδsep : 4 * C.M * δ < C.κ * C.lam)
    (hw : 2 * δ ≤ b - a) (hwT : b - a < period)
    (hclean : ∀ m ∈ Set.Icc (a + δ) (b - δ), r m ∉ openSegment ℝ (r a) (r b)) :
    Set.InjOn (piece r δ a b) (Set.Ico 0 period) := by
  have hden : 0 < period - (b - a) := by linarith
  have hab := Knot.apply_ne_of_lt hr (show a < b by linarith) (by linarith : b < a + period)
  intro x hx y hy heq
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx heq.symm (le_of_not_ge hxy)).symm
  by_cases hyw : y ≤ b - a
  · have hxw : x ≤ b - a := hxy.trans hyw
    rw [piece_eq_arc hxw, piece_eq_arc hyw] at heq
    exact arc_injOn hr C hδ hδlam hδsep hw hwT ⟨hx.1, hxw⟩ ⟨hy.1, hyw⟩ heq
  · rw [piece_eq_long (q := y) hδ hw (by linarith)] at heq
    by_cases hxw : x ≤ b - a
    · rw [piece_eq_arc hxw] at heq
      exfalso
      apply arc_avoids_openSegment hr C hδ hδlam hδsep hw hwT hclean ⟨hx.1, hxw⟩
      rw [heq, openSegment_symm, openSegment_eq_image']
      exact ⟨(y - (b - a)) / (period - (b - a)),
        ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith [hy.2])⟩, rfl⟩
    · rw [piece_eq_long hδ hw (by linarith)] at heq
      have hh := (div_left_inj' hden.ne').mp (chord_injective hab.symm heq)
      linarith

lemma piece_zero {r : ℝ → Space} {δ a b : ℝ} (hδ : 0 < δ) :
    piece r δ a b 0 = r a := by simp [piece, hδ.le, chord]

lemma piece_period {r : ℝ → Space} {δ a b : ℝ} (hδ : 0 < δ)
    (hw : 2 * δ ≤ b - a) (hwT : b - a < period) : piece r δ a b period = r a := by
  rw [piece_eq_long hδ hw hwT.le, div_self (by linarith : period - (b - a) ≠ 0), chord_one]

end Submission.Obl.qsec_clean_polygon_geometry
