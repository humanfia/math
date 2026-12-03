import Submission.Obl.br3_affine_block_law_closure_rules.RadialProjection
import Submission.Obl.br3_affine_block_law_closure_rules.ProjectiveGeometry

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

theorem chord_denominator_ne_zero {h sep u x : ℝ} (hh : 0 < h) (hsep : 0 < sep)
    (hsmall : 2 * h ≤ sep) (hu : sep ≤ |u|) (hx : |x| ≤ 1) : u - h * x ≠ 0 := by
  intro hz
  have heq : u = h * x := sub_eq_zero.mp hz
  have hmul : |h * x| ≤ h := by
    rw [abs_mul, abs_of_pos hh]
    nlinarith
  rw [← heq] at hmul
  linarith

theorem radial_ratio_relation {h u v x y : ℝ} (hu : u ≠ 0) (hden : u - h * x ≠ 0) :
    ((v - h * y) / (u - h * x)) * (u - h * x) = (v / u) * u - h * y := by
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hu]

theorem radial_ratio_close {h sep u v x y : ℝ} (hh : 0 < h) (hsep : 0 < sep)
    (hsmall : 2 * h ≤ sep) (hu : sep ≤ |u|) (hslope : |v / u| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(v - h * y) / (u - h * x) - v / u| ≤ 4 * h / sep := by
  exact chord_slope_change hh hsep hsmall hu hslope hx hy
    (radial_ratio_relation (abs_pos.mp (hsep.trans_le hu))
      (chord_denominator_ne_zero hh hsep hsmall hu hx))

/-- One actual representative per occupied code gives a cover without
evaluating a reciprocal chart at an artificial grid endpoint. -/
theorem finite_centers_of_codes {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p w : Ω → ℝ) (code : Ω → C) (ε : ℝ)
    (hclose : ∀ a b, 0 < p a → 0 < p b → code a = code b → |w a - w b| ≤ ε) :
    ∃ T : Finset ℝ, T.card ≤ ((univ.filter (fun a => 0 < p a)).image code).card ∧
      ∀ a, 0 < p a → ∃ c ∈ T, |w a - c| ≤ ε := by
  classical
  let B := (univ.filter (fun a => 0 < p a)).image code
  have hex (c : B) : ∃ a, 0 < p a ∧ code a = c.1 := by
    obtain ⟨a, ha, heq⟩ := mem_image.mp c.2
    exact ⟨a, (mem_filter.mp ha).2, heq⟩
  choose rep hrep using hex
  let T := univ.image (fun c : B => w (rep c))
  refine ⟨T, ?_, ?_⟩
  · exact card_image_le.trans (by simp only [card_univ, Fintype.card_coe, B]; exact le_rfl)
  · intro a ha
    let c : B := ⟨code a, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩, rfl⟩⟩
    exact ⟨w (rep c), mem_image_of_mem _ (mem_univ c),
      hclose a (rep c) ha (hrep c).1 (hrep c).2.symm⟩

/-- The radial graph of actual parameter differences, covered by its
canonical projective fine codes. This includes reciprocal-chart cells. -/
noncomputable def radialGeometry_of_codes {np nl : ℕ}
    (π : Fin np → Fin nl → ℝ) (x y : Fin np → ℝ) (u v : Fin nl → ℝ)
    {δ h sep : ℝ} (hδ1 : δ ≤ 1) (hh : 0 < h) (hsep : 0 < sep)
    (hsmall : 2 * h ≤ sep) (herror : 4 * h / sep ≤ δ)
    (hxy : ∀ a, |x a| ≤ 1 ∧ |y a| ≤ 1)
    (hu : ∀ k, sep ≤ |u k|) (hu1 : ∀ k, |u k| ≤ 1)
    (hslope : ∀ k, |v k / u k| ≤ 1) (N M : ℕ)
    (hmesh : 1 / (2 : ℝ) ^ N = h * δ)
    (hcount : ∀ k, ((univ.filter (fun a => 0 < π a k)).image
      (fun a => ProjectiveDirection.dyadicCode N
        (projectiveDirection (u k - h * x a) (v k - h * y a)))).card ≤ M) :
    RadialGeometry δ π x y (fun k => v k / u k) := by
  classical
  let w := fun a k => (v k - h * y a) / (u k - h * x a)
  have hden (a : Fin np) (k : Fin nl) : u k - h * x a ≠ 0 := by
    exact chord_denominator_ne_zero hh hsep hsmall (hu k) (hxy a).1
  have hu0 (k : Fin nl) : u k ≠ 0 := abs_pos.mp (hsep.trans_le (hu k))
  have hchord (a : Fin np) (k : Fin nl) :
      w a k * (u k - h * x a) = (v k / u k) * u k - h * y a := by
    exact radial_ratio_relation (hu0 k) (hden a k)
  have hw (a : Fin np) (k : Fin nl) : |w a k| ≤ 2 := by
    have hwt := chord_slope_change hh hsep hsmall (hu k) (hslope k)
      (hxy a).1 (hxy a).2 (hchord a k)
    have htri := abs_add_le (w a k - v k / u k) (v k / u k)
    rw [sub_add_cancel] at htri
    linarith [hslope k]
  refine {
    h := h, sep := sep, h_pos := hh, sep_pos := hsep
    h_small := hsmall, error_small := herror
    displacement := u, displacement_lower := hu, displacement_upper := hu1
    direction := w, chord := fun a k _ => hchord a k, C := 4, M := M, centers := ?_ }
  intro k
  obtain ⟨T, hT, hcover⟩ := finite_centers_of_codes (fun a => π a k) (fun a => w a k)
    (fun a => ProjectiveDirection.dyadicCode N
      (projectiveDirection (u k - h * x a) (v k - h * y a))) (4 * (h * δ)) (by
        intro a b _ _ hcode
        have hc := slope_close_of_projective_code (hden a k) (hden b k) (hw a k) (hw b k) N hcode
        simpa only [← hmesh, mul_one_div] using hc)
  exact ⟨T, hT.trans (hcount k), hcover⟩

end Submission.Obl.br3_affine_block_law_closure_rules
