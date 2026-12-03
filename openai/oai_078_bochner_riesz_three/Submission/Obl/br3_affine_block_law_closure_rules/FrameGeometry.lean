import Submission.Obl.br3_affine_block_law_closure_rules.RadialCodeGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.ProjectiveCharts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- Local radial covers in either affine chart. The fine original dyadic
mesh may be up to twice the product of the two working scales. -/
noncomputable def radialGeometry_inFrame {np nl : ℕ}
    (vertical : Bool) (π : Fin np → Fin nl → ℝ)
    (x y : Fin np → ℝ) (u v : Fin nl → ℝ)
    {δ h sep : ℝ} (hδ1 : δ ≤ 1) (hh : 0 < h) (hsep : 0 < sep)
    (hsmall : 2 * h ≤ sep) (herror : 4 * h / sep ≤ δ)
    (hxy : ∀ a, |x a| ≤ 1 ∧ |y a| ≤ 1)
    (hu : ∀ k, sep ≤ |u k|) (hu1 : ∀ k, |u k| ≤ 1)
    (hslope : ∀ k, |v k / u k| ≤ 1) (N M : ℕ)
    (hmesh : 1 / (2 : ℝ) ^ N ≤ 2 * (h * δ))
    (hcount : ∀ k, ((univ.filter (fun a => 0 < π a k)).image
      (fun a => ProjectiveDirection.dyadicCode N (directionInFrame vertical
        (u k - h * x a) (v k - h * y a)))).card ≤ M) :
    RadialGeometry δ π x y (fun k => v k / u k) := by
  classical
  let w := fun a k => (v k - h * y a) / (u k - h * x a)
  have hden (a : Fin np) (k : Fin nl) : u k - h * x a ≠ 0 :=
    chord_denominator_ne_zero hh hsep hsmall (hu k) (hxy a).1
  have hu0 (k : Fin nl) : u k ≠ 0 := abs_pos.mp (hsep.trans_le (hu k))
  have hchord (a : Fin np) (k : Fin nl) :
      w a k * (u k - h * x a) = (v k / u k) * u k - h * y a :=
    radial_ratio_relation (hu0 k) (hden a k)
  have hw (a : Fin np) (k : Fin nl) : |w a k| ≤ 2 := by
    have hwt := chord_slope_change hh hsep hsmall (hu k) (hslope k)
      (hxy a).1 (hxy a).2 (hchord a k)
    have htri := abs_add_le (w a k - v k / u k) (v k / u k)
    rw [sub_add_cancel] at htri
    linarith [hslope k]
  refine {
    h := h, sep := sep, h_pos := hh, sep_pos := hsep, h_small := hsmall
    error_small := herror, displacement := u, displacement_lower := hu
    displacement_upper := hu1, direction := w, chord := fun a k _ => hchord a k
    C := 8, M := M, centers := ?_ }
  intro k
  obtain ⟨T, hT, hcover⟩ := finite_centers_of_codes (fun a => π a k) (fun a => w a k)
    (fun a => ProjectiveDirection.dyadicCode N
      (directionInFrame vertical (u k - h * x a) (v k - h * y a))) (8 * (h * δ)) (by
        intro a b _ _ hcode
        have hc := frame_slope_close_of_code (hden a k) (hden b k) (hw a k) (hw b k) N hcode
        apply hc.trans
        calc
          4 / (2 : ℝ) ^ N = 4 * (1 / (2 : ℝ) ^ N) := by ring
          _ ≤ 8 * (h * δ) := by linarith)
  exact ⟨T, hT.trans (hcount k), hcover⟩

theorem radial_frame_coarse_code_count {Ω : Type*} (S : Finset Ω) (vertical : Bool)
    (x y : Ω → ℝ) {h sep u v : ℝ} (hh : 0 < h) (hsep : 0 < sep)
    (hsmall : 2 * h ≤ sep) (hu : sep ≤ |u|) (hslope : |v / u| ≤ 1)
    (hxy : ∀ a ∈ S, |x a| ≤ 1 ∧ |y a| ≤ 1) (b : ℕ)
    (hmesh : 1 / (2 : ℝ) ^ b = h) :
    ((S.image (fun a => ProjectiveDirection.dyadicCode b
      (directionInFrame vertical (u - h * x a) (v - h * y a)))).card : ℝ) ≤
      32 / sep + 4 := by
  have hc := frame_code_count_in_interval S vertical
    (fun a => u - h * x a) (fun a => v - h * y a) b
    (show 0 ≤ 4 * h / sep by positivity)
    (fun a ha => chord_denominator_ne_zero hh hsep hsmall hu (hxy a ha).1)
    (fun a ha => radial_ratio_close hh hsep hsmall hu hslope (hxy a ha).1 (hxy a ha).2)
  apply hc.trans_eq
  rw [← hmesh]
  field_simp
  <;> ring

end Submission.Obl.br3_affine_block_law_closure_rules
