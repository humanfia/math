import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.IMO2026P2.antiparallel_to_det`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.IMO2026P2__antiparallel_to_det`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/IMO2026P2__antiparallel_to_det/`
belong to this obligation.
-/

open Real

private abbrev Plane := IMO2026P2.Plane

/-! Bilinear-form lemmas on the plane. All helpers take fully explicit
arguments (no `variable` blocks). The frame: B = origin, U = A - B,
d = ‖U‖ > 0; sX := inner (X - B) U = d * (frame x),
tX := U 0 * (X - B) 1 - U 1 * (X - B) 0 = d * (frame y). -/

private lemma inner_real (r s : ℝ) : inner ℝ r s = r * s := by
  simp
  ring

private lemma inner2_comp (X Y : Plane) : inner ℝ X Y = X 0 * Y 0 + X 1 * Y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, inner_real, inner_real]

private lemma inner_symm_plane (X Y : Plane) : inner ℝ X Y = inner ℝ Y X := by
  rw [inner2_comp X Y, inner2_comp Y X]
  ring

private lemma hnormU (U : Plane) (d : ℝ) (hd0 : d = ‖U‖) : d ^ 2 = U 0 ^ 2 + U 1 ^ 2 := by
  rw [hd0, ← inner_self_eq_norm_sq (𝕜 := ℝ) U, PiLp.inner_apply, Fin.sum_univ_two, inner_real, inner_real]
  simp
  ring

private lemma ip_gen (X Y : Plane) (U : Plane) (d : ℝ) (hd0 : d = ‖U‖) :
    inner ℝ X Y * d ^ 2 =
      inner ℝ X U * inner ℝ Y U +
      (U 0 * X 1 - U 1 * X 0) * (U 0 * Y 1 - U 1 * Y 0) := by
  rw [hnormU U d hd0, inner2_comp X Y, inner2_comp X U, inner2_comp Y U]
  ring

private lemma cr_gen (X Y : Plane) (U : Plane) (d : ℝ) (hd0 : d = ‖U‖) :
    (X 0 * Y 1 - X 1 * Y 0) * d ^ 2 =
      inner ℝ X U * (U 0 * Y 1 - U 1 * Y 0) -
      (U 0 * X 1 - U 1 * X 0) * inner ℝ Y U := by
  rw [hnormU U d hd0, inner2_comp X U, inner2_comp Y U]
  ring

private lemma norm2_gen (X : Plane) (U : Plane) (d : ℝ) (hd0 : d = ‖U‖) :
    ‖X‖ ^ 2 * d ^ 2 = inner ℝ X U ^ 2 + (U 0 * X 1 - U 1 * X 0) ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℝ) X, hnormU U d hd0, inner2_comp X X, inner2_comp X U]
  simp
  ring

private lemma norm_shift (A B K : Plane) :
    ‖K‖ ^ 2 - ‖A‖ ^ 2 =
      (inner ℝ (K - B) (K - B) - inner ℝ (A - B) (A - B)) + 2 * inner ℝ (K - A) B := by
  have hK : K = (K - B) + B := by abel
  have hA : A = (A - B) + B := by abel
  calc
    ‖K‖ ^ 2 - ‖A‖ ^ 2
      = inner ℝ K K - inner ℝ A A := by
        rw [show ‖K‖ ^ 2 = inner ℝ K K from by rw [← inner_self_eq_norm_sq (𝕜 := ℝ) K]; simp,
            show ‖A‖ ^ 2 = inner ℝ A A from by rw [← inner_self_eq_norm_sq (𝕜 := ℝ) A]; simp]
      _ = inner ℝ ((K - B) + B) ((K - B) + B) - inner ℝ ((A - B) + B) ((A - B) + B) := by
        rw [show inner ℝ K K = inner ℝ ((K - B) + B) ((K - B) + B) from by rw [← hK],
            show inner ℝ A A = inner ℝ ((A - B) + B) ((A - B) + B) from by rw [← hA]]
      _ = (inner ℝ (K - B) (K - B) + 2 * inner ℝ (K - B) B + inner ℝ B B) -
          (inner ℝ (A - B) (A - B) + 2 * inner ℝ (A - B) B + inner ℝ B B) := by
        repeat' rw [inner_add_left]
        repeat' rw [inner_add_right]
        rw [inner_symm_plane B (K - B), inner_symm_plane B (A - B)]
        ring
      _ = (inner ℝ (K - B) (K - B) - inner ℝ (A - B) (A - B)) +
          2 * (inner ℝ (K - B) B - inner ℝ (A - B) B) := by ring
      _ = (inner ℝ (K - B) (K - B) - inner ℝ (A - B) (A - B)) + 2 * inner ℝ (K - A) B := by
        rw [show inner ℝ (K - B) B - inner ℝ (A - B) B = inner ℝ (K - A) B from by
          have hsum : K - B = (K - A) + (A - B) := by abel
          rw [hsum, inner_add_left]
          ring]

/- t-component (and smul-inner) bridges. -/

private lemma inner_smul_plane (r : ℝ) (X U : Plane) :
    inner ℝ (r • X) U = r * inner ℝ X U := by
  rw [inner2_comp (r • X) U, inner2_comp X U, show (r • X) 0 = r * X 0 by simp,
      show (r • X) 1 = r * X 1 by simp]
  ring

private lemma t_smul_plane (r : ℝ) (X U : Plane) :
    U 0 * (r • X) 1 - U 1 * (r • X) 0 = r * (U 0 * X 1 - U 1 * X 0) := by
  rw [show (r • X) 1 = r * X 1 by simp, show (r • X) 0 = r * X 0 by simp]
  ring

private lemma t_add_plane (X Y U : Plane) :
    U 0 * (X + Y) 1 - U 1 * (X + Y) 0 = (U 0 * X 1 - U 1 * X 0) + (U 0 * Y 1 - U 1 * Y 0) := by
  rw [show (X + Y) 1 = X 1 + Y 1 by simp, show (X + Y) 0 = X 0 + Y 0 by simp]
  ring

private lemma t_sub_plane (X Y U : Plane) :
    U 0 * (X - Y) 1 - U 1 * (X - Y) 0 = (U 0 * X 1 - U 1 * X 0) - (U 0 * Y 1 - U 1 * Y 0) := by
  rw [show (X - Y) 1 = X 1 - Y 1 by simp, show (X - Y) 0 = X 0 - Y 0 by simp]
  ring

private lemma t_neg_plane (X U : Plane) :
    U 0 * (-X) 1 - U 1 * (-X) 0 = -(U 0 * X 1 - U 1 * X 0) := by
  rw [show (-X) 1 = -(X 1) by simp, show (-X) 0 = -(X 0) by simp]
  ring

/-! Certificate polynomials in frame coordinates (d u v a b p q), generated and
identity-verified exactly by .hmz/lot/tmp/gen_lean.py and verify2.py.
7-var abbrevs take (d u v a b p q); 5-var ones take (d u v a b). -/

private noncomputable abbrev F1 (d u v a b p q : ℝ) : ℝ :=
    d * v * b * q - d * v * a * p - d * (v ^ 2) * b + d * u * b * p + d * u * a * q - d * (u ^ 2) * b - (d ^ 2) * b * p - (d ^ 2) * a * q + (d ^ 2) * v * a + (d ^ 2) * u * b
private noncomputable abbrev F2 (d u v a b p q : ℝ) : ℝ :=
    (1 / 2) * v * a * (q ^ 2) + (1 / 2) * v * a * (p ^ 2) + (1 / 4) * (v ^ 2) * b * p - (1 / 4) * (v ^ 2) * a * q - (1 / 2) * u * b * (q ^ 2) - (1 / 2) * u * b * (p ^ 2) + (1 / 4) * (u ^ 2) * b * p - (1 / 4) * (u ^ 2) * a * q + (1 / 2) * d * b * (q ^ 2) + (1 / 2) * d * b * (p ^ 2) - (1 / 2) * d * v * b * q - (1 / 2) * d * v * a * p - (1 / 4) * (d ^ 2) * b * p + (1 / 4) * (d ^ 2) * a * q
private noncomputable abbrev F3 (d u v a b p q : ℝ) : ℝ :=
    - (1 / 2) * d * (b ^ 2) * q - (1 / 2) * d * (a ^ 2) * q + (1 / 2) * d * v * b * q + (1 / 2) * d * v * (b ^ 2) - (1 / 2) * d * v * a * p + (1 / 2) * d * v * (a ^ 2) - (1 / 2) * d * (v ^ 2) * b + (1 / 2) * d * u * b * p + (1 / 2) * d * u * a * q - (1 / 2) * d * (u ^ 2) * b - (1 / 4) * (d ^ 2) * b * p + (1 / 4) * (d ^ 2) * a * q + (1 / 4) * (d ^ 2) * v * p - (1 / 4) * (d ^ 2) * v * a - (1 / 4) * (d ^ 2) * u * q + (1 / 4) * (d ^ 2) * u * b
private noncomputable abbrev D7 (d u v a b p q : ℝ) : ℝ :=
    (1 / 2) * v * (b ^ 2) * p - (1 / 2) * v * a * (q ^ 2) - (1 / 2) * v * a * (p ^ 2) + (1 / 2) * v * (a ^ 2) * p - (1 / 4) * (v ^ 2) * b * p + (1 / 4) * (v ^ 2) * a * q + (1 / 2) * u * b * (q ^ 2) + (1 / 2) * u * b * (p ^ 2) - (1 / 2) * u * (b ^ 2) * q - (1 / 2) * u * (a ^ 2) * q - (1 / 4) * (u ^ 2) * b * p + (1 / 4) * (u ^ 2) * a * q + (1 / 2) * d * v * (q ^ 2) + (1 / 2) * d * v * (p ^ 2) - (1 / 2) * d * v * (b ^ 2) - (1 / 2) * d * v * (a ^ 2) - (1 / 4) * d * (v ^ 2) * q + (1 / 4) * d * (v ^ 2) * b - (1 / 2) * d * u * b * p + (1 / 2) * d * u * a * q - (1 / 4) * d * (u ^ 2) * q + (1 / 4) * d * (u ^ 2) * b - (1 / 2) * (d ^ 2) * v * p + (1 / 2) * (d ^ 2) * v * a

private noncomputable abbrev A1c (d u v a b : ℝ) : ℝ :=
    - d * v * a + d * u * b - (d ^ 2) * b
private noncomputable abbrev B1c (d u v a b : ℝ) : ℝ :=
    d * v * b + d * u * a - (d ^ 2) * a
private noncomputable abbrev C1c (d u v a b : ℝ) : ℝ :=
    - d * (v ^ 2) * b - d * (u ^ 2) * b + (d ^ 2) * v * a + (d ^ 2) * u * b
private noncomputable abbrev A3c (d u v a b : ℝ) : ℝ :=
    - (1 / 2) * d * v * a + (1 / 2) * d * u * b - (1 / 4) * (d ^ 2) * b + (1 / 4) * (d ^ 2) * v
private noncomputable abbrev B3c (d u v a b : ℝ) : ℝ :=
    - (1 / 2) * d * (b ^ 2) - (1 / 2) * d * (a ^ 2) + (1 / 2) * d * v * b + (1 / 2) * d * u * a + (1 / 4) * (d ^ 2) * a - (1 / 4) * (d ^ 2) * u
private noncomputable abbrev C3c (d u v a b : ℝ) : ℝ :=
    (1 / 2) * d * v * (b ^ 2) + (1 / 2) * d * v * (a ^ 2) - (1 / 2) * d * (v ^ 2) * b - (1 / 2) * d * (u ^ 2) * b - (1 / 4) * (d ^ 2) * v * a + (1 / 4) * (d ^ 2) * u * b
private noncomputable abbrev Den5 (d u v a b : ℝ) : ℝ :=
    (1 / 2) * (d ^ 2) * v * a * (b ^ 2) + (1 / 2) * (d ^ 2) * v * (a ^ 3) - (1 / 2) * (d ^ 2) * u * (b ^ 3) - (1 / 2) * (d ^ 2) * u * (a ^ 2) * b + (1 / 2) * (d ^ 3) * (b ^ 3) + (1 / 2) * (d ^ 3) * (a ^ 2) * b - (1 / 4) * (d ^ 3) * v * (b ^ 2) - (3 / 4) * (d ^ 3) * v * (a ^ 2) - (1 / 4) * (d ^ 3) * (v ^ 2) * b + (1 / 2) * (d ^ 3) * u * a * b - (1 / 4) * (d ^ 3) * (u ^ 2) * b - (1 / 2) * (d ^ 4) * a * b + (1 / 4) * (d ^ 4) * v * a + (1 / 4) * (d ^ 4) * u * b

private noncomputable abbrev coefD (d u v a b : ℝ) : ℝ := v * a - u * b + d * b
private noncomputable abbrev coefF (d u v a b : ℝ) : ℝ := u * b + d * v - v * a
private noncomputable abbrev beta2p (d u v a b : ℝ) : ℝ :=
    (1 / 2) * coefD d u v a b * ((A1c d u v a b) ^ 2 + (B1c d u v a b) ^ 2)
private noncomputable abbrev alpha2Dp (d u v a b : ℝ) : ℝ :=
    (1 / 2) * coefF d u v a b * ((A1c d u v a b) ^ 2 + (B1c d u v a b) ^ 2)

private noncomputable abbrev g0p (d u v a b : ℝ) : ℝ :=
    - (1 / 2) * d * (v ^ 3) * (b ^ 2) - (1 / 2) * d * (v ^ 3) * (a ^ 2) - (1 / 2) * d * (u ^ 2) * v * (b ^ 2) - (1 / 2) * d * (u ^ 2) * v * (a ^ 2) + (d ^ 2) * u * v * (b ^ 2) + (d ^ 2) * u * v * (a ^ 2) - (1 / 2) * (d ^ 3) * v * (b ^ 2) - (1 / 2) * (d ^ 3) * v * (a ^ 2)
private noncomputable abbrev g1p (d u v a b : ℝ) : ℝ :=
    (1 / 2) * d * (v ^ 4) * (b ^ 3) + (1 / 2) * d * (v ^ 4) * (a ^ 2) * b + d * (u ^ 2) * (v ^ 2) * (b ^ 3) + d * (u ^ 2) * (v ^ 2) * (a ^ 2) * b + (1 / 2) * d * (u ^ 4) * (b ^ 3) + (1 / 2) * d * (u ^ 4) * (a ^ 2) * b - (1 / 2) * (d ^ 2) * (v ^ 3) * a * (b ^ 2) - (1 / 2) * (d ^ 2) * (v ^ 3) * (a ^ 3) - (3 / 2) * (d ^ 2) * u * (v ^ 2) * (b ^ 3) - (3 / 2) * (d ^ 2) * u * (v ^ 2) * (a ^ 2) * b - (1 / 2) * (d ^ 2) * (u ^ 2) * v * a * (b ^ 2) - (1 / 2) * (d ^ 2) * (u ^ 2) * v * (a ^ 3) - (3 / 2) * (d ^ 2) * (u ^ 3) * (b ^ 3) - (3 / 2) * (d ^ 2) * (u ^ 3) * (a ^ 2) * b + (1 / 2) * (d ^ 3) * (v ^ 2) * (b ^ 3) + (1 / 2) * (d ^ 3) * (v ^ 2) * (a ^ 2) * b + (d ^ 3) * u * v * a * (b ^ 2) + (d ^ 3) * u * v * (a ^ 3) + (3 / 2) * (d ^ 3) * (u ^ 2) * (b ^ 3) + (3 / 2) * (d ^ 3) * (u ^ 2) * (a ^ 2) * b - (1 / 2) * (d ^ 4) * v * a * (b ^ 2) - (1 / 2) * (d ^ 4) * v * (a ^ 3) - (1 / 2) * (d ^ 4) * u * (b ^ 3) - (1 / 2) * (d ^ 4) * u * (a ^ 2) * b

/-! Structural identities, all verified by `ring` (and exactly in Python). -/

private lemma F1_decomp (d u v a b p q : ℝ) :
    F1 d u v a b p q = A1c d u v a b * p + B1c d u v a b * q + C1c d u v a b := by
  ring

private lemma lin1 (d u v a b : ℝ) :
    A1c d u v a b * u + B1c d u v a b * v + C1c d u v a b = 0 := by
  ring

private lemma a1sqb1sq (d u v a b : ℝ) :
    (A1c d u v a b) ^ 2 + (B1c d u v a b) ^ 2 =
      (a ^ 2 + b ^ 2) * (d ^ 2 * v ^ 2 + (d * u - d ^ 2) ^ 2) := by
  ring

private lemma id1 (d u v a b p q : ℝ) :
    Den5 d u v a b * (p - u) = B3c d u v a b * F1 d u v a b p q - B1c d u v a b * F3 d u v a b p q := by
  ring

private lemma id2 (d u v a b p q : ℝ) :
    Den5 d u v a b * (q - v) = A1c d u v a b * F3 d u v a b p q - A3c d u v a b * F1 d u v a b p q := by
  ring

private lemma bigpoly (d u v a b p q c1d c2d : ℝ) :
    d ^ 2 * ((v * (p - d) - u * q) / 2) *
      (d ^ 2 * (a ^ 2 + b ^ 2 - d ^ 2) + 2 * (a * d - d ^ 2) * c1d + 2 * b * d * c2d) +
    d ^ 2 * ((u * b - v * (a - d)) / 2) *
      (d ^ 2 * (p ^ 2 + q ^ 2 - d ^ 2) + 2 * (p * d - d ^ 2) * c1d + 2 * q * d * c2d) +
    d ^ 2 * ((a - d) * q - b * (p - d)) *
      (d ^ 2 * (d * u / 2 + u ^ 2 / 4 + v ^ 2 / 4) + 2 * (d * u / 2) * c1d + 2 * (v * d / 2) * c2d) =
    D7 d u v a b p q * d ^ 4 := by
  ring

private lemma cert (d u v a b t : ℝ) :
    beta2p d u v a b * D7 d u v a b (u + t * B1c d u v a b) (v - t * A1c d u v a b) -
      alpha2Dp d u v a b * F2 d u v a b (u + t * B1c d u v a b) (v - t * A1c d u v a b) =
    (g0p d u v a b + g1p d u v a b * t) * Den5 d u v a b := by
  ring

/-! D7 = 0 from the certificate. Kept in its own lemma: its t0 computation and
the `exact cert` definitional check touch the big certificate polynomials, and
in the main proof's ~150-hypothesis context that work blows past the heartbeat
budget; here the local context is minimal. -/

private lemma d7zero (d u v a b p q : ℝ)
    (hf2 : F2 d u v a b p q = 0)
    (hperp : A1c d u v a b * (p - u) + B1c d u v a b * (q - v) = 0)
    (hSne0 : (A1c d u v a b) ^ 2 + (B1c d u v a b) ^ 2 ≠ 0)
    (hDen : Den5 d u v a b = 0)
    (hcoefDne0 : coefD d u v a b ≠ 0) :
    D7 d u v a b p q = 0 := by
  set S := (A1c d u v a b) ^ 2 + (B1c d u v a b) ^ 2 with hS
  have hSne0S : S ≠ 0 := hSne0
  set t0 := (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) / S with ht0
  have hpt : p - u = t0 * B1c d u v a b := by
    have hdiff : (p - u) * S -
        B1c d u v a b * (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) =
      A1c d u v a b * (A1c d u v a b * (p - u) + B1c d u v a b * (q - v)) := by ring
    have hkey : A1c d u v a b * (A1c d u v a b * (p - u) + B1c d u v a b * (q - v)) = 0 := by
      rw [hperp, mul_zero]
    have hsum0 : (p - u) * S =
        B1c d u v a b * (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) := by
      rw [show (p - u) * S =
              B1c d u v a b * (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) +
              A1c d u v a b * (A1c d u v a b * (p - u) + B1c d u v a b * (q - v)) from by
                rw [← hdiff]
                ring,
          hkey, add_zero]
    have hgoal : (p - u) * S = (t0 * B1c d u v a b) * S := by
      rw [hsum0]
      have H : B1c d u v a b * (t0 * S) =
          B1c d u v a b * (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) := by
        rw [show t0 * S = B1c d u v a b * (p - u) - A1c d u v a b * (q - v) from by
            rw [ht0]
            field_simp [hSne0S]]
      rw [← H]
      ring
    have hgoal2 : (p - u - t0 * B1c d u v a b) * S = 0 := by
      rw [show (p - u - t0 * B1c d u v a b) * S =
              (p - u) * S - (t0 * B1c d u v a b) * S by ring,
          hgoal, sub_self]
    rcases mul_eq_zero.mp hgoal2 with hX | hS0
    · linarith only [hX]
    · exfalso
      exact hSne0S hS0
  have hqt : q - v = -(t0 * A1c d u v a b) := by
    have hdiff : (q - v) * S +
        A1c d u v a b * (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) =
      B1c d u v a b * (A1c d u v a b * (p - u) + B1c d u v a b * (q - v)) := by ring
    have hkey : B1c d u v a b * (A1c d u v a b * (p - u) + B1c d u v a b * (q - v)) = 0 := by
      rw [hperp, mul_zero]
    have hsum0 : (q - v) * S =
        -(A1c d u v a b) * (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) := by
      rw [show (q - v) * S =
              -(A1c d u v a b) * (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) +
              B1c d u v a b * (A1c d u v a b * (p - u) + B1c d u v a b * (q - v)) from by
                rw [← hdiff]
                ring,
          hkey, add_zero]
    have hgoal : (q - v) * S = (-(t0 * A1c d u v a b)) * S := by
      rw [hsum0]
      have H : -(A1c d u v a b) * (t0 * S) =
          -(A1c d u v a b) * (B1c d u v a b * (p - u) - A1c d u v a b * (q - v)) := by
        rw [show t0 * S = B1c d u v a b * (p - u) - A1c d u v a b * (q - v) from by
            rw [ht0]
            field_simp [hSne0S]]
      rw [← H]
      ring
    have hgoal2 : (q - v + t0 * A1c d u v a b) * S = 0 := by
      rw [show (q - v + t0 * A1c d u v a b) * S =
              (q - v) * S - (-(t0 * A1c d u v a b)) * S by ring,
          hgoal, sub_self]
    rcases mul_eq_zero.mp hgoal2 with hX | hS0
    · linarith only [hX]
    · exfalso
      exact hSne0S hS0
  have hpt' : p = u + t0 * B1c d u v a b := by
    linarith only [hpt]
  have hqt' : q = v - t0 * A1c d u v a b := by
    linarith only [hqt]
  have hcert : beta2p d u v a b * D7 d u v a b p q - alpha2Dp d u v a b * F2 d u v a b p q =
      (g0p d u v a b + g1p d u v a b * t0) * Den5 d u v a b := by
    rw [hpt', hqt']
    exact cert d u v a b t0
  have hcert0 : beta2p d u v a b * D7 d u v a b p q - alpha2Dp d u v a b * F2 d u v a b p q = 0 := by
    rw [hcert, hDen]
    ring
  have hA : alpha2Dp d u v a b * F2 d u v a b p q = 0 := by
    rw [hf2]
    ring
  have hbf : beta2p d u v a b * D7 d u v a b p q = 0 := by
    rw [show beta2p d u v a b * D7 d u v a b p q =
          beta2p d u v a b * D7 d u v a b p q - alpha2Dp d u v a b * F2 d u v a b p q +
            alpha2Dp d u v a b * F2 d u v a b p q by ring,
        hcert0, hA]
    ring
  have hbeta2ne0 : beta2p d u v a b ≠ 0 := by
    intro hb
    rw [beta2p] at hb
    rcases mul_eq_zero.mp hb with hb1 | hb2
    · rcases mul_eq_zero.mp hb1 with hb1a | hb1b
      · exact (by norm_num : (1 / 2 : ℝ) ≠ 0) hb1a
      · exfalso
        exact hcoefDne0 hb1b
    · exfalso
      exact hSne0 hb2
  rcases mul_eq_zero.mp hbf with hb2 | hd7
  · exfalso
    exact hbeta2ne0 hb2
  · exact hd7

/-! Final assembly: the goal times d^4, rewritten as the frame-coordinate
identity (bigpoly) using D7 = 0. Kept in its own lemma with only the frame
identities it uses as parameters: in the main proof's ~140-hypothesis local
context, the kernel check of this section (the hND_*/hgoal calc and the
bigpoly definitional check) blows past the heartbeat budget. -/

private lemma goal0 (A B K L M N : Plane) (U : Plane) (d : ℝ)
    (hd0 : d = ‖U‖) (hd : 0 < d)
    (u v a b p q : ℝ)
    (hsL : inner ℝ (L - B) U = p * d)
    (hsA : inner ℝ (A - B) U = d ^ 2)
    (hsK : inner ℝ (K - B) U = a * d)
    (hsN : inner ℝ (N - B) U = d * (d + u) / 2)
    (hsM : inner ℝ (M - B) U = d ^ 2 / 2)
    (htL : U 0 * (L - B) 1 - U 1 * (L - B) 0 = q * d)
    (htA : U 0 * (A - B) 1 - U 1 * (A - B) 0 = 0)
    (htK : U 0 * (K - B) 1 - U 1 * (K - B) 0 = b * d)
    (htN : U 0 * (N - B) 1 - U 1 * (N - B) 0 = v * d / 2)
    (htM : U 0 * (M - B) 1 - U 1 * (M - B) 0 = 0)
    (hD7 : D7 d u v a b p q = 0) :
    ((L - A) 0 * (N - M) 1 - (L - A) 1 * (N - M) 0) * (‖K‖^2 - ‖A‖^2) +
      ((N - M) 0 * (K - A) 1 - (N - M) 1 * (K - A) 0) * (‖L‖^2 - ‖A‖^2) +
      ((K - A) 0 * (L - A) 1 - (K - A) 1 * (L - A) 0) * (‖N‖^2 - ‖M‖^2) = 0 := by
  set c1d := inner ℝ B U with hc1d
  set c2d := U 0 * B 1 - U 1 * B 0 with hc2d
  have hsla : inner ℝ (L - A) U = d * (p - d) := by
    rw [show L - A = (L - B) - (A - B) by abel, inner_sub_left, hsL, hsA]
    ring
  have hskac : inner ℝ (K - A) U = d * (a - d) := by
    rw [show K - A = (K - B) - (A - B) by abel, inner_sub_left, hsK, hsA]
    ring
  have hsnm : inner ℝ (N - M) U = d * u / 2 := by
    rw [show N - M = (N - B) - (M - B) by abel, inner_sub_left, hsN, hsM]
    ring
  have htla : U 0 * (L - A) 1 - U 1 * (L - A) 0 = q * d := by
    rw [show L - A = (L - B) - (A - B) by abel, t_sub_plane (L - B) (A - B) U, htL, htA]
    ring
  have htkac : U 0 * (K - A) 1 - U 1 * (K - A) 0 = b * d := by
    rw [show K - A = (K - B) - (A - B) by abel, t_sub_plane (K - B) (A - B) U, htK, htA]
    ring
  have htnm : U 0 * (N - M) 1 - U 1 * (N - M) 0 = v * d / 2 := by
    rw [show N - M = (N - B) - (M - B) by abel, t_sub_plane (N - B) (M - B) U, htN, htM]
    ring
  have hcrLA_NM : ((L - A) 0 * (N - M) 1 - (L - A) 1 * (N - M) 0) * d ^ 2 =
      d ^ 2 * ((v * (p - d) - u * q) / 2) := by
    rw [cr_gen (L - A) (N - M) U d hd0, hsla, htnm, htla, hsnm]
    ring
  have hcrNM_KA : ((N - M) 0 * (K - A) 1 - (N - M) 1 * (K - A) 0) * d ^ 2 =
      d ^ 2 * ((u * b - v * (a - d)) / 2) := by
    rw [cr_gen (N - M) (K - A) U d hd0, hsnm, htkac, htnm, hskac]
    ring
  have hcrKA_LA : ((K - A) 0 * (L - A) 1 - (K - A) 1 * (L - A) 0) * d ^ 2 =
      d ^ 2 * ((a - d) * q - b * (p - d)) := by
    rw [cr_gen (K - A) (L - A) U d hd0, hskac, htla, htkac, hsla]
    ring
  have hnormK : inner ℝ (K - B) (K - B) * d ^ 2 = d ^ 2 * (a ^ 2 + b ^ 2) := by
    have hnorm : inner ℝ (K - B) (K - B) = ‖K - B‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℝ) (K - B)]
      simp
    rw [hnorm, norm2_gen (K - B) U d hd0, hsK, htK]
    ring
  have hnormA : inner ℝ (A - B) (A - B) * d ^ 2 = d ^ 4 := by
    have hnorm : inner ℝ (A - B) (A - B) = ‖A - B‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℝ) (A - B)]
      simp
    rw [hnorm, norm2_gen (A - B) U d hd0, hsA, htA]
    ring
  have hnormL : inner ℝ (L - B) (L - B) * d ^ 2 = d ^ 2 * (p ^ 2 + q ^ 2) := by
    have hnorm : inner ℝ (L - B) (L - B) = ‖L - B‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℝ) (L - B)]
      simp
    rw [hnorm, norm2_gen (L - B) U d hd0, hsL, htL]
    ring
  have hnormN : inner ℝ (N - B) (N - B) * d ^ 2 = d ^ 2 * ((d + u) ^ 2 / 4 + v ^ 2 / 4) := by
    have hnorm : inner ℝ (N - B) (N - B) = ‖N - B‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℝ) (N - B)]
      simp
    rw [hnorm, norm2_gen (N - B) U d hd0, hsN, htN]
    ring
  have hnormM : inner ℝ (M - B) (M - B) * d ^ 2 = d ^ 4 / 4 := by
    have hnorm : inner ℝ (M - B) (M - B) = ‖M - B‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℝ) (M - B)]
      simp
    rw [hnorm, norm2_gen (M - B) U d hd0, hsM, htM]
    ring
  have hipB_KA : inner ℝ (K - A) B * d ^ 2 = (a * d - d ^ 2) * c1d + b * d * c2d := by
    rw [ip_gen (K - A) B U d hd0, hskac, ← hc1d, htkac, ← hc2d]
    ring
  have hipB_LA : inner ℝ (L - A) B * d ^ 2 = (p * d - d ^ 2) * c1d + q * d * c2d := by
    rw [ip_gen (L - A) B U d hd0, hsla, ← hc1d, htla, ← hc2d]
    ring
  have hipB_NM : inner ℝ (N - M) B * d ^ 2 = (d * u / 2) * c1d + (v * d / 2) * c2d := by
    -- the rw list leaves the goal syntactically X = X; rw closes it
    rw [ip_gen (N - M) B U d hd0, hsnm, ← hc1d, htnm, ← hc2d]
  have hND_KA : (‖K‖ ^ 2 - ‖A‖ ^ 2) * d ^ 2 =
      d ^ 2 * (a ^ 2 + b ^ 2 - d ^ 2) + 2 * (a * d - d ^ 2) * c1d + 2 * b * d * c2d := by
    rw [norm_shift A B K,
        show (inner ℝ (K - B) (K - B) - inner ℝ (A - B) (A - B) + 2 * inner ℝ (K - A) B) * d ^ 2 =
          (inner ℝ (K - B) (K - B) * d ^ 2 - inner ℝ (A - B) (A - B) * d ^ 2) +
          2 * (inner ℝ (K - A) B * d ^ 2) by ring,
        hnormK, hnormA, hipB_KA]
    ring
  have hND_LA : (‖L‖ ^ 2 - ‖A‖ ^ 2) * d ^ 2 =
      d ^ 2 * (p ^ 2 + q ^ 2 - d ^ 2) + 2 * (p * d - d ^ 2) * c1d + 2 * q * d * c2d := by
    rw [norm_shift A B L,
        show (inner ℝ (L - B) (L - B) - inner ℝ (A - B) (A - B) + 2 * inner ℝ (L - A) B) * d ^ 2 =
          (inner ℝ (L - B) (L - B) * d ^ 2 - inner ℝ (A - B) (A - B) * d ^ 2) +
          2 * (inner ℝ (L - A) B * d ^ 2) by ring,
        hnormL, hnormA, hipB_LA]
    ring
  have hND_NM : (‖N‖ ^ 2 - ‖M‖ ^ 2) * d ^ 2 =
      d ^ 2 * (d * u / 2 + u ^ 2 / 4 + v ^ 2 / 4) + 2 * (d * u / 2) * c1d + 2 * (v * d / 2) * c2d := by
    rw [norm_shift M B N,
        show (inner ℝ (N - B) (N - B) - inner ℝ (M - B) (M - B) + 2 * inner ℝ (N - M) B) * d ^ 2 =
          (inner ℝ (N - B) (N - B) * d ^ 2 - inner ℝ (M - B) (M - B) * d ^ 2) +
          2 * (inner ℝ (N - M) B * d ^ 2) by ring,
        hnormN, hnormM, hipB_NM]
    ring
  have hgoal : (((L - A) 0 * (N - M) 1 - (L - A) 1 * (N - M) 0) * (‖K‖^2 - ‖A‖^2) +
      ((N - M) 0 * (K - A) 1 - (N - M) 1 * (K - A) 0) * (‖L‖^2 - ‖A‖^2) +
      ((K - A) 0 * (L - A) 1 - (K - A) 1 * (L - A) 0) * (‖N‖^2 - ‖M‖^2)) * d ^ 4 =
      D7 d u v a b p q * d ^ 4 := by
    calc
      _ = ((L - A) 0 * (N - M) 1 - (L - A) 1 * (N - M) 0) * d ^ 2 *
            ((‖K‖^2 - ‖A‖^2) * d ^ 2) +
          ((N - M) 0 * (K - A) 1 - (N - M) 1 * (K - A) 0) * d ^ 2 *
            ((‖L‖^2 - ‖A‖^2) * d ^ 2) +
          ((K - A) 0 * (L - A) 1 - (K - A) 1 * (L - A) 0) * d ^ 2 *
            ((‖N‖^2 - ‖M‖^2) * d ^ 2) := by ring
      _ = d ^ 2 * ((v * (p - d) - u * q) / 2) *
            (d ^ 2 * (a ^ 2 + b ^ 2 - d ^ 2) + 2 * (a * d - d ^ 2) * c1d + 2 * b * d * c2d) +
          d ^ 2 * ((u * b - v * (a - d)) / 2) *
            (d ^ 2 * (p ^ 2 + q ^ 2 - d ^ 2) + 2 * (p * d - d ^ 2) * c1d + 2 * q * d * c2d) +
          d ^ 2 * ((a - d) * q - b * (p - d)) *
            (d ^ 2 * (d * u / 2 + u ^ 2 / 4 + v ^ 2 / 4) + 2 * (d * u / 2) * c1d + 2 * (v * d / 2) * c2d) := by
        rw [hcrLA_NM, hND_KA, hcrNM_KA, hND_LA, hcrKA_LA, hND_NM]
      _ = D7 d u v a b p q * d ^ 4 := by
        exact bigpoly d u v a b p q c1d c2d
  have H0 : (((L - A) 0 * (N - M) 1 - (L - A) 1 * (N - M) 0) * (‖K‖^2 - ‖A‖^2) +
      ((N - M) 0 * (K - A) 1 - (N - M) 1 * (K - A) 0) * (‖L‖^2 - ‖A‖^2) +
      ((K - A) 0 * (L - A) 1 - (K - A) 1 * (L - A) 0) * (‖N‖^2 - ‖M‖^2)) * d ^ 4 = 0 := by
    rw [hgoal, hD7]
    ring
  rcases mul_eq_zero.mp H0 with hg | hd4
  · exact hg
  · exfalso
    exact (pow_ne_zero 4 hd.ne') hd4

theorem Submission.IMO2026P2.antiparallel_to_det : ∀ (A B C K L M N : IMO2026P2.Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set IMO2026P2.Plane)) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C) (hK : IMO2026P2.InsideTriangle B M C K) (hL : IMO2026P2.InsideTriangle B N C L) (hKangle : IMO2026P2.InsideAngle L B A K) (hLangle : IMO2026P2.InsideAngle A C K L) (hR1 : ((K - B) 0 * (A - B) 1 - (K - B) 1 * (A - B) 0) * inner ℝ (L - C) (A - C) + inner ℝ (K - B) (A - B) * ((L - C) 0 * (A - C) 1 - (L - C) 1 * (A - C) 0) = 0) (hR2 : ((K - B) 0 * (L - B) 1 - (K - B) 1 * (L - B) 0) * inner ℝ (L - N) (C - N) + inner ℝ (K - B) (L - B) * ((L - N) 0 * (C - N) 1 - (L - N) 1 * (C - N) 0) = 0) (hR3 : ((K - C) 0 * (L - C) 1 - (K - C) 1 * (L - C) 0) * inner ℝ (B - M) (K - M) + inner ℝ (K - C) (L - C) * ((B - M) 0 * (K - M) 1 - (B - M) 1 * (K - M) 0) = 0), ((L - A) 0 * (N - M) 1 - (L - A) 1 * (N - M) 0) * (‖K‖^2 - ‖A‖^2) + ((N - M) 0 * (K - A) 1 - (N - M) 1 * (K - A) 0) * (‖L‖^2 - ‖A‖^2) + ((K - A) 0 * (L - A) 1 - (K - A) 1 * (L - A) 0) * (‖N‖^2 - ‖M‖^2) = 0 := by
  intro A B C K L M N hABC hM hN hK hL hKangle hLangle hR1 hR2 hR3
  set U := A - B with hU
  set d := ‖U‖ with hd0
  have hAneB : A ≠ B := by
    by_contra h
    apply hABC
    rw [h, show ({B, B, C} : Set Plane) = {B, C} by simp]
    exact collinear_pair ℝ B C
  have hd : 0 < d := by
    rw [hd0]
    by_contra h
    have hh0 : ‖U‖ ≤ 0 := le_of_not_gt h
    have hU0 : U = 0 := by
      rw [← norm_eq_zero]
      linarith [hh0, norm_nonneg U]
    apply hAneB
    rw [← sub_eq_zero, ← hU]
    exact hU0
  set u := inner ℝ (C - B) U / d with hu
  set v := (U 0 * (C - B) 1 - U 1 * (C - B) 0) / d with hv
  set a := inner ℝ (K - B) U / d with ha
  set b := (U 0 * (K - B) 1 - U 1 * (K - B) 0) / d with hb
  set p := inner ℝ (L - B) U / d with hp
  set q := (U 0 * (L - B) 1 - U 1 * (L - B) 0) / d with hq
  -- C is not on the line BA: otherwise A, B, C would be collinear.
  have hdv : v ≠ 0 := by
    by_contra hv0
    have htC0 : U 0 * (C - B) 1 - U 1 * (C - B) 0 = 0 := by
      have hdvd : d * ((U 0 * (C - B) 1 - U 1 * (C - B) 0) / d) =
          U 0 * (C - B) 1 - U 1 * (C - B) 0 := by field_simp [hd.ne']
      rw [← hdvd, ← hv, hv0, mul_zero]
    have h0 : (C - B) 0 * d ^ 2 = inner ℝ (C - B) U * U 0 := by
      have hdiff : (C - B) 0 * d ^ 2 - inner ℝ (C - B) U * U 0 =
          -(U 1 * (U 0 * (C - B) 1 - U 1 * (C - B) 0)) := by
        rw [hnormU U d hd0, inner2_comp (C - B) U]
        ring
      have hdiff0 : (C - B) 0 * d ^ 2 - inner ℝ (C - B) U * U 0 = 0 := by
        rw [hdiff, htC0, mul_zero, neg_zero]
      rw [sub_eq_zero] at hdiff0
      exact hdiff0
    have h1 : (C - B) 1 * d ^ 2 = inner ℝ (C - B) U * U 1 := by
      have hdiff : (C - B) 1 * d ^ 2 - inner ℝ (C - B) U * U 1 =
          U 0 * (U 0 * (C - B) 1 - U 1 * (C - B) 0) := by
        rw [hnormU U d hd0, inner2_comp (C - B) U]
        ring
      have hdiff0 : (C - B) 1 * d ^ 2 - inner ℝ (C - B) U * U 1 = 0 := by
        rw [hdiff, htC0, mul_zero]
      rw [sub_eq_zero] at hdiff0
      exact hdiff0
    have hc0 : (C - B) 0 = inner ℝ (C - B) U / d ^ 2 * U 0 := by
      calc
        (C - B) 0 = (C - B) 0 * d ^ 2 / d ^ 2 := by field_simp [hd.ne']
        _ = inner ℝ (C - B) U * U 0 / d ^ 2 := by rw [h0]
        _ = inner ℝ (C - B) U / d ^ 2 * U 0 := by ring
    have hc1 : (C - B) 1 = inner ℝ (C - B) U / d ^ 2 * U 1 := by
      calc
        (C - B) 1 = (C - B) 1 * d ^ 2 / d ^ 2 := by field_simp [hd.ne']
        _ = inner ℝ (C - B) U * U 1 / d ^ 2 := by rw [h1]
        _ = inner ℝ (C - B) U / d ^ 2 * U 1 := by ring
    have hCpar : C - B = (inner ℝ (C - B) U / d ^ 2) • U := by
      ext i
      fin_cases i
      · exact hc0
      · exact hc1
    apply hABC
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    use B, U
    intro P hP
    simp at hP
    rcases hP with (rfl | rfl | rfl)
    · use 1
      rw [one_smul, show U +ᵥ B = U + B by simp, hU]
      abel
    · use 0
      rw [zero_smul, show (0 : Plane) +ᵥ P = P by simp]
    · use inner ℝ (P - B) U / d ^ 2
      have hP1 : P = B + (P - B) := by abel
      have hrB : B + (P - B) = B + (inner ℝ (P - B) U / d ^ 2) • U :=
        congrArg (fun X : Plane => B + X) hCpar
      have hcomm : (inner ℝ (P - B) U / d ^ 2) • U + B =
          B + (inner ℝ (P - B) U / d ^ 2) • U := by abel
      have hvadd : (inner ℝ (P - B) U / d ^ 2) • U + B =
          (inner ℝ (P - B) U / d ^ 2) • U +ᵥ B := by simp
      rw [← hvadd, hcomm, ← hrB, ← hP1]
  -- midpoints
  have hMB : M - B = (1 / 2 : ℝ) • (A - B) := by
    rw [hM, midpoint_sub_right, show (⅟2 : ℝ) = (1 / 2 : ℝ) from by norm_num]
  have hNB : N - B = (1 / 2 : ℝ) • (A - C) + (C - B) := by
    rw [hN, show midpoint ℝ A C - B = (midpoint ℝ A C - C) + (C - B) by abel, midpoint_sub_right,
        show (⅟2 : ℝ) = (1 / 2 : ℝ) from by norm_num]
  -- frame coordinates of the named points
  have hsA : inner ℝ (A - B) U = d ^ 2 := by
    rw [← hU, inner2_comp U U, hnormU U d hd0]
    ring
  have htA : U 0 * (A - B) 1 - U 1 * (A - B) 0 = 0 := by
    rw [← hU]
    ring
  have hsC : inner ℝ (C - B) U = u * d := by
    rw [hu]
    field_simp [hd.ne']
  have htC : U 0 * (C - B) 1 - U 1 * (C - B) 0 = v * d := by
    rw [hv]
    field_simp [hd.ne']
  have hsK : inner ℝ (K - B) U = a * d := by
    rw [ha]
    field_simp [hd.ne']
  have htK : U 0 * (K - B) 1 - U 1 * (K - B) 0 = b * d := by
    rw [hb]
    field_simp [hd.ne']
  have hsL : inner ℝ (L - B) U = p * d := by
    rw [hp]
    field_simp [hd.ne']
  have htL : U 0 * (L - B) 1 - U 1 * (L - B) 0 = q * d := by
    rw [hq]
    field_simp [hd.ne']
  have hsM : inner ℝ (M - B) U = d ^ 2 / 2 := by
    rw [hMB, inner_smul_plane (1 / 2) (A - B) U, hsA]
    ring
  have htM : U 0 * (M - B) 1 - U 1 * (M - B) 0 = 0 := by
    rw [hMB, t_smul_plane (1 / 2) (A - B) U, htA]
    ring
  have hsAC : inner ℝ (A - C) U = d ^ 2 - u * d := by
    rw [show A - C = (A - B) - (C - B) by abel, inner_sub_left, hsA, hsC]
  have htAC : U 0 * (A - C) 1 - U 1 * (A - C) 0 = -(v * d) := by
    rw [show A - C = (A - B) - (C - B) by abel, t_sub_plane (A - B) (C - B) U, htA, htC]
    ring
  have hsN : inner ℝ (N - B) U = d * (d + u) / 2 := by
    rw [hNB, inner_add_left, inner_smul_plane (1 / 2) (A - C) U, hsAC, hsC]
    ring
  have htN : U 0 * (N - B) 1 - U 1 * (N - B) 0 = v * d / 2 := by
    rw [hNB, t_add_plane ((1 / 2 : ℝ) • (A - C)) (C - B) U, t_smul_plane (1 / 2) (A - C) U, htAC, htC]
    ring
  -- barycentric coordinates of K in triangle B M C, of L in triangle B N C
  rcases hK with ⟨α', β', γ', hα', hβ', hγ', hsum, hKp⟩
  rcases hL with ⟨α'', β'', γ'', hα'', hβ'', hγ'', hsum2, hLp⟩
  have hKB : K - B = β' • (M - B) + γ' • (C - B) := by
    have hB1 : B = (α' + β' + γ') • B := by rw [hsum, one_smul]
    rw [sub_eq_iff_eq_add, hKp,
        congrArg (fun Z : Plane => β' • (M - B) + γ' • (C - B) + Z) hB1,
        show β' • (M - B) = β' • M - β' • B from by rw [smul_sub],
        show γ' • (C - B) = γ' • C - γ' • B from by rw [smul_sub],
        add_smul, add_smul]
    abel
  have hLB : L - B = β'' • (N - B) + γ'' • (C - B) := by
    have hB1 : B = (α'' + β'' + γ'') • B := by rw [hsum2, one_smul]
    rw [sub_eq_iff_eq_add, hLp,
        congrArg (fun Z : Plane => β'' • (N - B) + γ'' • (C - B) + Z) hB1,
        show β'' • (N - B) = β'' • N - β'' • B from by rw [smul_sub],
        show γ'' • (C - B) = γ'' • C - γ'' • B from by rw [smul_sub],
        add_smul, add_smul]
    abel
  have hsKb : inner ℝ (K - B) U = β' * inner ℝ (M - B) U + γ' * inner ℝ (C - B) U := by
    rw [hKB, inner_add_left, inner_smul_plane β' (M - B) U, inner_smul_plane γ' (C - B) U]
  have htKb : U 0 * (K - B) 1 - U 1 * (K - B) 0 =
      β' * (U 0 * (M - B) 1 - U 1 * (M - B) 0) + γ' * (U 0 * (C - B) 1 - U 1 * (C - B) 0) := by
    rw [hKB, t_add_plane (β' • (M - B)) (γ' • (C - B)) U, t_smul_plane β' (M - B) U,
        t_smul_plane γ' (C - B) U]
  have ha' : a = β' * d / 2 + γ' * u := by
    rw [ha]
    field_simp [hd.ne']
    rw [hsKb, hsM, hsC]
    ring
  have hb' : b = γ' * v := by
    rw [hb]
    field_simp [hd.ne']
    rw [htKb, htM, htC]
    ring
  have hsLb : inner ℝ (L - B) U = β'' * inner ℝ (N - B) U + γ'' * inner ℝ (C - B) U := by
    rw [hLB, inner_add_left, inner_smul_plane β'' (N - B) U, inner_smul_plane γ'' (C - B) U]
  have htLb : U 0 * (L - B) 1 - U 1 * (L - B) 0 =
      β'' * (U 0 * (N - B) 1 - U 1 * (N - B) 0) + γ'' * (U 0 * (C - B) 1 - U 1 * (C - B) 0) := by
    rw [hLB, t_add_plane (β'' • (N - B)) (γ'' • (C - B)) U, t_smul_plane β'' (N - B) U,
        t_smul_plane γ'' (C - B) U]
  have hpb : p = β'' * (d + u) / 2 + γ'' * u := by
    rw [hp]
    field_simp [hd.ne']
    rw [hsLb, hsN, hsC]
    ring
  have hqb : q = v * (β'' / 2 + γ'') := by
    rw [hq]
    field_simp [hd.ne']
    rw [htLb, htN, htC]
    ring
  -- L ≠ C
  have hqv : q - v = -(v * (α'' + β'' / 2)) := by
    rw [hqb, show v * (β'' / 2 + γ'') - v = v * (β'' / 2 + γ'' - 1) by ring,
        show v * (β'' / 2 + γ'' - 1) = v * (β'' / 2 + γ'' - (α'' + β'' + γ'')) by rw [hsum2]]
    ring
  have hpos : 0 < α'' + β'' / 2 := by
    linarith [hα'', hβ'']
  have hprod : v * (α'' + β'' / 2) ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with hv0 | hs0
    · exfalso
      exact hdv hv0
    · exfalso
      exact (ne_of_gt hpos) hs0
  have hqv0 : q - v ≠ 0 := by
    intro h
    have h1 : v * (α'' + β'' / 2) = 0 := by
      rw [← neg_inj, ← hqv, h]
      ring
    exact hprod h1
  have hLneC : 0 < (p - u) ^ 2 + (q - v) ^ 2 := by
    have hsq : 0 < (q - v) ^ 2 := by
      rw [sq_pos_iff]
      exact hqv0
    linarith [hsq, sq_nonneg (p - u)]
  -- hR1  ==>  F1 = 0
  have hsLC : inner ℝ (L - C) U = d * (p - u) := by
    rw [show L - C = (L - B) - (C - B) by abel, inner_sub_left, hsL, hsC]
    ring
  have htLC : U 0 * (L - C) 1 - U 1 * (L - C) 0 = d * (q - v) := by
    rw [show L - C = (L - B) - (C - B) by abel, t_sub_plane (L - B) (C - B) U, htL, htC]
    ring
  have hcrKA : ((K - B) 0 * (A - B) 1 - (K - B) 1 * (A - B) 0) * d ^ 2 = -(b * d ^ 3) := by
    rw [cr_gen (K - B) (A - B) U d hd0, hsK, htA, htK, hsA]
    ring
  have hipLCA : inner ℝ (L - C) (A - C) * d ^ 2 = d ^ 2 * ((p - u) * (d - u) - v * (q - v)) := by
    rw [ip_gen (L - C) (A - C) U d hd0, hsLC, hsAC, htLC, htAC]
    ring
  have hipKBA : inner ℝ (K - B) (A - B) * d ^ 2 = a * d ^ 3 := by
    rw [ip_gen (K - B) (A - B) U d hd0, hsK, hsA, htK, htA]
    ring
  have hcrLCA : ((L - C) 0 * (A - C) 1 - (L - C) 1 * (A - C) 0) * d ^ 2 =
      d ^ 2 * (-v * (p - u) - (q - v) * (d - u)) := by
    rw [cr_gen (L - C) (A - C) U d hd0, hsLC, htAC, htLC, hsAC]
    ring
  have hf1d : ((((K - B) 0 * (A - B) 1 - (K - B) 1 * (A - B) 0) * inner ℝ (L - C) (A - C) +
        inner ℝ (K - B) (A - B) * ((L - C) 0 * (A - C) 1 - (L - C) 1 * (A - C) 0)) * d ^ 4) =
      F1 d u v a b p q * d ^ 4 := by
    calc
      _ = ((K - B) 0 * (A - B) 1 - (K - B) 1 * (A - B) 0) * d ^ 2 *
            (inner ℝ (L - C) (A - C) * d ^ 2) +
          (inner ℝ (K - B) (A - B) * d ^ 2) *
            (((L - C) 0 * (A - C) 1 - (L - C) 1 * (A - C) 0) * d ^ 2) := by ring
      _ = -(b * d ^ 3) * (d ^ 2 * ((p - u) * (d - u) - v * (q - v))) +
          a * d ^ 3 * (d ^ 2 * (-v * (p - u) - (q - v) * (d - u))) := by
        rw [hcrKA, hipLCA, hipKBA, hcrLCA]
      _ = F1 d u v a b p q * d ^ 4 := by ring
  have hf1 : F1 d u v a b p q = 0 := by
    have H0 : F1 d u v a b p q * d ^ 4 = 0 := by
      rw [← hf1d, hR1]
      ring
    rcases mul_eq_zero.mp H0 with hf1' | hd4
    · exact hf1'
    · exfalso
      exact (pow_ne_zero 4 hd.ne') hd4
  -- hR2  ==>  F2 = 0
  have hslnc : inner ℝ (L - N) U = d * (p - (d + u) / 2) := by
    rw [show L - N = (L - B) - (N - B) by abel, inner_sub_left, hsL, hsN]
    ring
  have hscnc : inner ℝ (C - N) U = d * (u - (d + u) / 2) := by
    rw [show C - N = (C - B) - (N - B) by abel, inner_sub_left, hsC, hsN]
    ring
  have htlnc : U 0 * (L - N) 1 - U 1 * (L - N) 0 = d * (q - v / 2) := by
    rw [show L - N = (L - B) - (N - B) by abel, t_sub_plane (L - B) (N - B) U, htL, htN]
    ring
  have htcnc : U 0 * (C - N) 1 - U 1 * (C - N) 0 = v * d / 2 := by
    rw [show C - N = (C - B) - (N - B) by abel, t_sub_plane (C - B) (N - B) U, htC, htN]
    ring
  have hcrKLB : ((K - B) 0 * (L - B) 1 - (K - B) 1 * (L - B) 0) * d ^ 2 = d ^ 2 * (a * q - b * p) := by
    rw [cr_gen (K - B) (L - B) U d hd0, hsK, htL, htK, hsL]
    ring
  have hipLNC : inner ℝ (L - N) (C - N) * d ^ 2 =
      d ^ 2 * ((p - (d + u) / 2) * (u - (d + u) / 2) + (q - v / 2) * (v / 2)) := by
    rw [ip_gen (L - N) (C - N) U d hd0, hslnc, hscnc, htlnc, htcnc]
    ring
  have hipKLB : inner ℝ (K - B) (L - B) * d ^ 2 = d ^ 2 * (a * p + b * q) := by
    rw [ip_gen (K - B) (L - B) U d hd0, hsK, hsL, htK, htL]
    ring
  have hcrLNC : ((L - N) 0 * (C - N) 1 - (L - N) 1 * (C - N) 0) * d ^ 2 =
      d ^ 2 * ((v / 2) * (p - (d + u) / 2) - (q - v / 2) * (u - (d + u) / 2)) := by
    rw [cr_gen (L - N) (C - N) U d hd0, hslnc, htcnc, htlnc, hscnc]
    ring
  have hf2d : ((((K - B) 0 * (L - B) 1 - (K - B) 1 * (L - B) 0) * inner ℝ (L - N) (C - N) +
        inner ℝ (K - B) (L - B) * ((L - N) 0 * (C - N) 1 - (L - N) 1 * (C - N) 0)) * d ^ 4) =
      F2 d u v a b p q * d ^ 4 := by
    calc
      _ = ((K - B) 0 * (L - B) 1 - (K - B) 1 * (L - B) 0) * d ^ 2 *
            (inner ℝ (L - N) (C - N) * d ^ 2) +
          (inner ℝ (K - B) (L - B) * d ^ 2) *
            (((L - N) 0 * (C - N) 1 - (L - N) 1 * (C - N) 0) * d ^ 2) := by ring
      _ = d ^ 2 * (a * q - b * p) *
          (d ^ 2 * ((p - (d + u) / 2) * (u - (d + u) / 2) + (q - v / 2) * (v / 2))) +
          d ^ 2 * (a * p + b * q) *
          (d ^ 2 * ((v / 2) * (p - (d + u) / 2) - (q - v / 2) * (u - (d + u) / 2))) := by
        rw [hcrKLB, hipLNC, hipKLB, hcrLNC]
      _ = F2 d u v a b p q * d ^ 4 := by ring
  have hf2 : F2 d u v a b p q = 0 := by
    have H0 : F2 d u v a b p q * d ^ 4 = 0 := by
      rw [← hf2d, hR2]
      ring
    rcases mul_eq_zero.mp H0 with hf2' | hd4
    · exact hf2'
    · exfalso
      exact (pow_ne_zero 4 hd.ne') hd4
  -- hR3  ==>  F3 = 0
  have hBM : B - M = - (M - B) := by
    abel
  have hbmu : inner ℝ (B - M) U = -(d ^ 2 / 2) := by
    rw [hBM, inner_neg_left, hsM]
  have hskmc : inner ℝ (K - M) U = d * (a - d / 2) := by
    rw [show K - M = (K - B) - (M - B) by abel, inner_sub_left, hsK, hsM]
    ring
  have httKMC : U 0 * (K - M) 1 - U 1 * (K - M) 0 = b * d := by
    rw [show K - M = (K - B) - (M - B) by abel, t_sub_plane (K - B) (M - B) U, htK, htM]
    ring
  have htBM : U 0 * (B - M) 1 - U 1 * (B - M) 0 = 0 := by
    rw [hBM, t_neg_plane (M - B) U, htM]
    ring
  have hskc : inner ℝ (K - C) U = d * (a - u) := by
    rw [show K - C = (K - B) - (C - B) by abel, inner_sub_left, hsK, hsC]
    ring
  have httKC : U 0 * (K - C) 1 - U 1 * (K - C) 0 = d * (b - v) := by
    rw [show K - C = (K - B) - (C - B) by abel, t_sub_plane (K - B) (C - B) U, htK, htC]
    ring
  have hcrKCLC : ((K - C) 0 * (L - C) 1 - (K - C) 1 * (L - C) 0) * d ^ 2 =
      d ^ 2 * ((a - u) * (q - v) - (b - v) * (p - u)) := by
    rw [cr_gen (K - C) (L - C) U d hd0, hskc, htLC, httKC, hsLC]
    ring
  have hipBMM : inner ℝ (B - M) (K - M) * d ^ 2 = d ^ 2 * ((d / 2) * (d / 2 - a)) := by
    rw [ip_gen (B - M) (K - M) U d hd0, hbmu, hskmc, htBM, httKMC]
    ring
  have hipKCLC : inner ℝ (K - C) (L - C) * d ^ 2 =
      d ^ 2 * ((a - u) * (p - u) + (b - v) * (q - v)) := by
    rw [ip_gen (K - C) (L - C) U d hd0, hskc, hsLC, httKC, htLC]
    ring
  have hcrBMM : ((B - M) 0 * (K - M) 1 - (B - M) 1 * (K - M) 0) * d ^ 2 =
      d ^ 2 * (-((d / 2) * b)) := by
    rw [cr_gen (B - M) (K - M) U d hd0, hbmu, httKMC, htBM, hskmc]
    ring
  have hf3d : ((((K - C) 0 * (L - C) 1 - (K - C) 1 * (L - C) 0) * inner ℝ (B - M) (K - M) +
        inner ℝ (K - C) (L - C) * ((B - M) 0 * (K - M) 1 - (B - M) 1 * (K - M) 0)) * d ^ 4) =
      F3 d u v a b p q * d ^ 4 := by
    calc
      _ = ((K - C) 0 * (L - C) 1 - (K - C) 1 * (L - C) 0) * d ^ 2 *
            (inner ℝ (B - M) (K - M) * d ^ 2) +
          (inner ℝ (K - C) (L - C) * d ^ 2) *
            (((B - M) 0 * (K - M) 1 - (B - M) 1 * (K - M) 0) * d ^ 2) := by ring
      _ = d ^ 2 * ((a - u) * (q - v) - (b - v) * (p - u)) * (d ^ 2 * ((d / 2) * (d / 2 - a))) +
          d ^ 2 * ((a - u) * (p - u) + (b - v) * (q - v)) * (d ^ 2 * (-((d / 2) * b))) := by
        rw [hcrKCLC, hipBMM, hipKCLC, hcrBMM]
      _ = F3 d u v a b p q * d ^ 4 := by ring
  have hf3 : F3 d u v a b p q = 0 := by
    have H0 : F3 d u v a b p q * d ^ 4 = 0 := by
      rw [← hf3d, hR3]
      ring
    rcases mul_eq_zero.mp H0 with hf3' | hd4
    · exact hf3'
    · exfalso
      exact (pow_ne_zero 4 hd.ne') hd4
  -- Den5 = 0 (L is not on the line F1 = 0, which passes through C)
  have hDen : Den5 d u v a b = 0 := by
    by_contra hden
    have h1 : Den5 d u v a b * (p - u) = 0 := by
      rw [id1 d u v a b p q, hf1, hf3]
      ring
    have h2 : Den5 d u v a b * (q - v) = 0 := by
      rw [id2 d u v a b p q, hf3, hf1]
      ring
    rcases mul_eq_zero.mp h1 with hden1 | hpu
    · exfalso
      exact hden hden1
    · rcases mul_eq_zero.mp h2 with hden2 | hqv'
      · exfalso
        exact hden hden2
      · have hsumsq : (p - u) ^ 2 + (q - v) ^ 2 = 0 := by
          rw [hpu, hqv']
          ring
        exfalso
        linarith [hLneC, hsumsq]
  -- A1c^2 + B1c^2 ≠ 0
  have hb0 : b ≠ 0 := by
    by_contra hb0
    rw [hb'] at hb0
    rcases mul_eq_zero.mp hb0 with hgam | hv0
    · exfalso
      linarith [hγ']
    · exfalso
      exact hdv hv0
  have hpos1 : 0 < a ^ 2 + b ^ 2 := by
    have hbsq : 0 < b ^ 2 := by
      rw [sq_pos_iff]
      exact hb0
    linarith [hbsq, sq_nonneg a]
  have hdv' : d * v ≠ 0 := by
    by_contra h
    rcases mul_eq_zero.mp h with hd0' | hv0
    · exfalso
      exact hd.ne' hd0'
    · exfalso
      exact hdv hv0
  have hpos2 : 0 < d ^ 2 * v ^ 2 + (d * u - d ^ 2) ^ 2 := by
    have h1 : 0 < (d * v) ^ 2 := by
      rw [sq_pos_iff]
      exact hdv'
    linarith [h1, sq_nonneg (d * u - d ^ 2)]
  have hSne0 : (A1c d u v a b) ^ 2 + (B1c d u v a b) ^ 2 ≠ 0 := by
    rw [a1sqb1sq d u v a b]
    intro h
    have hpos : 0 < (a ^ 2 + b ^ 2) * (d ^ 2 * v ^ 2 + (d * u - d ^ 2) ^ 2) := by
      exact mul_pos hpos1 hpos2
    exact (ne_of_gt hpos) h
  -- coefD ≠ 0
  have hcoefD : coefD d u v a b = d * v * (β' / 2 + γ') := by
    rw [ha', hb', coefD]
    ring
  have hcoefDne0 : coefD d u v a b ≠ 0 := by
    rw [hcoefD]
    intro h
    rcases mul_eq_zero.mp h with hdv0 | hs0
    · rcases mul_eq_zero.mp hdv0 with hd0 | hv0
      · exfalso
        exact hd.ne' hd0
      · exfalso
        exact hdv hv0
    · exfalso
      have hpos : 0 < β' / 2 + γ' := add_pos (div_pos hβ' (by norm_num)) hγ'
      exact (ne_of_gt hpos) hs0
  have hF1d : A1c d u v a b * p + B1c d u v a b * q + C1c d u v a b = 0 := by
    rw [← F1_decomp d u v a b p q, hf1]
  have hperp : A1c d u v a b * (p - u) + B1c d u v a b * (q - v) = 0 := by
    have hsub : (A1c d u v a b * p + B1c d u v a b * q + C1c d u v a b) -
        (A1c d u v a b * u + B1c d u v a b * v + C1c d u v a b) =
      A1c d u v a b * (p - u) + B1c d u v a b * (q - v) := by ring
    rw [← hsub, hF1d, lin1 d u v a b]
    ring
  -- the certificate, as a small-context lemma: D7 = 0 from F2 = Den5 = 0 and
  -- L on the line F1 = 0 through C (hperp). The big certificate rw and the
  -- kernel check stay inside d7zero, where the local context is minimal.
  have hD7 : D7 d u v a b p q = 0 :=
    d7zero d u v a b p q hf2 hperp hSne0 hDen hcoefDne0
  exact goal0 A B K L M N U d hd0 hd u v a b p q
      hsL hsA hsK hsN hsM htL htA htK htN htM hD7
