import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.Dynamics
import Submission.Seed.Mandelbar.CW

-- v4.36 port: noncomputable section
noncomputable section


open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

lemma mul_disk {x y x₀ y₀ : ℂ} {ex ey X Y : ℝ}
    (hx : ‖x - x₀‖ ≤ ex) (hy : ‖y - y₀‖ ≤ ey)
    (hX : ‖x₀‖ ≤ X) (hY : ‖y₀‖ ≤ Y) :
    ‖x * y - x₀ * y₀‖ ≤ X * ey + Y * ex + ex * ey := by
  have hex : 0 ≤ ex := (norm_nonneg _).trans hx
  have hey : 0 ≤ ey := (norm_nonneg _).trans hy
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  calc
    _ = ‖x₀ * (y - y₀) + y₀ * (x - x₀) + (x - x₀) * (y - y₀)‖ := by congr 1; ring
    _ ≤ ‖x₀ * (y - y₀)‖ + ‖y₀ * (x - x₀)‖ + ‖(x - x₀) * (y - y₀)‖ := norm_add₃_le
    _ ≤ _ := by simp only [norm_mul]; gcongr

lemma jet_disk_step {c c₀ z v a b v' a' b' : ℂ} {n : ℕ}
    {ec ev ea eb V A B rv ra rb ev' ea' eb' : ℝ}
    (hc : ‖c - c₀‖ ≤ ec)
    (hv : ‖(jet c z n).v - v‖ ≤ ev)
    (ha : ‖(jet c z n).a - a‖ ≤ ea)
    (hb : ‖(jet c z n).b - b‖ ≤ eb)
    (hV : ‖v‖ ≤ V) (hA : ‖a‖ ≤ A) (hB : ‖b‖ ≤ B)
    (hrv : ‖conj v ^ 2 + c₀ - v'‖ ≤ rv)
    (hra : ‖2 * conj v * conj a - a'‖ ≤ ra)
    (hrb : ‖conj a ^ 2 + 2 * conj v * conj b - b'‖ ≤ rb)
    (hev : ev * (2 * V + ev) + rv + ec ≤ ev')
    (hea : 2 * (V * ea + A * ev + ev * ea) + ra ≤ ea')
    (heb : ea * (2 * A + ea) + 2 * (V * eb + B * ev + ev * eb) + rb ≤ eb') :
    ‖(jet c z (n + 1)).v - v'‖ ≤ ev' ∧
    ‖(jet c z (n + 1)).a - a'‖ ≤ ea' ∧
    ‖(jet c z (n + 1)).b - b'‖ ≤ eb' := by
  have ha0 : 0 ≤ ea := (norm_nonneg _).trans ha
  have hvc : ‖conj (jet c z n).v - conj v‖ ≤ ev := by
    simpa only [← map_sub, Complex.norm_conj] using hv
  have hac : ‖conj (jet c z n).a - conj a‖ ≤ ea := by
    simpa only [← map_sub, Complex.norm_conj] using ha
  have hbc : ‖conj (jet c z n).b - conj b‖ ≤ eb := by
    simpa only [← map_sub, Complex.norm_conj] using hb
  have hmva := mul_disk hvc hac (by simpa using hV) (by simpa using hA)
  have hmvb := mul_disk hvc hbc (by simpa using hV) (by simpa using hB)
  have hmaa := mul_disk hac hac (by simpa using hA) (by simpa using hA)
  refine ⟨Submission.Seed.Mandelbar.disk_step hc hv hV hrv hev, ?_, ?_⟩
  · change ‖2 * conj (jet c z n).v * conj (jet c z n).a - a'‖ ≤ ea'
    calc
      _ = ‖2 * (conj (jet c z n).v * conj (jet c z n).a - conj v * conj a) +
          (2 * conj v * conj a - a')‖ := by congr 1; ring
      _ ≤ ‖2 * (conj (jet c z n).v * conj (jet c z n).a - conj v * conj a)‖ +
          ‖2 * conj v * conj a - a'‖ := norm_add_le _ _
      _ ≤ 2 * (V * ea + A * ev + ev * ea) + ra := by
        rw [norm_mul]
        norm_num only [Complex.norm_ofNat]
        gcongr
      _ ≤ ea' := hea
  · change ‖conj (jet c z n).a ^ 2 +
      2 * conj (jet c z n).v * conj (jet c z n).b - b'‖ ≤ eb'
    calc
      _ = ‖(conj (jet c z n).a * conj (jet c z n).a - conj a * conj a) +
          2 * (conj (jet c z n).v * conj (jet c z n).b - conj v * conj b) +
          (conj a ^ 2 + 2 * conj v * conj b - b')‖ := by congr 1; ring
      _ ≤ ‖conj (jet c z n).a * conj (jet c z n).a - conj a * conj a‖ +
          ‖2 * (conj (jet c z n).v * conj (jet c z n).b - conj v * conj b)‖ +
          ‖conj a ^ 2 + 2 * conj v * conj b - b'‖ := norm_add₃_le
      _ ≤ (A * ea + A * ea + ea * ea) +
          2 * (V * eb + B * ev + ev * eb) + rb := by
        rw [norm_mul]
        norm_num only [Complex.norm_ofNat]
        gcongr
      _ ≤ eb' := by nlinarith [heb]

/-- Remainder propagation through squaring. -/
lemma square_remainder {u v a b w : ℂ} {V A B C r C' : ℝ}
    (hV : ‖v‖ ≤ V) (hA : ‖a‖ ≤ A) (hB : ‖b‖ ≤ B)
    (hC : 0 ≤ C) (hr : ‖w‖ ≤ r)
    (he : ‖u - v - a * w - b * w ^ 2‖ ≤ C * ‖w‖ ^ 3)
    (hC' : 2 * V * C + 2 * A * B + B ^ 2 * r +
      2 * (A + B * r) * C * r + C ^ 2 * r ^ 3 ≤ C') :
    ‖u ^ 2 - v ^ 2 - (2 * v * a) * w - (a ^ 2 + 2 * v * b) * w ^ 2‖ ≤
      C' * ‖w‖ ^ 3 := by
  let e := u - v - a * w - b * w ^ 2
  have hV0 : 0 ≤ V := (norm_nonneg _).trans hV
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have hid : u ^ 2 - v ^ 2 - (2 * v * a) * w - (a ^ 2 + 2 * v * b) * w ^ 2 =
      2 * v * e + 2 * a * b * w ^ 3 + b ^ 2 * w ^ 4 +
        2 * (a * w + b * w ^ 2) * e + e ^ 2 := by dsimp [e]; ring
  have he' : ‖e‖ ≤ C * ‖w‖ ^ 3 := he
  have hab : ‖a * w + b * w ^ 2‖ ≤ A * ‖w‖ + B * ‖w‖ ^ 2 := by
    calc
      _ ≤ ‖a * w‖ + ‖b * w ^ 2‖ := norm_add_le _ _
      _ ≤ _ := by simp only [norm_mul, norm_pow]; gcongr
  rw [hid]
  calc
    _ ≤ ‖2 * v * e‖ + ‖2 * a * b * w ^ 3‖ + ‖b ^ 2 * w ^ 4‖ +
        ‖2 * (a * w + b * w ^ 2) * e‖ + ‖e ^ 2‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add₄_le) le_rfl)
    _ ≤ 2 * V * (C * ‖w‖ ^ 3) + 2 * A * B * ‖w‖ ^ 3 + B ^ 2 * ‖w‖ ^ 4 +
        2 * (A * ‖w‖ + B * ‖w‖ ^ 2) * (C * ‖w‖ ^ 3) + (C * ‖w‖ ^ 3) ^ 2 := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]
      gcongr
    _ = (2 * V * C + 2 * A * B + B ^ 2 * ‖w‖ +
        2 * (A + B * ‖w‖) * C * ‖w‖ + C ^ 2 * ‖w‖ ^ 3) * ‖w‖ ^ 3 := by ring
    _ ≤ (2 * V * C + 2 * A * B + B ^ 2 * r +
        2 * (A + B * r) * C * r + C ^ 2 * r ^ 3) * ‖w‖ ^ 3 := by gcongr
    _ ≤ C' * ‖w‖ ^ 3 := by gcongr

lemma norm_conj_iterate (n : ℕ) (w : ℂ) : ‖(conj : ℂ → ℂ)^[n] w‖ = ‖w‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Complex.norm_conj, ih]

/-- Uniform Taylor remainder bound for one iterate. -/
def TaylorBound (c z : ℂ) (n : ℕ) (r C : ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ ≤ r →
    ‖(jet c (z + w) n).v - (jet c z n).v -
      (jet c z n).a * (conj : ℂ → ℂ)^[n] w -
      (jet c z n).b * ((conj : ℂ → ℂ)^[n] w) ^ 2‖ ≤ C * ‖w‖ ^ 3

lemma taylorBound_zero (c z : ℂ) (r : ℝ) : TaylorBound c z 0 r 0 := by
  intro w hw
  simp [jet]

lemma taylorBound_step {c z : ℂ} {n : ℕ} {r V A B C C' : ℝ}
    (hV : ‖(jet c z n).v‖ ≤ V) (hA : ‖(jet c z n).a‖ ≤ A)
    (hB : ‖(jet c z n).b‖ ≤ B) (hC : 0 ≤ C)
    (he : TaylorBound c z n r C)
    (hC' : 2 * V * C + 2 * A * B + B ^ 2 * r +
      2 * (A + B * r) * C * r + C ^ 2 * r ^ 3 ≤ C') :
    TaylorBound c z (n + 1) r C' := by
  intro w hw
  have h := square_remainder
    (u := conj (jet c (z + w) n).v) (v := conj (jet c z n).v)
    (a := conj (jet c z n).a) (b := conj (jet c z n).b)
    (w := conj ((conj : ℂ → ℂ)^[n] w))
    (by simpa using hV) (by simpa using hA) (by simpa using hB) hC
    (by simpa only [Complex.norm_conj, norm_conj_iterate] using hw)
    (by
      simpa only [← map_sub, ← map_mul, ← map_pow, Complex.norm_conj,
        norm_conj_iterate] using he w hw) hC'
  simp only [Complex.norm_conj, norm_conj_iterate] at h
  convert! h using 1
  congr 1
  simp only [jet, Function.iterate_succ_apply']
  ring

end Submission.Obl.nonsymmetric_parabolic_five_witness
