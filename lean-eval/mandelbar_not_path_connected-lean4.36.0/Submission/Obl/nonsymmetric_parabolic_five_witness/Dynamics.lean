import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section


open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

structure Jet where
  v : ℂ
  a : ℂ
  b : ℂ

/-- Value and first two Taylor coefficients, with conjugation for an odd iterate. -/
def jet (c z : ℂ) : ℕ → Jet
  | 0 => ⟨z, 1, 0⟩
  | n + 1 => let j := jet c z n
    ⟨conj j.v ^ 2 + c, 2 * conj j.v * conj j.a,
      conj j.a ^ 2 + 2 * conj j.v * conj j.b⟩

@[simp] theorem jet_value (c z : ℂ) (n : ℕ) : (jet c z n).v = (Tantibar c)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [jet, ih, Function.iterate_succ_apply', Tantibar]

/-- Conjugating the input at odd times gives a holomorphic polynomial. -/
def holoJet (c : ℂ) (n : ℕ) (w : ℂ) : Jet := jet c ((conj : ℂ → ℂ)^[n] w) n

lemma holoJet_succ (c : ℂ) (n : ℕ) (w : ℂ) : holoJet c (n + 1) w =
    ⟨conj (holoJet c n (conj w)).v ^ 2 + c,
      2 * conj (holoJet c n (conj w)).v * conj (holoJet c n (conj w)).a,
      conj (holoJet c n (conj w)).a ^ 2 +
        2 * conj (holoJet c n (conj w)).v * conj (holoJet c n (conj w)).b⟩ := by
  simp only [holoJet, Function.iterate_succ_apply, jet]

lemma holoJet_hasDerivAt (c : ℂ) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun x => (holoJet c n x).v) (holoJet c n w).a w ∧
    HasDerivAt (fun x => (holoJet c n x).a) (2 * (holoJet c n w).b) w := by
  induction n generalizing w with
  | zero =>
      constructor
      · exact hasDerivAt_id w
      · change HasDerivAt (fun _ : ℂ => (1 : ℂ)) (2 * 0) w
        rw [mul_zero]
        exact hasDerivAt_const w (1 : ℂ)
  | succ n ih =>
      obtain ⟨hv, ha⟩ := ih (conj w)
      have hv' := hv.conj_conj
      have ha' := ha.conj_conj
      simp only [Function.comp_def, map_mul, map_ofNat, Complex.conj_conj] at hv' ha'
      constructor
      · convert! (hv'.pow 2).add_const c using 1 <;> simp [holoJet_succ]
      · convert! (hv'.const_mul 2).mul ha' using 1 <;> simp only [holoJet_succ] <;> ring

@[simp] theorem holoJet_ten (c w : ℂ) : holoJet c 10 w = jet c w 10 := by
  simp [holoJet, Function.iterate_succ_apply, Complex.conj_conj]

@[simp] theorem deriv_ten (c w : ℂ) : deriv ((Tantibar c)^[10]) w = (jet c w 10).a := by
  have h := (holoJet_hasDerivAt c 10 w).1
  simpa only [holoJet_ten, jet_value] using h.deriv

@[simp] theorem deriv_deriv_ten (c w : ℂ) :
    deriv (deriv ((Tantibar c)^[10])) w = 2 * (jet c w 10).b := by
  have h := (holoJet_hasDerivAt c 10 w).2
  have he : deriv ((Tantibar c)^[10]) = fun w => (holoJet c 10 w).a := by
    funext w
    simp only [deriv_ten, holoJet_ten]
  rw [he]
  simpa only [holoJet_ten] using h.deriv

/-- Real-coordinate implementation of the value and slope recurrence. -/
def realJet (cr ci x y : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (x, y, 1, 0)
  | n + 1 => let j := realJet cr ci x y n
    (j.1 * j.1 - j.2.1 * j.2.1 + cr, -2 * (j.1 * j.2.1) + ci,
      2 * (j.1 * j.2.2.1 - j.2.1 * j.2.2.2),
      -2 * (j.1 * j.2.2.2 + j.2.1 * j.2.2.1))

lemma realJet_eq (cr ci x y : ℝ) (n : ℕ) :
    let j := realJet cr ci x y n
    (jet ⟨cr, ci⟩ ⟨x, y⟩ n).v = ⟨j.1, j.2.1⟩ ∧
    (jet ⟨cr, ci⟩ ⟨x, y⟩ n).a = ⟨j.2.2.1, j.2.2.2⟩ := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      dsimp only [realJet, jet]
      rw [ih.1, ih.2]
      constructor <;> apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem jet_slope_add (c z : ℂ) (n m : ℕ) :
    (jet c z (n + m)).a = (jet c (jet c z n).v m).a *
      (conj : ℂ → ℂ)^[m] (jet c z n).a := by
  induction m with
  | zero => simp [jet]
  | succ m ih =>
      have hv : (jet c z (n + m)).v = (jet c (jet c z n).v m).v := by
        simp only [jet_value]
        rw [Nat.add_comm n m, Function.iterate_add_apply]
      rw [show n + (m + 1) = (n + m) + 1 by omega]
      simp only [jet, ih, hv, Function.iterate_succ_apply', map_mul]
      ring

theorem jet_ten_slope_of_five (c z : ℂ) (hp : (Tantibar c)^[5] z = z)
    (hm : Complex.normSq (jet c z 5).a = 1) : (jet c z 10).a = 1 := by
  have hv : (jet c z 5).v = z := by simpa using hp
  rw [show (10 : ℕ) = 5 + 5 by rfl, jet_slope_add, hv]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Complex.conj_conj]
  rw [Complex.mul_conj, hm]
  norm_num

end Submission.Obl.nonsymmetric_parabolic_five_witness
