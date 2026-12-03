-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/UniformA.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/UniformA.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Transfer
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Limit
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Generic

/-!
# The uniform bridge with independent coarse exponents and certificate slack

Own code of session x0827 (o209). This generalizes `Scalar.Uniform` to o005/x0114's
`ScalarProfileGain` of commit 4826bb10: head exponent `s`, inner (coarse) exponent `α`, fine
exponent `β`, all certified exactly on the continuum profile. On the finite arrays the
certificates carry an additive slack `ψ g τ · n`:

* `g` is the scheme's gain and `τ` its chart fraction;
* `ψ` is any allowance, monotone and positive at positive arguments, that the geometry can pay
  for (o209/x0826 04:08Z).

No regularization is needed. The slack absorbs the perturbation, and the slack allowed is a
function of the scheme's OWN gain, so the sequence argument closes.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Obl.br3_ren_wang.Narrow (FiniteOriginalProfiles)
open Filter

/-- o005/x0114's `ScalarProfileGain` (`ScalarProfileGain.lean`, commit 4826bb10), restated with
explicit inequalities and `contCost` (= `ballUnequalCost`, `ballUnequalCost_eq_contCost`). -/
def ScalarGainA (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ a c α β e : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c < 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < e ∧
    (∀ t, 0 ≤ t → t ≤ c → α * t ≤ g t) ∧
    (∀ t, 0 ≤ t → t ≤ 1 - a - c → β * t ≤ g (c + t) - g c) ∧
    ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ contCost h (s / 2 - γ) (α / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z

/-- The finite gain with certificate slack `ψ g · n`, on the finite menu `e ℕ`:
* coarse exponent `α' = i e` and fine exponent `β' = j e`, with `g ≤ α', β' ≤ 1`;
* reported gain `g = k e ≥ e`, also `g ≤ s` (the head menu);
* chart fraction at least `g`;
* the gain `g n` at every natural cut.
All menu indices are at most `1 / e`, so the menu is finite. -/
def FinGainA (s d γ e : ℝ) (ψ : ℝ → ℝ) (n : ℕ) (h f : ℕ → ℝ) : Prop :=
  ∃ (a c i j k : ℕ), e ≤ k * e ∧ k * e ≤ s ∧ k * e ≤ i * e ∧ i * e ≤ 1 ∧ k * e ≤ j * e ∧
    j * e ≤ 1 ∧ (a : ℝ) + c + (k * e) * n ≤ n ∧
    (∀ t : ℕ, t ≤ c → (i * e) * t ≤ f t + ψ (k * e) * n) ∧
    (∀ t : ℕ, a + c + t ≤ n → (j * e) * t ≤ f (c + t) - f c + ψ (k * e) * n) ∧
    ∀ oP oQ u v p q r z : ℕ, FinCutsIn n a c oP oQ u v p q r z →
      ((d + s) / 2 - γ + k * e) * n ≤
        finCost n h (s / 2 - γ) (i * e / 2 - γ) (j * e / 2 - γ) a c oP oQ u v p q r z

/-- One finite cut, with independent coarse exponents `α` (continuum) and `αf` (finite). -/
theorem cut_gain_of_closeA {s d γ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    {a c α β e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1)
    (hcost : ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ contCost H (s / 2 - γ) (α / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z)
    {N : ℕ} (hN : 0 < N) {hh : ℕ → ℝ} {σ ρ μ μC αf βf : ℝ}
    (hclose : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |lipExt N 2 hh x - H x| ≤ σ)
    {af c' : ℕ} (hafa : a ≤ (af : ℝ) / N) (hafρ : (af : ℝ) / N - a ≤ ρ)
    (hcc : c ≤ (c' : ℝ) / N) (hcρ : (c' : ℝ) / N - c ≤ ρ)
    (hμ : 0 ≤ μ) (hβf : β - βf ≤ 2 * μ) (hμC : 0 ≤ μC) (hαf : α - αf ≤ 2 * μC)
    {oP oQ u v p q r z : ℕ} (hcut : FinCutsIn N af c' oP oQ u v p q r z) :
    (d + s) / 2 - γ + e - (4 * (σ + 4 * ρ) + 14 * ρ + μC + μ) ≤
      contCost (lipExt N 2 hh) (s / 2 - γ) (αf / 2 - γ) (βf / 2 - γ)
        ((af : ℝ) / N) ((c' : ℝ) / N) ((oP : ℝ) / N) ((oQ : ℝ) / N) ((u : ℝ) / N) ((v : ℝ) / N)
        ((p : ℝ) / N) ((q : ℝ) / N) ((r : ℝ) / N) ((z : ℝ) / N) := by
  obtain ⟨hPQ, hQa, huv, hv, hup, hpq, hq, hvr, hrz, hz⟩ := hcut
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdivle : ∀ {x y : ℕ}, x ≤ y → (x : ℝ) / N ≤ (y : ℝ) / N := fun hxy =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) hNR.le
  have hdiv0 : ∀ x : ℕ, (0 : ℝ) ≤ (x : ℝ) / N := fun x => by positivity
  have hdiv1 : ∀ {x : ℕ}, x ≤ N → (x : ℝ) / N ≤ 1 := fun hx => by
    rw [div_le_one hNR]; exact_mod_cast hx
  have hadd : ∀ x y : ℕ, (x : ℝ) / N + (y : ℝ) / N = ((x + y : ℕ) : ℝ) / N := by
    intro x y; push_cast; ring
  have hρ0 : 0 ≤ ρ := le_trans (by linarith) hafρ
  -- the clamped continuum cut
  have hvtop : (v : ℝ) / N ≤ 1 - a - c := by
    have h1 : (v : ℝ) / N + (af : ℝ) / N + (c' : ℝ) / N ≤ 1 := by
      rw [hadd, hadd]; exact hdiv1 (by omega)
    linarith
  have hcutc : CutsIn a c (min ((oP : ℝ) / N) a) (min ((oQ : ℝ) / N) a) ((u : ℝ) / N)
      ((v : ℝ) / N) (min ((p : ℝ) / N) ((u : ℝ) / N + c)) (min ((q : ℝ) / N) ((u : ℝ) / N + c))
      (min ((r : ℝ) / N) ((v : ℝ) / N + c)) (min ((z : ℝ) / N) ((v : ℝ) / N + c)) := by
    refine ⟨le_min (hdiv0 _) ha, min_le_min (hdivle hPQ) le_rfl, min_le_right _ _,
      hdiv0 _, hdivle huv, hvtop, le_min (hdivle hup) (by linarith), min_le_min (hdivle hpq)
      le_rfl, min_le_right _ _, le_min (hdivle hvr) (by linarith),
      min_le_min (hdivle hrz) le_rfl, min_le_right _ _⟩
  have hgain := hcost _ _ _ _ _ _ _ _ hcutc
  -- coordinate shifts
  have shiftO : ∀ {x : ℕ}, x ≤ af → |(x : ℝ) / N - min ((x : ℝ) / N) a| ≤ ρ := by
    intro x hx
    have hxa : (x : ℝ) / N ≤ (af : ℝ) / N := hdivle hx
    rw [abs_le]; constructor
    · have := min_le_left ((x : ℝ) / N) a; linarith
    · rcases le_total ((x : ℝ) / N) a with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  have shiftI : ∀ {x w : ℕ}, x ≤ w + c' →
      |(x : ℝ) / N - min ((x : ℝ) / N) ((w : ℝ) / N + c)| ≤ ρ := by
    intro x w hx
    have hxw : (x : ℝ) / N ≤ (w : ℝ) / N + (c' : ℝ) / N := by
      rw [hadd]; exact hdivle hx
    rw [abs_le]; constructor
    · have := min_le_left ((x : ℝ) / N) ((w : ℝ) / N + c); linarith
    · rcases le_total ((x : ℝ) / N) ((w : ℝ) / N + c) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  have sO := shiftO (show oP ≤ af by omega)
  have sQ := shiftO hQa
  have sp := shiftI (w := u) (show p ≤ u + c' by omega)
  have sq := shiftI (w := u) (show q ≤ u + c' by omega)
  have sr := shiftI (w := v) (show r ≤ v + c' by omega)
  have sz := shiftI (w := v) (show z ≤ v + c' by omega)
  have sa : |(af : ℝ) / N - a| ≤ ρ := by rw [abs_le]; constructor <;> linarith
  have sc : |(c' : ℝ) / N - c| ≤ ρ := by rw [abs_le]; constructor <;> linarith
  have s0 : ∀ x : ℝ, |x - x| ≤ ρ := fun x => by rw [sub_self, abs_zero]; exact hρ0
  -- point values
  have pt : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x - y| ≤ 2 * ρ →
      |lipExt N 2 hh x - H y| ≤ σ + 4 * ρ := by
    intro x y hx0 hx1 hy0 hy1 hxy
    have h1 := hclose x hx0 hx1
    have h2 := hprof.abs_sub_le hx0 hx1 hy0 hy1
    have h3 := abs_sub_le (lipExt N 2 hh x) (H x) (H y)
    linarith
  have hafN : (af : ℝ) / N ≤ 1 := hdiv1 (by omega)
  have pin : ∀ {x w : ℕ}, x ≤ w + c' → w + af + c' ≤ N →
      |((af : ℝ) / N + (x : ℝ) / N) - (a + min ((x : ℝ) / N) ((w : ℝ) / N + c))| ≤ 2 * ρ ∧
        0 ≤ (af : ℝ) / N + (x : ℝ) / N ∧ (af : ℝ) / N + (x : ℝ) / N ≤ 1 ∧
        0 ≤ a + min ((x : ℝ) / N) ((w : ℝ) / N + c) ∧
        a + min ((x : ℝ) / N) ((w : ℝ) / N + c) ≤ 1 := by
    intro x w hx hw
    have h1 := shiftI (w := w) hx
    refine ⟨?_, by positivity, ?_, ?_, ?_⟩
    · have := abs_add_le ((af : ℝ) / N - a) ((x : ℝ) / N - min ((x : ℝ) / N) ((w : ℝ) / N + c))
      have e : (af : ℝ) / N + (x : ℝ) / N - (a + min ((x : ℝ) / N) ((w : ℝ) / N + c)) =
          ((af : ℝ) / N - a) + ((x : ℝ) / N - min ((x : ℝ) / N) ((w : ℝ) / N + c)) := by ring
      rw [e]; linarith
    · rw [hadd]; exact hdiv1 (by omega)
    · have := le_min (hdiv0 x) (show (0 : ℝ) ≤ (w : ℝ) / N + c by positivity); linarith
    · have h2 : (w : ℝ) / N ≤ 1 - a - c := by
        have h3 : (w : ℝ) / N + (af : ℝ) / N + (c' : ℝ) / N ≤ 1 := by
          rw [hadd, hadd]; exact hdiv1 hw
        linarith
      have := min_le_right ((x : ℝ) / N) ((w : ℝ) / N + c); linarith
  have hu' : u + af + c' ≤ N := by omega
  have hv' : v + af + c' ≤ N := by omega
  obtain ⟨p1, p2, p3, p4, p5⟩ := pin (show p ≤ u + c' by omega) hu'
  obtain ⟨q1, q2, q3, q4, q5⟩ := pin (show q ≤ u + c' by omega) hu'
  obtain ⟨r1, r2, r3, r4, r5⟩ := pin (show r ≤ v + c' by omega) hv'
  obtain ⟨z1, z2, z3, z4, z5⟩ := pin (show z ≤ v + c' by omega) hv'
  have hoP1 : (oP : ℝ) / N ≤ 1 := hdiv1 (by omega)
  have hoQ1 : (oQ : ℝ) / N ≤ 1 := hdiv1 (by omega)
  have ha1 : a ≤ 1 := le_trans hafa hafN
  have hminO : ∀ x : ℝ, 0 ≤ x → 0 ≤ min x a ∧ min x a ≤ 1 := fun x hx =>
    ⟨le_min hx ha, (min_le_right _ _).trans ha1⟩
  have eP := pt (hdiv0 oP) hoP1 (hminO _ (hdiv0 oP)).1 (hminO _ (hdiv0 oP)).2 (by linarith)
  have eQ := pt (hdiv0 oQ) hoQ1 (hminO _ (hdiv0 oQ)).1 (hminO _ (hdiv0 oQ)).2 (by linarith)
  have e0 := pt (le_refl (0 : ℝ)) zero_le_one (le_refl 0) zero_le_one (by simp; positivity)
  have eA := pt (hdiv0 af) hafN ha ha1 (by linarith)
  have ep := pt p2 p3 p4 p5 p1
  have eq := pt q2 q3 q4 q5 q1
  have er := pt r2 r3 r4 r5 r1
  have ez := pt z2 z3 z4 z5 z1
  have hk : |s / 2 - γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hkC : |α / 2 - γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hkF : |β / 2 - γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hqp0 : 0 ≤ (q : ℝ) / N - (p : ℝ) / N + ((z : ℝ) / N - (r : ℝ) / N) := by
    linarith [hdivle hpq, hdivle hrz]
  have hqp1 : (q : ℝ) / N - (p : ℝ) / N + ((z : ℝ) / N - (r : ℝ) / N) ≤ 2 := by
    have h1 : (q : ℝ) / N ≤ (u : ℝ) / N + (c' : ℝ) / N := by rw [hadd]; exact hdivle hq
    have h2 : (z : ℝ) / N ≤ (v : ℝ) / N + (c' : ℝ) / N := by rw [hadd]; exact hdivle hz
    have h3 : (c' : ℝ) / N ≤ 1 := hdiv1 (by omega)
    linarith [hdivle hup, hdivle hvr]
  have hvu0 : 0 ≤ (v : ℝ) / N - (u : ℝ) / N := by linarith [hdivle huv]
  have hvu1 : (v : ℝ) / N - (u : ℝ) / N ≤ 1 := by
    have := hdiv1 (show v ≤ N by omega); linarith [hdiv0 u]
  have hcmp := contCost_ge_of_close' (lipExt N 2 hh) H (kO := s / 2 - γ)
    (kC₁ := αf / 2 - γ) (kC₂ := α / 2 - γ)
    (kF₁ := βf / 2 - γ) (kF₂ := β / 2 - γ) (κ := σ + 4 * ρ) (ρ := ρ) (μC := μC) (μF := μ)
    hk hkC hkF eP eQ e0 ep eq er ez eA sa sc sO sQ (s0 _) (s0 _) sp sq sr sz hμC
    (by linarith) hqp0 hqp1 hμ (by linarith) hvu0 hvu1
  linarith

/-- The transfer with slack: a continuum `ScalarGainA` scheme of `(H, F)` gives `FinGainA` on a
finite profile whose extensions are within `σ`, for `σ` small. -/
theorem finGainA_of_close {s d γ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    {a c α β e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c < 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (he : 0 < e)
    (hcoarse : ∀ t, 0 ≤ t → t ≤ c → α * t ≤ F t)
    (hcert : ∀ t, 0 ≤ t → t ≤ 1 - a - c → β * t ≤ F (c + t) - F c)
    (hcost : ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ contCost H (s / 2 - γ) (α / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z)
    (ψ : ℝ → ℝ) (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y)
    {N : ℕ} (hN : 0 < N) {hh ff : ℕ → ℝ} {ε : ℝ}
    (hP : FiniteOriginalProfiles s d ε (ε * N) N hh ff)
    {σ rr : ℝ} (hrr : 0 < rr) (hrσ : rr ≤ σ) (hNσ : 1 / (N : ℝ) ≤ σ) (hεσ : ε ≤ σ)
    (hclose : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lipExt N 2 hh x - H x| ≤ σ ∧ |lipExt N 1 ff x - F x| ≤ σ)
    (hσ1 : σ ≤ e / 130) (hσ2 : σ ≤ (1 - a - c) / 4) (hσ3 : σ ≤ α / 4) (hσ4 : σ ≤ β / 4)
    (hσ6 : σ ≤ min (min (min (e / 2) (s / 2)) (α / 2)) (min (β / 2) ((1 - a - c) / 2)) / 2)
    (hσ5 : 5 * σ ≤ ψ (min (min (min (e / 2) (s / 2)) (α / 2)) (min (β / 2) ((1 - a - c) / 2)) / 2)) :
    FinGainA s d γ rr ψ N hh ff := by
  have hσ0 : 0 < σ := lt_of_lt_of_le hrr hrσ
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε0 : 0 ≤ ε := eps_nonneg hP hN
  have hT : 0 < 1 - a - c := by linarith
  -- grid indices
  obtain ⟨af, haf_def⟩ : ∃ af : ℕ, af = ⌈a * N⌉₊ := ⟨_, rfl⟩
  obtain ⟨cf, hcf_def⟩ : ∃ cf : ℕ, cf = ⌈c * N⌉₊ := ⟨_, rfl⟩
  have haf1 : a * N ≤ af := by rw [haf_def]; exact Nat.le_ceil _
  have haf2 : (af : ℝ) < a * N + 1 := by rw [haf_def]; exact Nat.ceil_lt_add_one (by positivity)
  have hcf1 : c * N ≤ cf := by rw [hcf_def]; exact Nat.le_ceil _
  have hcf2 : (cf : ℝ) < c * N + 1 := by rw [hcf_def]; exact Nat.ceil_lt_add_one (by positivity)
  have hTN : 4 ≤ (1 - a - c) * N := by
    have h1 : 4 * (1 / (N : ℝ)) ≤ 1 - a - c := by linarith
    have h2 : 4 * (1 / (N : ℝ)) * N ≤ (1 - a - c) * N := mul_le_mul_of_nonneg_right h1 hNR.le
    have e1 : 4 * (1 / (N : ℝ)) * N = 4 := by field_simp
    linarith
  have hmacro : (af : ℝ) + cf + (1 - a - c) / 2 * N ≤ N := by
    have e1 : a * N + c * N + (1 - a - c) * N = N := by ring
    have e2 : (1 - a - c) / 2 * N = (1 - a - c) * N / 2 := by ring
    linarith
  have hafcf : af + cf ≤ N := by
    have hpos : (0 : ℝ) ≤ (1 - a - c) / 2 * N := by positivity
    have : (af : ℝ) + cf ≤ N := by linarith
    exact_mod_cast this
  have hcfN : cf ≤ N := by omega
  -- grid closeness of the pencil
  have gridF : ∀ t : ℕ, t ≤ N → |ff t / N - F ((t : ℝ) / N)| ≤ 2 * σ := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ (t : ℝ) / N := by positivity
    have ht1 : (t : ℝ) / N ≤ 1 := by rw [div_le_one hNR]; exact_mod_cast ht
    have h1 := fExt_grid_lower hP hN ht
    have h2 := fExt_grid_upper (n := N) (f := ff) ht
    have h3 := (hclose _ ht0 ht1).2
    rw [abs_le] at h3 ⊢
    constructor <;> linarith
  have hcfc : c ≤ (cf : ℝ) / N := by rw [le_div_iff₀ hNR]; exact hcf1
  have hcfc' : (cf : ℝ) / N - c ≤ 1 / N := by
    have : (cf : ℝ) / N ≤ (c * N + 1) / N := div_le_div_of_nonneg_right hcf2.le hNR.le
    have e1 : (c * N + 1) / N = c + 1 / N := by field_simp
    linarith
  have hafa : a ≤ (af : ℝ) / N := by rw [le_div_iff₀ hNR]; exact haf1
  have hafa' : (af : ℝ) / N - a ≤ 1 / N := by
    have : (af : ℝ) / N ≤ (a * N + 1) / N := div_le_div_of_nonneg_right haf2.le hNR.le
    have e1 : (a * N + 1) / N = a + 1 / N := by field_simp
    linarith
  -- grid exponents
  obtain ⟨iα, hiα_def⟩ : ∃ i : ℕ, i = ⌊α / rr⌋₊ := ⟨_, rfl⟩
  obtain ⟨jβ, hjβ_def⟩ : ∃ j : ℕ, j = ⌊β / rr⌋₊ := ⟨_, rfl⟩
  have hiα1 : (iα : ℝ) * rr ≤ α := by
    have := Nat.floor_le (show 0 ≤ α / rr by positivity)
    rw [← hiα_def] at this; rw [← le_div_iff₀ hrr]; exact this
  have hiα2 : α - rr < (iα : ℝ) * rr := by
    have := Nat.lt_floor_add_one (α / rr)
    rw [← hiα_def, div_lt_iff₀ hrr] at this; linarith
  have hjβ1 : (jβ : ℝ) * rr ≤ β := by
    have := Nat.floor_le (show 0 ≤ β / rr by positivity)
    rw [← hjβ_def] at this; rw [← le_div_iff₀ hrr]; exact this
  have hjβ2 : β - rr < (jβ : ℝ) * rr := by
    have := Nat.lt_floor_add_one (β / rr)
    rw [← hjβ_def, div_lt_iff₀ hrr] at this; linarith
  -- the reported gain on the menu
  obtain ⟨gs, hgs_def⟩ : ∃ g : ℝ,
      g = min (min (min (e / 2) (s / 2)) (α / 2)) (min (β / 2) ((1 - a - c) / 2)) := ⟨_, rfl⟩
  rw [← hgs_def] at hσ5 hσ6
  have hgs1 : gs ≤ e / 2 := by
    rw [hgs_def]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hgs1' : gs ≤ s / 2 := by
    rw [hgs_def]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hgs2 : gs ≤ α / 2 := by rw [hgs_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hgs3 : gs ≤ β / 2 := by rw [hgs_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hgs4 : gs ≤ (1 - a - c) / 2 := by
    rw [hgs_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨kg, hkg_def⟩ : ∃ k : ℕ, k = ⌊gs / rr⌋₊ := ⟨_, rfl⟩
  have hgs0 : 0 < gs := by linarith
  have hkg1 : (kg : ℝ) * rr ≤ gs := by
    have := Nat.floor_le (show 0 ≤ gs / rr by positivity)
    rw [← hkg_def] at this; rw [← le_div_iff₀ hrr]; exact this
  have hkg2 : gs - rr < (kg : ℝ) * rr := by
    have := Nat.lt_floor_add_one (gs / rr)
    rw [← hkg_def, div_lt_iff₀ hrr] at this; linarith
  have hkg3 : gs / 2 ≤ (kg : ℝ) * rr := by linarith
  have hψk : 5 * σ ≤ ψ ((kg : ℝ) * rr) :=
    hσ5.trans (hψmono _ _ (by positivity) hkg3)
  have hmacro' : (af : ℝ) + cf + ((kg : ℝ) * rr) * N ≤ N := by
    have : ((kg : ℝ) * rr) * N ≤ (1 - a - c) / 2 * N :=
      mul_le_mul_of_nonneg_right (by linarith) hNR.le
    linarith
  refine ⟨af, cf, iα, jβ, kg, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, hmacro', ?_, ?_, ?_⟩
  · -- coarse certificate with slack
    intro t ht
    have htN : t ≤ N := ht.trans hcfN
    have ht0 : (0 : ℝ) ≤ (t : ℝ) / N := by positivity
    have hF : α * ((t : ℝ) / N) - 1 / N ≤ F ((t : ℝ) / N) := by
      rcases le_total ((t : ℝ) / N) c with h1 | h1
      · have := hcoarse _ ht0 h1
        have : (0 : ℝ) ≤ 1 / N := by positivity
        linarith
      · have h2 := hprof.f_mono c ((t : ℝ) / N) hc h1 (by
          rw [div_le_one hNR]; exact_mod_cast htN)
        have h3 := hcoarse c hc le_rfl
        have h4 : (t : ℝ) / N ≤ (cf : ℝ) / N := div_le_div_of_nonneg_right
          (Nat.cast_le.mpr ht) hNR.le
        have h5 : α * ((t : ℝ) / N - c) ≤ 1 * (1 / N) := by
          apply mul_le_mul hα1 (by linarith) (by linarith) zero_le_one
        linarith
    have g1 := gridF t htN
    rw [abs_le] at g1
    have h6 : (iα : ℝ) * rr * t ≤ α * t := mul_le_mul_of_nonneg_right hiα1 (Nat.cast_nonneg t)
    have h8 : ff t / N * N = ff t := by field_simp
    have h9 : (1 / (N : ℝ)) * N = 1 := by field_simp
    have h10 : (α * ((t : ℝ) / N) - 1 / N - 2 * σ) * N ≤ ff t / N * N :=
      mul_le_mul_of_nonneg_right (by linarith) hNR.le
    have e10 : (α * ((t : ℝ) / N) - 1 / N - 2 * σ) * N = α * t - 1 - 2 * (σ * N) := by
      field_simp
    have h11 : 5 * σ * N ≤ ψ ((kg : ℝ) * rr) * N :=
      mul_le_mul_of_nonneg_right hψk hNR.le
    have e11 : 5 * σ * N = 5 * (σ * N) := by ring
    have h12 : 1 ≤ σ * N := by
      have := mul_le_mul_of_nonneg_right hNσ hNR.le
      rw [h9] at this; exact this
    linarith
  · -- fine certificate with slack
    intro t ht
    have hct : cf + t ≤ N := by omega
    have hx0 : 0 ≤ ((cf + t : ℕ) : ℝ) / N - c := by
      have : (cf : ℝ) / N ≤ ((cf + t : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right cf t)) hNR.le
      linarith
    have hx1 : ((cf + t : ℕ) : ℝ) / N - c ≤ 1 - a - c := by
      have h1 : ((cf + t : ℕ) : ℝ) + af ≤ N := by exact_mod_cast (show cf + t + af ≤ N by omega)
      have h2 : ((cf + t : ℕ) : ℝ) / N + (af : ℝ) / N ≤ 1 := by
        rw [← add_div, div_le_one hNR]; exact h1
      linarith
    have hc1 := hcert _ hx0 hx1
    rw [add_sub_cancel] at hc1
    have hlip := hprof.f_lip c ((cf : ℝ) / N) hc hcfc (by
      rw [div_le_one hNR]; exact_mod_cast hcfN)
    have hxt : (t : ℝ) / N ≤ ((cf + t : ℕ) : ℝ) / N - c := by
      push_cast; rw [add_div]; linarith
    have hβx : β * ((t : ℝ) / N) ≤ β * (((cf + t : ℕ) : ℝ) / N - c) :=
      mul_le_mul_of_nonneg_left hxt hβ.le
    have g1 := gridF (cf + t) hct
    have g2 := gridF cf hcfN
    rw [abs_le] at g1 g2
    have h6 : (jβ : ℝ) * rr * t ≤ β * t := mul_le_mul_of_nonneg_right hjβ1 (Nat.cast_nonneg t)
    have key : β * ((t : ℝ) / N) - 1 / N - 4 * σ ≤ ff (cf + t) / N - ff cf / N := by linarith
    have h7 : (β * ((t : ℝ) / N) - 1 / N - 4 * σ) * N ≤ (ff (cf + t) / N - ff cf / N) * N :=
      mul_le_mul_of_nonneg_right key hNR.le
    have e1 : (β * ((t : ℝ) / N) - 1 / N - 4 * σ) * N = β * t - 1 - 4 * (σ * N) := by
      field_simp
    have e2 : (ff (cf + t) / N - ff cf / N) * N = ff (cf + t) - ff cf := by field_simp
    have h11 : 5 * σ * N ≤ ψ ((kg : ℝ) * rr) * N :=
      mul_le_mul_of_nonneg_right hψk hNR.le
    have e11 : 5 * σ * N = 5 * (σ * N) := by ring
    have h12 : 1 ≤ σ * N := by
      have := mul_le_mul_of_nonneg_right hNσ hNR.le
      have e3 : (1 / (N : ℝ)) * N = 1 := by field_simp
      rw [e3] at this; exact this
    linarith
  · -- the gain at every finite cut
    intro oP oQ u v p q r z hcut
    obtain ⟨hPQ, hQa, huv, hv, hup, hpq, hq, hvr, hrz, hz⟩ := hcut
    have hle : oP ≤ N ∧ oQ ≤ N ∧ af + p ≤ N ∧ af + q ≤ N ∧ af + r ≤ N ∧ af + z ≤ N ∧
        af ≤ N := ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hscale := finCost_eq_scaled hN hh (lipExt N 2 hh)
      (fun j hj => hExt_grid hP hN hj) (s / 2 - γ) ((iα : ℝ) * rr / 2 - γ)
      ((jβ : ℝ) * rr / 2 - γ) (u := u) (v := v) (c := cf) hle
    rw [hscale]
    have hcl := cut_gain_of_closeA (θ := θ) hs0 hs1 hγ0 hγ1 hprof ha hc hα hα1 hβ hβ1 hcost hN
      (hh := hh) (σ := σ) (ρ := 2 * σ) (μ := rr / 2) (μC := rr / 2) (αf := (iα : ℝ) * rr)
      (βf := (jβ : ℝ) * rr) (fun x hx0 hx1 => (hclose x hx0 hx1).1) hafa (by linarith)
      hcfc (by linarith) (by positivity) (by linarith) (by positivity) (by linarith)
      ⟨hPQ, hQa, huv, hv, hup, hpq, hq, hvr, hrz, hz⟩
    have hfin : (d + s) / 2 - γ + (kg : ℝ) * rr ≤
        contCost (lipExt N 2 hh) (s / 2 - γ) ((iα : ℝ) * rr / 2 - γ) ((jβ : ℝ) * rr / 2 - γ)
          ((af : ℝ) / N) ((cf : ℝ) / N) ((oP : ℝ) / N) ((oQ : ℝ) / N) ((u : ℝ) / N)
          ((v : ℝ) / N) ((p : ℝ) / N) ((q : ℝ) / N) ((r : ℝ) / N) ((z : ℝ) / N) := by
      linarith
    rw [mul_comm ((d + s) / 2 - γ + (kg : ℝ) * rr)]
    exact mul_le_mul_of_nonneg_left hfin hNR.le

/-- The uniform finite gain with slack, from the pointwise continuum gain with independent coarse
exponents. -/
theorem uniform_fin_gainA {s d γ θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hd0 : 0 ≤ d)
    (hd2 : d ≤ 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ψ : ℝ → ℝ)
    (hψ : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y)
    (hqual : ∀ H F : ℝ → ℝ, ContProfile s d θ H F → ScalarGainA H F s d γ) :
    ∃ e : ℝ, 0 < e ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (h f : ℕ → ℝ) (ε : ℝ), n₀ ≤ n → ε ≤ e →
      FiniteOriginalProfiles s d ε (ε * n) n h f → (∃ k ≤ n, d * k + θ * n ≤ h k) →
      FinGainA s d γ e ψ n h f := by
  by_contra hcon
  have key : ∀ m : ℕ, ∃ (n : ℕ) (h f : ℕ → ℝ) (ε : ℝ), m + 1 ≤ n ∧
      ε ≤ 1 / ((m : ℝ) + 1) ∧ FiniteOriginalProfiles s d ε (ε * n) n h f ∧
      (∃ k ≤ n, d * k + θ * n ≤ h k) ∧
      ¬ FinGainA s d γ (1 / ((m : ℝ) + 1)) ψ n h f := by
    intro m
    by_contra hm
    apply hcon
    refine ⟨1 / ((m : ℝ) + 1), by positivity, m + 1, ?_⟩
    intro n h f ε hn hε hP hexc
    by_contra hfg
    exact hm ⟨n, h, f, ε, hn, hε, hP, hexc, hfg⟩
  choose n h f ε hn hε hP hexc hnot using key
  obtain ⟨H, F, φ, hφ, hprof, hconv⟩ :=
    exists_limit_profile hd0 hd2 hs0.le hs1 n h f ε hn hε hP hexc
  obtain ⟨a, c, α, β, e, ha, hc, hac, hα, hα1, hβ, hβ1, he, hcoarse, hcert, hcost⟩ :=
    hqual H F hprof
  have hT : 0 < 1 - a - c := by linarith
  obtain ⟨gs, hgs_def⟩ : ∃ g : ℝ,
      g = min (min (min (e / 2) (s / 2)) (α / 2)) (min (β / 2) ((1 - a - c) / 2)) := ⟨_, rfl⟩
  have hgs0 : 0 < gs := by
    rw [hgs_def]
    exact lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
      (lt_min (by positivity) (by linarith))
  have hψpos := hψ (gs / 2) (by positivity)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (min (min (e / 130) ((1 - a - c) / 4)) (min (α / 4) (β / 4)))
      (min (gs / 2) (ψ (gs / 2) / 5)) := ⟨_, rfl⟩
  have hσ : 0 < σ := by
    rw [hσdef]
    exact lt_min (lt_min (lt_min (by positivity) (by linarith)) (lt_min (by positivity)
      (by positivity))) (lt_min (by positivity) (by positivity))
  have hσ1 : σ ≤ e / 130 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ2 : σ ≤ (1 - a - c) / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ3 : σ ≤ α / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ4 : σ ≤ β / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσ6 : σ ≤ gs / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hσ5 : 5 * σ ≤ ψ (gs / 2) := by
    have : σ ≤ ψ (gs / 2) / 5 := by
      rw [hσdef]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  rw [hgs_def] at hσ5 hσ6
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hσ
  obtain ⟨m, hmconv, hmM⟩ := ((hconv σ hσ).and (eventually_ge_atTop M)).exists
  have hMφ : M ≤ φ m := hmM.trans (hφ.id_le m)
  have hsmall : 1 / ((φ m : ℝ) + 1) ≤ σ := by
    have h1 : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ hMφ
    linarith
  have hnpos : 0 < n (φ m) := lt_of_lt_of_le (Nat.succ_pos _) (hn (φ m))
  have hNσ : 1 / (n (φ m) : ℝ) ≤ σ := by
    have h1 : 1 / (n (φ m) : ℝ) ≤ 1 / ((φ m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hn (φ m)
    linarith
  have hεσ : ε (φ m) ≤ σ := (hε (φ m)).trans hsmall
  exact hnot (φ m) (finGainA_of_close hs0.le hs1 hγ0 hγ1 hprof ha hc hac hα hα1 hβ hβ1 he
    hcoarse hcert hcost ψ hψmono hnpos (hP (φ m)) (by positivity) hsmall hNσ hεσ hmconv
    hσ1 hσ2 hσ3 hσ4 hσ6 hσ5)

/-- The soft branch as a pointwise finite transfer (`Scalar.Generic`). -/
theorem pointwiseTransfer_of_scalarGainA {s d γ θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ψ : ℝ → ℝ)
    (hψ : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F) (hgain : ScalarGainA H F s d γ) :
    PointwiseTransfer s d (fun r N hh ff => FinGainA s d γ r ψ N hh ff) H F := by
  obtain ⟨a, c, α, β, e, ha, hc, hac, hα, hα1, hβ, hβ1, he, hcoarse, hcert, hcost⟩ := hgain
  obtain ⟨gs, hgs_def⟩ : ∃ g : ℝ,
      g = min (min (min (e / 2) (s / 2)) (α / 2)) (min (β / 2) ((1 - a - c) / 2)) := ⟨_, rfl⟩
  have hgs0 : 0 < gs := by
    rw [hgs_def]
    exact lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
      (lt_min (by positivity) (by linarith))
  have hψpos := hψ (gs / 2) (by positivity)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (min (min (e / 130) ((1 - a - c) / 4)) (min (α / 4) (β / 4)))
      (min (gs / 2) (ψ (gs / 2) / 5)) := ⟨_, rfl⟩
  have hσ : 0 < σ := by
    rw [hσdef]
    exact lt_min (lt_min (lt_min (by positivity) (by linarith)) (lt_min (by positivity)
      (by positivity))) (lt_min (by positivity) (by positivity))
  have hσ1 : σ ≤ e / 130 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ2 : σ ≤ (1 - a - c) / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ3 : σ ≤ α / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ4 : σ ≤ β / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσ6 : σ ≤ gs / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hσ5 : 5 * σ ≤ ψ (gs / 2) := by
    have : σ ≤ ψ (gs / 2) / 5 := by
      rw [hσdef]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  rw [hgs_def] at hσ5 hσ6
  refine ⟨σ, hσ, ?_⟩
  intro r hr hrσ N hh ff ε hN hP hNσ hεσ hclose
  exact finGainA_of_close hs0.le hs1 hγ0 hγ1 hprof ha hc hac hα hα1 hβ hβ1 he
    hcoarse hcert hcost ψ hψmono hN hP hr hrσ hNσ hεσ hclose hσ1 hσ2 hσ3 hσ4 hσ6 hσ5

/-- `uniform_fin_gainA` again, through the generic compactness theorem. -/
theorem uniform_fin_gainA' {s d γ θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hd0 : 0 ≤ d)
    (hd2 : d ≤ 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ψ : ℝ → ℝ)
    (hψ : ∀ x : ℝ, 0 < x → 0 < ψ x) (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y)
    (hqual : ∀ H F : ℝ → ℝ, ContProfile s d θ H F → ScalarGainA H F s d γ) :
    ∃ e : ℝ, 0 < e ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (h f : ℕ → ℝ) (ε : ℝ), n₀ ≤ n → ε ≤ e →
      FiniteOriginalProfiles s d ε (ε * n) n h f → (∃ k ≤ n, d * k + θ * n ≤ h k) →
      FinGainA s d γ e ψ n h f :=
  uniform_of_transfer hs0.le hs1 hd0 hd2 (fun r N hh ff => FinGainA s d γ r ψ N hh ff)
    (fun H F hprof => pointwiseTransfer_of_scalarGainA hs0 hs1 hγ0 hγ1 ψ hψ hψmono hprof
      (hqual H F hprof))

end Submission.Obl.br3_ren_wang.Narrow.Scalar
