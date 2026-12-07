-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/TransferS.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/TransferS.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.FinShapes
import Submission.Obl.br3_ren_wang.Narrow.Scalar.UniformA

/-!
# Transfer of the shapes S1 and S2 to nearby finite profiles

Own code of session x0827 (o209). This is the S1/S2 analogue of `finGainA_of_close`. A continuum
S1 (resp. S2) scheme of an exact profile gives a finite S1 (resp. S2) gain on every finite
original profile whose extensions are close. The finite gain lives on the menu `r ℕ`, with
certificate slack `ψ(g) n`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Obl.br3_ren_wang.Narrow (FiniteOriginalProfiles)

/-- One finite cut of shape S1: its rescaled cost is close to the continuum S1 cost at the clamped
cut. -/
theorem cut_s1_of_close {s d γ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    {a c α β e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1)
    (hcost : ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ s1Cost H s γ α β a c oP oQ u v p q r z)
    {N : ℕ} (hN : 0 < N) {hh : ℕ → ℝ} {σ ρ μ αf βf : ℝ}
    (hclose : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |lipExt N 2 hh x - H x| ≤ σ)
    {af c' : ℕ} (hafa : a ≤ (af : ℝ) / N) (hafρ : (af : ℝ) / N - a ≤ ρ)
    (hcc : c ≤ (c' : ℝ) / N) (hcρ : (c' : ℝ) / N - c ≤ ρ)
    (hαf0 : 0 < αf) (hαf1 : αf ≤ 1) (hβf0 : 0 < βf) (hβf1 : βf ≤ 1)
    (dα : |α - αf| ≤ μ) (dβ : |β - βf| ≤ μ)
    {oP oQ u v p q r z : ℕ} (hcut : FinCutsIn N af c' oP oQ u v p q r z) :
    (d + s) / 2 - γ + e - (14 * (σ + 4 * ρ) + 26 * ρ + 3 * μ) ≤
      s1Cost (lipExt N 2 hh) s γ αf βf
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
  -- the two extra points a + u and a + v
  have hau : ∀ {w : ℕ}, w + af + c' ≤ N →
      |lipExt N 2 hh ((af : ℝ) / N + (w : ℝ) / N) - H (a + (w : ℝ) / N)| ≤ σ + 4 * ρ := by
    intro w hw
    have h0 : 0 ≤ (af : ℝ) / N + (w : ℝ) / N := by positivity
    have h1 : (af : ℝ) / N + (w : ℝ) / N ≤ 1 := by rw [hadd]; exact hdiv1 (by omega)
    have h2 : 0 ≤ a + (w : ℝ) / N := by positivity
    have h3 : a + (w : ℝ) / N ≤ 1 := by
      have h4 : (w : ℝ) / N + (af : ℝ) / N + (c' : ℝ) / N ≤ 1 := by
        rw [hadd, hadd]; exact hdiv1 hw
      have h5 : (0 : ℝ) ≤ (c' : ℝ) / N := hdiv0 c'
      linarith
    apply pt h0 h1 h2 h3
    have : (af : ℝ) / N + (w : ℝ) / N - (a + (w : ℝ) / N) = (af : ℝ) / N - a := by ring
    rw [this]; linarith
  have eU := hau hu'
  have eV := hau hv'
  have dα' : |α - αf| ≤ μ := dα
  have hcmp := s1Cost_ge_of_close (lipExt N 2 hh) H (s := s) (γ := γ) (α₁ := αf) (α₂ := α)
    (β₁ := βf) (β₂ := β) (κ := σ + 4 * ρ) (ρ := ρ) (μ := μ) hs0 hs1 hγ0 hγ1 hαf0 hαf1 hα hα1
    hβf0 hβf1 hβ hβ1 dα dβ eP eQ e0 eU eV ep eq er ez eA sa sc sO sQ (s0 _) (s0 _) sp sq sr sz
    (by linarith [hdivle hpq]) (by
      have h1 : (q : ℝ) / N ≤ (u : ℝ) / N + (c' : ℝ) / N := by rw [hadd]; exact hdivle hq
      have h3 : (c' : ℝ) / N ≤ 1 := hdiv1 (by omega)
      linarith [hdivle hup])
    (by
      have := min_le_min (hdivle hpq) (le_refl ((u : ℝ) / N + c)); linarith)
    (by
      have h1 := min_le_right ((q : ℝ) / N) ((u : ℝ) / N + c)
      have h2 := le_min (hdivle hup) (show (u : ℝ) / N ≤ (u : ℝ) / N + c by linarith)
      have hc1 : c ≤ 1 := by
        have := hvtop; have := hdiv0 v; linarith
      linarith)
    (by linarith [hdivle hrz]) (by
      have h1 : (z : ℝ) / N ≤ (v : ℝ) / N + (c' : ℝ) / N := by rw [hadd]; exact hdivle hz
      have h3 : (c' : ℝ) / N ≤ 1 := hdiv1 (by omega)
      linarith [hdivle hvr])
    (by
      have := min_le_min (hdivle hrz) (le_refl ((v : ℝ) / N + c)); linarith)
    (by
      have h1 := min_le_right ((z : ℝ) / N) ((v : ℝ) / N + c)
      have h2 := le_min (hdivle hvr) (show (v : ℝ) / N ≤ (v : ℝ) / N + c by linarith)
      have hc1 : c ≤ 1 := by
        have := hvtop; have := hdiv0 v; linarith
      linarith)
    (by linarith [hdivle huv])
    (by have := hdiv1 (show v ≤ N by omega); linarith [hdiv0 u])
  linarith

/-- The finite S1 gain on the menu `e ℕ`, with certificate slack `ψ(g) n` and the coarse length
at least `g n`. -/
def FinS1 (s d γ e : ℝ) (ψ : ℝ → ℝ) (n : ℕ) (h f : ℕ → ℝ) : Prop :=
  ∃ (a c i j k : ℕ), e ≤ k * e ∧ k * e ≤ s ∧ k * e ≤ i * e ∧ i * e ≤ 1 ∧ k * e ≤ j * e ∧
    j * e ≤ 1 ∧ (k * e) * n ≤ c ∧ (a : ℝ) + c + (k * e) * n ≤ n ∧
    (∀ t : ℕ, t ≤ c → (i * e) * t ≤ f t + ψ (k * e) * n) ∧
    (∀ t : ℕ, a + c + t ≤ n → (j * e) * t ≤ f (c + t) - f c + ψ (k * e) * n) ∧
    ∀ oP oQ u v p q r z : ℕ, FinCutsIn n a c oP oQ u v p q r z →
      ((d + s) / 2 - γ + k * e) * n ≤
        finS1Cost n h s γ (i * e) (j * e) a c oP oQ u v p q r z

/-- The S1 transfer: a continuum S1 scheme of `(H, F)` gives `FinS1` on a finite profile whose
extensions are within `σ`, for `σ` small. -/
theorem finS1_of_close {s d γ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    {a c α β e : ℝ} (ha : 0 ≤ a) (hcpos : 0 < c) (hac : a + c < 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (he : 0 < e)
    (hcoarse : ∀ t, 0 ≤ t → t ≤ c → α * t ≤ F t)
    (hcert : ∀ t, 0 ≤ t → t ≤ 1 - a - c → β * t ≤ F (c + t) - F c)
    (hcost : ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ s1Cost H s γ α β a c oP oQ u v p q r z)
    (ψ : ℝ → ℝ) (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y)
    {N : ℕ} (hN : 0 < N) {hh ff : ℕ → ℝ} {ε : ℝ}
    (hP : FiniteOriginalProfiles s d ε (ε * N) N hh ff)
    {σ rr : ℝ} (hrr : 0 < rr) (hrσ : rr ≤ σ) (hNσ : 1 / (N : ℝ) ≤ σ) (hεσ : ε ≤ σ)
    (hclose : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lipExt N 2 hh x - H x| ≤ σ ∧ |lipExt N 1 ff x - F x| ≤ σ)
    (hσ1 : σ ≤ e / 362) (hσ2 : σ ≤ (1 - a - c) / 4) (hσ3 : σ ≤ α / 4) (hσ4 : σ ≤ β / 4)
    (hσ6 : σ ≤ min (min (min (e / 2) (s / 2)) (min (α / 2) (c / 2)))
      (min (β / 2) ((1 - a - c) / 2)) / 2)
    (hσ5 : 5 * σ ≤ ψ (min (min (min (e / 2) (s / 2)) (min (α / 2) (c / 2)))
      (min (β / 2) ((1 - a - c) / 2)) / 2)) :
    FinS1 s d γ rr ψ N hh ff := by
  have hσ0 : 0 < σ := lt_of_lt_of_le hrr hrσ
  have hc : 0 ≤ c := hcpos.le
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
  obtain ⟨gs, hgs_def⟩ : ∃ g : ℝ, g = min (min (min (e / 2) (s / 2)) (min (α / 2) (c / 2)))
      (min (β / 2) ((1 - a - c) / 2)) := ⟨_, rfl⟩
  rw [← hgs_def] at hσ5 hσ6
  have hgs1 : gs ≤ e / 2 := by
    rw [hgs_def]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hgs1' : gs ≤ s / 2 := by
    rw [hgs_def]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hgs2 : gs ≤ α / 2 := by
    rw [hgs_def]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgs2' : gs ≤ c / 2 := by
    rw [hgs_def]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
  have hcfg : ((kg : ℝ) * rr) * N ≤ cf := by
    have : ((kg : ℝ) * rr) * N ≤ c * N := mul_le_mul_of_nonneg_right (by linarith) hNR.le
    linarith
  refine ⟨af, cf, iα, jβ, kg, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, hcfg, hmacro', ?_, ?_, ?_⟩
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
    have hscale := finS1Cost_eq_scaled hN hh (lipExt N 2 hh)
      (fun j hj => hExt_grid hP hN hj) s γ ((iα : ℝ) * rr) ((jβ : ℝ) * rr) hcut
    rw [hscale]
    have hcl := cut_s1_of_close (θ := θ) hs0 hs1 hγ0 hγ1 hprof ha hc hα hα1 hβ hβ1 hcost hN
      (hh := hh) (σ := σ) (ρ := 2 * σ) (μ := rr) (αf := (iα : ℝ) * rr)
      (βf := (jβ : ℝ) * rr) (fun x hx0 hx1 => (hclose x hx0 hx1).1) hafa (by linarith)
      hcfc (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) hcut
    have hfin : (d + s) / 2 - γ + (kg : ℝ) * rr ≤
        s1Cost (lipExt N 2 hh) s γ ((iα : ℝ) * rr) ((jβ : ℝ) * rr)
          ((af : ℝ) / N) ((cf : ℝ) / N) ((oP : ℝ) / N) ((oQ : ℝ) / N) ((u : ℝ) / N)
          ((v : ℝ) / N) ((p : ℝ) / N) ((q : ℝ) / N) ((r : ℝ) / N) ((z : ℝ) / N) := by
      linarith
    rw [mul_comm ((d + s) / 2 - γ + (kg : ℝ) * rr)]
    exact mul_le_mul_of_nonneg_left hfin hNR.le

/-- One finite cut of shape S2. -/
theorem cut_s2_of_close {s d γ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    {a₁ a₂ α e : ℝ} (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcost : ∀ oP oQ p q u v : ℝ, Cuts2In a₁ a₂ oP oQ p q u v →
      (d + s) / 2 - γ + e ≤ s2Cost H s γ α a₁ a₂ oP oQ p q u v)
    {N : ℕ} (hN : 0 < N) {hh : ℕ → ℝ} {σ μ αf : ℝ}
    (hclose : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |lipExt N 2 hh x - H x| ≤ σ)
    (hNσ : 1 / (N : ℝ) ≤ σ)
    {a₁f a₂f : ℕ} (h1a : a₁ ≤ (a₁f : ℝ) / N) (h1b : (a₁f : ℝ) / N - a₁ ≤ 1 / N)
    (h2a : a₂ ≤ (a₂f : ℝ) / N) (h2b : (a₂f : ℝ) / N - a₂ ≤ 1 / N) (ha₂f : a₂f ≤ N)
    (hαf0 : 0 < αf) (hαf1 : αf ≤ 1) (dα : |α - αf| ≤ μ)
    {oP oQ p q u v : ℕ} (hcut : FinCuts2In N a₁f a₂f oP oQ p q u v) :
    (d + s) / 2 - γ + e - (10 * (σ + 2 * (1 / (N : ℝ))) + 14 * (1 / (N : ℝ)) + μ) ≤
      s2Cost (lipExt N 2 hh) s γ αf ((a₁f : ℝ) / N) ((a₂f : ℝ) / N) ((oP : ℝ) / N)
        ((oQ : ℝ) / N) ((p : ℝ) / N) ((q : ℝ) / N) ((u : ℝ) / N) ((v : ℝ) / N) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcut
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdivle : ∀ {x y : ℕ}, x ≤ y → (x : ℝ) / N ≤ (y : ℝ) / N := fun hxy =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) hNR.le
  have hdiv0 : ∀ x : ℕ, (0 : ℝ) ≤ (x : ℝ) / N := fun x => by positivity
  have hdiv1 : ∀ {x : ℕ}, x ≤ N → (x : ℝ) / N ≤ 1 := fun hx => by
    rw [div_le_one hNR]; exact_mod_cast hx
  set ρ := 1 / (N : ℝ) with hρ_def
  have hρ0 : 0 ≤ ρ := by positivity
  -- clamped continuum cuts
  have hpa : a₁ ≤ (p : ℝ) / N := h1a.trans (hdivle h3)
  have hua : a₂ ≤ (u : ℝ) / N := h2a.trans (hdivle h6)
  have hcutc : Cuts2In a₁ a₂ (min ((oP : ℝ) / N) a₁) (min ((oQ : ℝ) / N) a₁)
      (min ((p : ℝ) / N) a₂) (min ((q : ℝ) / N) a₂) ((u : ℝ) / N) ((v : ℝ) / N) :=
    ⟨le_min (hdiv0 _) ha₁, min_le_min (hdivle h1) le_rfl, min_le_right _ _,
      le_min hpa ha₁₂.le, min_le_min (hdivle h4) le_rfl, min_le_right _ _, hua,
      hdivle h7, hdiv1 h8⟩
  have hgain := hcost _ _ _ _ _ _ hcutc
  -- shifts
  have shift : ∀ {x : ℕ} {b : ℝ} {bf : ℕ}, x ≤ bf → (bf : ℝ) / N - b ≤ ρ →
      |(x : ℝ) / N - min ((x : ℝ) / N) b| ≤ ρ := by
    intro x b bf hx hb
    have hxb : (x : ℝ) / N ≤ (bf : ℝ) / N := hdivle hx
    rw [abs_le]; constructor
    · have := min_le_left ((x : ℝ) / N) b; linarith
    · rcases le_total ((x : ℝ) / N) b with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  have sO' : |(oP : ℝ) / N - min ((oP : ℝ) / N) a₁| ≤ ρ := shift (h1.trans h2) h1b
  have sQ : |(oQ : ℝ) / N - min ((oQ : ℝ) / N) a₁| ≤ ρ := shift h2 h1b
  have sp : |(p : ℝ) / N - min ((p : ℝ) / N) a₂| ≤ ρ := shift (h4.trans h5) h2b
  have sq : |(q : ℝ) / N - min ((q : ℝ) / N) a₂| ≤ ρ := shift h5 h2b
  have s1 : |(a₁f : ℝ) / N - a₁| ≤ ρ := by rw [abs_le]; constructor <;> linarith
  have s2 : |(a₂f : ℝ) / N - a₂| ≤ ρ := by rw [abs_le]; constructor <;> linarith
  have s0 : ∀ x : ℝ, |x - x| ≤ ρ := fun x => by rw [sub_self, abs_zero]; exact hρ0
  -- points
  have pt : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x - y| ≤ ρ →
      |lipExt N 2 hh x - H y| ≤ σ + 2 * ρ := by
    intro x y hx0 hx1 hy0 hy1 hxy
    have h1 := hclose x hx0 hx1
    have h2 := hprof.abs_sub_le hx0 hx1 hy0 hy1
    have h3 := abs_sub_le (lipExt N 2 hh x) (H x) (H y)
    linarith
  have ha₁1 : a₁ ≤ 1 := by linarith
  have hmin : ∀ (x b : ℝ), 0 ≤ x → 0 ≤ b → b ≤ 1 → 0 ≤ min x b ∧ min x b ≤ 1 := fun x b hx hb hb1 =>
    ⟨le_min hx hb, (min_le_right _ _).trans hb1⟩
  have hoP1 : (oP : ℝ) / N ≤ 1 := hdiv1 (by omega)
  have hoQ1 : (oQ : ℝ) / N ≤ 1 := hdiv1 (by omega)
  have hp1 : (p : ℝ) / N ≤ 1 := hdiv1 (by omega)
  have hq1 : (q : ℝ) / N ≤ 1 := hdiv1 (by omega)
  have eP := pt (hdiv0 oP) hoP1 (hmin _ _ (hdiv0 oP) ha₁ ha₁1).1 (hmin _ _ (hdiv0 oP) ha₁ ha₁1).2
    (by rw [abs_sub_comm]; rw [abs_sub_comm] at sO'; exact sO')
  have eQ := pt (hdiv0 oQ) hoQ1 (hmin _ _ (hdiv0 oQ) ha₁ ha₁1).1 (hmin _ _ (hdiv0 oQ) ha₁ ha₁1).2
    sQ
  have e0 := pt (le_refl (0 : ℝ)) zero_le_one (le_refl 0) zero_le_one (s0 0)
  have eA1 := pt (hdiv0 a₁f) (hdiv1 (by omega)) ha₁ ha₁1 s1
  have eA2 := pt (hdiv0 a₂f) (hdiv1 ha₂f) (by linarith) ha₂ s2
  have eP' := pt (hdiv0 p) hp1 (hmin _ _ (hdiv0 p) (by linarith) ha₂).1
    (hmin _ _ (hdiv0 p) (by linarith) ha₂).2 sp
  have eQ' := pt (hdiv0 q) hq1 (hmin _ _ (hdiv0 q) (by linarith) ha₂).1
    (hmin _ _ (hdiv0 q) (by linarith) ha₂).2 sq
  have eU := pt (hdiv0 u) (hdiv1 (by omega)) (hdiv0 u) (hdiv1 (by omega)) (s0 _)
  have eV := pt (hdiv0 v) (hdiv1 h8) (hdiv0 v) (hdiv1 h8) (s0 _)
  have hcmp := s2Cost_ge_of_close (lipExt N 2 hh) H (s := s) (γ := γ) (α₁ := αf) (α₂ := α)
    (κ := σ + 2 * ρ) (ρ := ρ) (μ := μ) hs0 hs1 hγ0 hγ1 hαf0 hαf1 hα hα1 dα eP eQ e0 eA1 eP' eQ'
    eA2 eU eV s1 s2 sO' sQ sp sq (s0 _) (s0 _)
    (by linarith [hdivle h4]) (by linarith [hdiv0 p]) (by
      have := min_le_min (hdivle h4) (le_refl a₂); linarith)
    (by
      have h1 := min_le_right ((q : ℝ) / N) a₂
      have h2 := le_min hpa ha₁₂.le
      linarith)
  linarith

/-- The finite S2 gain on the menu `e ℕ`, with certificate slack `ψ(g) n` and a middle window of
length at least `g n`. -/
def FinS2 (s d γ e : ℝ) (ψ : ℝ → ℝ) (n : ℕ) (h f : ℕ → ℝ) : Prop :=
  ∃ (a₁ a₂ i k : ℕ), e ≤ k * e ∧ k * e ≤ s ∧ k * e ≤ i * e ∧ i * e ≤ 1 ∧
    (a₁ : ℝ) + (k * e) * n ≤ a₂ ∧ a₂ ≤ n ∧
    (∀ t : ℕ, t ≤ a₂ - a₁ → (i * e) * t ≤ f t + ψ (k * e) * n) ∧
    ∀ oP oQ p q u v : ℕ, FinCuts2In n a₁ a₂ oP oQ p q u v →
      ((d + s) / 2 - γ + k * e) * n ≤ finS2Cost n h s γ (i * e) a₁ a₂ oP oQ p q u v

/-- The S2 transfer. -/
theorem finS2_of_close {s d γ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    {a₁ a₂ α e : ℝ} (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (he : 0 < e) (hcert : ∀ t, 0 ≤ t → t ≤ a₂ - a₁ → α * t ≤ F t)
    (hcost : ∀ oP oQ p q u v : ℝ, Cuts2In a₁ a₂ oP oQ p q u v →
      (d + s) / 2 - γ + e ≤ s2Cost H s γ α a₁ a₂ oP oQ p q u v)
    (ψ : ℝ → ℝ) (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y)
    {N : ℕ} (hN : 0 < N) {hh ff : ℕ → ℝ} {ε : ℝ}
    (hP : FiniteOriginalProfiles s d ε (ε * N) N hh ff)
    {σ rr : ℝ} (hrr : 0 < rr) (hrσ : rr ≤ σ) (hNσ : 1 / (N : ℝ) ≤ σ) (hεσ : ε ≤ σ)
    (hclose : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lipExt N 2 hh x - H x| ≤ σ ∧ |lipExt N 1 ff x - F x| ≤ σ)
    (hσ1 : σ ≤ e / 90) (hσ2 : σ ≤ (a₂ - a₁) / 4) (hσ3 : σ ≤ α / 4)
    (hσ6 : σ ≤ min (min (e / 2) (s / 2)) (min (α / 2) ((a₂ - a₁) / 2)) / 2)
    (hσ5 : 5 * σ ≤ ψ (min (min (e / 2) (s / 2)) (min (α / 2) ((a₂ - a₁) / 2)) / 2)) :
    FinS2 s d γ rr ψ N hh ff := by
  have hσ0 : 0 < σ := lt_of_lt_of_le hrr hrσ
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε0 : 0 ≤ ε := eps_nonneg hP hN
  obtain ⟨a₁f, h1def⟩ : ∃ x : ℕ, x = ⌈a₁ * N⌉₊ := ⟨_, rfl⟩
  obtain ⟨a₂f, h2def⟩ : ∃ x : ℕ, x = ⌈a₂ * N⌉₊ := ⟨_, rfl⟩
  have h11 : a₁ * N ≤ a₁f := by rw [h1def]; exact Nat.le_ceil _
  have h12 : (a₁f : ℝ) < a₁ * N + 1 := by rw [h1def]; exact Nat.ceil_lt_add_one (by positivity)
  have h21 : a₂ * N ≤ a₂f := by rw [h2def]; exact Nat.le_ceil _
  have h22 : (a₂f : ℝ) < a₂ * N + 1 := by
    rw [h2def]; exact Nat.ceil_lt_add_one (by nlinarith)
  have ha₂fN : a₂f ≤ N := by
    rw [h2def]; apply Nat.ceil_le.mpr
    have : a₂ * N ≤ 1 * N := mul_le_mul_of_nonneg_right ha₂ hNR.le
    linarith
  have hdivle : ∀ {x y : ℕ}, x ≤ y → (x : ℝ) / N ≤ (y : ℝ) / N := fun hxy =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) hNR.le
  have h1a : a₁ ≤ (a₁f : ℝ) / N := by rw [le_div_iff₀ hNR]; exact h11
  have h1b : (a₁f : ℝ) / N - a₁ ≤ 1 / N := by
    have : (a₁f : ℝ) / N ≤ (a₁ * N + 1) / N := div_le_div_of_nonneg_right h12.le hNR.le
    have e1 : (a₁ * N + 1) / N = a₁ + 1 / N := by field_simp
    linarith
  have h2a : a₂ ≤ (a₂f : ℝ) / N := by rw [le_div_iff₀ hNR]; exact h21
  have h2b : (a₂f : ℝ) / N - a₂ ≤ 1 / N := by
    have : (a₂f : ℝ) / N ≤ (a₂ * N + 1) / N := div_le_div_of_nonneg_right h22.le hNR.le
    have e1 : (a₂ * N + 1) / N = a₂ + 1 / N := by field_simp
    linarith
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
  -- menu exponent and gain
  obtain ⟨gs, hgs_def⟩ : ∃ g : ℝ, g = min (min (e / 2) (s / 2)) (min (α / 2) ((a₂ - a₁) / 2)) :=
    ⟨_, rfl⟩
  rw [← hgs_def] at hσ5 hσ6
  have hgs1 : gs ≤ e / 2 := by rw [hgs_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hgs1' : gs ≤ s / 2 := by rw [hgs_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hgs2 : gs ≤ α / 2 := by rw [hgs_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hgs3 : gs ≤ (a₂ - a₁) / 2 := by
    rw [hgs_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hgs0 : 0 < gs := by linarith
  obtain ⟨iα, hiα_def⟩ : ∃ i : ℕ, i = ⌊α / rr⌋₊ := ⟨_, rfl⟩
  have hiα1 : (iα : ℝ) * rr ≤ α := by
    have := Nat.floor_le (show 0 ≤ α / rr by positivity)
    rw [← hiα_def] at this; rw [← le_div_iff₀ hrr]; exact this
  have hiα2 : α - rr < (iα : ℝ) * rr := by
    have := Nat.lt_floor_add_one (α / rr)
    rw [← hiα_def, div_lt_iff₀ hrr] at this; linarith
  obtain ⟨kg, hkg_def⟩ : ∃ k : ℕ, k = ⌊gs / rr⌋₊ := ⟨_, rfl⟩
  have hkg1 : (kg : ℝ) * rr ≤ gs := by
    have := Nat.floor_le (show 0 ≤ gs / rr by positivity)
    rw [← hkg_def] at this; rw [← le_div_iff₀ hrr]; exact this
  have hkg2 : gs - rr < (kg : ℝ) * rr := by
    have := Nat.lt_floor_add_one (gs / rr)
    rw [← hkg_def, div_lt_iff₀ hrr] at this; linarith
  have hkg3 : gs / 2 ≤ (kg : ℝ) * rr := by linarith
  have hψk : 5 * σ ≤ ψ ((kg : ℝ) * rr) := hσ5.trans (hψmono _ _ (by positivity) hkg3)
  have h12N : 1 ≤ σ * N := by
    have := mul_le_mul_of_nonneg_right hNσ hNR.le
    have e3 : (1 / (N : ℝ)) * N = 1 := by field_simp
    rw [e3] at this; exact this
  have hmid : (a₁f : ℝ) + ((kg : ℝ) * rr) * N ≤ a₂f := by
    have h3 : ((kg : ℝ) * rr) * N ≤ (a₂ - a₁) / 2 * N :=
      mul_le_mul_of_nonneg_right (by linarith) hNR.le
    have h4 : 2 ≤ (a₂ - a₁) / 2 * N := by
      have : 4 * σ * N ≤ (a₂ - a₁) * N := mul_le_mul_of_nonneg_right (by linarith) hNR.le
      nlinarith
    have e1 : (a₂ - a₁) / 2 * N = (a₂ * N - a₁ * N) / 2 := by ring
    linarith
  have hle12 : a₁f ≤ a₂f := by
    have h0 : (0 : ℝ) ≤ ((kg : ℝ) * rr) * N := by positivity
    have : (a₁f : ℝ) ≤ a₂f := by linarith
    exact_mod_cast this
  refine ⟨a₁f, a₂f, iα, kg, by linarith, by linarith, by linarith, by linarith, hmid, ha₂fN,
    ?_, ?_⟩
  · -- the middle certificate with slack
    intro t ht
    have ht2 : (t : ℝ) ≤ a₂f - a₁f := by
      have : t + a₁f ≤ a₂f := by omega
      have : (t : ℝ) + a₁f ≤ a₂f := by exact_mod_cast this
      linarith
    have htN : t ≤ N := by omega
    have ht0 : (0 : ℝ) ≤ (t : ℝ) / N := by positivity
    have htle : (t : ℝ) / N ≤ (a₂ - a₁) + 1 / N := by
      rw [div_le_iff₀ hNR]
      have e1 : ((a₂ - a₁) + 1 / N) * N = a₂ * N - a₁ * N + 1 := by field_simp
      rw [e1]; linarith
    have hF : α * ((t : ℝ) / N) - 1 / N ≤ F ((t : ℝ) / N) := by
      rcases le_total ((t : ℝ) / N) (a₂ - a₁) with h1 | h1
      · have := hcert _ ht0 h1
        have : (0 : ℝ) ≤ 1 / N := by positivity
        linarith
      · have h2 := hprof.f_mono (a₂ - a₁) ((t : ℝ) / N) (by linarith) h1 (by
          rw [div_le_one hNR]; exact_mod_cast htN)
        have h3 := hcert (a₂ - a₁) (by linarith) le_rfl
        have h5 : α * ((t : ℝ) / N - (a₂ - a₁)) ≤ 1 * (1 / N) := by
          apply mul_le_mul hα1 (by linarith) (by linarith) zero_le_one
        linarith
    have g1 := gridF t htN
    rw [abs_le] at g1
    have h6 : (iα : ℝ) * rr * t ≤ α * t := mul_le_mul_of_nonneg_right hiα1 (Nat.cast_nonneg t)
    have h8 : ff t / N * N = ff t := by field_simp
    have h10 : (α * ((t : ℝ) / N) - 1 / N - 2 * σ) * N ≤ ff t / N * N :=
      mul_le_mul_of_nonneg_right (by linarith) hNR.le
    have e10 : (α * ((t : ℝ) / N) - 1 / N - 2 * σ) * N = α * t - 1 - 2 * (σ * N) := by
      field_simp
    have h11 : 5 * σ * N ≤ ψ ((kg : ℝ) * rr) * N := mul_le_mul_of_nonneg_right hψk hNR.le
    have e11 : 5 * σ * N = 5 * (σ * N) := by ring
    linarith
  · -- the gain at every finite cut
    intro oP oQ p q u v hcut
    have hscale := finS2Cost_eq_scaled hN hh (lipExt N 2 hh)
      (fun j hj => hExt_grid hP hN hj) s γ ((iα : ℝ) * rr) hcut
    rw [hscale]
    have hcl := cut_s2_of_close (θ := θ) hs0 hs1 hγ0 hγ1 hprof ha₁ ha₁₂ ha₂ hα hα1 hcost hN
      (hh := hh) (σ := σ) (μ := rr) (αf := (iα : ℝ) * rr)
      (fun x hx0 hx1 => (hclose x hx0 hx1).1) hNσ h1a h1b h2a h2b ha₂fN (by linarith)
      (by linarith) (by rw [abs_le]; constructor <;> linarith) hcut
    have hfin : (d + s) / 2 - γ + (kg : ℝ) * rr ≤
        s2Cost (lipExt N 2 hh) s γ ((iα : ℝ) * rr) ((a₁f : ℝ) / N) ((a₂f : ℝ) / N)
          ((oP : ℝ) / N) ((oQ : ℝ) / N) ((p : ℝ) / N) ((q : ℝ) / N) ((u : ℝ) / N)
          ((v : ℝ) / N) := by
      linarith
    rw [mul_comm ((d + s) / 2 - γ + (kg : ℝ) * rr)]
    exact mul_le_mul_of_nonneg_left hfin hNR.le

end Submission.Obl.br3_ren_wang.Narrow.Scalar
