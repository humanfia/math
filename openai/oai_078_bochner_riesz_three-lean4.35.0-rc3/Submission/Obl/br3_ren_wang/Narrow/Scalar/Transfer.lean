-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Transfer.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Transfer.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Compare
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Grid

/-!
# Transfer of a continuum scheme to a nearby finite profile

Own code of session x0827 (o209). Let `(a, c, β, e)` be a continuum scheme of an exact profile
`(H, F)` with an exact fine certificate. Let a finite original profile have Lipschitz extensions
within `σ` of `(H, F)`. Then the finite profile has a `FinGain` with gain, grid mesh, exponent
floor and chart floor all equal to any `r ≤ σ`, provided `σ` is small in terms of `(a, c, β, e)`.

The finite fine contact is regularized. `c'` is a minimizer of `f j - (β - λ) j` on
`[⌈c n⌉, n - ⌈a n⌉]`. This gives an exact certificate `β - λ` on the array, and
`λ (c' - ⌈c n⌉) / n ≤ 2 (ε + σ) + 1 / n`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Obl.br3_ren_wang.Narrow (FiniteOriginalProfiles)

theorem ContProfile.abs_sub_le {s d θ : ℝ} {H F : ℝ → ℝ} (hp : ContProfile s d θ H F)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |H x - H y| ≤ 2 * |x - y| := by
  rcases le_total x y with hxy | hyx
  · have h1 := hp.h_lip x y hx0 hxy hy1
    have h2 := hp.h_mono x y hx0 hxy hy1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h1
  · have h1 := hp.h_lip y x hy0 hyx hx1
    have h2 := hp.h_mono y x hy0 hyx hx1
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1

/-- The regularized fine contact on the array. -/
theorem exists_regularized_contact {F : ℝ → ℝ} {ff : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    {a c β lam ζ : ℝ} (hβ : 0 < β) (hc : 0 ≤ c)
    (hcert : ∀ t, 0 ≤ t → t ≤ 1 - a - c → β * t ≤ F (c + t) - F c)
    (hflip : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → F y - F x ≤ y - x)
    (gridF : ∀ j : ℕ, j ≤ N → |ff j / N - F ((j : ℝ) / N)| ≤ ζ)
    {c0 Nend : ℕ} (hc0Nend : c0 ≤ Nend) (hNendN : Nend ≤ N)
    (hc0lo : c ≤ (c0 : ℝ) / N) (hc0hi : (c0 : ℝ) / N - c ≤ 1 / N)
    (hNend : (Nend : ℝ) / N ≤ 1 - a) :
    ∃ c' : ℕ, c0 ≤ c' ∧ c' ≤ Nend ∧
      (∀ j : ℕ, c' ≤ j → j ≤ Nend → (β - lam) * ((j : ℝ) - c') ≤ ff j - ff c') ∧
      lam * ((c' : ℝ) / N - (c0 : ℝ) / N) ≤ 2 * ζ + 1 / N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨c', hc'mem, hc'min⟩ := (Finset.Icc c0 Nend).exists_min_image
    (fun j => ff j - (β - lam) * j) ⟨c0, Finset.mem_Icc.mpr ⟨le_rfl, hc0Nend⟩⟩
  have hc'1 : c0 ≤ c' := (Finset.mem_Icc.mp hc'mem).1
  have hc'2 : c' ≤ Nend := (Finset.mem_Icc.mp hc'mem).2
  refine ⟨c', hc'1, hc'2, ?_, ?_⟩
  · intro j hj1 hj2
    have hm := hc'min j (Finset.mem_Icc.mpr ⟨hc'1.trans hj1, hj2⟩)
    have e1 : (β - lam) * ((j : ℝ) - c') = (β - lam) * j - (β - lam) * c' := by ring
    linarith
  · have hx'x0 : (c0 : ℝ) / N ≤ (c' : ℝ) / N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hc'1) hNR.le
    have hx'top : (c' : ℝ) / N ≤ 1 - a :=
      le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc'2) hNR.le) hNend
    have hc0one : (c0 : ℝ) / N ≤ 1 := by
      rw [div_le_one hNR]; exact_mod_cast hc0Nend.trans hNendN
    have hcert' := hcert ((c' : ℝ) / N - c) (by linarith) (by linarith)
    rw [add_sub_cancel] at hcert'
    have hlipF := hflip c ((c0 : ℝ) / N) hc hc0lo hc0one
    have hm := hc'min c0 (Finset.mem_Icc.mpr ⟨le_rfl, hc0Nend⟩)
    have hmN : ff c' / N - ff c0 / N ≤ (β - lam) * ((c' : ℝ) / N - (c0 : ℝ) / N) := by
      have h1 : ff c' - ff c0 ≤ (β - lam) * ((c' : ℝ) - c0) := by
        have e1 : (β - lam) * ((c' : ℝ) - c0) = (β - lam) * c' - (β - lam) * c0 := by ring
        linarith
      have h2 : (ff c' - ff c0) / N ≤ (β - lam) * ((c' : ℝ) - c0) / N :=
        div_le_div_of_nonneg_right h1 hNR.le
      have e2 : ff c' / N - ff c0 / N = (ff c' - ff c0) / N := by ring
      have e3 : (β - lam) * ((c' : ℝ) - c0) / N = (β - lam) * ((c' : ℝ) / N - (c0 : ℝ) / N) := by
        ring
      linarith
    have g1 := gridF c' (hc'2.trans hNendN)
    have g2 := gridF c0 (hc0Nend.trans hNendN)
    rw [abs_le] at g1 g2
    have hβx : β * ((c' : ℝ) / N - (c0 : ℝ) / N) ≤ β * ((c' : ℝ) / N - c) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have e4 : (β - lam) * ((c' : ℝ) / N - (c0 : ℝ) / N) =
        β * ((c' : ℝ) / N - (c0 : ℝ) / N) - lam * ((c' : ℝ) / N - (c0 : ℝ) / N) := by ring
    linarith

/-- One finite cut: its rescaled cost is close to the continuum cost at the clamped cut. -/
theorem cut_gain_of_close {s d γ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    {a c β e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hcost : ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ contCost H (s / 2 - γ) (s / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z)
    {N : ℕ} (hN : 0 < N) {hh : ℕ → ℝ} {σ ρ μ βf : ℝ}
    (hclose : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |lipExt N 2 hh x - H x| ≤ σ)
    {af c' : ℕ} (hafa : a ≤ (af : ℝ) / N) (hafρ : (af : ℝ) / N - a ≤ ρ)
    (hcc : c ≤ (c' : ℝ) / N) (hcρ : (c' : ℝ) / N - c ≤ ρ)
    (hμ : 0 ≤ μ) (hβf : β - βf ≤ 2 * μ)
    {oP oQ u v p q r z : ℕ} (hcut : FinCutsIn N af c' oP oQ u v p q r z) :
    (d + s) / 2 - γ + e - (4 * (σ + 4 * ρ) + 14 * ρ + μ) ≤
      contCost (lipExt N 2 hh) (s / 2 - γ) (s / 2 - γ) (βf / 2 - γ)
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
  have hkF : |β / 2 - γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hvu0 : 0 ≤ (v : ℝ) / N - (u : ℝ) / N := by linarith [hdivle huv]
  have hvu1 : (v : ℝ) / N - (u : ℝ) / N ≤ 1 := by
    have := hdiv1 (show v ≤ N by omega); linarith [hdiv0 u]
  have hcmp := contCost_ge_of_close (lipExt N 2 hh) H (kO := s / 2 - γ) (kC := s / 2 - γ)
    (kF₁ := βf / 2 - γ) (kF₂ := β / 2 - γ) (κ := σ + 4 * ρ) (ρ := ρ) (μ := μ) hk hk hkF
    eP eQ e0 ep eq er ez eA sa sc sO sQ (s0 _) (s0 _) sp sq sr sz hμ (by linarith) hvu0 hvu1
  linarith

/-- The transfer of a continuum scheme to a nearby finite profile. -/
theorem finGain_of_close {s d γ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    {a c β e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (he : 0 < e) (hcert : ∀ t, 0 ≤ t → t ≤ 1 - a - c → β * t ≤ F (c + t) - F c)
    (hcost : ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ contCost H (s / 2 - γ) (s / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z)
    {N : ℕ} (hN : 0 < N) {hh ff : ℕ → ℝ} {ε : ℝ}
    (hP : FiniteOriginalProfiles s d ε (ε * N) N hh ff)
    {σ rr : ℝ} (hrr : 0 < rr) (hrσ : rr ≤ σ) (hNσ : 1 / (N : ℝ) ≤ σ) (hεσ : ε ≤ σ)
    (hclose : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lipExt N 2 hh x - H x| ≤ σ ∧ |lipExt N 1 ff x - F x| ≤ σ)
    (hσ1 : σ ≤ e * (min β e / 4) / 912) (hσ2 : σ ≤ (β - min β e / 4) / 2)
    (hσ3 : σ ≤ (1 - a - c) * (min β e / 4) / 8) (hσ4 : σ ≤ (1 - a - c) / 2) :
    FinGain s d γ rr rr rr rr N hh ff := by
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = min β e / 4 := ⟨_, rfl⟩
  rw [← hlam_def] at hσ1 hσ2 hσ3
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = 1 - a - c := ⟨_, rfl⟩
  rw [← hT_def] at hσ3 hσ4
  have hT : 0 < T := by rw [hT_def]; linarith
  have hlam : 0 < lam := by rw [hlam_def]; positivity
  have hlamβ : lam ≤ β / 4 := by rw [hlam_def]; linarith [min_le_left β e]
  have hlame : lam ≤ e / 4 := by rw [hlam_def]; linarith [min_le_right β e]
  have hσ0 : 0 < σ := lt_of_lt_of_le hrr hrσ
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε0 : 0 ≤ ε := eps_nonneg hP hN
  have hN1 : (1 : ℝ) / N * N = 1 := by field_simp
  have hσlam : σ / lam ≤ e / 912 := by
    rw [div_le_iff₀ hlam]; linarith
  have hσle : σ ≤ σ / lam := by
    rw [le_div_iff₀ hlam]
    have : lam ≤ 1 := by linarith
    nlinarith
  -- grid indices
  obtain ⟨af, haf_def⟩ : ∃ af : ℕ, af = ⌈a * N⌉₊ := ⟨_, rfl⟩
  obtain ⟨c0, hc0_def⟩ : ∃ c0 : ℕ, c0 = ⌈c * N⌉₊ := ⟨_, rfl⟩
  have haf1 : a * N ≤ af := by rw [haf_def]; exact Nat.le_ceil _
  have haf2 : (af : ℝ) < a * N + 1 := by rw [haf_def]; exact Nat.ceil_lt_add_one (by positivity)
  have hc01 : c * N ≤ c0 := by rw [hc0_def]; exact Nat.le_ceil _
  have hc02 : (c0 : ℝ) < c * N + 1 := by rw [hc0_def]; exact Nat.ceil_lt_add_one (by positivity)
  have hTN : 2 ≤ T * N := by
    have h1 : 2 * (1 / (N : ℝ)) ≤ T := by linarith
    have h2 : 2 * (1 / (N : ℝ)) * N ≤ T * N := mul_le_mul_of_nonneg_right h1 hNR.le
    have e1 : 2 * (1 / (N : ℝ)) * N = 2 := by field_simp
    linarith
  have hafc0R : (af : ℝ) + c0 ≤ N := by
    have e1 : (a + c + T) * N = N := by rw [hT_def]; ring
    have e2 : (a + c + T) * N = a * N + c * N + T * N := by ring
    linarith
  have hafc0 : af + c0 ≤ N := by exact_mod_cast hafc0R
  have hafN : af ≤ N := by omega
  -- grid closeness of the pencil
  have gridF : ∀ j : ℕ, j ≤ N → |ff j / N - F ((j : ℝ) / N)| ≤ ε + σ := by
    intro j hj
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
    have hj1 : (j : ℝ) / N ≤ 1 := by rw [div_le_one hNR]; exact_mod_cast hj
    have h1 := fExt_grid_lower hP hN hj
    have h2 := fExt_grid_upper (n := N) (f := ff) hj
    have h3 := (hclose _ hj0 hj1).2
    rw [abs_le] at h3 ⊢
    constructor <;> linarith
  have hc0lo : c ≤ (c0 : ℝ) / N := by rw [le_div_iff₀ hNR]; exact hc01
  have hc0hi : (c0 : ℝ) / N - c ≤ 1 / N := by
    have : (c0 : ℝ) / N ≤ (c * N + 1) / N := div_le_div_of_nonneg_right hc02.le hNR.le
    have e1 : (c * N + 1) / N = c + 1 / N := by field_simp
    linarith
  have hNend : ((N - af : ℕ) : ℝ) / N ≤ 1 - a := by
    rw [Nat.cast_sub hafN, div_le_iff₀ hNR]
    have : (1 - a) * N = N - a * N := by ring
    linarith
  obtain ⟨c', hc'1, hc'2, hc'cert, hreg⟩ := exists_regularized_contact (lam := lam) hN hβ hc
    hcert hprof.f_lip gridF (show c0 ≤ N - af by omega) (Nat.sub_le N af) hc0lo hc0hi hNend
  have hx'x0 : (c0 : ℝ) / N ≤ (c' : ℝ) / N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hc'1) hNR.le
  -- the shift of the contact
  have hΔ0 : (c' : ℝ) / N - (c0 : ℝ) / N ≤ 5 * (σ / lam) := by
    have h1 : lam * ((c' : ℝ) / N - (c0 : ℝ) / N) ≤ 5 * σ := by linarith
    have h2 : (c' : ℝ) / N - (c0 : ℝ) / N ≤ 5 * σ / lam := by
      rw [le_div_iff₀ hlam]; linarith
    have e1 : 5 * σ / lam = 5 * (σ / lam) := by ring
    linarith
  have hcc : c ≤ (c' : ℝ) / N := le_trans hc0lo hx'x0
  have hcρ : (c' : ℝ) / N - c ≤ 6 * (σ / lam) := by linarith
  have hafa : a ≤ (af : ℝ) / N := by rw [le_div_iff₀ hNR]; exact haf1
  have hafρ : (af : ℝ) / N - a ≤ 6 * (σ / lam) := by
    have : (af : ℝ) / N ≤ (a * N + 1) / N := div_le_div_of_nonneg_right haf2.le hNR.le
    have e1 : (a * N + 1) / N = a + 1 / N := by field_simp
    linarith
  -- the fine exponent on the grid `rr ℕ`
  obtain ⟨jβ, hjβ_def⟩ : ∃ j : ℕ, j = ⌊(β - lam) / rr⌋₊ := ⟨_, rfl⟩
  have hjβ1 : (jβ : ℝ) * rr ≤ β - lam := by
    have := Nat.floor_le (show 0 ≤ (β - lam) / rr by apply div_nonneg _ hrr.le; linarith)
    rw [← hjβ_def] at this
    rw [← le_div_iff₀ hrr]; exact this
  have hjβ2 : β - lam - rr < (jβ : ℝ) * rr := by
    have := Nat.lt_floor_add_one ((β - lam) / rr)
    rw [← hjβ_def, div_lt_iff₀ hrr] at this
    linarith
  refine ⟨af, c', jβ, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · -- macroscopic chart
    have h1 : (af : ℝ) / N + (c' : ℝ) / N + rr ≤ 1 := by
      have hafN' : (af : ℝ) / N ≤ a + 1 / N := by
        have h5 : (af : ℝ) / N ≤ (a * N + 1) / N := div_le_div_of_nonneg_right haf2.le hNR.le
        have e1 : (a * N + 1) / N = a + 1 / N := by field_simp
        linarith
      have hσT : σ / lam ≤ T / 8 := by rw [div_le_iff₀ hlam]; linarith
      have hσT2 : σ ≤ T / 32 := by
        have h6 : T * lam ≤ T * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) hT.le
        linarith
      rw [hT_def] at hσT hσT2
      linarith
    have h4 : ((af : ℝ) / N + (c' : ℝ) / N + rr) * N ≤ 1 * N :=
      mul_le_mul_of_nonneg_right h1 hNR.le
    have e1 : ((af : ℝ) / N + (c' : ℝ) / N + rr) * N = af + c' + rr * N := by field_simp
    linarith
  · -- the exact fine certificate on the array
    intro t ht
    have hct := hc'cert (c' + t) (Nat.le_add_right c' t) (by omega)
    push_cast at hct
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : (jβ : ℝ) * rr * t ≤ (β - lam) * t := mul_le_mul_of_nonneg_right hjβ1 ht0
    have e1 : (β - lam) * ((c' : ℝ) + t - c') = (β - lam) * t := by ring
    linarith
  · -- the gain at every finite cut
    intro oP oQ u v p q r z hcut
    obtain ⟨hPQ, hQa, huv, hv, hup, hpq, hq, hvr, hrz, hz⟩ := hcut
    have hle : oP ≤ N ∧ oQ ≤ N ∧ af + p ≤ N ∧ af + q ≤ N ∧ af + r ≤ N ∧ af + z ≤ N ∧
        af ≤ N := ⟨by omega, by omega, by omega, by omega, by omega, by omega, hafN⟩
    have hscale := finCost_eq_scaled hN hh (lipExt N 2 hh)
      (fun j hj => hExt_grid hP hN hj) (s / 2 - γ) (s / 2 - γ) ((jβ : ℝ) * rr / 2 - γ)
      (u := u) (v := v) (c := c') hle
    rw [hscale]
    have hμ : 0 ≤ (lam + rr) / 2 := by positivity
    have hcl := cut_gain_of_close (θ := θ) hs0 hs1 hγ0 hγ1 hprof ha hc hβ hβ1 hcost hN
      (hh := hh) (σ := σ) (ρ := 6 * (σ / lam)) (μ := (lam + rr) / 2) (βf := (jβ : ℝ) * rr)
      (fun x hx0 hx1 => (hclose x hx0 hx1).1) hafa hafρ hcc hcρ hμ (by linarith)
      ⟨hPQ, hQa, huv, hv, hup, hpq, hq, hvr, hrz, hz⟩
    have hloss : 4 * (σ + 4 * (6 * (σ / lam))) + 14 * (6 * (σ / lam)) + (lam + rr) / 2 ≤
        e - rr := by
      have h1 : σ ≤ e / 912 := le_trans hσle hσlam
      linarith
    have hfin : (d + s) / 2 - γ + rr ≤
        contCost (lipExt N 2 hh) (s / 2 - γ) (s / 2 - γ) ((jβ : ℝ) * rr / 2 - γ)
          ((af : ℝ) / N) ((c' : ℝ) / N) ((oP : ℝ) / N) ((oQ : ℝ) / N) ((u : ℝ) / N)
          ((v : ℝ) / N) ((p : ℝ) / N) ((q : ℝ) / N) ((r : ℝ) / N) ((z : ℝ) / N) := by
      linarith
    rw [mul_comm ((d + s) / 2 - γ + rr)]
    exact mul_le_mul_of_nonneg_left hfin hNR.le

end Submission.Obl.br3_ren_wang.Narrow.Scalar
