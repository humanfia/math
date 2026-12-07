-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/TubeClockRounding.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FullWindowFunctional
import Submission.Lib.BR3ChartProfileTools.Information

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Lib.BR3ChartChainCuts (cutCost cutCost_mono)
open Submission.Lib.BR3ChartProfileTools.Information (information_cancellation)

theorem cutCost_common_add (s γ L A B T D : ℝ) :
    cutCost s γ L (A + D) (B + D) T = cutCost s γ L A B T + D := by
  have hh := information_cancellation s γ L A B T (-D)
  simp only [sub_neg_eq_add] at hh
  linarith only [hh]

theorem cutCost_tail_add (s γ L A B T D : ℝ) :
    cutCost s γ L A B (T + D) = cutCost s γ L A B T + D := by
  unfold cutCost
  split_ifs <;> ring

theorem fullWindowCost_root_add (h : ℝ → ℝ) (s γ a b u v : ℝ) :
    h a + fullWindowCost h s γ a b u v =
      cutCost s γ (v - u) (h u) (h v) (b - v) :=
  information_cancellation s γ (v - u) (h u) (h v) (b - v) (h a)

/-- The full ordinary branches of one ball/tube cost, with coarse cuts
written relative to its outer ball. The unknown coarse parent values
have canceled exactly. -/
noncomputable def fullBallCost (h : ℝ → ℝ)
    (sO sC γ κ a c oP oQ u v p q r z : ℝ) : ℝ :=
  fullWindowCost h sO γ 0 a oP oQ +
    (cutCost sC γ (q - p) (h (a + p)) (h (a + q)) (u + c - q) +
      cutCost sC γ (z - r) (h (a + r)) (h (a + z)) (v + c - z)) / 2 - h a +
    κ * (v - u) + (1 - a - c - v)

theorem fullBallCost_eq_ballPairCost (h : ℝ → ℝ)
    (sO sC γ κ a c oP oQ u v p q r z : ℝ) :
    fullBallCost h sO sC γ κ a c oP oQ u v p q r z =
      ballPairCost h (fullWindowCost h sO γ) (fullWindowCost h sC γ) κ
        a c oP oQ u v (a + p) (a + q) (a + r) (a + z) := by
  have hU := fullWindowCost_root_add h sC γ (a + u) (a + u + c) (a + p) (a + q)
  have hV := fullWindowCost_root_add h sC γ (a + v) (a + v + c) (a + r) (a + z)
  have hL₀ : (a + q) - (a + p) = q - p := by ring
  have hL₁ : (a + z) - (a + r) = z - r := by ring
  have hT₀ : (a + u + c) - (a + q) = u + c - q := by ring
  have hT₁ : (a + v + c) - (a + z) = v + c - z := by ring
  rw [hL₀, hT₀] at hU
  rw [hL₁, hT₁] at hV
  unfold fullBallCost ballPairCost
  linarith only [hU, hV]

/-- Rounding the ball start and coarse clock down leaves a nearby
admissible old cut tuple. All four incidence branches are retained. -/
theorem exists_full_ball_cuts_of_round_down
    {h : ℝ → ℝ} {K sO sC γ κ a c b e oP oQ u v p q r z : ℝ}
    (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |h x - h y| ≤ K * |x - y|)
    (hb : 0 ≤ b) (hba : b ≤ a) (he : 0 ≤ e) (hec : e ≤ c) (hac : a + c ≤ 1)
    (hoP : 0 ≤ oP) (hoPQ : oP ≤ oQ) (hoQ : oQ ≤ b)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - b - e)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + e)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + e) :
    ∃ U V P Q R Z : ℝ,
      0 ≤ U ∧ U ≤ V ∧ V ≤ 1 - a - c ∧
      U ≤ P ∧ P ≤ Q ∧ Q ≤ U + c ∧
      V ≤ R ∧ R ≤ Z ∧ Z ≤ V + c ∧
      fullBallCost h sO sC γ κ a c oP oQ U V P Q R Z ≤
        fullBallCost h sO sC γ κ b e oP oQ u v p q r z +
          (2 * K + 2 * |κ| + 1) * ((a - b) + (c - e)) := by
  let L := 1 - a - c
  let U := min u L
  let V := min v L
  let du := u - U
  let dv := v - V
  let δ := (a - b) + (c - e)
  have hδ : 0 ≤ δ := by dsimp only [δ]; linarith only [hba, hec]
  have ha : 0 ≤ a := hb.trans hba
  have hc : 0 ≤ c := he.trans hec
  have hL : 0 ≤ L := by dsimp only [L]; linarith only [hac]
  have hU : 0 ≤ U := le_min hu hL
  have hV : 0 ≤ V := le_min (hu.trans huv) hL
  have hUV : U ≤ V := min_le_min huv le_rfl
  have hUL : U ≤ L := min_le_right _ _
  have hVL : V ≤ L := min_le_right _ _
  have hdu : 0 ≤ du := sub_nonneg.mpr (min_le_left _ _)
  have hdv : 0 ≤ dv := sub_nonneg.mpr (min_le_left _ _)
  have hduδ : du ≤ δ := by
    dsimp only [du, U]
    by_cases hh : u ≤ L
    · rw [min_eq_left hh]
      simpa only [sub_self] using hδ
    · rw [min_eq_right (le_of_not_ge hh)]
      dsimp only [L, δ]
      linarith only [huv, hv]
  have hdvδ : dv ≤ δ := by
    dsimp only [dv, V]
    by_cases hh : v ≤ L
    · rw [min_eq_left hh]
      simpa only [sub_self] using hδ
    · rw [min_eq_right (le_of_not_ge hh)]
      dsimp only [L, δ]
      linarith only [hv]
  have habδ : a - b ≤ δ := by dsimp only [δ]; linarith only [hec]
  have hobs (w w₀ x : ℝ) (hw₀ : 0 ≤ w₀) (hwL : w₀ ≤ L)
      (hrem : 0 ≤ w - w₀) (hremδ : w - w₀ ≤ δ)
      (hwx : w ≤ x) (hxe : x ≤ w + e) (hwEnd : w ≤ 1 - b - e) :
      h (a + (x - (w - w₀))) ≤ h (b + x) + K * δ := by
    have hOld : a + (x - (w - w₀)) ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [L] at hwL
      constructor <;> linarith only [ha, hw₀, hwx, hxe, hwL, hec]
    have hNew : b + x ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith only [hb, hw₀, hrem, hwx, hxe, hwEnd]
    have hdist : |(a + (x - (w - w₀))) - (b + x)| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith only [hba, habδ, hrem, hremδ]
    have hh := (le_abs_self (h (a + (x - (w - w₀))) - h (b + x))).trans
      ((hlip _ hOld _ hNew).trans (mul_le_mul_of_nonneg_left hdist hK))
    linarith only [hh]
  have hHp := hobs u U p hU hUL hdu hduδ hup (hpq.trans hq) (huv.trans hv)
  have hHq := hobs u U q hU hUL hdu hduδ (hup.trans hpq) hq (huv.trans hv)
  have hHr := hobs v V r hV hVL hdv hdvδ hvr (hrz.trans hz) hv
  have hHz := hobs v V z hV hVL hdv hdvδ (hvr.trans hrz) hz hv
  have hroot : h b - h a ≤ K * δ := by
    have ha1 : a ≤ 1 := by linarith only [hac, hc]
    have hb1 : b ≤ 1 := hba.trans ha1
    have hd : |b - a| ≤ δ := by rw [abs_of_nonpos (sub_nonpos.mpr hba)]; linarith only [habδ]
    exact (le_abs_self _).trans ((hlip b ⟨hb, hb1⟩ a ⟨ha, ha1⟩).trans
      (mul_le_mul_of_nonneg_left hd hK))
  have hhead : fullWindowCost h sO γ 0 a oP oQ =
      fullWindowCost h sO γ 0 b oP oQ + (a - b) := by
    unfold fullWindowCost
    rw [show a - oQ = (b - oQ) + (a - b) by ring, cutCost_tail_add]
  have hcoarseU : cutCost sC γ (q - p) (h (a + (p - du))) (h (a + (q - du)))
      ((u + e - q) + (c - e)) ≤
      cutCost sC γ (q - p) (h (b + p)) (h (b + q)) (u + e - q) + K * δ + (c - e) := by
    calc
      _ ≤ cutCost sC γ (q - p) (h (b + p) + K * δ) (h (b + q) + K * δ)
          ((u + e - q) + (c - e)) := cutCost_mono hHp hHq
      _ = _ := by rw [cutCost_common_add, cutCost_tail_add]; ring
  have hcoarseV : cutCost sC γ (z - r) (h (a + (r - dv))) (h (a + (z - dv)))
      ((v + e - z) + (c - e)) ≤
      cutCost sC γ (z - r) (h (b + r)) (h (b + z)) (v + e - z) + K * δ + (c - e) := by
    calc
      _ ≤ cutCost sC γ (z - r) (h (b + r) + K * δ) (h (b + z) + K * δ)
          ((v + e - z) + (c - e)) := cutCost_mono hHr hHz
      _ = _ := by rw [cutCost_common_add, cutCost_tail_add]; ring
  have hκu := (mul_le_mul_of_nonneg_right (le_abs_self κ) hdu).trans
    (mul_le_mul_of_nonneg_left hduδ (abs_nonneg κ))
  have hκv := (mul_le_mul_of_nonneg_right
    (show 1 - κ ≤ 1 + |κ| by linarith only [neg_abs_le κ]) hdv).trans
      (mul_le_mul_of_nonneg_left hdvδ (by positivity : 0 ≤ 1 + |κ|))
  refine ⟨U, V, p - du, q - du, r - dv, z - dv, hU, hUV, hVL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [du]; linarith only [hup]
  · linarith only [hpq]
  · dsimp only [du]; linarith only [hq, hec]
  · dsimp only [dv]; linarith only [hvr]
  · linarith only [hrz]
  · dsimp only [dv]; linarith only [hz, hec]
  · unfold fullBallCost
    rw [hhead,
      show (q - du) - (p - du) = q - p by ring,
      show (z - dv) - (r - dv) = z - r by ring,
      show U + c - (q - du) = (u + e - q) + (c - e) by dsimp only [du]; ring,
      show V + c - (z - dv) = (v + e - z) + (c - e) by dsimp only [dv]; ring]
    dsimp only [du, dv, δ] at hκu hκv hroot hcoarseU hcoarseV ⊢
    nlinarith only [hκu, hκv, hroot, hcoarseU, hcoarseV]

/-- A full all-cut gain survives rounding both selected clocks down.
The error involves only the point Lipschitz constant and the fine rate. -/
theorem full_ball_gain_round_down
    {h : ℝ → ℝ} {K sO sC γ κ a c b e G : ℝ}
    (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |h x - h y| ≤ K * |x - y|)
    (hb : 0 ≤ b) (hba : b ≤ a) (he : 0 ≤ e) (hec : e ≤ c) (hac : a + c ≤ 1)
    (hgain : ∀ oP oQ u v p q r z : ℝ,
      0 ≤ oP → oP ≤ oQ → oQ ≤ a →
      0 ≤ u → u ≤ v → v ≤ 1 - a - c →
      u ≤ p → p ≤ q → q ≤ u + c → v ≤ r → r ≤ z → z ≤ v + c →
      G ≤ fullBallCost h sO sC γ κ a c oP oQ u v p q r z) :
    ∀ oP oQ u v p q r z : ℝ,
      0 ≤ oP → oP ≤ oQ → oQ ≤ b →
      0 ≤ u → u ≤ v → v ≤ 1 - b - e →
      u ≤ p → p ≤ q → q ≤ u + e → v ≤ r → r ≤ z → z ≤ v + e →
      G - (2 * K + 2 * |κ| + 1) * ((a - b) + (c - e)) ≤
        fullBallCost h sO sC γ κ b e oP oQ u v p q r z := by
  intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  obtain ⟨U, V, P, Q, R, Z, hU, hUV, hV, hUP, hPQ, hQ, hVR, hRZ, hZ, hcost⟩ :=
    exists_full_ball_cuts_of_round_down hK hlip hb hba he hec hac
      hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hg := hgain oP oQ U V P Q R Z hoP hoPQ (hoQ.trans hba)
    hU hUV hV hUP hPQ hQ hVR hRZ hZ
  linarith only [hg, hcost]

/-- Rounding down enlarges the available fine clock by only the two
rounding errors. A TRUE original fine pencil certificate retains a
global additive error of beta times their sum. No derivative or
one-sided continuity premise is needed. -/
theorem rounded_pencil_tail_lower {g : ℝ → ℝ} {β a c b e : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b) (hba : b ≤ a) (he : 0 ≤ e) (hec : e ≤ c)
    (hac : a + c ≤ 1)
    (hmono : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      x ≤ y → g x ≤ g y)
    (htail : ∀ t ∈ Set.Icc (0 : ℝ) (1 - a - c), β * t ≤ g (c + t) - g c) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 - b - e),
      β * t - β * ((a - b) + (c - e)) ≤ g (e + t) - g e := by
  intro t ht
  have ha : 0 ≤ a := hb.trans hba
  have hc : 0 ≤ c := he.trans hec
  have ha1 : a ≤ 1 := by linarith only [hac, hc]
  have hc1 : c ≤ 1 := by linarith only [hac, ha]
  have he1 : e ≤ 1 := hec.trans hc1
  have hx : e + t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [he, ht.1], by linarith only [ht.2, hb]⟩
  have hroot := hmono e ⟨he, he1⟩ c ⟨hc, hc1⟩ hec
  by_cases hxc : e + t ≤ c
  · have hh := hmono e ⟨he, he1⟩ (e + t) hx (by linarith only [ht.1])
    have hclock : t ≤ (a - b) + (c - e) := by linarith only [hxc, hba]
    have hm := mul_le_mul_of_nonneg_left hclock hβ
    linarith only [hh, hm]
  have hcx : c ≤ e + t := le_of_not_ge hxc
  by_cases hxa : e + t ≤ 1 - a
  · have htr : e + t - c ∈ Set.Icc (0 : ℝ) (1 - a - c) :=
      ⟨by linarith only [hcx], by linarith only [hxa]⟩
    have hh := htail (e + t - c) htr
    rw [show c + (e + t - c) = e + t by ring] at hh
    have hclock := mul_nonneg hβ (sub_nonneg.mpr hba)
    nlinarith only [hh, hroot, hclock]
  · have hh := htail (1 - a - c) ⟨by linarith only [hac], le_rfl⟩
    rw [show c + (1 - a - c) = 1 - a by ring] at hh
    have htop := hmono (1 - a) ⟨by linarith only [ha1], by linarith only [ha]⟩
      (e + t) hx (le_of_not_ge hxa)
    have hclock := mul_le_mul_of_nonneg_left ht.2 hβ
    nlinarith only [hh, hroot, htop, hclock]

/-- Both selected clocks have actual integer representatives with
total normalized rounding error at most two original blocks. -/
theorem exists_integer_tube_clocks {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hac : a + c ≤ 1) {M : ℕ} (hM : 0 < M) (hcM : 1 ≤ (M : ℝ) * c) :
    ∃ A K : ℕ, 0 < K ∧ A + K ≤ M ∧
      (A : ℝ) / M ≤ a ∧ (K : ℝ) / M ≤ c ∧
      0 ≤ (a - (A : ℝ) / M) + (c - (K : ℝ) / M) ∧
      (a - (A : ℝ) / M) + (c - (K : ℝ) / M) ≤ 2 / M := by
  let A := ⌊(M : ℝ) * a⌋₊
  let K := ⌊(M : ℝ) * c⌋₊
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hA : (A : ℝ) ≤ (M : ℝ) * a := Nat.floor_le (mul_nonneg hMr.le ha)
  have hK : (K : ℝ) ≤ (M : ℝ) * c := Nat.floor_le (mul_nonneg hMr.le hc.le)
  have hA' : (M : ℝ) * a < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK' : (M : ℝ) * c < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hAK : A + K ≤ M := by
    have hh := mul_le_mul_of_nonneg_left hac hMr.le
    have hh' : (A : ℝ) + K ≤ M := by nlinarith only [hA, hK, hh]
    exact_mod_cast hh'
  have hAr : (A : ℝ) / M ≤ a := (div_le_iff₀ hMr).mpr (by nlinarith only [hA])
  have hKr : (K : ℝ) / M ≤ c := (div_le_iff₀ hMr).mpr (by nlinarith only [hK])
  have hroundA : a - (A : ℝ) / M < 1 / M := by
    rw [show a - (A : ℝ) / M = ((M : ℝ) * a - A) / M by field_simp]
    exact div_lt_div_of_pos_right (by linarith only [hA']) hMr
  have hroundK : c - (K : ℝ) / M < 1 / M := by
    rw [show c - (K : ℝ) / M = ((M : ℝ) * c - K) / M by field_simp]
    exact div_lt_div_of_pos_right (by linarith only [hK']) hMr
  refine ⟨A, K, Nat.floor_pos.mpr hcM, hAK, hAr, hKr, ?_, ?_⟩
  · linarith only [hAr, hKr]
  · rw [show (2 : ℝ) / M = 1 / M + 1 / M by ring]
    linarith only [hroundA, hroundK]

/-- A fixed scalar witness has profitable integer clocks on every
sufficiently long original grid. The cutoff precedes the grid and any
incidence source, and the actual coarse clock remains positive. -/
theorem exists_integer_full_ball_gain
    {h : ℝ → ℝ} {K sO sC γ κ a c G ε : ℝ}
    (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |h x - h y| ≤ K * |x - y|)
    (ha : 0 ≤ a) (hc : 0 < c) (hac : a + c ≤ 1) (hε : 0 < ε)
    (hgain : ∀ oP oQ u v p q r z : ℝ,
      0 ≤ oP → oP ≤ oQ → oQ ≤ a →
      0 ≤ u → u ≤ v → v ≤ 1 - a - c →
      u ≤ p → p ≤ q → q ≤ u + c → v ≤ r → r ≤ z → z ≤ v + c →
      G ≤ fullBallCost h sO sC γ κ a c oP oQ u v p q r z) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      ∃ A C : ℕ, 0 < C ∧ A + C ≤ M ∧ (A : ℝ) / M ≤ a ∧ (C : ℝ) / M ≤ c ∧
        ∀ oP oQ u v p q r z : ℝ,
          0 ≤ oP → oP ≤ oQ → oQ ≤ (A : ℝ) / M →
          0 ≤ u → u ≤ v → v ≤ 1 - (A : ℝ) / M - (C : ℝ) / M →
          u ≤ p → p ≤ q → q ≤ u + (C : ℝ) / M →
          v ≤ r → r ≤ z → z ≤ v + (C : ℝ) / M →
          G - ε ≤ fullBallCost h sO sC γ κ ((A : ℝ) / M) ((C : ℝ) / M)
            oP oQ u v p q r z := by
  let Q := 2 * K + 2 * |κ| + 1
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 1 (max (1 / c) (2 * Q / ε)))
  have hM₀pos : 0 < M₀ := by
    have hh := (le_max_left (1 : ℝ) _).trans_lt hM₀
    have hh' : (0 : ℝ) < M₀ := lt_trans zero_lt_one hh
    exact_mod_cast hh'
  refine ⟨M₀, hM₀pos, ?_⟩
  intro M hMM
  have hM : 0 < M := hM₀pos.trans_le hMM
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMl : max 1 (max (1 / c) (2 * Q / ε)) ≤ (M : ℝ) :=
    hM₀.le.trans (Nat.cast_le.mpr hMM)
  have hcM : 1 ≤ (M : ℝ) * c :=
    (div_le_iff₀ hc).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hMl)
  have herror : Q * (2 / (M : ℝ)) ≤ ε := by
    have hh : 2 * Q / ε ≤ (M : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hMl
    have hh' := (div_le_iff₀ hε).mp hh
    rw [show Q * (2 / (M : ℝ)) = (2 * Q) / M by ring]
    apply (div_le_iff₀ hMr).mpr
    nlinarith only [hh']
  obtain ⟨A, C, hC, hAC, hAa, hCc, _hδ, hδerr⟩ := exists_integer_tube_clocks ha hc hac hM hcM
  refine ⟨A, C, hC, hAC, hAa, hCc, ?_⟩
  have hδprice := (mul_le_mul_of_nonneg_left hδerr hQ).trans herror
  have hgain' := full_ball_gain_round_down hK hlip
    (show (0 : ℝ) ≤ (A : ℝ) / M by positivity) hAa
    (show (0 : ℝ) ≤ (C : ℝ) / M by positivity) hCc hac hgain
  intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hg := hgain' oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  dsimp only [Q] at hδprice
  linarith only [hg, hδprice]

end Submission.Obl.br3_ren_wang.WeightedChart
