-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ContactProfileCost.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ContactProfileCost.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ContactProfileCost.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.UnequalPencilCost
import Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileGridAmplification

/-!
An outer point-ball shift can expose a point excess at a prescribed
pencil contact clock. The old excess at the outer ball is charged
explicitly and paid by a finite amplification step. No concavity of
the point profile is used.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- A coarse ordinary ball, followed by the complete tube cost on its
remaining point clock. The translated point profile starts at zero. -/
noncomputable def ballTubeCost (h : ℝ → ℝ)
    (k a c oP oQ u v p q r z : ℝ) : ℝ :=
  windowCost h k 0 a oP oQ +
    terminalNestedCost (fun t => h (a + t) - h a) k k (1 - a) c u v p q r z

/-- The global lower chord supplies the ordinary outer-ball baseline. -/
theorem windowCost_lower_of_baseline {h : ℝ → ℝ} {d k a p q : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (ha : a ≤ 1) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ a)
    (hzero : h 0 = 0)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t) :
    (d / 2 + k) * a ≤ windowCost h k 0 a p q := by
  have hp1 : p ≤ 1 := hpq.trans (hq.trans ha)
  have hq0 : 0 ≤ q := hp.trans hpq
  have hq1 : q ≤ 1 := hq.trans ha
  have hfp := hbase p ⟨hp, hp1⟩
  have hfq := hbase q ⟨hq0, hq1⟩
  have hleft := mul_nonneg hA hp
  have hright := mul_nonneg hB (sub_nonneg.mpr hq)
  unfold windowCost
  rw [hzero]
  nlinarith only [hfp, hfq, hleft, hright]

/-- A sufficiently amplified shifted excess pays the old point-ball
excess and leaves a strict gain in every full ball-and-tube cut cost. -/
theorem ballTubeCost_gap_of_amplification
    {h : ℝ → ℝ} {d k K ζ a c θ oP oQ u v p q r z : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (hK : 0 ≤ K) (hζ : 0 < ζ) (hζA : ζ ≤ d / 2 - k)
    (hζB : ζ ≤ (1 - d / 2 - k) / 2)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hoP : 0 ≤ oP) (hoPQ : oP ≤ oQ) (hoQ : oQ ≤ a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - a - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hzero : h 0 = 0)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hamp : (4 * (K + ζ) / ζ) * (h a - d * a) + θ ≤
      h (a + c) - d * (a + c)) :
    d / 2 + k + ζ * θ / (4 * (K + ζ)) ≤
      ballTubeCost h k a c oP oQ u v p q r z := by
  let H := fun t : ℝ => h (a + t) - d * a
  let E := h a - d * a
  let C := 4 * (K + ζ) / ζ
  let A := ζ / (4 * (K + ζ))
  have hKζ : 0 < K + ζ := add_pos_of_nonneg_of_pos hK hζ
  have hApos : 0 < A := by dsimp [A]; positivity
  have ha1 : a ≤ 1 := by linarith only [hac, hc]
  have hHbase : ∀ t ∈ Set.Icc (0 : ℝ) (1 - a), d * t ≤ H t := by
    intro t ht
    have hh := hbase (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [H]
    nlinarith only [hh]
  have hq0 : 0 ≤ q := hu.trans (hup.trans hpq)
  have hqL : q ≤ 1 - a := by linarith only [hq, huv, hv]
  have hHlip : |(H c - d * c) - (H q - d * q)| ≤ K * |c - q| := by
    have hh := hlip (a + c) ⟨by linarith, hac⟩
      (a + q) ⟨by linarith, by linarith only [hqL]⟩
    have he : a + c - (a + q) = c - q := by ring
    have he' : (H c - d * c) - (H q - d * q) =
        (h (a + c) - d * (a + c)) - (h (a + q) - d * (a + q)) := by
      dsimp only [H]
      ring
    rw [he']
    simpa only [he] using hh
  have hHexcess : d * c + (h (a + c) - d * (a + c)) ≤ H c := by
    dsimp only [H]
    nlinarith only []
  have hi := terminalNestedCost_gap hA hB hA hB hK hζ hζA hζB
    (show c ∈ Set.Icc 0 (1 - a) from ⟨hc, by linarith only [hac]⟩)
    hu huv hv hup hpq hq hvr hrz hz hHbase hHexcess hHlip
  have ho := windowCost_lower_of_baseline hA hB ha1 hoP hoPQ hoQ hzero hbase
  have hshift : terminalNestedCost (fun t => h (a + t) - h a)
      k k (1 - a) c u v p q r z =
        terminalNestedCost H k k (1 - a) c u v p q r z - E := by
    unfold terminalNestedCost unequalNestedCost windowCost H E
    ring
  have hcancel : A * C = 1 := by
    dsimp only [A, C]
    field_simp
  have hamp' : E + A * θ ≤ A * (h (a + c) - d * (a + c)) := by
    calc
      _ = A * (C * E + θ) := by rw [mul_add, ← mul_assoc, hcancel]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hamp hApos.le
  have hi' : (d / 2 + k) * (1 - a) + A * (h (a + c) - d * (a + c)) ≤
      terminalNestedCost H k k (1 - a) c u v p q r z := by
    convert hi using 1 <;> dsimp only [A] <;> ring
  have hf : d / 2 + k + A * θ ≤ windowCost h k 0 a oP oQ +
      terminalNestedCost H k k (1 - a) c u v p q r z - E := by
    nlinarith only [hi', ho, hamp']
  unfold ballTubeCost
  rw [hshift]
  convert hf using 1 <;> (try dsimp only [A]) <;> ring

/-- At any fixed sufficiently small pencil contact clock, every point
profile with a fixed excess has a uniformly profitable outer-ball shift.
Both the gain and the remaining chart length precede the point profile. -/
theorem exists_outer_ball_gain_on_meshes
    {d k K ζ θ c₀ : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (hK : 0 < K) (hζ : 0 < ζ) (hζA : ζ ≤ d / 2 - k)
    (hζB : ζ ≤ (1 - d / 2 - k) / 2)
    (hθ : 0 < θ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ e ℓ : ℝ, 0 < e ∧ 0 < ℓ ∧ ∀ c : ℝ, c₀ ≤ c → c ≤ 1 → K * c ≤ θ / 2 →
      ∀ h : ℝ → ℝ,
      h 0 = 0 → h 1 = d →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|) →
      (∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x) →
      ∃ a : ℝ, 0 ≤ a ∧ a + c ≤ 1 ∧ ℓ ≤ 1 - a - c ∧
        ∀ oP oQ u v p q r z : ℝ,
          0 ≤ oP → oP ≤ oQ → oQ ≤ a →
          0 ≤ u → u ≤ v → v ≤ 1 - a - c →
          u ≤ p → p ≤ q → q ≤ u + c →
          v ≤ r → r ≤ z → z ≤ v + c →
          d / 2 + k + e ≤ ballTubeCost h k a c oP oQ u v p q r z := by
  let C := 4 * (K + ζ) / ζ
  let M : ℕ := ⌊1 / c₀⌋₊
  let δ := θ / (4 * (M : ℝ) * C ^ M)
  let e := ζ * δ / (4 * (K + ζ))
  let ℓ := δ / K
  have hKζ : 0 < K + ζ := add_pos hK hζ
  have hC : 1 ≤ C := by
    dsimp only [C]
    apply (le_div_iff₀ hζ).mpr
    linarith only [hK, hζ]
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hM : 0 < M := Nat.floor_pos.mpr ((le_div_iff₀ hc₀).mpr (by simpa using hc₀1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have hℓ : 0 < ℓ := div_pos hδ hK
  refine ⟨e, ℓ, he, hℓ, ?_⟩
  intro c hcc hc1 hmesh h hzero hone hbase hlip hexcess
  have hc : 0 < c := hc₀.trans_le hcc
  let E := fun t : ℝ => h t - d * t
  have hEzero : E 0 = 0 := by simp only [E, hzero, mul_zero, sub_self]
  have hEone : E 1 = 0 := by simp only [E, hone, mul_one, sub_self]
  obtain ⟨j, hjM, hjc, hj⟩ :=
    Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileGridAmplification.exists_grid_amplification_on_meshes E
      hc₀ hcc hc1 hK.le hC hθ hmesh hEzero hlip (by
        obtain ⟨x, hx, hh⟩ := hexcess
        exact ⟨x, hx, by dsimp only [E]; linarith only [hh]⟩)
  let a := (j : ℝ) * c
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hc.le
  have hac : a + c ≤ 1 := by
    simpa only [a, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hjc
  have ha1 : a ≤ 1 := by linarith only [hac, hc]
  have hEa : 0 ≤ E a := sub_nonneg.mpr (hbase a ⟨ha, ha1⟩)
  have hamp : C * E a + δ ≤ E (a + c) := by
    have heq : (((j + 1 : ℕ) : ℝ) * c) = a + c := by
      dsimp only [a]
      push_cast
      ring
    change δ ≤ E (((j + 1 : ℕ) : ℝ) * c) - C * E a at hj
    rw [heq] at hj
    linarith only [hj]
  have hEnext : δ ≤ E (a + c) :=
    (le_add_of_nonneg_left (mul_nonneg hCpos.le hEa)).trans hamp
  have hremain : ℓ ≤ 1 - a - c := by
    have hloc := (le_abs_self (E (a + c) - E 1)).trans
      (hlip (a + c) ⟨by linarith, hac⟩ 1 ⟨zero_le_one, le_rfl⟩)
    rw [hEone, sub_zero, abs_of_nonpos (sub_nonpos.mpr hac)] at hloc
    dsimp only [ℓ]
    apply (div_le_iff₀ hK).mpr
    nlinarith only [hEnext, hloc]
  refine ⟨a, ha, hac, hremain, ?_⟩
  intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  exact ballTubeCost_gap_of_amplification hA hB hK.le hζ hζA hζB ha hc.le hac
    hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz hzero hbase hlip hamp

/-- Fixed contact-clock specialization of the uniform mesh theorem. -/
theorem exists_outer_ball_gain
    {d k K ζ θ c : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (hK : 0 < K) (hζ : 0 < ζ) (hζA : ζ ≤ d / 2 - k)
    (hζB : ζ ≤ (1 - d / 2 - k) / 2)
    (hθ : 0 < θ) (hc : 0 < c) (hc1 : c ≤ 1) (hmesh : K * c ≤ θ / 2) :
    ∃ e ℓ : ℝ, 0 < e ∧ 0 < ℓ ∧ ∀ h : ℝ → ℝ,
      h 0 = 0 → h 1 = d →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|) →
      (∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x) →
      ∃ a : ℝ, 0 ≤ a ∧ a + c ≤ 1 ∧ ℓ ≤ 1 - a - c ∧
        ∀ oP oQ u v p q r z : ℝ,
          0 ≤ oP → oP ≤ oQ → oQ ≤ a →
          0 ≤ u → u ≤ v → v ≤ 1 - a - c →
          u ≤ p → p ≤ q → q ≤ u + c →
          v ≤ r → r ≤ z → z ≤ v + c →
          d / 2 + k + e ≤ ballTubeCost h k a c oP oQ u v p q r z := by
  obtain ⟨e, ℓ, he, hℓ, hh⟩ := exists_outer_ball_gain_on_meshes hA hB hK hζ
    hζA hζB hθ hc hc1
  exact ⟨e, ℓ, he, hℓ, hh c le_rfl hc1 hmesh⟩

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
