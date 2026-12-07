import ChallengeDeps
import Submission.Helpers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Submission


/-- The key inequality: for an admissible `f` and all positive `x y`,
`|h x - h y| * (f x + x + y + f y) ≤ (x - f y)^2` where `h t = f t - t`. -/
private lemma key_ineq (f : PositiveReal → PositiveReal) (hf : IsAdmissible f)
    (x y : PositiveReal) :
    |((f x : ℝ) - (x:ℝ)) - ((f y : ℝ) - (y:ℝ))| *
      ((f x : ℝ) + (x:ℝ) + (y:ℝ) + (f y : ℝ)) ≤ ((x:ℝ) - (f y : ℝ))^2 := by
  obtain ⟨h1, h2⟩ := hf x y
  have hX : (0:ℝ) < (x:ℝ) := x.2
  have hY : (0:ℝ) < (y:ℝ) := y.2
  have hFX : (0:ℝ) < (f x : ℝ) := (f x).2
  have hFY : (0:ℝ) < (f y : ℝ) := (f y).2
  have ha : (0:ℝ) ≤ ((x:ℝ)^2 + (f y:ℝ)^2)/2 := by positivity
  have hb : (0:ℝ) ≤ ((f x : ℝ) + (y:ℝ))/2 := by positivity
  have hsq1 : ((f x : ℝ) + (y:ℝ))^2 ≤ 2*(x:ℝ)^2 + 2*(f y:ℝ)^2 := by
    have hs : (Real.sqrt (((x:ℝ)^2 + (f y:ℝ)^2)/2))^2 = ((x:ℝ)^2 + (f y:ℝ)^2)/2 :=
      Real.sq_sqrt ha
    have hbb : (((f x : ℝ) + (y:ℝ))/2) * (((f x : ℝ) + (y:ℝ))/2) ≤
        Real.sqrt (((x:ℝ)^2 + (f y:ℝ)^2)/2) * Real.sqrt (((x:ℝ)^2 + (f y:ℝ)^2)/2) :=
      mul_self_le_mul_self hb h1
    nlinarith [hbb, hs]
  have hsq2 : 4*(x:ℝ)*(f y:ℝ) ≤ ((f x : ℝ) + (y:ℝ))^2 := by
    have hc : (0:ℝ) ≤ (x:ℝ)*(f y:ℝ) := by positivity
    have hs : (Real.sqrt ((x:ℝ)*(f y:ℝ)))^2 = (x:ℝ)*(f y:ℝ) := Real.sq_sqrt hc
    have hbb : Real.sqrt ((x:ℝ)*(f y:ℝ)) * Real.sqrt ((x:ℝ)*(f y:ℝ)) ≤
        (((f x : ℝ) + (y:ℝ))/2) * (((f x : ℝ) + (y:ℝ))/2) :=
      mul_self_le_mul_self (Real.sqrt_nonneg _) h2
    nlinarith [hbb, hs]
  have hmain : |((f x:ℝ)+(y:ℝ))^2 - ((x:ℝ)+(f y:ℝ))^2| ≤ ((x:ℝ)-(f y:ℝ))^2 := by
    rw [abs_le]
    constructor <;> nlinarith [hsq1, hsq2]
  have hfac : ((f x:ℝ)+(y:ℝ))^2 - ((x:ℝ)+(f y:ℝ))^2
      = (((f x : ℝ) - (x:ℝ)) - ((f y : ℝ) - (y:ℝ))) *
        ((f x : ℝ) + (x:ℝ) + (y:ℝ) + (f y : ℝ)) := by
    ring
  have hpos : (0:ℝ) < (f x : ℝ) + (x:ℝ) + (y:ℝ) + (f y : ℝ) := by linarith
  rw [hfac, abs_mul, abs_of_pos hpos] at hmain
  exact hmain

/-- `h (f y) = h y`. -/
private lemma h_fix (f : PositiveReal → PositiveReal) (hf : IsAdmissible f)
    (y : PositiveReal) :
    (f (f y) : ℝ) - (f y : ℝ) = (f y : ℝ) - (y:ℝ) := by
  have h := key_ineq f hf (f y) y
  have h0 : ((f y : ℝ) - (f y : ℝ))^2 = 0 := by ring
  have h' : |((f (f y):ℝ) - (f y:ℝ)) - ((f y:ℝ) - (y:ℝ))| *
      ((f (f y) : ℝ) + (f y : ℝ) + (y:ℝ) + (f y : ℝ)) ≤ 0 := by
    simpa [h0] using h
  have hS : (0:ℝ) < (f (f y) : ℝ) + (f y : ℝ) + (y:ℝ) + (f y : ℝ) := by
    have h1 := (f (f y)).2
    have h2 := (f y).2
    have h3 := y.2
    linarith
  have hzero : |((f (f y):ℝ) - (f y:ℝ)) - ((f y:ℝ) - (y:ℝ))| = 0 := by
    have hge : (0:ℝ) ≤ |((f (f y):ℝ) - (f y:ℝ)) - ((f y:ℝ) - (y:ℝ))| *
        ((f (f y) : ℝ) + (f y : ℝ) + (y:ℝ) + (f y : ℝ)) :=
      mul_nonneg (abs_nonneg _) (le_of_lt hS)
    have heq : |((f (f y):ℝ) - (f y:ℝ)) - ((f y:ℝ) - (y:ℝ))| *
        ((f (f y) : ℝ) + (f y : ℝ) + (y:ℝ) + (f y : ℝ)) = 0 := le_antisymm h' hge
    rcases mul_eq_zero.mp heq with hh | hh
    · exact hh
    · exact absurd hh (ne_of_gt hS)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- `h` is constant along iterates `f^[n] z`. -/
private lemma H_iter (f : PositiveReal → PositiveReal)
    (hfix : ∀ y : PositiveReal, (f (f y):ℝ) - (f y:ℝ) = (f y:ℝ) - (y:ℝ))
    (z : PositiveReal) :
    ∀ n : ℕ, (f (f^[n] z) : ℝ) - ((f^[n] z : PositiveReal) : ℝ) = (f z:ℝ) - (z:ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hfix (f^[n] z)).trans ih

/-- The value of iterates. -/
private lemma iter_val (f : PositiveReal → PositiveReal)
    (hfix : ∀ y : PositiveReal, (f (f y):ℝ) - (f y:ℝ) = (f y:ℝ) - (y:ℝ))
    (z : PositiveReal) :
    ∀ n : ℕ, ((f^[n] z : PositiveReal) : ℝ) = (z:ℝ) + n * ((f z:ℝ)-(z:ℝ)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 := H_iter f hfix z n
      have h2 : ((f (f^[n] z) : PositiveReal) : ℝ) =
          ((f^[n] z : PositiveReal) : ℝ) + ((f z:ℝ)-(z:ℝ)) := by linarith
      rw [h2, ih]
      push_cast
      ring

/-- `h ≥ 0`. -/
private lemma h_nonneg (f : PositiveReal → PositiveReal) (hf : IsAdmissible f)
    (x : PositiveReal) : 0 ≤ (f x : ℝ) - (x:ℝ) := by
  have hfix : ∀ y : PositiveReal, (f (f y):ℝ) - (f y:ℝ) = (f y:ℝ) - (y:ℝ) :=
    fun y => h_fix f hf y
  by_contra hcon
  push_neg at hcon
  set a : ℝ := (f x : ℝ) - (x:ℝ) with ha
  have ha_neg : a < 0 := hcon
  obtain ⟨n, hn⟩ := exists_nat_gt ((x:ℝ) / (-a))
  have hval : ((f^[n] x : PositiveReal) : ℝ) = (x:ℝ) + n * a := by
    rw [iter_val f hfix x n, ha]
  have hpos : (0:ℝ) < ((f^[n] x : PositiveReal) : ℝ) := (f^[n] x).2
  have hlt : (x:ℝ) + n * a < 0 := by
    have h2 : (x:ℝ) < (n:ℝ) * (-a) := (div_lt_iff₀ (by linarith : (0:ℝ) < -a)).mp hn
    nlinarith
  linarith

/-- Two distinct positive values of `h` cannot both occur. -/
private lemma h_pos_eq (f : PositiveReal → PositiveReal) (hf : IsAdmissible f)
    {x y : PositiveReal}
    (hx : 0 < (f x:ℝ) - (x:ℝ)) (hy : 0 < (f y:ℝ) - (y:ℝ)) :
    (f x:ℝ) - (x:ℝ) = (f y:ℝ) - (y:ℝ) := by
  have hfix : ∀ z : PositiveReal, (f (f z):ℝ) - (f z:ℝ) = (f z:ℝ) - (z:ℝ) :=
    fun z => h_fix f hf z
  by_contra hne
  set a : ℝ := (f x : ℝ) - (x:ℝ) with ha
  set b : ℝ := (f y : ℝ) - (y:ℝ) with hb
  have ha_pos : 0 < a := hx
  have hb_pos : 0 < b := hy
  have hne' : a ≠ b := hne
  have hd_pos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne')
  set c : ℝ := (x:ℝ) - (y:ℝ) - b with hc
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((-c)/a)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (b^2 / (8 * (|a - b|) * a))
  set n : ℕ := max N1 N2 with hn
  have hn1 : (N1:ℝ) ≤ (n:ℝ) := by
    have h : N1 ≤ n := by rw [hn]; exact le_max_left _ _
    exact_mod_cast h
  have hn2 : (N2:ℝ) ≤ (n:ℝ) := by
    have h : N2 ≤ n := by rw [hn]; exact le_max_right _ _
    exact_mod_cast h
  have hcpos : 0 < c + (n:ℝ) * a := by
    have h2 : -c < (N1:ℝ) * a := (div_lt_iff₀ ha_pos).mp hN1
    nlinarith
  set t : ℝ := (c + (n:ℝ) * a) / b with ht
  have ht_pos : 0 < t := by rw [ht]; positivity
  set m : ℕ := Nat.floor (t + 1/2) with hm
  have hm_ub : (m:ℝ) ≤ t + 1/2 := Nat.floor_le (by linarith)
  have hm_lb : t + 1/2 < (m:ℝ) + 1 := Nat.lt_floor_add_one (t + 1/2)
  have hm_abs : |t - (m:ℝ)| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith
  have hbound : |c + (n:ℝ) * a - (m:ℝ) * b| ≤ b/2 := by
    have h1 : c + (n:ℝ)*a - (m:ℝ)*b = b * (t - (m:ℝ)) := by
      rw [ht]
      field_simp
    rw [h1, abs_mul, abs_of_pos hb_pos]
    nlinarith [hm_abs]
  have hkey := key_ineq f hf (f^[n] x) (f^[m] y)
  have hHx : (f (f^[n] x) : ℝ) - ((f^[n] x : PositiveReal) : ℝ) = a := by
    rw [H_iter f hfix x n, ha]
  have hHy : (f (f^[m] y) : ℝ) - ((f^[m] y : PositiveReal) : ℝ) = b := by
    rw [H_iter f hfix y m, hb]
  have hVx : ((f^[n] x : PositiveReal) : ℝ) = (x:ℝ) + (n:ℝ) * a := by
    rw [iter_val f hfix x n, ha]
  have hVy : ((f^[m] y : PositiveReal) : ℝ) = (y:ℝ) + (m:ℝ) * b := by
    rw [iter_val f hfix y m, hb]
  have hfx : (f (f^[n] x) : ℝ) = ((f^[n] x : PositiveReal) : ℝ) + a := by linarith
  have hfy : (f (f^[m] y) : ℝ) = ((f^[m] y : PositiveReal) : ℝ) + b := by linarith
  rw [hHx, hHy] at hkey
  have hLHS_ge : (|a-b|) * (2 * (n:ℝ) * a) ≤ (|a-b|) *
      ((f (f^[n] x) : ℝ) + ((f^[n] x : PositiveReal) : ℝ) +
        ((f^[m] y : PositiveReal) : ℝ) + (f (f^[m] y) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [hfx, hfy, hVx, hVy]
    nlinarith [x.2, y.2, (Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ)), (Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))]
  have hRHS_le : (((f^[n] x : PositiveReal) : ℝ) - (f (f^[m] y) : ℝ))^2 ≤ b^2/4 := by
    rw [hVx, hfy, hVy]
    have h1 : ((x:ℝ) + (n:ℝ)*a) - ((y:ℝ) + (m:ℝ)*b + b) = c + (n:ℝ)*a - (m:ℝ)*b := by
      rw [hc]; ring
    rw [h1]
    have h2 : |c + (n:ℝ)*a - (m:ℝ)*b|^2 ≤ (b/2)^2 := by
      have h3 : |c + (n:ℝ)*a - (m:ℝ)*b| * |c + (n:ℝ)*a - (m:ℝ)*b| ≤ (b/2) * (b/2) :=
        mul_self_le_mul_self (abs_nonneg _) hbound
      nlinarith
    rw [sq_abs (c + (n:ℝ) * a - (m:ℝ) * b)] at h2
    nlinarith
  have hbig : b^2/4 < (|a-b|) * (2 * (n:ℝ) * a) := by
    have h2 : 0 < 8 * (|a-b|) * a := by positivity
    have h3 : b^2 < (N2:ℝ) * (8 * (|a-b|) * a) := (div_lt_iff₀ h2).mp hN2
    have h4 : (N2:ℝ) * (8 * (|a-b|) * a) ≤ (n:ℝ) * (8 * (|a-b|) * a) :=
      mul_le_mul_of_nonneg_right hn2 (le_of_lt h2)
    nlinarith
  have hchain : (|a-b|) * (2 * (n:ℝ) * a) ≤ b^2/4 :=
    le_trans hLHS_ge (le_trans hkey hRHS_le)
  linarith

/-- Total version of `f t - t` on the reals. -/
private noncomputable def Hf (f : PositiveReal → PositiveReal) (t : ℝ) : ℝ :=
  if h : 0 < t then (f ⟨t, h⟩ : ℝ) - t else 0

private lemma Hf_of_pos (f : PositiveReal → PositiveReal) {t : ℝ} (h : 0 < t) :
    Hf f t = (f ⟨t, h⟩ : ℝ) - t := dif_pos h

private lemma Hf_subtype (f : PositiveReal → PositiveReal) (x : PositiveReal) :
    Hf f (x:ℝ) = (f x : ℝ) - (x:ℝ) := by
  rw [Hf_of_pos f x.2]

/-- The key inequality in terms of `Hf`. -/
private lemma keyHf (f : PositiveReal → PositiveReal) (hf : IsAdmissible f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |Hf f s - Hf f t| * (Hf f s + Hf f t + 2*s + 2*t) ≤ (s - Hf f t - t)^2 := by
  have h := key_ineq f hf ⟨s, hs⟩ ⟨t, ht⟩
  have h1 : Hf f s = (f ⟨s, hs⟩ : ℝ) - s := Hf_of_pos f hs
  have h2 : Hf f t = (f ⟨t, ht⟩ : ℝ) - t := Hf_of_pos f ht
  rw [h1, h2]
  convert h using 2 <;> ring

/-- If `h` has a zero, then `h` is identically zero. -/
private lemma h_zero_all (f : PositiveReal → PositiveReal) (hf : IsAdmissible f)
    {y0 : PositiveReal} (hy0 : Hf f (y0:ℝ) = 0) :
    ∀ x : PositiveReal, Hf f (x:ℝ) = 0 := by
  have hnn : ∀ z : PositiveReal, 0 ≤ Hf f (z:ℝ) := by
    intro z; rw [Hf_subtype]; exact h_nonneg f hf z
  have hpe : ∀ z w : PositiveReal, 0 < (f z:ℝ) - (z:ℝ) → 0 < (f w:ℝ) - (w:ℝ) →
      (f z:ℝ) - (z:ℝ) = (f w:ℝ) - (w:ℝ) := fun z w => h_pos_eq f hf
  have key : ∀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t),
      |Hf f s - Hf f t| * (Hf f s + Hf f t + 2*s + 2*t) ≤ (s - Hf f t - t)^2 :=
    fun s t hs ht => keyHf f hf hs ht
  by_contra hcon
  push_neg at hcon
  obtain ⟨x0, hx0⟩ := hcon
  have hx0pos : 0 < Hf f (x0:ℝ) := lt_of_le_of_ne (hnn x0) (Ne.symm hx0)
  set a : ℝ := Hf f (x0:ℝ) with ha
  have ha_pos : 0 < a := hx0pos
  have hval : ∀ z : PositiveReal, Hf f (z:ℝ) = 0 ∨ Hf f (z:ℝ) = a := by
    intro z
    rcases eq_or_lt_of_le (hnn z) with h | h
    · exact Or.inl h.symm
    · right
      have hz : 0 < (f z:ℝ) - (z:ℝ) := by rw [← Hf_subtype f z]; exact h
      have hx0' : 0 < (f x0:ℝ) - (x0:ℝ) := by rw [← Hf_subtype f x0]; exact hx0pos
      rw [Hf_subtype f z, hpe z x0 hz hx0', ← Hf_subtype f x0]
  have hUopen : IsOpen {t : ℝ | 0 < t ∧ Hf f t = 0} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨htpos, htH⟩ := ht
    have hbound : ∀ s : ℝ, 0 < s → Hf f s * (2*t) ≤ (s - t)^2 := by
      intro s hs
      have hk := key s t hs htpos
      rw [htH, sub_zero, sub_zero] at hk
      have hnn_s : 0 ≤ Hf f s := by rw [Hf_of_pos f hs]; exact h_nonneg f hf ⟨s, hs⟩
      rw [abs_of_nonneg hnn_s] at hk
      have hle : Hf f s * (2*t) ≤ Hf f s * (Hf f s + 0 + 2*s + 2*t) := by
        apply mul_le_mul_of_nonneg_left _ hnn_s
        linarith
      linarith
    set δ : ℝ := min (t/2) (Real.sqrt (2*t*a)/2) with hδ
    have hδpos : 0 < δ := by
      rw [hδ]
      apply lt_min (by linarith)
      have h2 : 0 < Real.sqrt (2*t*a) := Real.sqrt_pos.mpr (by nlinarith)
      linarith
    have hδ2 : δ^2 < 2*t*a := by
      have h1 : δ ≤ Real.sqrt (2*t*a)/2 := by rw [hδ]; exact min_le_right _ _
      have h2 : (Real.sqrt (2*t*a))^2 = 2*t*a := Real.sq_sqrt (by nlinarith)
      nlinarith [Real.sqrt_nonneg (2*t*a)]
    have hδt : δ ≤ t/2 := by rw [hδ]; exact min_le_left _ _
    refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)) ?_
    intro s hs
    rw [Set.mem_Ioo] at hs
    obtain ⟨hsl, hsr⟩ := hs
    have hspos : 0 < s := by linarith
    have h1 : |s - t| < δ := by rw [abs_lt]; constructor <;> linarith
    have hsq : (s - t)^2 < 2*t*a := by
      have h2 : |s - t|^2 < δ^2 := by nlinarith [abs_nonneg (s - t)]
      rw [sq_abs (s - t)] at h2
      linarith
    have hb := hbound s hspos
    have h2t : (0:ℝ) < 2*t := by linarith
    have hlt : Hf f s < a := by
      have hlt2 : Hf f s * (2*t) < a * (2*t) := by nlinarith
      exact lt_of_mul_lt_mul_right hlt2 (le_of_lt h2t)
    rcases hval ⟨s, hspos⟩ with h | h
    · exact ⟨hspos, h⟩
    · rw [h] at hlt; linarith
  have hVopen : IsOpen {t : ℝ | 0 < t ∧ Hf f t = a} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨htpos, htH⟩ := ht
    have hsqr : a < Real.sqrt (a*(2*t+a)) := by
      have h3 : Real.sqrt (a^2) < Real.sqrt (a*(2*t+a)) := by
        apply Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      rwa [Real.sqrt_sq (le_of_lt ha_pos)] at h3
    set δ : ℝ := min (t/2) ((Real.sqrt (a*(2*t+a)) - a)/2) with hδ
    have hδpos : 0 < δ := by
      rw [hδ]
      apply lt_min (by linarith)
      linarith
    have hδt : δ ≤ t/2 := by rw [hδ]; exact min_le_left _ _
    have hδa : δ ≤ (Real.sqrt (a*(2*t+a)) - a)/2 := by rw [hδ]; exact min_le_right _ _
    refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)) ?_
    intro s hs
    rw [Set.mem_Ioo] at hs
    obtain ⟨hsl, hsr⟩ := hs
    have hspos : 0 < s := by linarith
    refine ⟨hspos, ?_⟩
    rcases hval ⟨s, hspos⟩ with h | h
    · exfalso
      have hk := key s t hspos htpos
      rw [h, htH] at hk
      have h8 : |(0:ℝ) - a| = a := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [h8] at hk
      have h9 : a*(2*t+a) ≤ a*(a+2*s+2*t) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ha_pos)
      have h4 : |s - t| + a < Real.sqrt (a*(2*t+a)) := by
        have h4a : |s - t| < δ := by rw [abs_lt]; constructor <;> linarith
        linarith
      have h5 : |s - a - t| ≤ |s - t| + a := by
        have h6 : s - a - t = (s - t) - a := by ring
        rw [h6, abs_sub_le_iff]
        constructor <;> nlinarith [le_abs_self (s - t), neg_le_abs (s - t),
          abs_nonneg (s - t)]
      have h6 : (s - a - t)^2 < a*(2*t+a) := by
        have h7 : |s - a - t|^2 < (Real.sqrt (a*(2*t+a)))^2 := by
          nlinarith [abs_nonneg (s - a - t)]
        rw [sq_abs (s - a - t), Real.sq_sqrt (by nlinarith)] at h7
        linarith
      nlinarith
    · exact h
  have hdisj : Disjoint {t : ℝ | 0 < t ∧ Hf f t = 0} {t : ℝ | 0 < t ∧ Hf f t = a} := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    obtain ⟨-, h1⟩ := ht1
    obtain ⟨-, h2⟩ := ht2
    rw [h1] at h2
    linarith
  have hcover : Set.Ioi (0:ℝ) ⊆
      {t : ℝ | 0 < t ∧ Hf f t = 0} ∪ {t : ℝ | 0 < t ∧ Hf f t = a} := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [Set.mem_union]
    rcases hval ⟨t, ht⟩ with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hUne : ({t : ℝ | 0 < t ∧ Hf f t = 0} : Set ℝ).Nonempty := ⟨(y0:ℝ), y0.2, hy0⟩
  have hVne : ({t : ℝ | 0 < t ∧ Hf f t = a} : Set ℝ).Nonempty := ⟨(x0:ℝ), x0.2, ha.symm⟩
  have hres := IsPreconnected.subset_or_subset hUopen hVopen hdisj hcover
    (isPreconnected_Ioi (a := (0:ℝ)))
  rcases hres with h | h
  · obtain ⟨v, hvpos, hv⟩ := hVne
    have hvU : v ∈ {t : ℝ | 0 < t ∧ Hf f t = 0} := h (Set.mem_Ioi.mpr hvpos)
    exact (Set.disjoint_left.mp hdisj hvU) ⟨hvpos, hv⟩
  · obtain ⟨u, hu⟩ := hUne
    have huV : u ∈ {t : ℝ | 0 < t ∧ Hf f t = a} := h (Set.mem_Ioi.mpr hu.1)
    exact absurd huV.2 (by rw [hu.2]; linarith)

/-- `h` is constant, with nonnegative value. -/
private lemma h_const (f : PositiveReal → PositiveReal) (hf : IsAdmissible f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : PositiveReal, (f x : ℝ) = (x:ℝ) + c := by
  have hnn : ∀ z : PositiveReal, 0 ≤ Hf f (z:ℝ) := by
    intro z; rw [Hf_subtype]; exact h_nonneg f hf z
  have hpeH : ∀ z w : PositiveReal, 0 < Hf f (z:ℝ) → 0 < Hf f (w:ℝ) →
      Hf f (z:ℝ) = Hf f (w:ℝ) := by
    intro z w hz' hw'
    have h1 := Hf_subtype f z
    have h2 := Hf_subtype f w
    rw [h1, h2]
    exact h_pos_eq f hf (by rw [← h1]; exact hz') (by rw [← h2]; exact hw')
  by_cases hz : ∃ y : PositiveReal, Hf f (y:ℝ) = 0
  · obtain ⟨y, hy⟩ := hz
    have hall := h_zero_all f hf hy
    refine ⟨0, le_refl 0, fun x => ?_⟩
    have h := hall x
    rw [Hf_subtype] at h
    linarith
  · push_neg at hz
    have hpos : ∀ z : PositiveReal, 0 < Hf f (z:ℝ) :=
      fun z => lt_of_le_of_ne (hnn z) (Ne.symm (hz z))
    refine ⟨Hf f ((1:ℝ)), hnn ⟨1, one_pos⟩, fun x => ?_⟩
    have h := hpeH x ⟨1, one_pos⟩ (hpos x) (hpos ⟨1, one_pos⟩)
    rw [Hf_subtype f x] at h
    linarith

theorem main_theorem (f : PositiveReal → PositiveReal) :
    IsAdmissible f ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x : PositiveReal, (f x : ℝ) = (x : ℝ) + c := by
  constructor
  · exact h_const f
  · rintro ⟨c, hc0, hcf⟩ x y
    have hfx : (f x : ℝ) = (x:ℝ) + c := hcf x
    have hfy : (f y : ℝ) = (y:ℝ) + c := hcf y
    have hx : (0:ℝ) < (x:ℝ) := x.2
    have hy : (0:ℝ) < (y:ℝ) := y.2
    constructor
    · rw [ge_iff_le, hfx, hfy]
      rw [Real.le_sqrt (show (0:ℝ) ≤ ((x:ℝ) + c + (y:ℝ))/2 by linarith)
        (show (0:ℝ) ≤ ((x:ℝ)^2 + ((y:ℝ)+c)^2)/2 by positivity)]
      nlinarith [sq_nonneg ((x:ℝ) - ((y:ℝ) + c))]
    · rw [ge_iff_le, hfx, hfy]
      calc Real.sqrt ((x:ℝ) * ((y:ℝ)+c))
          ≤ Real.sqrt ((((x:ℝ) + c + (y:ℝ))/2)^2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [sq_nonneg ((x:ℝ) - ((y:ℝ) + c))]
        _ = ((x:ℝ) + c + (y:ℝ))/2 := Real.sqrt_sq (by linarith)

end Submission
