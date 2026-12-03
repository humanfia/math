import Submission.Obl.iharm_propagation_finite_laws.WalkTools
import Submission.Obl.iharm_propagation_finite_laws.Potentials

/-!
# Localization in a fitted frame after a mark

The mark at the integer level `m` (time `r = m * ε`) is the endpoint of the same
stopped walk with its lower level raised to `m`; once the mark is reached it is
frozen. In the frame of the mark, with slope `p = fp mark`, we follow the walk
through its normalized sheared displacement `disp` and its normalized time
`ntime = t / r`.

The bounded potential `fpot` is `1` outside the frame box (after the mark, with
`K ≤ ‖disp‖` or `16 ≤ ntime`) and `min 1 gpot` elsewhere, where `gpot` is the
quadratic travel potential of `Potentials.lean` divided by `K ^ 2`, plus `ntime / 16`,
after the mark, and its initial value before. It is a supermartingale up to the
energy cost `(K + 1) / K ^ 2 * energy`. Hence no auxiliary frozen walk and no
conditioning on the mark are needed: the probability of a lower hit whose terminal
point is not localized in the frame is at most
`initialPotential Cq K / K ^ 2 + 1 / 16 + (K + 1) / K ^ 2 * (energy budget)`.
-/

namespace Submission.Obl.iharm_propagation_finite_laws

open WalkTools Real

namespace Frames

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Core

variable (ε r K Cq : ℝ)

/-- The unbounded frame potential, for the frame `(X, r, p)`, at position `x` and
integer time `k`. -/
def gfr (X p x : E) (k : ℤ) : ℝ :=
  potential Cq K (r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p)) ((k : ℝ) * ε / r) / K ^ 2 +
    (k : ℝ) * ε / r / 16

variable {ε r K Cq}

theorem initialPotential_nonneg (hK : 0 ≤ K) : 0 ≤ initialPotential Cq K := by
  unfold initialPotential
  positivity

theorem gfr_nonneg (hK : 0 ≤ K) {X p x : E} {k : ℤ} (ht0 : 0 ≤ (k : ℝ) * ε / r)
    (ht16 : (k : ℝ) * ε / r ≤ 16) : 0 ≤ gfr ε r K Cq X p x k := by
  unfold gfr
  have h := norm_sq_le_potential (C := Cq) (x := r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p)) hK ht0
    ht16
  have h2 : 0 ≤ potential Cq K (r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p)) ((k : ℝ) * ε / r) :=
    (sq_nonneg _).trans h
  positivity

theorem one_le_gfr (hK : 0 < K) {X p x : E} {k : ℤ} (ht0 : 0 ≤ (k : ℝ) * ε / r)
    (ht16 : (k : ℝ) * ε / r ≤ 16)
    (hout : K ≤ ‖r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p)‖ ∨ 16 ≤ (k : ℝ) * ε / r) :
    1 ≤ gfr ε r K Cq X p x k := by
  unfold gfr
  have h := norm_sq_le_potential (C := Cq) (x := r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p)) hK.le
    ht0 ht16
  have hK2 : 0 < K ^ 2 := by positivity
  rcases hout with hout | hout
  · have hsq : K ^ 2 ≤ ‖r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p)‖ ^ 2 :=
      pow_le_pow_left₀ hK.le hout 2
    have h1 : 1 ≤ potential Cq K (r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p))
        ((k : ℝ) * ε / r) / K ^ 2 := by
      rw [le_div_iff₀ hK2]
      linarith
    have h2 : 0 ≤ (k : ℝ) * ε / r / 16 := by positivity
    linarith
  · have h1 : 0 ≤ potential Cq K (r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p))
        ((k : ℝ) * ε / r) / K ^ 2 := div_nonneg ((sq_nonneg _).trans h) hK2.le
    have h2 : 1 ≤ (k : ℝ) * ε / r / 16 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
      linarith
    linarith

/-- The one-step drift of the unbounded frame potential inside the frame box. -/
theorem gfr_step (hε : 0 < ε) (hr : 0 < r) (hεr : ε ≤ r) (hK : 0 < K)
    {X p x qpv qmv q0v : E} {k : ℤ} (hk : 1 ≤ k)
    (hin : ‖r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p)‖ < K) (ht : (k : ℝ) * ε / r < 16)
    (hq : ‖q0v - p‖ ≤ Cq * ((1 + log (K + 18)) ^ 2 + |log ((k : ℝ) * ε / r)|)) :
    (gfr ε r K Cq X p (x + ε • qpv) (k + 1) + gfr ε r K Cq X p (x - ε • qmv) (k - 1)) / 2 ≤
      gfr ε r K Cq X p x k + (K + 1) / K ^ 2 * (‖qpv - q0v‖ ^ 2 + ‖qmv - q0v‖ ^ 2) := by
  set y : E := r⁻¹ • (x - X - ((k : ℝ) * ε - r) • p) with hy
  set t : ℝ := (k : ℝ) * ε / r with ht_def
  set d : ℝ := ε / r with hd_def
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd0 : 0 ≤ d := div_nonneg hε.le hr.le
  have hd1 : d ≤ 1 := (div_le_one hr).mpr hεr
  have htpos : 0 < t := by
    rw [ht_def]
    have : 0 < (k : ℝ) * ε := mul_pos (by linarith) hε
    positivity
  have hdt : d ≤ t := by
    rw [hd_def, ht_def]
    apply div_le_div_of_nonneg_right _ hr.le
    nlinarith
  have hup : r⁻¹ • (x + ε • qpv - X - (((k + 1 : ℤ) : ℝ) * ε - r) • p) = y + d • (qpv - p) := by
    rw [hy, hd_def]
    push_cast
    rw [div_eq_inv_mul, ← smul_smul]
    simp only [← smul_add]
    congr 1
    simp only [add_mul, one_mul, smul_sub, sub_smul, add_smul]
    abel
  have hdn : r⁻¹ • (x - ε • qmv - X - (((k - 1 : ℤ) : ℝ) * ε - r) • p) = y - d • (qmv - p) := by
    rw [hy, hd_def]
    push_cast
    rw [div_eq_inv_mul, ← smul_smul]
    simp only [← smul_sub]
    congr 1
    simp only [sub_mul, one_mul, smul_sub, sub_smul]
    abel
  have htup : (((k + 1 : ℤ) : ℝ) * ε / r) = t + d := by
    rw [ht_def, hd_def]; push_cast; ring
  have htdn : (((k - 1 : ℤ) : ℝ) * ε / r) = t - d := by
    rw [ht_def, hd_def]; push_cast; ring
  have hpd := potential_drift (C := Cq) (R := K) (x := y) (qp := qpv - p) (qm := qmv - p)
    (q := q0v - p) hd0 hd1 htpos hdt ht.le hin.le hq
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hpd
  unfold gfr
  rw [hup, hdn, htup, htdn, ← hy, ← ht_def]
  have hK2 : 0 < K ^ 2 := by positivity
  have key : (potential Cq K (y + d • (qpv - p)) (t + d) / K ^ 2 + (t + d) / 16 +
      (potential Cq K (y - d • (qmv - p)) (t - d) / K ^ 2 + (t - d) / 16)) / 2 =
      (potential Cq K (y + d • (qpv - p)) (t + d) +
        potential Cq K (y - d • (qmv - p)) (t - d)) / 2 / K ^ 2 + t / 16 := by
    field_simp
    ring
  rw [key]
  have h2 : (potential Cq K (y + d • (qpv - p)) (t + d) +
        potential Cq K (y - d • (qmv - p)) (t - d)) / 2 / K ^ 2 ≤
      (potential Cq K y t + (K + 1) * (‖qpv - q0v‖ ^ 2 + ‖qmv - q0v‖ ^ 2)) / K ^ 2 :=
    div_le_div_of_nonneg_right hpd hK2.le
  have h3 : (potential Cq K y t + (K + 1) * (‖qpv - q0v‖ ^ 2 + ‖qmv - q0v‖ ^ 2)) / K ^ 2 =
      potential Cq K y t / K ^ 2 + (K + 1) / K ^ 2 * (‖qpv - q0v‖ ^ 2 + ‖qmv - q0v‖ ^ 2) := by
    ring
  linarith

/-- Capping a drift inequality at one. -/
theorem min_one_avg_le {a b g c : ℝ} (hc : 0 ≤ c) (h : (a + b) / 2 ≤ g + c) :
    (min 1 a + min 1 b) / 2 ≤ min 1 g + c := by
  rcases le_total g 1 with hg | hg
  · rw [min_eq_right hg]
    have := min_le_right 1 a
    have := min_le_right 1 b
    linarith
  · rw [min_eq_left hg]
    have := min_le_left 1 a
    have := min_le_left 1 b
    linarith

end Core

section Walk

variable (ε R : ℝ) (lo m hi : ℤ) (qp qm q0 : E × ℝ → E) (s₀ : E × ℤ) (fp : E × ℝ → E)
  (r K Cq : ℝ)

/-- The mark has been reached. -/
def reached (h : List Bool) : Prop := (StoppedWalk.run ε R m hi qp qm s₀ h).2 = m

/-- The normalized sheared displacement in the frame of the mark. -/
def disp (h : List Bool) : E :=
  r⁻¹ • ((StoppedWalk.run ε R lo hi qp qm s₀ h).1 - (StoppedWalk.run ε R m hi qp qm s₀ h).1 -
    (((StoppedWalk.run ε R lo hi qp qm s₀ h).2 : ℝ) * ε - r) •
      fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h)))

/-- The normalized time. -/
def ntime (h : List Bool) : ℝ := ((StoppedWalk.run ε R lo hi qp qm s₀ h).2 : ℝ) * ε / r

/-- After the mark and outside the frame box. -/
def outside (h : List Bool) : Prop :=
  reached ε R m hi qp qm s₀ h ∧
    (K ≤ ‖disp ε R lo m hi qp qm s₀ fp r h‖ ∨ 16 ≤ ntime ε R lo hi qp qm s₀ r h)

open Classical in
/-- The unbounded potential: the frame potential after the mark, its initial value
before. -/
def gpot (h : List Bool) : ℝ :=
  if reached ε R m hi qp qm s₀ h then
    gfr ε r K Cq (StoppedWalk.run ε R m hi qp qm s₀ h).1
      (fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h)))
      (StoppedWalk.run ε R lo hi qp qm s₀ h).1 (StoppedWalk.run ε R lo hi qp qm s₀ h).2
  else initialPotential Cq K / K ^ 2 + 1 / 16

open Classical in
/-- The bounded potential. -/
def fpot (h : List Bool) : ℝ :=
  if outside ε R lo m hi qp qm s₀ fp r K h then 1 else min 1 (gpot ε R lo m hi qp qm s₀ fp r K Cq h)

variable {ε R lo m hi qp qm q0 s₀ fp r K Cq}

theorem fpot_le_one (h : List Bool) : fpot ε R lo m hi qp qm s₀ fp r K Cq h ≤ 1 := by
  unfold fpot
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem fpot_congr {h h' : List Bool}
    (h1 : StoppedWalk.run ε R lo hi qp qm s₀ h' = StoppedWalk.run ε R lo hi qp qm s₀ h)
    (h2 : StoppedWalk.run ε R m hi qp qm s₀ h' = StoppedWalk.run ε R m hi qp qm s₀ h) :
    fpot ε R lo m hi qp qm s₀ fp r K Cq h' = fpot ε R lo m hi qp qm s₀ fp r K Cq h := by
  unfold fpot gpot outside reached disp ntime
  rw [h1, h2]

theorem live_of_live_m (hlom : lo ≤ m) {s : E × ℤ} (hl : StoppedWalk.live m hi R s) :
    StoppedWalk.live lo hi R s :=
  ⟨lt_of_le_of_lt hlom hl.1, hl.2.1, hl.2.2⟩

theorem not_live_of_eq {s : E × ℤ} (hs : s.2 = m) : ¬ StoppedWalk.live m hi R s := by
  intro hl
  have h := hl.1
  rw [hs] at h
  exact lt_irrefl _ h

/-- After the mark, the marked walk is frozen. -/
theorem run_m_cons_of_reached {h : List Bool} (hrch : reached ε R m hi qp qm s₀ h) (b : Bool) :
    StoppedWalk.run ε R m hi qp qm s₀ (b :: h) = StoppedWalk.run ε R m hi qp qm s₀ h :=
  StoppedWalk.next_of_not_live (not_live_of_eq hrch) b

/-- Before the mark, the marked walk is the original walk, strictly above the mark. -/
theorem run_m_eq_of_not_reached (hlom : lo ≤ m) (hm : m ≤ s₀.2) (hhi : s₀.2 ≤ hi)
    {h : List Bool} (hn : ¬ reached ε R m hi qp qm s₀ h) :
    StoppedWalk.run ε R m hi qp qm s₀ h = StoppedWalk.run ε R lo hi qp qm s₀ h ∧
      m < (StoppedWalk.run ε R lo hi qp qm s₀ h).2 := by
  rcases StoppedWalk.higher_lower_compare (ε := ε) (R := R) (qp := qp) (qm := qm) hlom
    ⟨hm, hhi⟩ h with h1 | h1
  · exact absurd h1 hn
  · refine ⟨h1, ?_⟩
    have hb := (StoppedWalk.run_time_bounds (ε := ε) (R := R) (qp := qp) (qm := qm)
      (lo := m) (hi := hi) ⟨hm, hhi⟩ h).1
    rw [← h1]
    exact lt_of_le_of_ne hb (fun he => hn he.symm)

theorem run_m_cons_of_not_reached (hlom : lo ≤ m) (hm : m ≤ s₀.2) (hhi : s₀.2 ≤ hi)
    {h : List Bool} (hn : ¬ reached ε R m hi qp qm s₀ h) (b : Bool) :
    StoppedWalk.run ε R m hi qp qm s₀ (b :: h) = StoppedWalk.run ε R lo hi qp qm s₀ (b :: h) := by
  obtain ⟨he, hlt⟩ := run_m_eq_of_not_reached hlom hm hhi hn
  change StoppedWalk.next ε R m hi qp qm b (StoppedWalk.run ε R m hi qp qm s₀ h) =
    StoppedWalk.next ε R lo hi qp qm b (StoppedWalk.run ε R lo hi qp qm s₀ h)
  rw [he]
  exact (StoppedWalk.next_eq_higher_lower hlom hlt.le hlt.ne' b).symm

theorem run_cons_of_not_live {h : List Bool}
    (hl : ¬ StoppedWalk.live lo hi R (StoppedWalk.run ε R lo hi qp qm s₀ h)) (b : Bool) :
    StoppedWalk.run ε R lo hi qp qm s₀ (b :: h) = StoppedWalk.run ε R lo hi qp qm s₀ h :=
  StoppedWalk.next_of_not_live hl b

theorem run_m_cons_of_not_live (hlom : lo ≤ m) (hm : m ≤ s₀.2) (hhi : s₀.2 ≤ hi)
    {h : List Bool}
    (hl : ¬ StoppedWalk.live lo hi R (StoppedWalk.run ε R lo hi qp qm s₀ h)) (b : Bool) :
    StoppedWalk.run ε R m hi qp qm s₀ (b :: h) = StoppedWalk.run ε R m hi qp qm s₀ h := by
  apply StoppedWalk.next_of_not_live
  intro hlm
  by_cases hrch : reached ε R m hi qp qm s₀ h
  · exact not_live_of_eq hrch hlm
  · obtain ⟨he, -⟩ := run_m_eq_of_not_reached hlom hm hhi hrch
    rw [he] at hlm
    exact hl (live_of_live_m hlom hlm)

theorem run_cons_true_of_live {h : List Bool}
    (hl : StoppedWalk.live lo hi R (StoppedWalk.run ε R lo hi qp qm s₀ h)) :
    StoppedWalk.run ε R lo hi qp qm s₀ (true :: h) =
      ((StoppedWalk.run ε R lo hi qp qm s₀ h).1 +
          ε • qp (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)),
        (StoppedWalk.run ε R lo hi qp qm s₀ h).2 + 1) := by
  change StoppedWalk.next ε R lo hi qp qm true (StoppedWalk.run ε R lo hi qp qm s₀ h) = _
  simp [StoppedWalk.next, hl]

theorem run_cons_false_of_live {h : List Bool}
    (hl : StoppedWalk.live lo hi R (StoppedWalk.run ε R lo hi qp qm s₀ h)) :
    StoppedWalk.run ε R lo hi qp qm s₀ (false :: h) =
      ((StoppedWalk.run ε R lo hi qp qm s₀ h).1 -
          ε • qm (StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)),
        (StoppedWalk.run ε R lo hi qp qm s₀ h).2 - 1) := by
  change StoppedWalk.next ε R lo hi qp qm false (StoppedWalk.run ε R lo hi qp qm s₀ h) = _
  simp [StoppedWalk.next, hl]

/-- Where the marked walk and the walk agree, the bounded potential has its initial
value: at the moment of marking the displacement is zero and the normalized time one. -/
theorem fpot_of_eq (hK : 0 < K) (hr : (m : ℝ) * ε = r) (hr0 : r ≠ 0) {h : List Bool}
    (he : StoppedWalk.run ε R m hi qp qm s₀ h = StoppedWalk.run ε R lo hi qp qm s₀ h) :
    fpot ε R lo m hi qp qm s₀ fp r K Cq h = min 1 (initialPotential Cq K / K ^ 2 + 1 / 16) := by
  by_cases hrch : reached ε R m hi qp qm s₀ h
  · have hk : (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = m := by rw [← he]; exact hrch
    have hd : disp ε R lo m hi qp qm s₀ fp r h = 0 := by
      simp only [disp, he, hk, hr, sub_self, zero_smul, smul_zero]
    have ht : ntime ε R lo hi qp qm s₀ r h = 1 := by
      simp only [ntime, hk, hr]
      exact div_self hr0
    have hout : ¬ outside ε R lo m hi qp qm s₀ fp r K h := by
      rintro ⟨-, h1 | h1⟩
      · rw [hd, norm_zero] at h1
        linarith
      · rw [ht] at h1
        norm_num at h1
    have hg : gpot ε R lo m hi qp qm s₀ fp r K Cq h = initialPotential Cq K / K ^ 2 + 1 / 16 := by
      have hd' : r⁻¹ • ((StoppedWalk.run ε R lo hi qp qm s₀ h).1 -
          (StoppedWalk.run ε R m hi qp qm s₀ h).1 -
          (((StoppedWalk.run ε R lo hi qp qm s₀ h).2 : ℝ) * ε - r) •
            fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))) = 0 := hd
      have ht' : ((StoppedWalk.run ε R lo hi qp qm s₀ h).2 : ℝ) * ε / r = 1 := ht
      simp only [gpot, if_pos hrch, gfr, hd', ht', potential_initial]
    simp only [fpot, if_neg hout, hg]
  · have hout : ¬ outside ε R lo m hi qp qm s₀ fp r K h := fun ho => hrch ho.1
    simp only [fpot, if_neg hout, gpot, if_neg hrch]

/-- The bounded frame potential is a supermartingale up to the energy cost. -/
theorem fpot_step (hε : 0 < ε) (hlo : 1 ≤ lo) (hlom : lo ≤ m) (hm : m < s₀.2)
    (hhi : s₀.2 ≤ hi) (hr : (m : ℝ) * ε = r) (hK : 0 < K)
    (hvel : ∀ (x₀ : E) (z : E × ℝ), ε < z.2 → z.2 ≤ 16 * r →
      ‖z.1 - x₀ - (z.2 - r) • fp (x₀, r)‖ ≤ K * r →
      ‖q0 z - fp (x₀, r)‖ ≤ Cq * ((1 + log (K + 18)) ^ 2 + |log (z.2 / r)|))
    (h : List Bool) :
    (fpot ε R lo m hi qp qm s₀ fp r K Cq (true :: h) +
        fpot ε R lo m hi qp qm s₀ fp r K Cq (false :: h)) / 2 ≤
      fpot ε R lo m hi qp qm s₀ fp r K Cq h +
        (K + 1) / K ^ 2 * StoppedWalk.energy ε R lo hi qp qm q0 s₀ h := by
  classical
  have hm1 : (1 : ℤ) ≤ m := hlo.trans hlom
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hr0 : 0 < r := by rw [← hr]; exact mul_pos (by linarith) hε
  have hεr : ε ≤ r := by rw [← hr]; nlinarith
  have hen := StoppedWalk.energy_nonneg ε R lo hi qp qm q0 s₀ h
  have hc : 0 ≤ (K + 1) / K ^ 2 * StoppedWalk.energy ε R lo hi qp qm q0 s₀ h := by positivity
  by_cases hl : StoppedWalk.live lo hi R (StoppedWalk.run ε R lo hi qp qm s₀ h)
  · by_cases hrch : reached ε R m hi qp qm s₀ h
    · by_cases hout : outside ε R lo m hi qp qm s₀ fp r K h
      · -- outside the box: the potential is one and never exceeds one
        have h1 := fpot_le_one (ε := ε) (R := R) (lo := lo) (m := m) (hi := hi) (qp := qp)
          (qm := qm) (s₀ := s₀) (fp := fp) (r := r) (K := K) (Cq := Cq) (true :: h)
        have h2 := fpot_le_one (ε := ε) (R := R) (lo := lo) (m := m) (hi := hi) (qp := qp)
          (qm := qm) (s₀ := s₀) (fp := fp) (r := r) (K := K) (Cq := Cq) (false :: h)
        have he : fpot ε R lo m hi qp qm s₀ fp r K Cq h = 1 := by simp only [fpot, if_pos hout]
        rw [he]
        linarith
      · -- inside the box after the mark
        set s := StoppedWalk.run ε R lo hi qp qm s₀ h with hs
        set X := (StoppedWalk.run ε R m hi qp qm s₀ h).1 with hX
        set p := fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h)) with hp
        have hpX : p = fp (X, r) := by
          rw [hp, hX]
          simp only [StoppedWalk.point]
          rw [show (StoppedWalk.run ε R m hi qp qm s₀ h).2 = m from hrch, hr]
        have hfreeze : ∀ b, StoppedWalk.run ε R m hi qp qm s₀ (b :: h) =
            StoppedWalk.run ε R m hi qp qm s₀ h := fun b => run_m_cons_of_reached hrch b
        have hrch' : ∀ b, reached ε R m hi qp qm s₀ (b :: h) := by
          intro b
          unfold reached
          rw [hfreeze b]
          exact hrch
        have hin : ‖r⁻¹ • (s.1 - X - ((s.2 : ℝ) * ε - r) • p)‖ < K ∧
            (s.2 : ℝ) * ε / r < 16 := by
          have := not_and.mp hout hrch
          push_neg at this
          exact this
        -- integer time facts
        have hk1 : 1 ≤ s.2 := hlo.trans hl.1.le
        have hk2 : 2 ≤ s.2 := by have := hl.1; omega
        have hk16 : s.2 < 16 * m := by
          have h1 : (s.2 : ℝ) * ε < 16 * ((m : ℝ) * ε) := by
            have := hin.2
            rw [div_lt_iff₀ hr0, ← hr] at this
            linarith
          have h2 : (s.2 : ℝ) < 16 * (m : ℝ) := by nlinarith
          exact_mod_cast h2
        have htime : ∀ k : ℤ, 0 ≤ k → k ≤ 16 * m →
            0 ≤ (k : ℝ) * ε / r ∧ (k : ℝ) * ε / r ≤ 16 := by
          intro k hk0 hk
          have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
          have hk' : (k : ℝ) ≤ 16 * m := by exact_mod_cast hk
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hr0, ← hr]
          nlinarith
        -- the velocity bound in the frame
        have hq : ‖q0 (StoppedWalk.point ε s) - p‖ ≤
            Cq * ((1 + log (K + 18)) ^ 2 + |log ((s.2 : ℝ) * ε / r)|) := by
          rw [hpX]
          apply hvel X (StoppedWalk.point ε s)
          · simp only [StoppedWalk.point]
            have : (2 : ℝ) ≤ s.2 := by exact_mod_cast hk2
            nlinarith
          · simp only [StoppedWalk.point]
            have := hin.2
            rw [div_lt_iff₀ hr0] at this
            linarith
          · simp only [StoppedWalk.point]
            rw [← hpX]
            have h1 := hin.1
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0] at h1
            linarith
        have hstep := gfr_step (Cq := Cq) hε hr0 hεr hK (X := X) (p := p) (x := s.1)
          (qpv := qp (StoppedWalk.point ε s)) (qmv := qm (StoppedWalk.point ε s))
          (q0v := q0 (StoppedWalk.point ε s)) hk1 hin.1 hin.2 hq
        -- the next states
        have hT := run_cons_true_of_live (qp := qp) (qm := qm) (s₀ := s₀) hl
        have hF := run_cons_false_of_live (qp := qp) (qm := qm) (s₀ := s₀) hl
        rw [← hs] at hT hF
        have hgT : gpot ε R lo m hi qp qm s₀ fp r K Cq (true :: h) =
            gfr ε r K Cq X p (s.1 + ε • qp (StoppedWalk.point ε s)) (s.2 + 1) := by
          simp only [gpot, if_pos (hrch' true), hfreeze true, hT] <;> rfl
        have hgF : gpot ε R lo m hi qp qm s₀ fp r K Cq (false :: h) =
            gfr ε r K Cq X p (s.1 - ε • qm (StoppedWalk.point ε s)) (s.2 - 1) := by
          simp only [gpot, if_pos (hrch' false), hfreeze false, hF] <;> rfl
        have hg : gpot ε R lo m hi qp qm s₀ fp r K Cq h = gfr ε r K Cq X p s.1 s.2 := by
          simp only [gpot, if_pos hrch] <;> rfl
        -- the bounded potential at the next states is the capped one
        have hcapT : fpot ε R lo m hi qp qm s₀ fp r K Cq (true :: h) =
            min 1 (gpot ε R lo m hi qp qm s₀ fp r K Cq (true :: h)) := by
          unfold fpot
          split_ifs with ho
          · rw [hgT]
            refine (min_eq_left ?_).symm
            obtain ⟨t0, t16⟩ := htime (s.2 + 1) (by omega) (by omega)
            apply one_le_gfr hK t0 t16
            have ho2 := ho.2
            simp only [disp, ntime, hfreeze true, hT] at ho2
            exact ho2
          · rfl
        have hcapF : fpot ε R lo m hi qp qm s₀ fp r K Cq (false :: h) =
            min 1 (gpot ε R lo m hi qp qm s₀ fp r K Cq (false :: h)) := by
          unfold fpot
          split_ifs with ho
          · rw [hgF]
            refine (min_eq_left ?_).symm
            obtain ⟨t0, t16⟩ := htime (s.2 - 1) (by omega) (by omega)
            apply one_le_gfr hK t0 t16
            have ho2 := ho.2
            simp only [disp, ntime, hfreeze false, hF] at ho2
            exact ho2
          · rfl
        have hcap : fpot ε R lo m hi qp qm s₀ fp r K Cq h =
            min 1 (gpot ε R lo m hi qp qm s₀ fp r K Cq h) := by
          simp only [fpot, if_neg hout]
        have hen' : StoppedWalk.energy ε R lo hi qp qm q0 s₀ h =
            ‖qp (StoppedWalk.point ε s) - q0 (StoppedWalk.point ε s)‖ ^ 2 +
              ‖qm (StoppedWalk.point ε s) - q0 (StoppedWalk.point ε s)‖ ^ 2 := by
          simp only [StoppedWalk.energy, ← hs, if_pos hl]
        rw [hcapT, hcapF, hcap, hgT, hgF, hg, hen']
        rw [hen'] at hc
        exact min_one_avg_le hc hstep
    · -- live but before the mark: the bounded potential stays at its initial value
      have hmle : m ≤ s₀.2 := hm.le
      have hr0 : r ≠ 0 := by
        rw [← hr]
        exact mul_ne_zero (by positivity) hε.ne'
      have hnow := fpot_of_eq (Cq := Cq) (fp := fp) hK hr hr0
        (run_m_eq_of_not_reached hlom hmle hhi hrch).1
      have hT := fpot_of_eq (Cq := Cq) (fp := fp) hK hr hr0
        (run_m_cons_of_not_reached hlom hmle hhi hrch true)
      have hF := fpot_of_eq (Cq := Cq) (fp := fp) hK hr hr0
        (run_m_cons_of_not_reached hlom hmle hhi hrch false)
      rw [hnow, hT, hF]
      linarith
  · -- stopped: nothing moves
    have hT := fpot_congr (fp := fp) (K := K) (Cq := Cq) (r := r)
      (run_cons_of_not_live hl true) (run_m_cons_of_not_live hlom hm.le hhi hl true)
    have hF := fpot_congr (fp := fp) (K := K) (Cq := Cq) (r := r)
      (run_cons_of_not_live hl false) (run_m_cons_of_not_live hlom hm.le hhi hl false)
    rw [hT, hF]
    linarith

/-- **Localization in a fitted frame.** The probability that the walk hits its lower
level while its terminal point is not within `K * r` of the sheared center of the
mark at level `m` is bounded by the initial frame potential, the time exit `1 / 16`,
and the energy budget. -/
theorem frame_bad_probability (hε : 0 < ε) (hlo : 1 ≤ lo) (hlom : lo ≤ m) (hm : m < s₀.2)
    (hhi : s₀.2 ≤ hi) (hr : (m : ℝ) * ε = r) (hK : 0 < K)
    (hvel : ∀ (x₀ : E) (z : E × ℝ), ε < z.2 → z.2 ≤ 16 * r →
      ‖z.1 - x₀ - (z.2 - r) • fp (x₀, r)‖ ≤ K * r →
      ‖q0 z - fp (x₀, r)‖ ≤ Cq * ((1 + log (K + 18)) ^ 2 + |log (z.2 / r)|))
    (n : ℕ) :
    FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo ∧
        K * r < ‖(StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).1 -
          (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h)).1 -
          ((StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).2 - r) •
            fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))‖ then 1 else 0) [] ≤
      initialPotential Cq K / K ^ 2 + 1 / 16 +
        (K + 1) / K ^ 2 * FairWalk.reward (List.cons true) (List.cons false) n
          (StoppedWalk.energy ε R lo hi qp qm q0 s₀) [] := by
  classical
  have hm1 : (1 : ℤ) ≤ m := hlo.trans hlom
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hr0 : 0 < r := by rw [← hr]; exact mul_pos (by linarith) hε
  -- the indicator of the bad event is below the bounded potential
  have hpt : ∀ h : List Bool,
      (if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo ∧
        K * r < ‖(StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).1 -
          (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h)).1 -
          ((StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).2 - r) •
            fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))‖ then (1 : ℝ) else 0) ≤
        fpot ε R lo m hi qp qm s₀ fp r K Cq h := by
    intro h
    split_ifs with hbad
    · have hrch : reached ε R m hi qp qm s₀ h :=
        StoppedWalk.higher_mark_reached_of_lower_hit hlom ⟨hm.le, hhi⟩ h hbad.1
      have hout : outside ε R lo m hi qp qm s₀ fp r K h := by
        refine ⟨hrch, Or.inl ?_⟩
        have h2 : K * r < ‖(StoppedWalk.run ε R lo hi qp qm s₀ h).1 -
            (StoppedWalk.run ε R m hi qp qm s₀ h).1 -
            (((StoppedWalk.run ε R lo hi qp qm s₀ h).2 : ℝ) * ε - r) •
              fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))‖ := hbad.2
        simp only [disp]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, le_inv_mul_iff₀ hr0]
        linarith
      simp only [fpot, if_pos hout, le_refl]
    · -- the bounded potential is nonnegative
      unfold fpot
      split_ifs with hout
      · norm_num
      · apply le_min zero_le_one
        unfold gpot
        split_ifs with hrch
        · have hin : ¬ (K ≤ ‖disp ε R lo m hi qp qm s₀ fp r h‖ ∨
              16 ≤ ntime ε R lo hi qp qm s₀ r h) := fun ho => hout ⟨hrch, ho⟩
          push_neg at hin
          have hk : lo ≤ (StoppedWalk.run ε R lo hi qp qm s₀ h).2 :=
            (StoppedWalk.run_time_bounds (ε := ε) (R := R) (qp := qp) (qm := qm)
              (lo := lo) (hi := hi) ⟨hlom.trans hm.le, hhi⟩ h).1
          have hk0 : (0 : ℝ) ≤ (StoppedWalk.run ε R lo hi qp qm s₀ h).2 := by
            have : (0 : ℤ) ≤ (StoppedWalk.run ε R lo hi qp qm s₀ h).2 := by omega
            exact_mod_cast this
          apply gfr_nonneg hK.le (by positivity) hin.2.le
        · have := initialPotential_nonneg (Cq := Cq) hK.le
          positivity
  have hmono := FairWalk.mean_mono (List.cons true) (List.cons false) n hpt []
  have hup := FairWalk.potential_upper (List.cons true) (List.cons false) n
    (F := fpot ε R lo m hi qp qm s₀ fp r K Cq)
    (cost := fun h => (K + 1) / K ^ 2 * StoppedWalk.energy ε R lo hi qp qm q0 s₀ h)
    (fun h => fpot_step hε hlo hlom hm hhi hr hK hvel h) []
  rw [FairWalk.reward_smul] at hup
  -- at the start the mark is not reached
  have hstart : ¬ reached ε R m hi qp qm s₀ [] := by
    unfold reached
    change s₀.2 ≠ m
    exact hm.ne'
  have h0 : fpot ε R lo m hi qp qm s₀ fp r K Cq [] ≤ initialPotential Cq K / K ^ 2 + 1 / 16 := by
    have hout : ¬ outside ε R lo m hi qp qm s₀ fp r K [] := fun ho => hstart ho.1
    simp only [fpot, if_neg hout, gpot, if_neg hstart]
    exact min_le_right _ _
  linarith

/-- Splitting an indicator along a threshold. -/
theorem indicator_split (A : Prop) [Decidable A] (x c : ℝ) :
    (if A then (1 : ℝ) else 0) = (if A ∧ x ≤ c then 1 else 0) + (if A ∧ c < x then 1 else 0) := by
  by_cases hA : A
  · by_cases hx : x ≤ c
    · simp [hA, hx, not_lt.mpr hx]
    · simp [hA, hx, lt_of_not_ge hx]
  · simp [hA]

/-- **Localized lower hits.** With the cutoff `initialPotential Cq K + (K + 1) * D ≤ K ^ 2 / 8`
of `Cutoffs.lean` and lower-hit probability at least `5 / 8`, the walk hits its lower
level with its terminal point within `K * r` of the sheared center of the mark at level
`m` with probability at least `1 / 4`. -/
theorem frame_good_probability (hε : 0 < ε) (hlo : 1 ≤ lo) (hlom : lo ≤ m) (hm : m < s₀.2)
    (hhi : s₀.2 ≤ hi) (hr : (m : ℝ) * ε = r) (hK : 0 < K)
    (hvel : ∀ (x₀ : E) (z : E × ℝ), ε < z.2 → z.2 ≤ 16 * r →
      ‖z.1 - x₀ - (z.2 - r) • fp (x₀, r)‖ ≤ K * r →
      ‖q0 z - fp (x₀, r)‖ ≤ Cq * ((1 + log (K + 18)) ^ 2 + |log (z.2 / r)|))
    (n : ℕ) {D : ℝ}
    (hD : FairWalk.reward (List.cons true) (List.cons false) n
      (StoppedWalk.energy ε R lo hi qp qm q0 s₀) [] ≤ D)
    (hcut : initialPotential Cq K + (K + 1) * D ≤ K ^ 2 / 8)
    (hsucc : (5 / 8 : ℝ) ≤ FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo then 1 else 0) []) :
    (1 / 4 : ℝ) ≤ FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo ∧
        ‖(StoppedWalk.run ε R lo hi qp qm s₀ h).1 -
          (StoppedWalk.run ε R m hi qp qm s₀ h).1 -
          ((StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).2 - r) •
            fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))‖ ≤ K * r
        then 1 else 0) [] := by
  classical
  have hbad := frame_bad_probability (R := R) (qp := qp) (qm := qm) (q0 := q0) (fp := fp)
    (Cq := Cq) hε hlo hlom hm hhi hr hK hvel n
  -- the lower hits split into localized and non-localized ones
  have hsplit := FairWalk.mean_add (List.cons true) (List.cons false) n
    (fun h => if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo ∧
        ‖(StoppedWalk.run ε R lo hi qp qm s₀ h).1 -
          (StoppedWalk.run ε R m hi qp qm s₀ h).1 -
          ((StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).2 - r) •
            fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))‖ ≤ K * r
        then (1 : ℝ) else 0)
    (fun h => if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo ∧
        K * r < ‖(StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).1 -
          (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h)).1 -
          ((StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).2 - r) •
            fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))‖ then (1 : ℝ) else 0)
    []
  have hcongr : FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo then (1 : ℝ) else 0) [] =
      FairWalk.mean (List.cons true) (List.cons false) n
      (fun h => (if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo ∧
        ‖(StoppedWalk.run ε R lo hi qp qm s₀ h).1 -
          (StoppedWalk.run ε R m hi qp qm s₀ h).1 -
          ((StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).2 - r) •
            fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))‖ ≤ K * r
        then (1 : ℝ) else 0) +
        (if (StoppedWalk.run ε R lo hi qp qm s₀ h).2 = lo ∧
        K * r < ‖(StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).1 -
          (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h)).1 -
          ((StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm s₀ h)).2 - r) •
            fp (StoppedWalk.point ε (StoppedWalk.run ε R m hi qp qm s₀ h))‖ then (1 : ℝ) else 0))
      [] := by
    congr 1
    funext h
    exact indicator_split _ _ _
  -- the energy part of the frame bound is at most `1 / 8`
  have hK2 : 0 < K ^ 2 := by positivity
  have hrew : FairWalk.reward (List.cons true) (List.cons false) n
      (StoppedWalk.energy ε R lo hi qp qm q0 s₀) [] ≤ D := hD
  have hfrac : initialPotential Cq K / K ^ 2 + (K + 1) / K ^ 2 *
      FairWalk.reward (List.cons true) (List.cons false) n
        (StoppedWalk.energy ε R lo hi qp qm q0 s₀) [] ≤ 1 / 8 := by
    have h1 : (K + 1) / K ^ 2 * FairWalk.reward (List.cons true) (List.cons false) n
        (StoppedWalk.energy ε R lo hi qp qm q0 s₀) [] ≤ (K + 1) / K ^ 2 * D :=
      mul_le_mul_of_nonneg_left hrew (by positivity)
    have h2 : initialPotential Cq K / K ^ 2 + (K + 1) / K ^ 2 * D ≤ 1 / 8 := by
      have he : initialPotential Cq K / K ^ 2 + (K + 1) / K ^ 2 * D =
          (initialPotential Cq K + (K + 1) * D) / K ^ 2 := by ring
      rw [he, div_le_iff₀ hK2]
      linarith
    linarith
  linarith

end Walk

end

end Frames

end Submission.Obl.iharm_propagation_finite_laws
