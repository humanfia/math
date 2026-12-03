/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnalyticChain.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnalyticChain.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o103, branch x0379, commit 0d4e209c639bc053dd5d9470399f9563b10056cf.
Source: Submission/Obl/br3_critical_aspect_plane_certificate/Chain.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticBasic

/-!
# Antitone first-coordinate increments along an earlier plane point

Written by session x0379 (Mathlib only).  For a profile with nonpositive mixed
rectangle differences on the depth domain, the increment in the first data
coordinate (the clock-zero coordinate `X`) at the plane point `(i, u-h)` is at
least the increment at the advanced path point `P(b,u) + (i-b) e_X`, provided
`b ≤ i` and `i - b ≤ c_k h` for every positive clock.  The proof raises the
label time first and then the other data depths in increasing clock order;
every intermediate rectangle stays in the domain.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate

open MeasureTheory Filter Topology

namespace ClockSetting

variable {m : ℝ} (σ : ClockSetting m)

/-- The unit vector of the clock-zero data coordinate. -/
noncomputable def eX : Fin (σ.n + 1) → ℝ := Pi.single (σ.ι 0).castSucc 1

theorem castSucc_first_ne_last : (σ.ι 0).castSucc ≠ Fin.last σ.n :=
  (Fin.castSucc_lt_last _).ne

theorem lt_of_mem_E {j k : Fin σ.n} (h : (j, k) ∈ σ.E) : j < k := σ.E_lt _ h

theorem ne_first_of_mem_E {j k : Fin σ.n} (h : (j, k) ∈ σ.E) : (k : ℕ) ≠ 0 := by
  have := σ.lt_of_mem_E h
  rw [Fin.lt_def] at this
  omega

theorem eq_first_iff (j : Fin σ.n) : j = σ.ι 0 ↔ (j : ℕ) = 0 := by
  constructor
  · intro h; rw [h, σ.first]
  · intro h; exact Fin.ext (by rw [h, σ.first])

/-- A snoc point whose data obey the cone constraints at label `v`, shifted
forward in the clock-zero coordinate, lies in the domain. -/
theorem snoc_add_mem_domain {g : Fin σ.n → ℝ} {v t : ℝ} (hv : v ∈ Set.Ioo (0:ℝ) 1)
    (ht : 0 ≤ t) (hg : ∀ j k : Fin σ.n, (j, k) ∈ σ.E → g k - g j ≤ (σ.c k - σ.c j) * v) :
    (Fin.snoc g v : Fin (σ.n + 1) → ℝ) + t • σ.eX ∈ σ.domain := by
  have hlast : σ.eX (Fin.last σ.n) = 0 := by
    simp [ClockSetting.eX, (σ.castSucc_first_ne_last).symm]
  refine ⟨fun j k hjk => ?_, ?_⟩
  · have hk : k ≠ σ.ι 0 := by
      rw [Ne, σ.eq_first_iff]; exact σ.ne_first_of_mem_E hjk
    have hk' : σ.eX k.castSucc = 0 := by
      simp [ClockSetting.eX, Fin.castSucc_inj, hk]
    have hj' : 0 ≤ σ.eX j.castSucc := by
      simp only [ClockSetting.eX, Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Fin.snoc_last,
      hk', hlast]
    have := hg j k hjk
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last, hlast]
    simpa using hv

/-- Data of the partially raised point: the clock-zero depth is `i`, the
depths of index `≤ k` are raised to the path values `b + c_j u`, the others
stay at the plane values `i + c_j (u-h)`. -/
noncomputable def raised (b i u h : ℝ) (k : ℕ) (j : Fin σ.n) : ℝ :=
  if (j : ℕ) = 0 then i else if (j : ℕ) ≤ k then b + σ.c j * u else i + σ.c j * (u - h)

theorem raised_cone {b i u h : ℝ} (hh : 0 ≤ h) (hbi : b ≤ i)
    (hib : ∀ k : Fin σ.n, (k : ℕ) ≠ 0 → i - b ≤ σ.c k * h) (k : ℕ) :
    ∀ j k' : Fin σ.n, (j, k') ∈ σ.E →
      σ.raised b i u h k k' - σ.raised b i u h k j ≤ (σ.c k' - σ.c j) * u := by
  intro j k' hjk
  have hlt := σ.lt_of_mem_E hjk
  have hk'0 := σ.ne_first_of_mem_E hjk
  have hc : σ.c j < σ.c k' := σ.mono hlt
  have hlt' : (j : ℕ) < k' := hlt
  have hcj0 : (j : ℕ) = 0 → σ.c j = 0 := by
    intro h0
    rw [(σ.eq_first_iff j).mpr h0, σ.clock_first]
  have hibk := hib k' hk'0
  unfold ClockSetting.raised
  rw [ite_eq_right hk'0]
  by_cases hj0 : (j : ℕ) = 0
  · rw [ite_eq_left hj0, hcj0 hj0]
    split_ifs with h1
    · nlinarith
    · have := σ.clock_nonneg k'
      nlinarith
  · rw [ite_eq_right hj0]
    by_cases hjk : (j : ℕ) ≤ k
    · rw [ite_eq_left hjk]
      split_ifs with h1
      · nlinarith
      · nlinarith
    · rw [ite_eq_right hjk, ite_eq_right (by omega)]
      nlinarith

/-- The partially raised point. -/
noncomputable def raisedPt (b i u h : ℝ) (k : ℕ) (v : ℝ) : Fin (σ.n + 1) → ℝ :=
  Fin.snoc (σ.raised b i u h k) v

theorem raisedPt_zero {b i u h : ℝ} :
    σ.raisedPt b i u h 0 (u - h) = σ.plane (i, u - h) := by
  unfold ClockSetting.raisedPt ClockSetting.plane
  congr 1
  funext j
  unfold ClockSetting.raised
  by_cases hj : (j : ℕ) = 0
  · rw [ite_eq_left hj, (σ.eq_first_iff j).mpr hj, σ.clock_first]; simp
  · rw [ite_eq_right hj, ite_eq_right (by omega)]

theorem raisedPt_label {b i u h : ℝ} :
    σ.raisedPt b i u h 0 u =
      σ.raisedPt b i u h 0 (u - h) + h • Pi.single (Fin.last σ.n) 1 := by
  funext x
  refine Fin.lastCases ?_ (fun j => ?_) x
  · simp [ClockSetting.raisedPt]
  · simp [ClockSetting.raisedPt, (Fin.castSucc_lt_last j).ne]

theorem raisedPt_succ {b i u h : ℝ} {k : ℕ} (hk : k + 1 < σ.n) :
    σ.raisedPt b i u h (k + 1) u =
      σ.raisedPt b i u h k u +
        ((b + σ.c ⟨k + 1, hk⟩ * u) - (i + σ.c ⟨k + 1, hk⟩ * (u - h))) •
          Pi.single (Fin.castSucc (⟨k + 1, hk⟩ : Fin σ.n)) 1 := by
  funext x
  refine Fin.lastCases ?_ (fun j => ?_) x
  · have hne : Fin.last σ.n ≠ Fin.castSucc (⟨k + 1, hk⟩ : Fin σ.n) :=
      (Fin.castSucc_lt_last _).ne'
    simp only [ClockSetting.raisedPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last,
      Pi.single_apply]
    rw [ite_eq_right hne]
    ring
  · simp only [ClockSetting.raisedPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj]
    unfold ClockSetting.raised
    by_cases hj : j = ⟨k + 1, hk⟩
    · subst hj
      simp
    · have hj' : (j : ℕ) ≠ k + 1 := fun h => hj (Fin.ext h)
      rw [ite_eq_right hj]
      by_cases h0 : (j : ℕ) = 0
      · simp [h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases hle : (j : ℕ) ≤ k
        · rw [ite_eq_left hle, ite_eq_left (by omega)]; ring
        · rw [ite_eq_right hle, ite_eq_right (by omega)]; ring

theorem raisedPt_top {b i u h : ℝ} :
    σ.raisedPt b i u h (σ.n - 1) u = σ.plane (b, u) + (i - b) • σ.eX := by
  funext x
  refine Fin.lastCases ?_ (fun j => ?_) x
  · simp [ClockSetting.raisedPt, ClockSetting.plane, ClockSetting.eX,
      (σ.castSucc_first_ne_last).symm]
  · simp only [ClockSetting.raisedPt, ClockSetting.plane, ClockSetting.eX, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj]
    unfold ClockSetting.raised
    by_cases h0 : (j : ℕ) = 0
    · have hj : j = σ.ι 0 := (σ.eq_first_iff j).mpr h0
      rw [ite_eq_left h0, ite_eq_left hj, hj, σ.clock_first]; ring
    · have hj : j ≠ σ.ι 0 := fun h => h0 ((σ.eq_first_iff j).mp h)
      have := j.isLt
      rw [ite_eq_right h0, ite_eq_left (by omega), ite_eq_right hj]; ring

end ClockSetting

/-- Nonpositive mixed rectangle differences on the domain. -/
def MixedNonpos {m : ℝ} (σ : ClockSetting m) (f : (Fin (σ.n + 1) → ℝ) → ℝ) : Prop :=
  ∀ (z : Fin (σ.n + 1) → ℝ) (j k : Fin (σ.n + 1)) (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s →
    z ∈ σ.domain → z + t • Pi.single j 1 ∈ σ.domain → z + s • Pi.single k 1 ∈ σ.domain →
    z + t • Pi.single j 1 + s • Pi.single k 1 ∈ σ.domain →
    f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
      f (z + s • Pi.single k 1) + f z ≤ 0

namespace ClockSetting

variable {m : ℝ} (σ : ClockSetting m)

/-- One rectangle step: raising another coordinate decreases the clock-zero increment. -/
theorem increment_step {f : (Fin (σ.n + 1) → ℝ) → ℝ} (hmix : MixedNonpos σ f)
    {z : Fin (σ.n + 1) → ℝ} {k : Fin (σ.n + 1)} {t s : ℝ} (hk : k ≠ (σ.ι 0).castSucc)
    (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h1 : z ∈ σ.domain) (h2 : z + t • σ.eX ∈ σ.domain) (h3 : z + s • Pi.single k 1 ∈ σ.domain)
    (h4 : z + s • Pi.single k 1 + t • σ.eX ∈ σ.domain) :
    f (z + s • Pi.single k 1 + t • σ.eX) - f (z + s • Pi.single k 1) ≤
      f (z + t • σ.eX) - f z := by
  have e : z + s • Pi.single k 1 + t • σ.eX = z + t • σ.eX + s • Pi.single k 1 := by
    abel
  have := hmix z (σ.ι 0).castSucc k t s (Ne.symm hk) ht hs h1 h2 h3 (e ▸ h4)
  unfold ClockSetting.eX at e ⊢
  rw [e]
  linarith

/-- The clock-zero increment at the earlier plane point dominates the one at the
advanced path point. -/
theorem increment_antitone {f : (Fin (σ.n + 1) → ℝ) → ℝ} (hmix : MixedNonpos σ f)
    {b i u h t : ℝ} (hh : 0 < h) (hhu : h < u) (hu1 : u < 1) (hbi : b ≤ i)
    (hib : ∀ k : Fin σ.n, (k : ℕ) ≠ 0 → i - b ≤ σ.c k * h) (ht : 0 ≤ t) :
    f (σ.plane (b, u) + (i - b) • σ.eX + t • σ.eX) - f (σ.plane (b, u) + (i - b) • σ.eX) ≤
      f (σ.plane (i, u - h) + t • σ.eX) - f (σ.plane (i, u - h)) := by
  have hcone := σ.raised_cone (u := u) hh.le hbi hib
  have huI : u ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, hu1⟩
  have hmem : ∀ (k : ℕ) (t' : ℝ), 0 ≤ t' → σ.raisedPt b i u h k u + t' • σ.eX ∈ σ.domain :=
    fun k t' ht' => σ.snoc_add_mem_domain huI ht' (hcone k)
  have hmem0 : ∀ k, σ.raisedPt b i u h k u ∈ σ.domain := fun k => by
    simpa using hmem k 0 le_rfl
  -- the earlier plane point
  have hplane : ∀ t' : ℝ, 0 ≤ t' → σ.plane (i, u - h) + t' • σ.eX ∈ σ.domain := by
    intro t' ht'
    have := σ.snoc_add_mem_domain (g := fun j => i + σ.c j * (u - h)) (v := u - h)
      ⟨by linarith, by linarith⟩ ht' (fun j k _ => by nlinarith)
    simpa [ClockSetting.plane] using this
  -- induction along the raising order
  have key : ∀ k : ℕ, k + 1 ≤ σ.n →
      f (σ.raisedPt b i u h k u + t • σ.eX) - f (σ.raisedPt b i u h k u) ≤
        f (σ.plane (i, u - h) + t • σ.eX) - f (σ.plane (i, u - h)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [σ.raisedPt_label, σ.raisedPt_zero]
      refine σ.increment_step hmix (k := Fin.last σ.n) (Ne.symm (σ.castSucc_first_ne_last))
        ht hh.le ?_ ?_ ?_ ?_
      · exact (σ.plane_mem_domain ⟨by linarith, by linarith⟩)
      · exact hplane t ht
      · rw [← σ.raisedPt_zero, ← σ.raisedPt_label]; exact hmem0 0
      · rw [← σ.raisedPt_zero, ← σ.raisedPt_label]; exact hmem 0 t ht
    | succ k ih =>
      intro hk
      have hk' : k + 1 < σ.n := by omega
      refine le_trans ?_ (ih (by omega))
      rw [σ.raisedPt_succ hk']
      have hs : 0 ≤ (b + σ.c ⟨k + 1, hk'⟩ * u) - (i + σ.c ⟨k + 1, hk'⟩ * (u - h)) := by
        have := hib ⟨k + 1, hk'⟩ (by simp)
        nlinarith
      refine σ.increment_step hmix ?_ ht hs (hmem0 k) (hmem k t ht) ?_ ?_
      · intro he
        have := congrArg Fin.val (Fin.castSucc_injective _ he)
        simp [σ.first] at this
      · rw [← σ.raisedPt_succ hk']; exact hmem0 (k + 1)
      · rw [← σ.raisedPt_succ hk']; exact hmem (k + 1) t ht
  have := key (σ.n - 1) (by have := σ.two_le; omega)
  rw [σ.raisedPt_top] at this
  exact this

end ClockSetting

end Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate
