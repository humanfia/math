/-
# Conservative chords of finite pencil profiles

Adapted from: here:o078

Own code by x0283, promoted from
Submission/Obl/br3_rw_subcritical_step/PencilParabolicContact.lean
at commit7e4781fb. The quadratic contact is selected among the ORIGINAL
integer levels. Its coarse prefix error and weighted-average defect stay
explicit. The fine slope may be zero; no incidence rate is asserted.
-/
import Mathlib

namespace Submission.Lib.BR3PencilProfiles

/-- An actual contact with a quadratic lower profile supplies two lower
chords. The same vertical error occurs at the contact and every later
level, so the fine chord has no additive error. The two chord slopes keep
the original weighted pencil exponent exactly. -/
theorem chords_of_quadratic_contact (f : ℕ → ℝ) {n k : ℕ} {s β E : ℝ}
    (hβ : 0 ≤ β) (hkn : k ≤ n)
    (hlower : ∀ j ≤ n,
      s*j+β*j*((n:ℝ)-j)-E ≤ f j-f 0)
    (hcontact : f k-f 0=s*k+β*k*((n:ℝ)-k)-E) :
    (∀ j ≤ k, (s+β*((n:ℝ)-k))*j-E ≤ f j-f 0) ∧
    (∀ j : ℕ, k ≤ j → j ≤ n →
      (s-β*k)*((j:ℝ)-k) ≤ f j-f k) ∧
    (s+β*((n:ℝ)-k))*k+(s-β*k)*((n:ℝ)-k)=s*n := by
  refine ⟨?_,?_,by ring⟩
  · intro j hjk
    have hle := hlower j (hjk.trans hkn)
    have hjk' : (j:ℝ) ≤ k := by exact_mod_cast hjk
    have hh := mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg j))
      (sub_nonneg.mpr hjk')
    nlinarith only [hle,hh]
  · intro j hkj hjn
    have hle := hlower j hjn
    have hkj' : (k:ℝ) ≤ j := by exact_mod_cast hkj
    have hjn' : (j:ℝ) ≤ n := by exact_mod_cast hjn
    have hh := mul_nonneg (mul_nonneg hβ (sub_nonneg.mpr hkj'))
      (sub_nonneg.mpr hjn')
    nlinarith only [hle,hcontact,hh]

/-- Every finite pencil profile has a quadratic lower contact at an
interior level. This is an actual minimum over its original levels. No
concavity or altered final horizon is assumed. A chosen vertical reserve
is retained in the coarse prefix bound and cancels in the fine bound. -/
theorem exists_quadratic_contact (f : ℕ → ℝ) {n : ℕ} {s E : ℝ}
    (hn : 2 ≤ n) (hE : 0 ≤ E)
    (hbase : ∀ j ≤ n, s*j-E ≤ f j-f 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ ∃ β : ℝ, 0 ≤ β ∧
      (∀ j ≤ n, s*j+β*j*((n:ℝ)-j)-E ≤ f j-f 0) ∧
      f k-f 0=s*k+β*k*((n:ℝ)-k)-E := by
  let S := Finset.Icc 1 (n-1)
  have hS : S.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  let ratio : ℕ → ℝ := fun j =>
    (f j-f 0-s*j+E)/((j:ℝ)*((n:ℝ)-j))
  obtain ⟨k,hk,hval⟩ := Finset.exists_mem_eq_inf' hS ratio
  have hk' := Finset.mem_Icc.mp hk
  have hk0 : 0 < k := by omega
  have hkn : k < n := by omega
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk0
  have hkRn : (k:ℝ) < n := Nat.cast_lt.mpr hkn
  have hden : 0 < (k:ℝ)*((n:ℝ)-k) := mul_pos hkR (sub_pos.mpr hkRn)
  have hnum : 0 ≤ f k-f 0-s*k+E := by
    have hh := hbase k hkn.le
    linarith only [hh]
  have hratio : 0 ≤ ratio k := div_nonneg hnum hden.le
  have hcontact : f k-f 0=s*k+ratio k*k*((n:ℝ)-k)-E := by
    have hh := (div_mul_cancel₀ (f k-f 0-s*k+E) hden.ne')
    change ratio k*((k:ℝ)*((n:ℝ)-k))=f k-f 0-s*k+E at hh
    nlinarith only [hh]
  refine ⟨k,hk0,hkn,ratio k,hratio,?_,hcontact⟩
  intro j hjn
  by_cases hj0 : j=0
  · subst j
    simpa using hE
  by_cases hje : j=n
  · subst j
    simpa using hbase n le_rfl
  have hj : j ∈ S := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hmin : ratio k ≤ ratio j := by
    rw [← hval]
    exact Finset.inf'_le ratio hj
  have hjR : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjRn : (j:ℝ) < n := Nat.cast_lt.mpr (by omega)
  have hdenj : 0 < (j:ℝ)*((n:ℝ)-j) := mul_pos hjR (sub_pos.mpr hjRn)
  have hh := (le_div_iff₀ hdenj).mp hmin
  nlinarith only [hh]

/-- The general finite-profile selector in the two-slope form needed
for a tube chart. A zero fine slope is explicit and remains possible. -/
theorem exists_conservative_chord_pair (f : ℕ → ℝ) {n : ℕ} {s E : ℝ}
    (hn : 2 ≤ n) (hE : 0 ≤ E)
    (hbase : ∀ j ≤ n, s*j-E ≤ f j-f 0) :
    ∃ (k : ℕ) (p σ : ℝ), 0 < k ∧ k < n ∧ s ≤ p ∧ σ ≤ s ∧
      p*k+σ*((n:ℝ)-k)=s*n ∧
      (∀ j ≤ k, p*j-E ≤ f j-f 0) ∧
      (∀ j : ℕ, k ≤ j → j ≤ n → σ*((j:ℝ)-k) ≤ f j-f k) ∧
      p*k=f k-f 0+E := by
  obtain ⟨k,hk,hkn,β,hβ,hlower,hcontact⟩ := exists_quadratic_contact f hn hE hbase
  obtain ⟨hcoarse,hfine,hconserve⟩ :=
    chords_of_quadratic_contact f hβ hkn.le hlower hcontact
  refine ⟨k,s+β*((n:ℝ)-k),s-β*k,hk,hkn,?_,?_,hconserve,hcoarse,hfine,?_⟩
  · have hh := mul_nonneg hβ (sub_nonneg.mpr (Nat.cast_le.mpr hkn.le : (k:ℝ) ≤ n))
    linarith only [hh]
  · have hh := mul_nonneg hβ (Nat.cast_nonneg k)
    linarith only [hh]
  · nlinarith only [hcontact]

/-- Clamp the selected coarse/fine dimensions to their genuine ranges.
Monotonicity supplies the zero fine endpoint. The only change in the
weighted average is the displayed original profile errors. -/
theorem exists_bounded_conservative_chord_pair (f : ℕ → ℝ)
    {n : ℕ} {s E U V : ℝ} (hn : 2 ≤ n)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hE : 0 ≤ E) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hbase : ∀ j ≤ n, s*j-E ≤ f j-f 0)
    (hupper : ∀ j ≤ n, f j-f 0 ≤ j+U)
    (hend : f n-f 0 ≤ s*n+V)
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ n → f i ≤ f j) :
    ∃ (k : ℕ) (p σ : ℝ), 0 < k ∧ k < n ∧ s ≤ p ∧ p ≤ 1 ∧
      0 ≤ σ ∧ σ ≤ s ∧
      s*n-(E+U) ≤ p*k+σ*((n:ℝ)-k) ∧
      p*k+σ*((n:ℝ)-k) ≤ s*n+(E+V) ∧
      (∀ j ≤ k, p*j-E ≤ f j-f 0) ∧
      (∀ j : ℕ, k ≤ j → j ≤ n → σ*((j:ℝ)-k) ≤ f j-f k) := by
  obtain ⟨k,p₀,σ₀,hk0,hkn,hsp₀,hσ₀s,hconserve,hcoarse,hfine,hvalue⟩ :=
    exists_conservative_chord_pair f hn hE hbase
  let p := min p₀ 1
  let σ := max σ₀ 0
  have hkR : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have htail : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr hkn.le)
  have hps : s ≤ p := le_min hsp₀ hs1
  have hp1 : p ≤ 1 := min_le_right _ _
  have hσ0 : 0 ≤ σ := le_max_right _ _
  have hσs : σ ≤ s := max_le hσ₀s hs
  have hp_le : p ≤ p₀ := min_le_left _ _
  have hσ_ge : σ₀ ≤ σ := le_max_left _ _
  have hpcost : (p₀-p)*k ≤ E+U := by
    by_cases hp : p₀ ≤ 1
    · simp only [p,min_eq_left hp,sub_self,zero_mul]
      exact add_nonneg hE hU
    · have hh := hupper k hkn.le
      rw [show p=1 by exact min_eq_right (le_of_not_ge hp)]
      nlinarith only [hh,hvalue]
  have hσcost : (σ-σ₀)*((n:ℝ)-k) ≤ E+V := by
    by_cases hσ : 0 ≤ σ₀
    · simp only [σ,max_eq_left hσ,sub_self,zero_mul]
      exact add_nonneg hE hV
    · have hh := hmono k n hkn.le le_rfl
      rw [show σ=0 by exact max_eq_right (le_of_not_ge hσ)]
      nlinarith only [hh,hend,hvalue,hconserve]
  have hpgain := mul_nonneg (sub_nonneg.mpr hp_le) hkR
  have hσgain := mul_nonneg (sub_nonneg.mpr hσ_ge) htail
  refine ⟨k,p,σ,hk0,hkn,hps,hp1,hσ0,hσs,?_,?_,?_,?_⟩
  · nlinarith only [hconserve,hpcost,hσgain]
  · nlinarith only [hconserve,hσcost,hpgain]
  · intro j hjk
    have hh := mul_le_mul_of_nonneg_right hp_le (Nat.cast_nonneg j)
    exact (sub_le_sub_right hh E).trans (hcoarse j hjk)
  · intro j hkj hjn
    by_cases hσ : 0 ≤ σ₀
    · simpa only [σ,max_eq_left hσ] using hfine j hkj hjn
    · simpa only [σ,max_eq_right (le_of_not_ge hσ),zero_mul] using
        sub_nonneg.mpr (hmono k j hkj hjn)

end Submission.Lib.BR3PencilProfiles
