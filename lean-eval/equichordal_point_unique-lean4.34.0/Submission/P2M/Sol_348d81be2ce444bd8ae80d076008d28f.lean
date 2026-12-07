import Submission.P2M.Context_8d6db4019adb4981a1b7d47d6e15b050
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Card
                                              
                                                
                                              
                            
                                     

open Topology Filter Metric Set

private def rotationStabilizer {E : Type*} (g : ℂ → E) (n : ℕ) : Subgroup ℂˣ where
  carrier := {ζ | ζ ∈ rootsOfUnity n ℂ ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), g ((ζ : ℂ) * z) = g z}
  one_mem' := ⟨(rootsOfUnity n ℂ).one_mem, by simp⟩
  mul_mem' := by
    rintro ζ η ⟨hζ, hgζ⟩ ⟨hη, hgη⟩
    refine ⟨(rootsOfUnity n ℂ).mul_mem hζ hη, ?_⟩
    have ht : Tendsto (fun z : ℂ => (η : ℂ) * z) (𝓝 0) (𝓝 0) := by
      simpa only [Pi.mul_apply, mul_zero] using!
        ((continuous_const.mul continuous_id : Continuous (fun z : ℂ => (η : ℂ) * z)).tendsto 0)
    filter_upwards [ht.eventually hgζ, hgη] with z hz₁ hz₂
    simpa only [Units.val_mul, mul_assoc] using hz₁.trans hz₂
  inv_mem' := by
    rintro ζ ⟨hζ, hgζ⟩
    refine ⟨(rootsOfUnity n ℂ).inv_mem hζ, ?_⟩
    have ht : Tendsto (fun z : ℂ => ((ζ⁻¹ : ℂˣ) : ℂ) * z) (𝓝 0) (𝓝 0) := by
      simpa only [Pi.mul_apply, mul_zero] using!
        ((continuous_const.mul continuous_id : Continuous
          (fun z : ℂ => ((ζ⁻¹ : ℂˣ) : ℂ) * z)).tendsto 0)
    filter_upwards [ht.eventually hgζ] with z hz
    simpa only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul] using hz.symm

private theorem finite_subgroup_eq_roots (H : Subgroup ℂˣ) (hH : (H : Set ℂˣ).Finite) :
    0 < Nat.card H ∧ H = rootsOfUnity (Nat.card H) ℂ := by
  let : Finite H := hH.to_subtype
  have hd : 0 < Nat.card H := Nat.card_pos
  let : NeZero (Nat.card H) := ⟨hd.ne'⟩
  have hle : H ≤ rootsOfUnity (Nat.card H) ℂ := by
    intro ζ hζ
    rw [mem_rootsOfUnity]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨ζ, hζ⟩ : H)))
  have hRf : (rootsOfUnity (Nat.card H) ℂ : Set ℂˣ).Finite :=
    Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity (Nat.card H) ℂ))
  refine ⟨hd, SetLike.ext' (Set.eq_of_subset_of_ncard_le hle ?_ hRf)⟩
  change Nat.card (rootsOfUnity (Nat.card H) ℂ) ≤ Nat.card H
  rw [Complex.card_rootsOfUnity]

-- The finite rotation stabilizer determines every local equality of vector values.
theorem _root_.P2M_Sol_348d81be2ce444bd8ae80d076008d28f.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (g : ℂ → E) (hg : AnalyticAt ℂ g 0) (L : E →L[ℂ] ℂ)
    (n : ℕ) (hn : 0 < n)
    (hscalar : ∀ᶠ z in 𝓝 (0 : ℂ), L (g z) = L (g 0) + z ^ n)
    (V : Set ℂ) (hV : V ∈ 𝓝 (0 : ℂ)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ ∃ r > 0,
      ball (0 : ℂ) r ⊆ V ∧ AnalyticOnNhd ℂ g (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
        g z = g w ↔ z ^ d = w ^ d := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let H := rotationStabilizer g n
  have hHR : H ≤ rootsOfUnity n ℂ := fun ζ hζ => hζ.1
  have hRfinite : (rootsOfUnity n ℂ : Set ℂˣ).Finite :=
    Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity n ℂ))
  have hHfinite : (H : Set ℂˣ).Finite := hRfinite.subset hHR
  obtain ⟨hd, hHeq⟩ := finite_subgroup_eq_roots H hHfinite
  let d := Nat.card H
  change 0 < d at hd
  have hdn : d ∣ n := by
    simpa only [Complex.card_rootsOfUnity] using Subgroup.card_dvd_of_le hHR
  have hrot (ζ : rootsOfUnity n ℂ) :
      ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
        (g (((ζ : ℂˣ) : ℂ) * z) = g z ↔ (ζ : ℂˣ) ∈ H) := by
    by_cases hζ : (ζ : ℂˣ) ∈ H
    · filter_upwards [hζ.2] with z hz
      exact fun _ => iff_of_true hz hζ
    · have hcomp : AnalyticAt ℂ (fun z => g (((ζ : ℂˣ) : ℂ) * z)) 0 := by
        exact hg.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
      have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g (((ζ : ℂˣ) : ℂ) * z) ≠ g z :=
        (hcomp.eventually_eq_or_eventually_ne hg).resolve_left
          (fun h => hζ ⟨ζ.property, h⟩)
      filter_upwards [eventually_nhdsWithin_iff.mp hne] with z hz
      exact fun hz0 => iff_of_false (hz hz0) hζ
  have hall : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ ζ : rootsOfUnity n ℂ, z ≠ 0 →
      (g (((ζ : ℂˣ) : ℂ) * z) = g z ↔ (ζ : ℂˣ) ∈ H) :=
    (Filter.eventually_all).mpr hrot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ V from hV).and
      (hg.eventually_analyticAt.and (hscalar.and hall)))
  refine ⟨d, hd, hdn, r, hr, fun z hz => (hball hz).1,
    fun z hz => (hball hz).2.1, ?_⟩
  intro z hz w hw
  have hsz := (hball hz).2.2.1
  have hsw := (hball hw).2.2.1
  by_cases hz0 : z = 0
  · subst z
    constructor
    · intro heq
      have hp : w ^ n = 0 := by
        have h := congrArg L heq
        rw [hsw] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have hw0 := (pow_eq_zero_iff hn.ne').mp hp
      simp [hw0]
    · intro hp
      have hw0 : w = 0 := (pow_eq_zero_iff hd.ne').mp
        (by simpa only [zero_pow hd.ne'] using hp.symm)
      simp [hw0]
  by_cases hw0 : w = 0
  · subst w
    constructor
    · intro heq
      have hp : z ^ n = 0 := by
        have h := congrArg L heq
        rw [hsz] at h
        exact add_left_cancel (h.trans (add_zero _).symm)
      exact (hz0 ((pow_eq_zero_iff hn.ne').mp hp)).elim
    · intro hp
      exact (hz0 ((pow_eq_zero_iff hd.ne').mp
        (by simpa only [zero_pow hd.ne'] using hp))).elim
  let ζ : ℂˣ := Units.mk0 (w / z) (div_ne_zero hw0 hz0)
  have hζz : (ζ : ℂ) * z = w := div_mul_cancel₀ w hz0
  have hroot_iff (k : ℕ) : ζ ∈ rootsOfUnity k ℂ ↔ z ^ k = w ^ k := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    change (w / z) ^ k = 1 ↔ z ^ k = w ^ k
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero k hz0), eq_comm]
  constructor
  · intro heq
    have hpow : z ^ n = w ^ n := by
      have h := congrArg L heq
      rwa [hsz, hsw, add_left_cancel_iff] at h
    have hζroot := (hroot_iff n).mpr hpow
    have hζH : ζ ∈ H := ((hball hz).2.2.2 ⟨ζ, hζroot⟩ hz0).mp (by
      simpa only [hζz] using heq.symm)
    apply (hroot_iff d).mp
    rwa [← hHeq]
  · intro hpow
    have hζH : ζ ∈ H := by
      rw [hHeq]
      exact (hroot_iff d).mpr hpow
    have h := ((hball hz).2.2.2 ⟨ζ, hHR hζH⟩ hz0).mpr hζH
    simpa only [hζz] using h.symm

