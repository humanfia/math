import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set MeasureTheory
open scoped Topology ContDiff

/-- An absolutely continuous real curve whose derivative agrees almost everywhere
with a continuous function has that derivative at every interior point. -/
theorem hasDerivAt_of_ae_deriv_eq_continuousOn
    {f g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : ContinuousOn g (Icc a b))
    (he : ∀ᵐ t : ℝ, t ∈ Icc a b → deriv f t = g t) (hx : x ∈ Ioo a b) :
    HasDerivAt f (g x) x := by
  have hrepr : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, g s := by
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := by
      simpa only [uIcc_of_le ht.1, uIcc_of_le hab] using Icc_subset_Icc le_rfl ht.2
    have hFTC := (hf.mono hsub).integral_deriv_eq_sub
    have hI : ∫ s in a..t, deriv f s = ∫ s in a..t, g s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [he] with s hs hst
      apply hs
      have hst' : s ∈ Icc a t := by
        simpa only [uIcc_of_le ht.1] using uIoc_subset_uIcc hst
      exact ⟨hst'.1, hst'.2.trans ht.2⟩
    rw [hI] at hFTC
    linarith
  have hG : HasDerivAt (fun t => f a + ∫ s in a..t, g s) (g x) x := by
    simpa only [zero_add] using
      (intervalIntegral.integral_hasDerivAt_right
        ((hg.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) x hx)
        (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_add (f a)
  apply hG.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
  exact hrepr t ht

/-- The preceding local regularity statement for a globally continuous derivative. -/
theorem hasDerivAt_of_ae_deriv_eq_continuous
    {f g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : Continuous g)
    (he : ∀ᵐ t : ℝ, t ∈ Icc a b → deriv f t = g t) (hx : x ∈ Ioo a b) :
    HasDerivAt f (g x) x :=
  hasDerivAt_of_ae_deriv_eq_continuousOn hab hf hg.continuousOn he hx

/-- An absolutely continuous curve is C¹ on the interior when its a.e. derivative
has a continuous representative on the closed interval. -/
theorem contDiffOn_one_of_ae_deriv_eq_continuousOn
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : ContinuousOn g (Icc a b))
    (he : ∀ᵐ t : ℝ, t ∈ Ioo a b → deriv f t = g t) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  have he' : ∀ᵐ t : ℝ, t ∈ Icc a b → deriv f t = g t := by
    filter_upwards [he, volume.ae_ne a, volume.ae_ne b] with t ht hta htb
    intro htab
    exact ht ⟨lt_of_le_of_ne htab.1 (Ne.symm hta), lt_of_le_of_ne htab.2 htb⟩
  have hd := fun x hx => hasDerivAt_of_ae_deriv_eq_continuousOn hab hf hg he' (x := x) hx
  change ContDiffOn ℝ (0 + 1) f (Ioo a b)
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (hg.mono Ioo_subset_Icc_self).congr (fun x hx => (hd x hx).deriv)

/-- The same regularity upgrade for a finite tuple of real coordinates. -/
theorem hasDerivAt_pi_of_ae_deriv_eq_continuous
    {ι : Type*} [Fintype ι] {f g : ℝ → ι → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf : ∀ i, AbsolutelyContinuousOnInterval (fun t => f t i) a b)
    (hg : Continuous g)
    (he : ∀ i, ∀ᵐ t : ℝ, t ∈ Icc a b → deriv (fun s => f s i) t = g t i)
    (hx : x ∈ Ioo a b) : HasDerivAt f (g x) x := by
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_of_ae_deriv_eq_continuous hab (hf i)
    ((continuous_apply i).comp hg) (he i) hx


/-- The local C¹ upgrade in finitely many coordinates. -/
theorem contDiffOn_pi_one_of_ae_deriv_eq_continuousOn
    {ι : Type*} [Fintype ι] {f g : ℝ → ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ i, AbsolutelyContinuousOnInterval (fun t => f t i) a b)
    (hg : ContinuousOn g (Icc a b))
    (he : ∀ i, ∀ᵐ t : ℝ, t ∈ Ioo a b → deriv (fun s => f s i) t = g t i) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  apply contDiffOn_pi.mpr
  intro i
  exact contDiffOn_one_of_ae_deriv_eq_continuousOn hab (hf i)
    ((continuous_apply i).comp_continuousOn hg) (he i)

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
