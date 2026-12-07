import Submission.P2M.Context_2433a29b8db44d65ae5962d316a01d8a
import Submission.Theorems.Thm_Geometry_Equichordal_contMDiff_eq_of_eventuallyEq
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                     
                                           
                                                                
                                                      

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_a453b2e5d26b43ff84b7ed497826bb86.solution {Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f g : ℂ → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g 0)
    (d : ℕ) (hd : 0 < d)
    (hseed : f =ᶠ[𝓝 0] (fun z => g (z ^ d))) :
    ∃ G : ℂ → Y,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G ∧
      (∀ z, G (z ^ d) = f z) ∧ G =ᶠ[𝓝 0] g ∧
      range G = range f ∧
      ∀ G' : ℂ → Y, (∀ z, G' (z ^ d) = f z) → G' = G := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  have hrot (c : ℂ) (hc : c ^ d = 1) : ∀ z, f (c * z) = f z := by
    have hca : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => c * z) :=
      (contDiff_const.mul contDiff_id).contMDiff
    have hct : Tendsto (fun z : ℂ => c * z) (𝓝 0) (𝓝 0) := by
      simpa using hca.continuous.continuousAt.tendsto (x := (0 : ℂ))
    have heq : (fun z => f (c * z)) =ᶠ[𝓝 0] f := by
      filter_upwards [hseed, hseed.comp_tendsto hct] with z hz hcz
      dsimp only [Function.comp_def] at hcz
      rw [hcz, hz, mul_pow, hc, one_mul]
    exact congrFun (contMDiff_eq_of_eventuallyEq _ _ (hf.comp hca) hf 0 heq)
  have hfiber (z w : ℂ) (hzw : z ^ d = w ^ d) : f z = f w := by
    by_cases hw : w = 0
    · subst w
      have hz : z = 0 := (pow_eq_zero_iff hd.ne').mp (by simpa [hd.ne'] using hzw)
      simp [hz]
    · have hc : (z / w) ^ d = 1 := by rw [div_pow, hzw, div_self (pow_ne_zero _ hw)]
      simpa only [div_mul_cancel₀ z hw] using hrot (z / w) hc w
  have hsurj : Surjective (fun z : ℂ => z ^ d) :=
    (Complex.isOpenQuotientMap_pow d).surjective
  choose root hroot using (fun a => hsurj a)
  let G : ℂ → Y := fun z => f (root z)
  have hG (z : ℂ) : G (z ^ d) = f z := hfiber _ _ (hroot _)
  have hGeq : G =ᶠ[𝓝 0] g := by
    have hopen := (Complex.isOpenQuotientMap_pow d).isOpenMap
    have hmap : 𝓝 (0 : ℂ) ≤ map (fun z : ℂ => z ^ d) (𝓝 0) := by
      simpa only [zero_pow hd.ne'] using (isOpenMap_iff_nhds_le.mp hopen (0 : ℂ))
    apply Filter.Eventually.filter_mono hmap
    change ∀ᶠ z : ℂ in 𝓝 0, G (z ^ d) = g (z ^ d)
    filter_upwards [hseed] with z hz
    rw [hG, hz]
  have hGa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G := by
    intro a
    by_cases ha : a = 0
    · subst a
      exact hg.congr_of_eventuallyEq hGeq
    · obtain ⟨b, hb⟩ := hsurj a
      have hb0 : b ≠ 0 := by intro h; subst b; simp [hd.ne'] at hb; exact ha hb.symm
      have hp : AnalyticAt ℂ (fun z : ℂ => z ^ d) b := analyticAt_id.pow d
      have hpd : deriv (fun z : ℂ => z ^ d) b ≠ 0 := by
        rw [(hasDerivAt_pow d b).deriv]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hb0)
      let k := hp.hasStrictDerivAt.localInverse (fun z : ℂ => z ^ d)
        (deriv (fun z : ℂ => z ^ d) b) b hpd
      have hka : AnalyticAt ℂ k a := by
        simpa only [hb] using hp.analyticAt_localInverse hpd
      have hk : ∀ᶠ z in 𝓝 a, (k z) ^ d = z := by
        simpa only [hb] using hp.hasStrictDerivAt.eventually_right_inverse hpd
      have hlocal : G =ᶠ[𝓝 a] (fun z => f (k z)) := by
        filter_upwards [hk] with z hz
        rw [← hG (k z), hz]
      exact ((hf (k a)).comp a hka.contDiffAt.contMDiffAt).congr_of_eventuallyEq hlocal
  refine ⟨G, hGa, hG, hGeq, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨root z, rfl⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨z ^ d, hG z⟩
  · intro G' hG'
    funext a
    obtain ⟨z, rfl⟩ := hsurj a
    rw [hG', hG]

