import Submission.P2M.Context_3ea80591af6b4b7899175c0301ad575e
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_exists_of_meromorphic_at_infinity
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_reconstruction_of_nonzero_slope_germ
import Submission.Theorems.Thm_Geometry_Equichordal_rational_equichordal_obstruction_of_nonzero
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_rational_slope_identities
                                                                                  
                                                                                     
                                                                                    
                                                                                       

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_6649b908d67f44db9bd9fc669067d32d.solution (μ b : ℝ) (x y : ℂ → ℂ)
    (hb : b ∈ Ioo 0 (1 / 2))
    (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hs : Meromorphic (fun z => y z / (x z - (b : ℂ))))
    (hsi : MeromorphicAt (fun z => y z⁻¹ / (x z⁻¹ - (b : ℂ))) 0)
    (hxne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x z ≠ (b : ℂ))
    (hyne : ∃ᶠ z in 𝓝[≠] (0 : ℂ), y z ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), CartesianAffineRelation (b : ℂ)
      (x z, y z) (x ((μ : ℂ) * z), y ((μ : ℂ) * z))) : False := by
  have hμpos : 0 < μ := by
    rw [hμeq]
    exact div_pos (by linarith [hb.2]) (by linarith [hb.1])
  have hμne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have hscale : Tendsto (fun z : ℂ => (μ : ℂ) * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun z : ℂ => (μ : ℂ) * z) 0 := by fun_prop
      simpa only [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hμne hz
  let s : ℂ → ℂ := fun z => y z / (x z - (b : ℂ))
  have hsn : ∃ᶠ z in 𝓝[≠] (0 : ℂ), s z ≠ 0 := by
    apply (hyne.and_eventually hxne).mono
    rintro z ⟨hyz, hxz⟩
    exact div_ne_zero hyz (sub_ne_zero.mpr hxz)
  obtain ⟨W, hWco, _⟩ := ratfunc_exists_of_meromorphic_at_infinity s hs hsi
  have hWg : s =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => RatFunc.eval (RingHom.id ℂ) z W) :=
    hWco.filter_mono (nhdsNE_le_cofinite 0)
  have hW : W ≠ 0 := by
    intro hzero
    obtain ⟨z, hzn, hze⟩ := (hsn.and_eventually hWg).exists
    exact hzn (by simpa only [hzero, RatFunc.eval_zero] using hze)
  have hid : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (x z + x ((μ : ℂ) * z)) ^ 2 * (1 + s z ^ 2) = 1 ∧
      (x ((μ : ℂ) * z) - (b : ℂ)) * s ((μ : ℂ) * z) =
        (x ((μ : ℂ) * z) + (b : ℂ)) * s z := by
    filter_upwards [hrel, hxne, hscale.eventually hxne] with z hz hxz hxμz
    exact (cartesian_affine_iff_rational_slope_identities (b : ℂ)
      (x z, y z) (x ((μ : ℂ) * z), y ((μ : ℂ) * z)) hxz hxμz).mp hz
  obtain ⟨X, D, hP8, _, _⟩ := ratfunc_reconstruction_of_nonzero_slope_germ
    μ b hμpos.ne' hb.1.ne' x s (fun z => x z + x ((μ : ℂ) * z)) W hW hWg
    (hid.mono fun _ h => h.1) (Eventually.of_forall fun _ => by ring)
    (hid.mono fun _ h => h.2)
  exact rational_equichordal_obstruction_of_nonzero hb hμeq hP8 hW

