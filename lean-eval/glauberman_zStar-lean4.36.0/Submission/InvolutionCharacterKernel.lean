import Submission.FinalCharacterArithmetic
import Submission.InvolutionFractionTrace

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem linearMap_eq_one_of_sq_eq_one_of_trace_eq_finrank
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (A : Module.End ℂ V) (hA : A * A = 1)
    (htrace : LinearMap.trace ℂ V A = (Module.finrank ℂ V : ℂ)) :
    A = 1 := by
  let Q : Module.End ℂ V := (2 : ℂ)⁻¹ • (LinearMap.id - A)
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hQ : IsIdempotentElem Q :=
    half_one_sub_involution_isIdempotent A hA htwo
  have hQtrace : LinearMap.trace ℂ V Q = 0 := by
    dsimp only [Q]
    rw [map_smul, map_sub, LinearMap.trace_id, htrace]
    ring
  have hRangeCast :
      (Module.finrank ℂ (LinearMap.range Q) : ℂ) = 0 := by
    rw [← idempotent_trace_eq_finrank_range Q hQ, hQtrace]
  have hRangeFinrank : Module.finrank ℂ (LinearMap.range Q) = 0 := by
    exact_mod_cast hRangeCast
  have hRange : LinearMap.range Q = ⊥ :=
    Submodule.finrank_eq_zero.mp hRangeFinrank
  have hQzero : Q = 0 := LinearMap.range_eq_bot.mp hRange
  have hsub : LinearMap.id - A = 0 := by
    exact (smul_eq_zero.mp hQzero).resolve_left (inv_ne_zero htwo)
  exact (sub_eq_zero.mp hsub).symm

theorem involution_mem_ker_of_character_eq_degree
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (htχ : χ.character t = χ.character 1) :
    t ∈ MonoidHom.ker (FDRep.ρ χ.rep) := by
  have hρ2 : FDRep.ρ χ.rep t * FDRep.ρ χ.rep t = 1 := by
    rw [← map_mul, ht2, map_one]
  have htrace : LinearMap.trace ℂ χ.rep (FDRep.ρ χ.rep t) =
      (Module.finrank ℂ χ.rep : ℂ) := by
    change χ.character t = (Module.finrank ℂ χ.rep : ℂ)
    rw [htχ, OrdinaryIrrep.character, FDRep.char_one]
  rw [MonoidHom.mem_ker]
  exact linearMap_eq_one_of_sq_eq_one_of_trace_eq_finrank
    (FDRep.ρ χ.rep t) hρ2 htrace

end

end Submission
