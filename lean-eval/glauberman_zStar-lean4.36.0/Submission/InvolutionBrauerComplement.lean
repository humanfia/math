import Submission.InvolutionBrauerQuotient

namespace Submission

noncomputable section

universe u v

theorem fixed_mem_range_one_add_of_ambient_action_eq_one_of_restriction_action_eq_zero
    {R V : Type u} {G : Type v} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (t : G) (ht2 : t * t = 1)
    (x : MonoidAlgebra R G)
    (hxcomm : MonoidAlgebra.single t 1 * x = x * MonoidAlgebra.single t 1)
    (hxone : representationGroupAlgebraActionOf ρ x = 1)
    (v : V) (hvfixed : ρ t v = v)
    (hvrestriction : representationGroupAlgebraActionOf
      (ρ.comp (Subgroup.centralizer ({t} : Set G)).subtype)
      (involutionCentralizerRestriction t x) v = 0) :
    v ∈ LinearMap.range (LinearMap.id + ρ t) := by
  obtain ⟨w, hw⟩ :=
    representationGroupAlgebraAction_eq_centralizerRestriction_add_relativeTrace
      ρ t ht2 x hxcomm v hvfixed
  rw [hxone, Module.End.one_apply, hvrestriction, zero_add] at hw
  refine ⟨w, ?_⟩
  simpa only [LinearMap.add_apply, LinearMap.id_apply] using hw.symm

noncomputable def involutionRelativeTrace
    {R V : Type u} {G : Type v} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (t : G) : V →ₗ[R] V :=
  LinearMap.id + ρ t

theorem involutionRelativeTrace_apply
    {R V : Type u} {G : Type v} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (t : G) (v : V) :
    involutionRelativeTrace ρ t v = v + ρ t v := by
  rfl

theorem involutionRelativeTrace_range_le_ker
    {R V : Type u} {G : Type v} [CommRing R] [Group G]
    [CharP R 2] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (t : G) (ht2 : t * t = 1) :
    LinearMap.range (involutionRelativeTrace ρ t) ≤
      LinearMap.ker (involutionRelativeTrace ρ t) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, involutionRelativeTrace_apply,
    involutionRelativeTrace_apply, map_add]
  have hρsq : ρ t (ρ t v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, ht2, map_one,
      Module.End.one_apply]
  have htwo (w : V) : w + w = 0 := by
    rw [← two_smul R w, show (2 : R) = 0 from CharP.cast_eq_zero R 2,
      zero_smul]
  rw [hρsq]
  calc
    (v + ρ t v) + (ρ t v + v) = (v + v) + (ρ t v + ρ t v) := by abel
    _ = 0 := by rw [htwo, htwo, zero_add]

theorem involutionRelativeTrace_ker_eq_range_of_fixed_mem_range
    {R V : Type u} {G : Type v} [CommRing R] [Group G]
    [CharP R 2] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (t : G) (ht2 : t * t = 1)
    (hfixed : ∀ v, ρ t v = v →
      v ∈ LinearMap.range (involutionRelativeTrace ρ t)) :
    LinearMap.ker (involutionRelativeTrace ρ t) =
      LinearMap.range (involutionRelativeTrace ρ t) := by
  apply le_antisymm
  · intro v hv
    apply hfixed v
    rw [LinearMap.mem_ker, involutionRelativeTrace_apply] at hv
    have hneg : -v = v := by
      have htwo : v + v = 0 := by
        rw [← two_smul R v,
          show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_smul]
      exact (eq_neg_of_add_eq_zero_left htwo).symm
    exact (eq_neg_of_add_eq_zero_right hv).trans hneg
  · exact involutionRelativeTrace_range_le_ker ρ t ht2

end

end Submission
