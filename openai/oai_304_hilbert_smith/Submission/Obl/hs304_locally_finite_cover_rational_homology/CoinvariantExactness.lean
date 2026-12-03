-- Adapted from this LOT tree, obligation o055, session x0341, commit baed0a10d2cba1773eb087855aa4355e7005e836,
-- Submission/Lib/HS304RationalCoinvariants/Exactness.lean. Not yet accepted into lib when adapted.
-- Adapted from: here:o055
-- Original proofs developed by session x0341.
import Mathlib

/-!
# Rational coinvariants of a torsion abelian group preserve injections

A relation in the coinvariants uses finitely many group elements. They generate
a finite subgroup. Summing over this subgroup reduces injectivity to cancellation
of its nonzero order in `ℚ`; no bound on the whole group's order is required.
-/

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology.CoinvariantExactness

noncomputable section

universe u v w
section General

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℚ V]
  {W : Type w} [AddCommGroup W] [Module ℚ W]

/-- The unnormalized finite-group averaging operator. -/
def normSum [Fintype G] (ρ : Representation ℚ G V) : V →ₗ[ℚ] V := ∑ g : G, ρ g

theorem normSum_action [Fintype G] (ρ : Representation ℚ G V) (g : G) (v : V) :
    normSum ρ (ρ g v) = normSum ρ v := by
  simp only [normSum, LinearMap.sum_apply, ← Module.End.mul_apply, ← map_mul]
  exact Function.Bijective.sum_comp (Group.mulRight_bijective g) (fun h => ρ h v)

/-- Finite-group norms kill every coinvariant relation. -/
theorem normSum_eq_zero_of_mem_ker [Fintype G] (ρ : Representation ℚ G V)
    (v : V) (hv : v ∈ Representation.Coinvariants.ker ρ) : normSum ρ v = 0 := by
  have hle : Representation.Coinvariants.ker ρ ≤ (normSum ρ).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, w⟩, rfl⟩
    change normSum ρ (ρ g w - w) = 0
    rw [map_sub, normSum_action, sub_self]
  exact hle hv

theorem normSum_coinvariant [Fintype G] (ρ : Representation ℚ G V) (v : V) :
    Representation.Coinvariants.mk ρ (normSum ρ v) =
      (Fintype.card G : ℚ) • Representation.Coinvariants.mk ρ v := by
  simp [normSum, ← Nat.cast_smul_eq_nsmul ℚ]

/-- An injection of rational representations reflects the coinvariant relation
submodule when the group is finite. -/
theorem mem_ker_of_injective_finite [Fintype G] (ρ : Representation ℚ G V)
    (τ : Representation ℚ G W) (f : Representation.IntertwiningMap ρ τ)
    (hf : Function.Injective f) (v : V)
    (hv : f v ∈ Representation.Coinvariants.ker τ) :
    v ∈ Representation.Coinvariants.ker ρ := by
  have hnorm : f (normSum ρ v) = normSum τ (f v) := by
    simp only [normSum, LinearMap.sum_apply, map_sum, f.isIntertwining]
  have hz : normSum ρ v = 0 := hf (by
    rw [hnorm, normSum_eq_zero_of_mem_ker τ (f v) hv, map_zero])
  have hc : (Fintype.card G : ℚ) • Representation.Coinvariants.mk ρ v = 0 := by
    rw [← normSum_coinvariant, hz, map_zero]
  apply (Representation.Coinvariants.mk_eq_zero ρ).mp
  exact (smul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)


/-- Restriction to a subgroup introduces only global coinvariant relations. -/
theorem ker_restrict_le (ρ : Representation ℚ G V) (H : Subgroup G) :
    Representation.Coinvariants.ker (ρ.comp H.subtype) ≤
      Representation.Coinvariants.ker ρ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g, v⟩, rfl⟩
  exact Representation.Coinvariants.sub_mem_ker (ρ := ρ) g.val v

/-- Every coinvariant relation already occurs in a finitely generated subgroup. -/
theorem mem_ker_exists_fg (ρ : Representation ℚ G V) (v : V)
    (hv : v ∈ Representation.Coinvariants.ker ρ) :
    ∃ H : Subgroup G, H.FG ∧ v ∈ Representation.Coinvariants.ker (ρ.comp H.subtype) := by
  classical
  obtain ⟨s, hs, hvs⟩ := Submodule.mem_span_finite_of_mem_span hv
  let r : s → G × V := fun t => Classical.choose (hs t.property)
  have hr (t : s) : ρ (r t).1 (r t).2 - (r t).2 = t.val :=
    Classical.choose_spec (hs t.property)
  let S : Finset G := Finset.univ.image (fun t : s => (r t).1)
  let H := Subgroup.closure (S : Set G)
  have hHfg : H.FG := (Group.fg_iff_subgroup_fg H).mp (inferInstance : Group.FG H)
  refine ⟨H, hHfg, ?_⟩
  have hle : Submodule.span ℚ (s : Set V) ≤
      Representation.Coinvariants.ker (ρ.comp H.subtype) := by
    apply Submodule.span_le.mpr
    intro t ht
    let t' : s := ⟨t, ht⟩
    have hg : (r t').1 ∈ H := Subgroup.subset_closure
      (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩)
    have hgen := Representation.Coinvariants.sub_mem_ker
      (ρ := ρ.comp H.subtype) (⟨(r t').1, hg⟩ : H) (r t').2
    change ρ (r t').1 (r t').2 - (r t').2 ∈
      Representation.Coinvariants.ker (ρ.comp H.subtype) at hgen
    have he : ρ (r t').1 (r t').2 - (r t').2 = t := hr t'
    rw [← he]
    exact hgen
  exact hle hvs

/-- Injective equivariant maps reflect coinvariant relations for locally finite groups. -/
theorem mem_ker_of_injective_locally_finite
    (hfinite : ∀ H : Subgroup G, H.FG → Finite H)
    (ρ : Representation ℚ G V) (τ : Representation ℚ G W)
    (f : Representation.IntertwiningMap ρ τ) (hf : Function.Injective f) (v : V)
    (hv : f v ∈ Representation.Coinvariants.ker τ) :
    v ∈ Representation.Coinvariants.ker ρ := by
  obtain ⟨H, hHfg, hH⟩ := mem_ker_exists_fg τ (f v) hv
  let := hfinite H hHfg
  let := Fintype.ofFinite H
  let fH : Representation.IntertwiningMap (ρ.comp H.subtype) (τ.comp H.subtype) :=
    { f.toLinearMap with isIntertwining' := fun g => f.isIntertwining' g.val }
  exact ker_restrict_le ρ H
    (mem_ker_of_injective_finite (ρ.comp H.subtype) (τ.comp H.subtype) fH hf v hH)

/-- Rational coinvariants preserve injections for any locally finite group. -/
theorem coinvariants_map_injective_locally_finite
    (hfinite : ∀ H : Subgroup G, H.FG → Finite H)
    (ρ : Representation ℚ G V) (τ : Representation ℚ G W)
    (f : Representation.IntertwiningMap ρ τ) (hf : Function.Injective f) :
    Function.Injective (Representation.Coinvariants.map ρ τ f) := by
  have hzero : ∀ z, Representation.Coinvariants.map ρ τ f z = 0 → z = 0 := by
    intro z
    refine Representation.Coinvariants.induction_on z fun v hv => ?_
    exact (Representation.Coinvariants.mk_eq_zero ρ).mpr
      (mem_ker_of_injective_locally_finite hfinite ρ τ f hf v
        ((Representation.Coinvariants.mk_eq_zero τ).mp hv))
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hxy, sub_self]

end General

open CategoryTheory

variable {G : Type u} [Group G]

/-- Exactness of rational coinvariants for locally finite groups. -/
theorem preservesHomology (hfinite : ∀ H : Subgroup G, H.FG → Finite H) :
    (Rep.coinvariantsFunctor.{v} ℚ G).PreservesHomology := by
  letI : (Rep.coinvariantsFunctor.{v} ℚ G).PreservesMonomorphisms :=
    { preserves := fun f hf => (ModuleCat.mono_iff_injective _).mpr
        (coinvariants_map_injective_locally_finite hfinite _ _ f.hom
          ((Rep.mono_iff_injective f).mp hf)) }
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _


end

end Submission.Obl.hs304_locally_finite_cover_rational_homology.CoinvariantExactness
