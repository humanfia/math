import Submission.Obl.Configuration__existsPoweredPairDirection.Hemispheres

/-!
# Powered extension over the antipodal parameter sphere

On passing from an equator to the next sphere, attach the product of the
truncation ball with the upper hemisphere disk. A new positive power extends
over this product ball. Use the antipode for the lower hemisphere. The
equatorial extension from the previous stage is already even.
-/

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Submission.Lib FixedDisk TetrahedronIntegral Metric

noncomputable section

theorem fill_even_family (h : SpherePowerNull) (n : ℕ)
    (f : C(SphereOf TruncationSpace × SphereOf (V n), QuatSphere))
    (even : ∀ a u, f (a,antipode u) = f (a,u)) :
    ∃ k : ℕ, 0 < k ∧ ∃ g : C(BallOf TruncationSpace × SphereOf (V n), QuatSphere),
      (∀ a u, g (a,antipode u) = g (a,u)) ∧ ∀ a u, g (ballIncl a,u) = f (a,u) ^ k := by
  induction n with
  | zero =>
    have empty (u : SphereOf (V 0)) : False := by
      have hz : u.val = 0 := by ext i; exact Fin.elim0 i
      exact ne_of_mem_sphere u.prop one_ne_zero hz
    exact ⟨1,one_pos,1,fun _ u ↦ (empty u).elim,fun _ u ↦ (empty u).elim⟩
  | succ n ih =>
    let e := f.comp ((ContinuousMap.id _).prodMap equator)
    have he (a u) : e (a,antipode u) = e (a,u) := by
      change f (a,equator (antipode u)) = f (a,equator u)
      rw [equator_antipode, even]
    obtain ⟨d,hd,g,hge,hgb⟩ := ih e he
    let b := (f.comp ((ContinuousMap.id _).prodMap hemisphere)) ^ d
    have agree (a u) : b (a,ballIncl u) = g (ballIncl a,u) := (hgb a u).symm
    have dim : Module.finrank ℝ (TruncationSpace × V n) = (6+n)+1 := by
      simp only [TruncationSpace, Base, E, FixedDisk.V, Module.finrank_prod, Module.finrank_self,
        finrank_euclideanSpace_fin]
      omega
    obtain ⟨k,hk,p,pl,pr⟩ := fill_product_ball h (6+n) (by omega) dim b g agree
    obtain ⟨G,Ge,Gp⟩ := extend_hemispheres p (by
      intro x u
      rw [pr,pr,hge])
    refine ⟨d*k,Nat.mul_pos hd hk,G,Ge,?_⟩
    intro a u
    rcases hemisphere_cover u with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · rw [Gp,pl,pow_mul]
      rfl
    · rw [Ge,even,Gp,pl,pow_mul]
      rfl

/-- Transport the quaternion-group extension back to the tuple-valued power
prescription on the physical direction sphere. -/
theorem powerFilling_of_spherePowerNull (h : SpherePowerNull) : PowerFilling := by
  intro f hf
  let toQ : C(SphereOf E, QuatSphere) :=
    ⟨fun u ↦ ⟨coord.symm u.val, mem_sphere_zero_iff_norm.mpr (by
      rw [coord.symm.norm_map, mem_sphere_zero_iff_norm.mp u.prop])⟩,
      (coord.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let fromQ : C(QuatSphere, SphereOf E) :=
    ⟨fun u ↦ ⟨coord u.val, mem_sphere_zero_iff_norm.mpr (by
      rw [coord.norm_map, mem_sphere_zero_iff_norm.mp u.prop])⟩,
      (coord.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨k,hk,g,hge,hgb⟩ := fill_even_family h 4 (toQ.comp f) (fun a u ↦ congrArg toQ (hf a u))
  exact ⟨k,hk,fromQ.comp g,fun a u ↦ congrArg fromQ (hge a u),
    fun a u ↦ congrArg (fun z : QuatSphere ↦ coord z.val) (hgb a u)⟩

end

end Submission.Obl.Configuration__existsPoweredPairDirection
