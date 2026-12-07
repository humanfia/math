import Submission.Lib.SphereRealization
import Submission.Obl.Configuration__existsPoweredPairDirection.Smoothing

/-! Extending a nullhomotopic boundary value radially, in any coordinates for a
finite-dimensional ball. -/

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Metric NormedSpace Topology Function
open scoped unitInterval Quaternion

noncomputable section

abbrev QuatSphere := SphereOf (Quaternion ℝ)

/-- The sphere torsion input to the cell extensions. -/
def SpherePowerNull : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ f : C(Submission.Lib.SphereRealization.UnitSphere n, QuatSphere),
    ∃ k : ℕ, 0 < k ∧ (f ^ k).Homotopic 1

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def normalizedEquivMap (e : V ≃L[ℝ] W) : C(SphereOf V, SphereOf W) := by
  have hn (x : SphereOf V) : e x.val ≠ 0 :=
    e.map_ne_zero_iff.mpr (ne_of_mem_sphere x.prop one_ne_zero)
  exact ⟨fun x ↦ ⟨normalize (e x.val), mem_sphere_zero_iff_norm.mpr (norm_normalize (hn x))⟩,
    (((e.continuous.comp continuous_subtype_val).norm.inv₀
      (fun x ↦ norm_ne_zero_iff.mpr (hn x))).smul (e.continuous.comp continuous_subtype_val)).subtype_mk _⟩

theorem normalizedEquivMap_left (e : V ≃L[ℝ] W) (x : SphereOf V) :
    normalizedEquivMap e.symm (normalizedEquivMap e x) = x := by
  apply Subtype.ext
  change normalize (e.symm (‖e x.val‖⁻¹ • e x.val)) = x.val
  rw [map_smul, e.symm_apply_apply, normalize_smul_of_pos,
    normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.prop)]
  exact inv_pos.mpr (norm_pos_iff.mpr (e.map_ne_zero_iff.mpr (ne_of_mem_sphere x.prop one_ne_zero)))

/-- Collapsing the zero end of the cylinder gives the closed ball. -/
theorem extend_nullhomotopic [FiniteDimensional ℝ V] (u₀ : SphereOf V)
    {Y : Type*} [TopologicalSpace Y] (y : Y) {f : C(SphereOf V, Y)}
    (h : f.Homotopic (.const _ y)) :
    ∃ g : C(BallOf V, Y), ∀ x : SphereOf V, g (ballIncl x) = f x := by
  let q : C(I × SphereOf V, BallOf V) :=
    ⟨fun z ↦ ⟨(z.1 : ℝ) • z.2.val, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg z.1.prop.1, mem_sphere_zero_iff_norm.mp z.2.prop, mul_one]
      exact z.1.prop.2)⟩,
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hs : Surjective q := by
    intro x
    by_cases hx : x.val = 0
    · exact ⟨(0,u₀), Subtype.ext (by change (0 : ℝ) • _ = x.val; rw [hx, zero_smul])⟩
    · let r : I := ⟨‖x.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp x.prop⟩
      exact ⟨(r, ⟨normalize x.val, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩),
        Subtype.ext (norm_smul_normalize x.val)⟩
  have hq := q.continuous.isClosedMap.isQuotientMap q.continuous hs
  obtain ⟨H⟩ := h.symm
  have fac : FactorsThrough H q := by
    rintro ⟨r,u⟩ ⟨s,v⟩ he
    have hv : (r : ℝ) • u.val = (s : ℝ) • v.val := congrArg Subtype.val he
    have hr := congrArg norm hv
    rw [norm_smul, norm_smul, Real.norm_of_nonneg r.prop.1, Real.norm_of_nonneg s.prop.1,
      mem_sphere_zero_iff_norm.mp u.prop, mem_sphere_zero_iff_norm.mp v.prop, mul_one, mul_one] at hr
    obtain rfl : r = s := Subtype.ext hr
    by_cases h0 : r = 0
    · subst r
      simp
    · have hne : (r : ℝ) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
      obtain rfl : u = v := Subtype.ext ((smul_right_injective _ hne) hv)
      rfl
  let g := hq.lift H.toContinuousMap fac
  refine ⟨g, fun x ↦ ?_⟩
  have h1 : q (1,x) = ballIncl x := Subtype.ext (one_smul ℝ x.val)
  rw [← h1]
  exact (DFunLike.congr_fun (hq.lift_comp H.toContinuousMap fac) (1,x)).trans (H.map_one_left x)

/-- A power of a map on the boundary of a ball of dimension at least seven
extends over that ball. The norm may be a product norm. -/
theorem fill_ball_of_spherePowerNull (h : SpherePowerNull) [FiniteDimensional ℝ V]
    (n : ℕ) (hn : 6 ≤ n) (hd : Module.finrank ℝ V = n + 1) (f : C(SphereOf V, QuatSphere)) :
    ∃ k : ℕ, 0 < k ∧ ∃ g : C(BallOf V, QuatSphere), ∀ x, g (ballIncl x) = f x ^ k := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hd)
  let q := normalizedEquivMap e.symm
  obtain ⟨k,hk,⟨H⟩⟩ := h n hn (f.comp q)
  let H' := H.compContinuousMap (normalizedEquivMap e)
  have hf : ((f.comp q) ^ k).comp (normalizedEquivMap e) = f ^ k := by
    ext1 x
    change f (normalizedEquivMap e.symm (normalizedEquivMap e x)) ^ k = f x ^ k
    rw [normalizedEquivMap_left]
  have hc : (f ^ k).Homotopic (.const _ (1 : QuatSphere)) := hf ▸ ⟨H'⟩
  let u : Submission.Lib.SphereRealization.UnitSphere n :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨k,hk,extend_nullhomotopic (q u) 1 hc⟩

end

end Submission.Obl.Configuration__existsPoweredPairDirection
