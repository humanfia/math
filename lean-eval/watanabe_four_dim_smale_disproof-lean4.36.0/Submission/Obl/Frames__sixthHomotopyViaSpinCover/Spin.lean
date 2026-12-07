import Mathlib

/-! The unit quaternion pairs act on Euclidean four-space by left and right
multiplication. We use reflections to identify the image and its other coset. -/
namespace Submission.Obl.Frames__sixthHomotopyViaSpinCover

open scoped Quaternion RealInnerProductSpace Topology
open Topology Submodule

noncomputable section

abbrev UnitQuat := Metric.sphere (0 : ℍ) 1
abbrev Ortho := ℍ ≃ₗᵢ[ℝ] ℍ

def orthoOperator (U : Ortho) : ℍ →L[ℝ] ℍ := U.toContinuousLinearEquiv.toContinuousLinearMap

scoped instance : TopologicalSpace Ortho := .induced orthoOperator inferInstance

theorem orthoEmbedding : IsEmbedding orthoOperator :=
  ⟨⟨rfl⟩, fun _ _ h ↦ LinearIsometryEquiv.ext fun x ↦ DFunLike.congr_fun h x⟩

local instance : T2Space Ortho := orthoEmbedding.t2Space

theorem continuous_ortho_iff {A : Type*} [TopologicalSpace A] {f : A → Ortho} :
    Continuous f ↔ ∀ x, Continuous (fun a ↦ f a x) :=
  orthoEmbedding.isInducing.continuous_iff.trans continuous_clm_apply

private theorem quat_norm (q : UnitQuat) : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.prop

private theorem star_unit (q : UnitQuat) : star q.val = q.val⁻¹ := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, quat_norm]
  simp

/-- The homomorphism from pairs of unit quaternions to the orthogonal group. -/
def spin : UnitQuat × UnitQuat →* Ortho where
  toFun q := ((⟨(ContinuousLinearMap.mulLeftRight ℝ ℍ q.1.val (star q.2.val)).toLinearMap,
    fun x ↦ by
      change ‖q.1.val * x * star q.2.val‖ = ‖x‖
      simp [norm_mul]⟩ : ℍ →ₗᵢ[ℝ] ℍ).toLinearIsometryEquiv rfl)
  map_one' := by ext x : 1; change 1 * x * star (1 : ℍ) = x; simp
  map_mul' := by
    intro a b
    ext x : 1
    change (a.1.val * b.1.val) * x * star (a.2.val * b.2.val) =
      a.1.val * (b.1.val * x * star b.2.val) * star a.2.val
    simp [mul_assoc]

theorem spin_apply (q : UnitQuat × UnitQuat) (x : ℍ) :
    spin q x = q.1.val * x * star q.2.val := rfl

/-- Quaternion conjugation, as a real orthogonal transformation. -/
private def conjIso : Ortho where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' := Quaternion.star_smul
  norm_map' := Quaternion.norm_star

theorem spin_continuous : Continuous spin := by
  apply continuous_ortho_iff.mpr
  intro x
  simp only [spin_apply]
  have h₁ : Continuous (fun q : UnitQuat × UnitQuat ↦ q.1.val) :=
    (continuous_subtype_val (p := fun a : ℍ ↦ a ∈ UnitQuat)).comp continuous_fst
  have h₂ : Continuous (fun q : UnitQuat × UnitQuat ↦ q.2.val) :=
    (continuous_subtype_val (p := fun a : ℍ ↦ a ∈ UnitQuat)).comp continuous_snd
  have hs : Continuous (fun q : UnitQuat × UnitQuat ↦ star q.2.val) := conjIso.continuous.comp h₂
  exact (h₁.mul continuous_const).mul hs

private theorem conj_mul_spin (q : UnitQuat × UnitQuat) :
    conjIso * spin q = spin q.swap * conjIso := by
  ext x : 1
  change star (q.1.val * x * star q.2.val) = q.2.val * star x * star q.1.val
  simp [mul_assoc]

private theorem conj_mul_self : conjIso * conjIso = 1 := by
  ext x : 1
  exact star_star x

private theorem reflection_unit (u : UnitQuat) :
    (ℝ ∙ u.val)ᗮ.reflection = spin (-u, u⁻¹) * conjIso := by
  ext x : 1
  rw [reflection_orthogonal_apply, reflection_singleton_apply, quat_norm]
  have hu : star u.val * u.val = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, quat_norm]
    simp
  have e := congrArg (· * u.val) (Quaternion.self_add_star' (u.val * star x))
  simp only [star_mul, star_star, add_mul, mul_assoc, hu, mul_one, Quaternion.coe_mul_eq_smul] at e
  change -(2 • (inner ℝ u.val x / (1:ℝ)^2) • u.val - x) =
    (-u.val) * star x * star (u.val⁻¹)
  rw [← star_unit, star_star, neg_mul, neg_mul, neg_inj, one_pow, div_one,
    two_nsmul, ← add_smul, ← two_mul, Quaternion.inner_def, ← e]
  rw [mul_assoc]
  abel

private def Represented (U : Ortho) : Prop :=
  ∃ q, U = spin q ∨ U = spin q * conjIso

private theorem represented_mul {U V : Ortho} (hu : Represented U) (hv : Represented V) :
    Represented (U * V) := by
  obtain ⟨a, rfl | rfl⟩ := hu <;> obtain ⟨b, rfl | rfl⟩ := hv
  · exact ⟨a * b, .inl (spin.map_mul ..).symm⟩
  · exact ⟨a * b, .inr (by rw [map_mul, mul_assoc])⟩
  · exact ⟨a * b.swap, .inr (by rw [map_mul, mul_assoc, conj_mul_spin, mul_assoc])⟩
  · exact ⟨a * b.swap, .inl (by
      rw [map_mul, mul_assoc, ← mul_assoc conjIso, conj_mul_spin, mul_assoc, conj_mul_self,
        mul_one])⟩

private theorem represented_all (U : Ortho) : Represented U := by
  obtain ⟨l, hlen, rfl⟩ := U.reflections_generate_dim
  clear hlen
  induction l with
  | nil => exact ⟨1, .inl spin.map_one.symm⟩
  | cons v vs ih =>
    apply represented_mul _ ih
    by_cases hv : v = 0
    · subst v
      refine ⟨1, .inl ?_⟩
      rw [map_one]
      ext x : 1
      apply reflection_mem_subspace_eq_self
      simp
    · let u : UnitQuat := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)⟩
      have he : ℝ ∙ u.val = ℝ ∙ v :=
        span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
      refine ⟨(-u, u⁻¹), .inr ?_⟩
      change (ℝ ∙ v)ᗮ.reflection = _
      exact (congrArg (fun p : Submodule ℝ ℍ ↦ pᗮ.reflection) he.symm).trans (reflection_unit u)

private theorem spin_range_open : IsOpen (spin.range : Set Ortho) := by
  by_cases hc : conjIso ∈ spin.range
  · have hu : (spin.range : Set Ortho) = Set.univ := Set.eq_univ_iff_forall.mpr fun U ↦ by
      obtain ⟨q, rfl | rfl⟩ := represented_all U
      · exact ⟨q, rfl⟩
      · exact spin.range.mul_mem ⟨q, rfl⟩ hc
    rw [hu]
    exact isOpen_univ
  · have e : (spin.range : Set Ortho)ᶜ = Set.range (fun q ↦ spin q * conjIso) := by
      ext U
      constructor
      · intro h
        obtain ⟨q, rfl | rfl⟩ := represented_all U
        · exact (h ⟨q, rfl⟩).elim
        · exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩ h
        exact hc ((spin.range.mul_mem_cancel_left (show spin q ∈ spin.range from ⟨q, rfl⟩)).mp h)
    apply isClosed_compl_iff.mp
    rw [e]
    apply (isCompact_range _).isClosed
    apply continuous_ortho_iff.mpr
    intro x
    exact continuous_ortho_iff.mp spin_continuous (conjIso x)

private theorem central_real (a : ℍ) (h : ∀ x, a * x = x * a) : a = (a.re : ℝ) := by
  let i : ℍ := ⟨0, 1, 0, 0⟩
  let j : ℍ := ⟨0, 0, 1, 0⟩
  have h₁ := congrArg QuaternionAlgebra.imK (h j)
  have h₂ := congrArg QuaternionAlgebra.imK (h i)
  have h₃ := congrArg QuaternionAlgebra.imJ (h i)
  simp [i, j] at h₁ h₂ h₃
  apply Quaternion.ext <;> simp <;> linarith

private theorem spin_kernel_finite : (spin.ker : Set (UnitQuat × UnitQuat)).Finite := by
  apply (Set.toFinite ({((1, 1) : UnitQuat × UnitQuat), (-1, -1)} : Set _)).subset
  rintro ⟨u, v⟩ h
  have e (x : ℍ) : u.val * x * star v.val = x :=
    DFunLike.congr_fun (spin.mem_ker.mp h) x
  have cancel (x : ℍ) : u.val * x = x * v.val := by
    have he := congrArg (· * v.val) (e x)
    simpa only [mul_assoc, star_unit, inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere v), mul_one]
      using he
  have huv : u = v := Subtype.ext (by simpa using cancel 1)
  subst v
  have hreal := central_real u.val cancel
  have he : |u.val.re| = 1 := by
    rw [← Real.norm_eq_abs, ← Quaternion.norm_coe, ← hreal, quat_norm]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp he with hp | hn
  · have : u = 1 := Subtype.ext (by rw [hreal, hp]; rfl)
    simp [this]
  · have : u = -1 := Subtype.ext (by rw [hreal, hn]; rfl)
    simp [this]

/-- Over its image, the quaternion action is the quotient by the diagonal
pair of signs. The complementary component has empty fibers. -/
theorem spin_isCoveringMap : IsCoveringMap spin := by
  have hc : Continuous spin.rangeRestrict := spin_continuous.subtype_mk _
  have hq := hc.isClosedMap.isQuotientMap hc spin.rangeRestrict_surjective
  have hd : IsDiscrete (spin.rangeRestrict.ker : Set (UnitQuat × UnitQuat)) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact spin_kernel_finite.isDiscrete
  have hl := (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd).isLocalHomeomorph
  exact isLocalHomeomorph_iff_isCoveringMap.mp
    (spin_range_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hl)

end
end Submission.Obl.Frames__sixthHomotopyViaSpinCover
