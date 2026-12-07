-- Adapted from this LOT tree, o060 at f6e9829, PhaseHyperplanes.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, PhaseHyperplanes.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.FiniteSpectralInertia

/-! An invariant Hessian at a critical circle orbit has the same reduced
quadratic form on any two hyperplanes complementary to the orbit tangent. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading.PhaseHyperplanes

open Module GaugeInertia
open scoped RealInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def along (p : V) (ℓ : V →ₗ[ℝ] ℝ) : End ℝ V :=
  LinearMap.id - ((ℓ p)⁻¹ • ℓ).smulRight p

private theorem along_apply (p x : V) (ℓ : V →ₗ[ℝ] ℝ) :
    along p ℓ x = x-((ℓ p)⁻¹*ℓ x) • p := rfl

private theorem along_mem (p x : V) (ℓ : V →ₗ[ℝ] ℝ) (hp : ℓ p ≠ 0) :
    along p ℓ x ∈ ℓ.ker := by
  change ℓ (along p ℓ x) = 0
  rw [along_apply,map_sub,map_smul,smul_eq_mul]
  field_simp <;> ring

private theorem along_self (p : V) (ℓ : V →ₗ[ℝ] ℝ) (hp : ℓ p ≠ 0) : along p ℓ p = 0 := by
  rw [along_apply,inv_mul_cancel₀ hp,one_smul,sub_self]

private theorem along_fixed (p : V) (ℓ : V →ₗ[ℝ] ℝ) {x : V} (hx : x ∈ ℓ.ker) :
    along p ℓ x = x := by
  rw [along_apply,show ℓ x = 0 from hx,mul_zero,zero_smul,sub_zero]

private theorem along_comp (p x : V) (f k : V →ₗ[ℝ] ℝ) (hp : f p ≠ 0) :
    along p f (along p k x) = along p f x := by
  rw [along_apply p x k,map_sub,map_smul,along_self p f hp,smul_zero,sub_zero]

private def sliceMap (K : Submodule ℝ V) (w : V) (hw : w ∈ K) (f k : V →ₗ[ℝ] ℝ) (hk : k w ≠ 0) :
    (K ⊓ f.ker : Submodule ℝ V) →ₗ[ℝ] (K ⊓ k.ker : Submodule ℝ V) :=
  ((along w k).comp (K ⊓ f.ker).subtype).codRestrict _ (fun x =>
    ⟨by change along w k x.val ∈ K; rw [along_apply]; exact K.sub_mem x.property.1 (K.smul_mem _ hw),
      along_mem w x.val k hk⟩)

/-- Projection along one common transverse vector identifies two
hyperplanes in a finite window, independently of the quadratic form. -/
def sliceEquiv (K : Submodule ℝ V) (w : V) (hw : w ∈ K) (f k : V →ₗ[ℝ] ℝ) (hf : f w ≠ 0) (hk : k w ≠ 0) :
    (K ⊓ f.ker : Submodule ℝ V) ≃ₗ[ℝ] (K ⊓ k.ker : Submodule ℝ V) := by
  let F := sliceMap K w hw f k hk
  let G := sliceMap K w hw k f hf
  have left (v) : G (F v) = v := Subtype.ext ((along_comp w v.val f k hf).trans (along_fixed w f v.property.2))
  have right (v) : F (G v) = v := Subtype.ext ((along_comp w v.val k f hk).trans (along_fixed w k v.property.2))
  exact LinearEquiv.ofBijective F ⟨Function.LeftInverse.injective left,Function.RightInverse.surjective right⟩

theorem sliceEquiv_apply (K : Submodule ℝ V) (w : V) (hw : w ∈ K) (f k : V →ₗ[ℝ] ℝ)
    (hf : f w ≠ 0) (hk : k w ≠ 0) (x : (K ⊓ f.ker : Submodule ℝ V)) :
    ((sliceEquiv K w hw f k hf hk x : (K ⊓ k.ker : Submodule ℝ V)) : V) = x.val - ((k w)⁻¹*k x.val) • w := rfl

private theorem form_along (Q : QuadraticForm ℝ V) (p : V)
    (radical : ∀ x, Q.associated p x = 0) (ℓ : V →ₗ[ℝ] ℝ) (x : V) :
    Q (along p ℓ x) = Q x := by
  have right (w : V) : Q.associated w p = 0 := (QuadraticMap.associated_isSymm ℝ Q w p).trans (radical w)
  have rp : Q.associated p = 0 := LinearMap.ext radical
  have eqmap : Q.associated (along p ℓ x) = Q.associated x := by
    rw [along_apply,map_sub,map_smul,rp,smul_zero,sub_zero]
  calc
    _ = Q.associated (along p ℓ x) (along p ℓ x) :=
      (QuadraticMap.associated_eq_self_apply ℝ Q _).symm
    _ = _ := by rw [eqmap,along_apply,map_sub,map_smul,right,smul_zero,sub_zero,
      QuadraticMap.associated_eq_self_apply]

/-- Projection along the actual phase tangent identifies the two reduced
quadratic forms, allowing the comparison slice to be centered at a nearby
monopole. This holds also for a degenerate quadratic form. -/
theorem equivalent (Q : QuadraticForm ℝ V) (p : V) (radical : ∀ x, Q.associated p x = 0)
    (f k : V →ₗ[ℝ] ℝ) (hf : f p ≠ 0) (hk : k p ≠ 0) :
    (Q.restrict f.ker).Equivalent (Q.restrict k.ker) := by
  let F := ((along p k).comp f.ker.subtype).codRestrict k.ker (fun x => along_mem p x k hk)
  let G := ((along p f).comp k.ker.subtype).codRestrict f.ker (fun x => along_mem p x f hf)
  have left (x : f.ker) : G (F x) = x := Subtype.ext
    ((along_comp p (x:V) f k hf).trans (along_fixed p f x.property))
  have right (x : k.ker) : F (G x) = x := Subtype.ext
    ((along_comp p (x:V) k f hk).trans (along_fixed p k x.property))
  let e : f.ker ≃ₗ[ℝ] k.ker := LinearEquiv.ofBijective F
    ⟨Function.LeftInverse.injective left,Function.RightInverse.surjective right⟩
  exact ⟨{toLinearEquiv := e, map_app' := fun x => form_along Q p radical k x}⟩

theorem signature (Q : QuadraticForm ℝ V) (p : V) (radical : ∀ x, Q.associated p x = 0)
    (f k : V →ₗ[ℝ] ℝ) (hf : f p ≠ 0) (hk : k p ≠ 0) :
    sigNeg (Q.restrict f.ker) = sigNeg (Q.restrict k.ker) :=
  (equivalent Q p radical f k hf hk).sigNeg_eq

/-- A phase sufficiently close to a detected reference phase is transverse
to the hyperplane cut out by the reference. -/
theorem phase_nonorthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {q p : H}
    (close : ‖p-q‖ < ‖q‖) : ⟪q,p⟫ ≠ 0 := by
  intro orth
  have h := real_inner_le_norm q (q-p)
  rw [inner_sub_right,orth,sub_zero,real_inner_self_eq_norm_sq,pow_two,norm_sub_rev q p] at h
  exact (not_le_of_gt close) (le_of_mul_le_mul_left h (lt_of_le_of_lt (norm_nonneg _) close))

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading.PhaseHyperplanes
