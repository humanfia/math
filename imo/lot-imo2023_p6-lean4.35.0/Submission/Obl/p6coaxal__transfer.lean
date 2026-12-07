import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-!
# `Submission.p6coaxal.transfer`

An affine map multiplying all distances by one fixed positive constant preserves Euclidean
angles and belongs to the family of similarities, so it maps circumspheres of simplices to
circumspheres of their images.

The main work is in two helper lemmas:

* `angle_map_of_dist_mul`: the linear part of such a map scales norms by the constant, hence
  after rescaling is a linear isometry, and the unoriented angle is invariant under a nonzero
  scalar multiple and under a linear isometry;
* `mem_circumsphere_map`: the image circumsphere is the image of the circumsphere, because the
  image of the circumcenter is equidistant from the image vertices and lies in their affine
  span, and the radius scales by the constant.
-/

namespace Submission.Obl.p6coaxal__transfer

variable {V P V' P' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [MetricSpace P'] [NormedAddTorsor V' P']

/-- The linear part of a map multiplying all distances by `c` scales norms by `c`. -/
lemma norm_linear_eq_mul (f : P →ᵃ[ℝ] P') (c : ℝ) (hc : 0 < c)
    (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y) (v : V) :
    ‖f.linear v‖ = c * ‖v‖ := by
  have h := hf (v +ᵥ AddTorsor.nonempty.some) AddTorsor.nonempty.some
  rw [dist_eq_norm_vsub V', dist_eq_norm_vsub V] at h
  rw [← AffineMap.linear_apply_vsub, vadd_vsub] at h
  exact h

/-- A similarity whose distance scale is `c > 0` is injective. -/
lemma injective_of_dist_mul (f : P →ᵃ[ℝ] P') (c : ℝ) (hc : 0 < c)
    (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y) : Function.Injective f := by
  intro x y hxy
  have h : c * dist x y = 0 := by rw [← hf x y, hxy, dist_self]
  exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')

/-- The linear part of a similarity, rescaled by the inverse of its scale, is a linear
isometry. -/
noncomputable def linearIsometryOf (f : P →ᵃ[ℝ] P') (c : ℝ) (hc : 0 < c)
    (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y) : V →ₗᵢ[ℝ] V' :=
  LinearIsometry.mk ((c⁻¹ : ℝ) • f.linear) fun v => by
    rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc,
      norm_linear_eq_mul f c hc hf, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- A similarity preserves the (unoriented) angle at a point. -/
lemma angle_map_of_dist_mul (f : P →ᵃ[ℝ] P') (c : ℝ) (hc : 0 < c)
    (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y) (x y z : P) :
    EuclideanGeometry.angle (f x) (f y) (f z) = EuclideanGeometry.angle x y z := by
  simp only [EuclideanGeometry.angle]
  rw [← AffineMap.linear_apply_vsub f x y, ← AffineMap.linear_apply_vsub f z y]
  set L := linearIsometryOf f c hc hf
  have hL : ∀ v : V, f.linear v = c • L v := by
    intro v
    show f.linear v = c • ((c⁻¹ : ℝ) • f.linear v)
    rw [smul_smul, mul_comm c c⁻¹, inv_mul_cancel₀ hc.ne', one_smul]
  rw [hL, hL, InnerProductGeometry.angle_smul_smul hc.ne', L.angle_map]

/-- Membership in the circumsphere is preserved by a similarity, in the sense that `X` lies
on the circumsphere of a simplex iff `f X` lies on the circumsphere of its image. -/
lemma mem_circumsphere_map (f : P →ᵃ[ℝ] P') (c : ℝ) (hc : 0 < c)
    (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y)
    {n : ℕ} (s : Affine.Simplex ℝ P n) (X : P) :
    X ∈ s.circumsphere ↔
      f X ∈ (s.map f (injective_of_dist_mul f c hc hf)).circumsphere := by
  have hinj := injective_of_dist_mul f c hc hf
  have hp : f s.circumcenter ∈ affineSpan ℝ (Set.range (s.map f hinj).points) := by
    have h1 : f s.circumcenter ∈ AffineSubspace.map f (affineSpan ℝ (Set.range s.points)) :=
      AffineSubspace.mem_map_of_mem f s.circumcenter_mem_affineSpan
    rw [AffineSubspace.map_span] at h1
    rw [Affine.Simplex.map_points, Set.range_comp]
    exact h1
  have hd : ∀ i : Fin (n + 1),
      dist ((s.map f hinj).points i) (f s.circumcenter) = c * s.circumradius := by
    intro i
    rw [Affine.Simplex.map_points, Function.comp_apply, hf,
      Affine.Simplex.dist_circumcenter_eq_circumradius]
  have hcenter : (s.map f hinj).circumcenter = f s.circumcenter :=
    ((s.map f hinj).eq_circumcenter_of_dist_eq hp hd).symm
  have hradius : (s.map f hinj).circumradius = c * s.circumradius :=
    ((s.map f hinj).eq_circumradius_of_dist_eq hp hd).symm
  simp only [EuclideanGeometry.mem_sphere, Affine.Simplex.circumsphere_center,
    Affine.Simplex.circumsphere_radius, hcenter, hradius]
  rw [hf X s.circumcenter]
  exact ⟨fun h => congrArg (c * ·) h, fun h => mul_left_cancel₀ hc.ne' h⟩

end Submission.Obl.p6coaxal__transfer

theorem Submission.p6coaxal.transfer : ∀ {V P V' P' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [MetricSpace P'] [NormedAddTorsor V' P'] (f : P →ᵃ[ℝ] P') (c : ℝ) (hc : 0 < c) (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y), (∀ x y z : P, EuclideanGeometry.angle (f x) (f y) (f z) = EuclideanGeometry.angle x y z) ∧ (∀ (A A₁ A₂ : P) (h : AffineIndependent ℝ ![A, A₁, A₂]) (h' : AffineIndependent ℝ ![f A, f A₁, f A₂]) (X : P), (X ∈ (⟨![A, A₁, A₂], h⟩ : Affine.Triangle ℝ P).circumsphere ↔ f X ∈ (⟨![f A, f A₁, f A₂], h'⟩ : Affine.Triangle ℝ P').circumsphere)) := by
  intro V P V' P' iV iV' iP iP' iV₂ iV₂' iP₂ iP₂' f c hc hf
  constructor
  · intro x y z
    exact Submission.Obl.p6coaxal__transfer.angle_map_of_dist_mul f c hc hf x y z
  · intro A A₁ A₂ h h' X
    have hmap : ((⟨![A, A₁, A₂], h⟩ : Affine.Triangle ℝ P).map f
        (Submission.Obl.p6coaxal__transfer.injective_of_dist_mul f c hc hf)) =
        (⟨![f A, f A₁, f A₂], h'⟩ : Affine.Triangle ℝ P') := by
      ext i
      fin_cases i <;> rfl
    rw [← hmap]
    exact Submission.Obl.p6coaxal__transfer.mem_circumsphere_map f c hc hf _ X
