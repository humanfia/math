-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RadialHomotopy.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SpherePuncture.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.Contractible
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy
import Mathlib.Geometry.Manifold.Instances.Sphere

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RadialHomotopy.lean ======
section


/-! # The original punctured normed space and its same unit sphere -/

noncomputable section

open CategoryTheory ContinuousMap Set Metric
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

/-- Projection from a positive-radius product is a homotopy equivalence
whose section uses radius EXACTLY one. The same radius is interpolated
linearly, remaining positive throughout the homotopy. -/
def positiveRadiusProdHomotopyEquiv (X : Type u) [TopologicalSpace X] :
    (X × Ioi (0 : ℝ)) ≃ₕ X where
  toFun := ⟨Prod.fst, continuous_fst⟩
  invFun := ⟨fun x => (x, (⟨1, by norm_num⟩ : Ioi (0 : ℝ))), by fun_prop⟩
  left_inv := by
    refine ⟨⟨⟨fun p => (p.2.1, ⟨(1 - p.1.val) • (1 : ℝ) + p.1.val • p.2.2.val, ?_⟩), ?_⟩, ?_, ?_⟩⟩
    · exact (show Convex ℝ (Ioi (0 : ℝ)) from convex_Ioi 0) (by norm_num) p.2.2.property
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel 1 _)
    · fun_prop
    · intro x
      refine Prod.ext ?_ ?_
      · rfl
      · apply Subtype.ext
        simp
    · intro x
      refine Prod.ext ?_ ?_
      · rfl
      · apply Subtype.ext
        simp
  right_inv := Homotopic.refl _

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The SAME actual radial normalization retracts the original punctured
space onto its unit sphere, with the unit-radius inclusion as inverse. -/
def puncturedSpaceSphereHomotopyEquiv : ({0}ᶜ : Set E) ≃ₕ sphere (0 : E) 1 :=
  (homeomorphUnitSphereProd E).toHomotopyEquiv.trans
    (positiveRadiusProdHomotopyEquiv (sphere (0 : E) 1))

/-- The forward map is the actual radial normalization of the original point. -/
theorem puncturedSpaceSphereHomotopyEquiv_apply (x : ({0}ᶜ : Set E)) :
    ((puncturedSpaceSphereHomotopyEquiv E).toFun x : E) = ‖x.val‖⁻¹ • x.val :=
  homeomorphUnitSphereProd_apply_fst_coe E x

/-- The inverse is the SAME original sphere inclusion into the punctured space. -/
theorem puncturedSpaceSphereHomotopyEquiv_inv_apply (x : sphere (0 : E) 1) :
    ((puncturedSpaceSphereHomotopyEquiv E).invFun x : E) = x.val := by
  change (1 : ℝ) • x.val = x.val
  exact one_smul ℝ x.val

/-- The resulting isomorphism concerns the ORIGINAL singular homology
groups, and is induced by the same radial normalization. -/
def integralPuncturedSpaceSphereHomologyEquiv (n : ℕ) :
    integralSingularHomology n ({0}ᶜ : Set E) ≃ₗ[ℤ] integralSingularHomology n (sphere (0 : E) 1) :=
  integralSingularHomologyHomotopyEquiv n (puncturedSpaceSphereHomotopyEquiv E)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RadialHomotopy.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SpherePuncture.lean ======
section


/-! # The actual punctured sphere and stereographic coordinates -/

noncomputable section

open ContinuousMap Set Metric
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E]

/-- A unit vector and its antipode are distinct. -/
theorem unitSphere_ne_antipode (v : sphere (0 : E) 1) : v ≠ -v := by
  intro h
  have he : (v : E) = -(v : E) := congrArg Subtype.val h
  have hz : (2 : ℝ) • (v : E) = 0 := by
    rw [two_smul]
    exact (congrArg (fun x : E => x + (v : E)) he).trans (neg_add_cancel _)
  have hv : (v : E) = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hn := norm_eq_of_mem_sphere v
  rw [hv, norm_zero] at hn
  norm_num at hn

end

variable [InnerProductSpace ℝ E]

/-- Stereographic projection identifies the original sphere minus its
specified pole with the actual orthogonal hyperplane. -/
def spherePunctureHomeomorph (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ (v : E))ᗮ :=
  (stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ _)

/-- This homeomorphism uses the original stereographic map. -/
theorem spherePunctureHomeomorph_apply (v : sphere (0 : E) 1)
    (x : ({v}ᶜ : Set (sphere (0 : E) 1))) :
    spherePunctureHomeomorph v x = stereographic (norm_eq_of_mem_sphere v) x.val := rfl

/-- Every actual single-pole complement is contractible. -/
theorem spherePuncture_contractible (v : sphere (0 : E) 1) :
    ContractibleSpace ({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (spherePunctureHomeomorph v).contractibleSpace


/-- The two original antipodal pole complements cover the entire sphere. -/
theorem spherePunctures_cover (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ∪ {-v}ᶜ = univ := by
  ext x
  simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_cases h : x = v
  · exact Or.inr (h ▸ unitSphere_ne_antipode v)
  · exact Or.inl h

/-- Within the opposite-pole chart, the omitted north pole is exactly
coordinate zero, so the same two-pole intersection is a punctured hyperplane. -/
def sphereDoublePunctureHomeomorph (v : sphere (0 : E) 1) :
    {x : ({-v}ᶜ : Set (sphere (0 : E) 1)) | x.val ≠ v} ≃ₜ
      ({0}ᶜ : Set (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) := by
  let p : ({-v}ᶜ : Set (sphere (0 : E) 1)) := ⟨v, unitSphere_ne_antipode v⟩
  have hp : spherePunctureHomeomorph (-v) p = 0 := stereographic_neg_apply v
  refine (spherePunctureHomeomorph (-v)).subtype (fun x => ?_)
  change (x.val ≠ v) ↔ spherePunctureHomeomorph (-v) x ≠ 0
  rw [← hp, (spherePunctureHomeomorph (-v)).injective.ne_iff]
  apply not_congr
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SpherePuncture.lean ======
