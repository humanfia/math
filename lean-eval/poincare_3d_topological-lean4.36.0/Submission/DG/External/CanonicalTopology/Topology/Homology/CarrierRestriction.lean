-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionBoundary.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopy.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopyIdentity.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineNaturality.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionNaturality.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CarrierRestriction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.AffineSubdivision
import Submission.DG.External.CanonicalTopology.Topology.Homology.ChainSupport

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionBoundary.lean ======
section


/-! # Subdivision commutes with the original affine-chain boundary -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Barycentric subdivision commutes with the original singular boundary
on every affine chain in the same convex carrier, including degree one. -/
theorem affineSingularSubdivision_boundary (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularChainsIn (n + 1) A) :
    (integralSingularChains E).d (n + 1) n (affineSingularSubdivision (n + 1) c) =
      affineSingularSubdivision n ((integralSingularChains E).d (n + 1) n c) := by
  induction n with
  | zero =>
    let F := ((integralSingularChains E).d 1 0).hom.comp (affineSingularSubdivision 1) -
      (affineSingularSubdivision 0).comp ((integralSingularChains E).d 1 0).hom
    have h : affineSingularChainsIn 1 A ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change F (affineSingularChain 1 v) = 0
      apply sub_eq_zero.mpr
      change (integralSingularChains E).d 1 0
        (affineSingularSubdivision 1 (affineSingularChain 1 v)) = _
      rw [affineSingularSubdivision_succ, affineSingularSubdivision_zero]
      exact affineSingularCone_bounds_zero (affineSimplexBarycenter 1 v) A
        (affineSingularChainsIn_boundary 0 A (affineSingularChain_mem 1 A v hv))
          (LinearMap.congr_fun integralSingularAugmentation_boundary (affineSingularChain 1 v))
    exact sub_eq_zero.mp (h hc)
  | succ n ih =>
    let F := ((integralSingularChains E).d (n + 2) (n + 1)).hom.comp
      (affineSingularSubdivision (n + 2)) - (affineSingularSubdivision (n + 1)).comp
        ((integralSingularChains E).d (n + 2) (n + 1)).hom
    have h : affineSingularChainsIn (n + 2) A ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change F (affineSingularChain (n + 2) v) = 0
      apply sub_eq_zero.mpr
      have hδ := affineSingularChainsIn_boundary (n + 1) A
        (affineSingularChain_mem (n + 2) A v hv)
      have hS := affineSingularSubdivision_mem (n + 1) hA hδ
      have hz := ih hδ
      have hdd : (integralSingularChains E).d (n + 1) n
          ((integralSingularChains E).d (n + 2) (n + 1) (affineSingularChain (n + 2) v)) = 0 :=
        congrArg (fun f : (integralSingularChains E).X (n + 2) ⟶
          (integralSingularChains E).X n => f (affineSingularChain (n + 2) v))
            ((integralSingularChains E).d_comp_d (n + 2) (n + 1) n)
      rw [hdd, map_zero] at hz
      change (integralSingularChains E).d (n + 2) (n + 1)
        (affineSingularSubdivision (n + 2) (affineSingularChain (n + 2) v)) = _
      rw [affineSingularSubdivision_succ, affineSingularCone_boundary n _ A hS,
        hz, map_zero, sub_zero]
      rfl
    exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionBoundary.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopy.lean ======
section


/-! # The original affine subdivision homotopy and its carriers -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursively cone the difference between the same original chain and
its subdivision, corrected by the homotopy of its original boundary. -/
def affineSubdivisionHomotopy (n : ℕ) :
    (integralSingularChains E).X n →ₗ[ℤ] (integralSingularChains E).X (n + 1) :=
  match n with
  | 0 => 0
  | n + 1 => by
    classical
    exact (integralSingularChainBasis (n + 1) E).constr
      (M' := (integralSingularChains E).X (n + 2)) ℕ (fun σ =>
        if h : ∃ v, affineSingularSimplex (n + 1) v = σ then
          affineSingularCone (n + 1) (affineSimplexBarycenter (n + 1) h.choose)
            (integralSimplexChain (n + 1) σ -
              affineSingularSubdivision (n + 1) (integralSimplexChain (n + 1) σ) -
              affineSubdivisionHomotopy n ((integralSingularChains E).d (n + 1) n
                (integralSimplexChain (n + 1) σ))) else 0)

/-- The original degree-zero homotopy is zero, since subdivision is identity. -/
theorem affineSubdivisionHomotopy_zero (c : (integralSingularChains E).X 0) :
    affineSubdivisionHomotopy 0 c = 0 := rfl

/-- The homotopy recursion uses the same original affine generator and
its exact subdivision and boundary. -/
theorem affineSubdivisionHomotopy_succ (n : ℕ) (v : Fin (n + 2) → E) :
    affineSubdivisionHomotopy (n + 1) (affineSingularChain (n + 1) v) =
      affineSingularCone (n + 1) (affineSimplexBarycenter (n + 1) v)
        (affineSingularChain (n + 1) v -
          affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v) -
          affineSubdivisionHomotopy n ((integralSingularChains E).d (n + 1) n
            (affineSingularChain (n + 1) v))) := by
  classical
  rw [affineSubdivisionHomotopy]
  change ((integralSingularChainBasis (n + 1) E).constr
    (M' := (integralSingularChains E).X (n + 2)) ℕ _)
      (integralSimplexChain (n + 1) (affineSingularSimplex (n + 1) v)) = _
  rw [← integralSingularChainBasis_apply, Basis.constr_basis]
  let h : ∃ w, affineSingularSimplex (n + 1) w = affineSingularSimplex (n + 1) v := ⟨v, rfl⟩
  rw [dite_eq_left h, affineSingularSimplex_injective (n + 1) h.choose_spec]
  rfl

/-- The same actual convex carrier is preserved by every homotopy component. -/
theorem affineSubdivisionHomotopy_mem (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    affineSubdivisionHomotopy n c ∈ affineSingularChainsIn (n + 1) A := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    have h : affineSingularChainsIn (n + 1) A ≤
        Submodule.comap (affineSubdivisionHomotopy (n + 1)) (affineSingularChainsIn (n + 2) A) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change affineSubdivisionHomotopy (n + 1) (affineSingularChain (n + 1) v) ∈
        affineSingularChainsIn (n + 2) A
      rw [affineSubdivisionHomotopy_succ]
      have hgen := affineSingularChain_mem (n + 1) A v hv
      exact affineSingularCone_mem (n + 1) (affineSimplexBarycenter_mem (n + 1) v hA hv)
        (Submodule.sub_mem _ (Submodule.sub_mem _ hgen
          (affineSingularSubdivision_mem (n + 1) hA hgen))
            (ih (affineSingularChainsIn_boundary n A hgen)))
    exact h hc

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopy.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopyIdentity.lean ======
section


/-! # The exact affine subdivision homotopy identity -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The constructed homotopy has the exact original identity-minus-subdivision
boundary equation, on every affine chain in the same convex carrier. -/
theorem affineSubdivisionHomotopy_boundary (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularChainsIn (n + 1) A) :
    (integralSingularChains E).d (n + 2) (n + 1) (affineSubdivisionHomotopy (n + 1) c) =
      c - affineSingularSubdivision (n + 1) c -
        affineSubdivisionHomotopy n ((integralSingularChains E).d (n + 1) n c) := by
  induction n with
  | zero =>
    let F := ((integralSingularChains E).d 2 1).hom.comp (affineSubdivisionHomotopy 1) -
      (LinearMap.id - affineSingularSubdivision 1 -
        (affineSubdivisionHomotopy 0).comp ((integralSingularChains E).d 1 0).hom)
    have h : affineSingularChainsIn 1 A ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change F (affineSingularChain 1 v) = 0
      apply sub_eq_zero.mpr
      have hgen := affineSingularChain_mem 1 A v hv
      have hb : affineSingularChain 1 v - affineSingularSubdivision 1 (affineSingularChain 1 v) ∈
          affineSingularChainsIn 1 A :=
        Submodule.sub_mem _ hgen (affineSingularSubdivision_mem 1 hA hgen)
      have hz : (integralSingularChains E).d 1 0
          (affineSingularChain 1 v - affineSingularSubdivision 1 (affineSingularChain 1 v)) = 0 := by
        rw [map_sub, affineSingularSubdivision_boundary 0 hA hgen, affineSingularSubdivision_zero,
          sub_self]
      change (integralSingularChains E).d 2 1
        (affineSubdivisionHomotopy 1 (affineSingularChain 1 v)) = _
      rw [affineSubdivisionHomotopy_succ, affineSubdivisionHomotopy_zero, sub_zero,
        affineSingularCone_boundary 0 _ A hb, hz, map_zero, sub_zero]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        affineSubdivisionHomotopy_zero, sub_zero]
    exact sub_eq_zero.mp (h hc)
  | succ n ih =>
    let F := ((integralSingularChains E).d (n + 3) (n + 2)).hom.comp
      (affineSubdivisionHomotopy (n + 2)) -
        (LinearMap.id - affineSingularSubdivision (n + 2) -
          (affineSubdivisionHomotopy (n + 1)).comp ((integralSingularChains E).d (n + 2) (n + 1)).hom)
    have h : affineSingularChainsIn (n + 2) A ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change F (affineSingularChain (n + 2) v) = 0
      apply sub_eq_zero.mpr
      have hgen := affineSingularChain_mem (n + 2) A v hv
      have hδ := affineSingularChainsIn_boundary (n + 1) A hgen
      have hb := Submodule.sub_mem (affineSingularChainsIn (n + 2) A)
        (Submodule.sub_mem _ hgen (affineSingularSubdivision_mem (n + 2) hA hgen))
          (affineSubdivisionHomotopy_mem (n + 1) hA hδ)
      have hz : (integralSingularChains E).d (n + 2) (n + 1)
          (affineSingularChain (n + 2) v - affineSingularSubdivision (n + 2) (affineSingularChain (n + 2) v) -
            affineSubdivisionHomotopy (n + 1)
              ((integralSingularChains E).d (n + 2) (n + 1) (affineSingularChain (n + 2) v))) = 0 := by
        rw [map_sub, map_sub, affineSingularSubdivision_boundary (n + 1) hA hgen, ih hδ]
        have hdd : (integralSingularChains E).d (n + 1) n
            ((integralSingularChains E).d (n + 2) (n + 1) (affineSingularChain (n + 2) v)) = 0 :=
          congrArg (fun f : (integralSingularChains E).X (n + 2) ⟶
            (integralSingularChains E).X n => f (affineSingularChain (n + 2) v))
              ((integralSingularChains E).d_comp_d (n + 2) (n + 1) n)
        rw [hdd, map_zero]
        abel
      change (integralSingularChains E).d (n + 3) (n + 2)
        (affineSubdivisionHomotopy (n + 2) (affineSingularChain (n + 2) v)) = _
      rw [affineSubdivisionHomotopy_succ, affineSingularCone_boundary (n + 1) _ A hb,
        hz, map_zero, sub_zero]
      rfl
    exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopyIdentity.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineNaturality.lean ======
section


/-! # Original affine chains under continuous linear maps -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear maps act on the SAME barycentric affine maps. -/
theorem affineSimplexMap_linear {ι : Type*} [Fintype ι] (f : E →L[ℝ] F)
    (v : ι → E) (t : Convexity.StdSimplex ℝ ι) :
    f (affineSimplexMap v t) = affineSimplexMap (f ∘ v) t := by
  change f (∑ i, t.weights i • v i) = ∑ i, t.weights i • f (v i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact f.map_smul _ _

/-- The actual original image simplex has the same image vertex list. -/
theorem affineSingularSimplex_linear (n : ℕ) (f : E →L[ℝ] F) (v : Fin (n + 1) → E) :
    integralSingularSimplexMap n ⟨f, f.continuous⟩ (affineSingularSimplex n v) =
      affineSingularSimplex n (f ∘ v) := by
  apply (integralSingularSimplexEquiv n F).injective
  rw [integralSingularSimplexMap_apply]
  unfold affineSingularSimplex
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  exact affineSimplexMap_linear f v t

/-- The original chain map preserves coefficient-one affine generators. -/
theorem affineSingularChain_linear (n : ℕ) (f : E →L[ℝ] F) (v : Fin (n + 1) → E) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f n (affineSingularChain n v) =
      affineSingularChain n (f ∘ v) := by
  unfold affineSingularChain
  rw [integralSimplexChain_map, affineSingularSimplex_linear]

/-- The image chains retain their actual image carrier. -/
theorem affineSingularChainsIn_linear (n : ℕ) (f : E →L[ℝ] F) (A : Set E)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f n c ∈ affineSingularChainsIn n (f '' A) := by
  have h : affineSingularChainsIn n A ≤
      Submodule.comap ((integralSingularChainMap ⟨f, f.continuous⟩).f n).hom
        (affineSingularChainsIn n (f '' A)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change (integralSingularChainMap ⟨f, f.continuous⟩).f n (affineSingularChain n v) ∈
      affineSingularChainsIn n (f '' A)
    rw [affineSingularChain_linear]
    exact affineSingularChain_mem n (f '' A) (f ∘ v) (fun i => ⟨v i, hv i, rfl⟩)
  exact h hc

/-- Coning commutes with the original continuous-linear chain map, without
requiring injectivity or nondegeneracy of the image simplex. -/
theorem affineSingularCone_linear (n : ℕ) (f : E →L[ℝ] F) (a : E) (A : Set E)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1) (affineSingularCone n a c) =
      affineSingularCone n (f a) ((integralSingularChainMap ⟨f, f.continuous⟩).f n c) := by
  let D := ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)).hom.comp (affineSingularCone n a) -
    (affineSingularCone n (f a)).comp ((integralSingularChainMap ⟨f, f.continuous⟩).f n).hom
  have h : affineSingularChainsIn n A ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    change D (affineSingularChain n v) = 0
    apply sub_eq_zero.mpr
    change (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)
      (affineSingularCone n a (affineSingularChain n v)) = _
    rw [affineSingularCone_affine, affineSingularChain_linear]
    change affineSingularChain (n + 1) (f ∘ Fin.cons a v) =
      affineSingularCone n (f a) ((integralSingularChainMap ⟨f, f.continuous⟩).f n (affineSingularChain n v))
    rw [affineSingularChain_linear, affineSingularCone_affine]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact sub_eq_zero.mp (h hc)

/-- The barycenter is transported by the SAME continuous linear map. -/
theorem affineSimplexBarycenter_linear (n : ℕ) (f : E →L[ℝ] F) (v : Fin (n + 1) → E) :
    f (affineSimplexBarycenter n v) = affineSimplexBarycenter n (f ∘ v) :=
  affineSimplexMap_linear f v _

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineNaturality.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionNaturality.lean ======
section


/-! # Naturality of the original affine subdivision under face maps -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

/-- Original continuous-map chain images commute with the original boundary. -/
theorem integralSingularChainMap_boundary {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) (c : (integralSingularChains X).X (n + 1)) :
    (integralSingularChainMap f).f n ((integralSingularChains X).d (n + 1) n c) =
      (integralSingularChains Y).d (n + 1) n ((integralSingularChainMap f).f (n + 1) c) :=
  (congrArg (fun h : (integralSingularChains X).X (n + 1) ⟶
    (integralSingularChains Y).X n => h c) ((integralSingularChainMap f).comm (n + 1) n)).symm

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original continuous-linear chain map commutes with the constructed
affine subdivision, even for maps collapsing the simplex dimension. -/
theorem affineSingularSubdivision_linear (n : ℕ) (f : E →L[ℝ] F)
    {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f n (affineSingularSubdivision n c) =
      affineSingularSubdivision n ((integralSingularChainMap ⟨f, f.continuous⟩).f n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let D := ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)).hom.comp
      (affineSingularSubdivision (n + 1)) - (affineSingularSubdivision (n + 1)).comp
        ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)).hom
    have h : affineSingularChainsIn (n + 1) A ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change D (affineSingularChain (n + 1) v) = 0
      apply sub_eq_zero.mpr
      have hgen := affineSingularChain_mem (n + 1) A v hv
      have hδ := affineSingularChainsIn_boundary n A hgen
      have hS := affineSingularSubdivision_mem n hA hδ
      change (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)
        (affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v)) =
          affineSingularSubdivision (n + 1) ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)
            (affineSingularChain (n + 1) v))
      rw [affineSingularSubdivision_succ, affineSingularCone_linear n f _ A hS, ih hδ,
        integralSingularChainMap_boundary, affineSingularChain_linear, affineSimplexBarycenter_linear,
        affineSingularSubdivision_succ]
    exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionNaturality.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CarrierRestriction.lean ======
section


/-! # Exact restriction of original singular chains to their carrier -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- Retain the original carrier submodule's integer scalar action. -/
instance integralSingularChainsInModule (n : ℕ) (A : Set X) :
    Module ℤ (integralSingularChainsIn n A) := (integralSingularChainsIn n A).module

/-- Inclusion is injective in each original chain degree. -/
theorem integralSingularChainInclusion_injective (n : ℕ) (A : Set X) :
    Function.Injective ((integralSingularChainMap (singularSubspaceInclusion A)).f n) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

/-- Chains on the original subspace are exactly the original chains carried
by it, with the same coefficients and boundary parametrizations. -/
def integralSingularChainCarrierEquiv (n : ℕ) (A : Set X) :
    (integralSingularChains A).X n ≃ₗ[ℤ] integralSingularChainsIn n A :=
  (LinearEquiv.ofInjective ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom
    (integralSingularChainInclusion_injective n A)).trans
      (LinearEquiv.ofEq _ _ (integralSingularChainsIn_eq_range n A).symm)

/-- This equivalence has the original inclusion as its underlying map. -/
theorem integralSingularChainCarrierEquiv_coe (n : ℕ) (A : Set X)
    (c : (integralSingularChains A).X n) :
    (integralSingularChainCarrierEquiv n A c).val =
      (integralSingularChainMap (singularSubspaceInclusion A)).f n c := rfl

/-- Exact linear restriction to the actual carrier, inverse to inclusion. -/
def integralSingularChainRestriction (n : ℕ) (A : Set X) :
    integralSingularChainsIn n A →ₗ[ℤ] (integralSingularChains A).X n :=
  (integralSingularChainCarrierEquiv n A).symm.toLinearMap

/-- Including a restricted chain recovers that SAME original chain. -/
theorem integralSingularChainRestriction_inclusion (n : ℕ) (A : Set X)
    (c : integralSingularChainsIn n A) :
    (integralSingularChainMap (singularSubspaceInclusion A)).f n
      (integralSingularChainRestriction n A c) = c.val :=
  congrArg Subtype.val ((integralSingularChainCarrierEquiv n A).apply_symm_apply c)

/-- Restriction commutes with the actual boundary, through the proved
carrier preservation of that same boundary. -/
theorem integralSingularChainRestriction_boundary (n : ℕ) (A : Set X)
    (c : integralSingularChainsIn (n + 1) A) :
    integralSingularChainRestriction n A
      ⟨(integralSingularChains X).d (n + 1) n c.val, integralSingularChainsIn_boundary n A c.property⟩ =
      (integralSingularChains A).d (n + 1) n (integralSingularChainRestriction (n + 1) A c) := by
  apply integralSingularChainInclusion_injective n A
  rw [integralSingularChainRestriction_inclusion, integralSingularChainMap_boundary,
    integralSingularChainRestriction_inclusion]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CarrierRestriction.lean ======
