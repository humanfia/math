-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/SphereVanishing.lean, DifferentialGeometry/Topology/Homology/Local/Graded.lean, DifferentialGeometry/Topology/Homology/Local/NeighborhoodReduced.lean, DifferentialGeometry/Topology/Homology/Local/NeighborhoodSphere.lean, DifferentialGeometry/Topology/Homology/Local/Generator.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Topology.LocalDegree.SphereGenerator
import Submission.DG.Topology.Homology.Local.Manifold
import Submission.DG.Topology.Homology.Relative.ReducedMap

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/SphereVanishing.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Metric
noncomputable section
namespace DifferentialGeometry.LocalDegree
open DifferentialGeometry.Homology
variable {k : Type} [Ring k] (R : ModuleCat k)

private theorem pathConnected_euclideanSphere (d : ℕ) :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere
  · exact Module.one_lt_rank_of_one_lt_finrank (by simp)
  · norm_num

theorem isZero_euclideanSphere_reducedHomology (d n : ℕ) (h : n ≠ d) :
    IsZero (reducedSingularHomology R
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) n) := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero => exact (h rfl).elim
    | succ n => exact isZero_euclideanZeroSphere_reducedHomology_succ R n
  | succ d ih =>
    cases n with
    | zero =>
      let := pathConnected_euclideanSphere d
      exact isZero_reducedSingularHomology_zero_of_pathConnected R _
    | succ n =>
      exact IsZero.of_iso (ih n (by omega))
        (euclideanSphereReducedHomologySuccIso R (d + 1) n)

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/SphereVanishing.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/Graded.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric
open scoped Manifold

namespace DifferentialGeometry.Homology

variable {k : Type} [Ring k] (R : ModuleCat k)

def localEuclideanSphereHomologyIso (n q : ℕ) :
    relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin n)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) R (q + 1) ≅
        reducedSingularHomology R
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) q :=
  relativeReducedConnectingIso _ _ R q ≪≫
    reducedSingularHomologyIso R (puncturedSpaceSphereHomotopyEquiv _) q

theorem isZero_localEuclidean_succ (n q : ℕ) (h : q + 1 ≠ n) :
    IsZero (relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin n)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) R (q + 1)) := by
  apply IsZero.of_iso _ (localEuclideanSphereHomologyIso R n q)
  cases n with
  | zero => exact isZero_reducedSingularHomology_of_isEmpty R _ q
  | succ n => exact DifferentialGeometry.LocalDegree.isZero_euclideanSphere_reducedHomology R n q (by omega)


theorem isZero_localEuclidean_of_gt (n q : ℕ) (h : n < q) :
    IsZero (relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin n)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) R q) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  exact isZero_localEuclidean_succ R n q (by omega)

theorem not_isZero_localEuclidean_top (n : ℕ) :
    ¬IsZero (relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ModuleCat.of ℤ ℤ) (n + 1)) := by
  intro h
  have hz := h.of_iso (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (n + 1) n).symm
  have := ModuleCat.isZero_iff_subsingleton.mp hz
  exact DifferentialGeometry.LocalDegree.euclideanSphereTopGenerator_ne_zero n
    (Subsingleton.elim _ _)


theorem isZero_localEuclidean_at_of_gt (n q : ℕ) (p : EuclideanSpace ℝ (Fin n)) (h : n < q) :
    IsZero (relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin n)))
      ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) R q) := by
  let e := (Homeomorph.subRight p).toOpenPartialHomeomorph
  have he : e p = 0 := sub_self p
  have hi := chartLocalHomologyIso (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (Y := TopCat.of (EuclideanSpace ℝ (Fin n))) e p (mem_univ p) R q
  rw [he] at hi
  exact (isZero_localEuclidean_of_gt R n q h).of_iso hi

theorem isZero_localEuclidean_at_succ (n q : ℕ) (p : EuclideanSpace ℝ (Fin n)) (h : q + 1 ≠ n) :
    IsZero (relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin n)))
      ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) R (q + 1)) := by
  let e := (Homeomorph.subRight p).toOpenPartialHomeomorph
  have he : e p = 0 := sub_self p
  have hi := chartLocalHomologyIso (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (Y := TopCat.of (EuclideanSpace ℝ (Fin n))) e p (mem_univ p) R (q + 1)
  rw [he] at hi
  exact (isZero_localEuclidean_succ R n q h).of_iso hi


theorem not_isZero_localEuclidean_at_top (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ¬IsZero (relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))
      ({p}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (ModuleCat.of ℤ ℤ) (n + 1)) := by
  intro h
  let e := (Homeomorph.subRight p).toOpenPartialHomeomorph
  have he : e p = 0 := sub_self p
  have hi := chartLocalHomologyIso (X := TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))
    (Y := TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))) e p (mem_univ p) (ModuleCat.of ℤ ℤ) (n + 1)
  rw [he] at hi
  exact not_isZero_localEuclidean_top n (h.of_iso hi.symm)

theorem isZero_localHalfSpace_succ {n : ℕ} [NeZero n] (p : EuclideanHalfSpace n)
    (hp : p.val 0 = 0) (q : ℕ) :
    IsZero (relativeHomology (TopCat.of (EuclideanHalfSpace n))
      ({p}ᶜ : Set (EuclideanHalfSpace n)) R (q + 1)) := by
  let := contractibleSpace_euclideanHalfSpace (n := n)
  let := contractibleSpace_puncturedHalfSpace p hp
  exact (isZero_reducedSingularHomology_of_contractible R _ q).of_iso
    (relativeReducedConnectingIso _ _ R q)

section Manifold
variable {n : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [T1Space M] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
  (x : M)

theorem isZero_localManifold_interior_of_gt (hx : I.IsInteriorPoint x) (q : ℕ) (hq : n < q) :
    IsZero (relativeHomology (TopCat.of M) ({x}ᶜ : Set M) R q) := by
  let e := (DifferentialGeometry.Manifold.interiorChart I 0 x).toOpenPartialHomeomorph
  have he : x ∈ e.source := (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I 0 x).mpr hx
  exact (isZero_localEuclidean_at_of_gt R n q (e x) hq).of_iso
    (chartLocalHomologyIso (X := TopCat.of M)
      (Y := TopCat.of (EuclideanSpace ℝ (Fin n))) e x he R q)

theorem isZero_localManifold_interior_of_lt (hx : I.IsInteriorPoint x) (q : ℕ) (hq0 : q ≠ 0)
    (hq : q < n) :
    IsZero (relativeHomology (TopCat.of M) ({x}ᶜ : Set M) R q) := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
  let e := (DifferentialGeometry.Manifold.interiorChart I 0 x).toOpenPartialHomeomorph
  have he : x ∈ e.source := (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I 0 x).mpr hx
  exact (isZero_localEuclidean_at_succ R n q' (e x) (by omega)).of_iso
    (chartLocalHomologyIso (X := TopCat.of M)
      (Y := TopCat.of (EuclideanSpace ℝ (Fin n))) e x he R (q' + 1))

end Manifold

section Boundary
variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [T1Space M] (x : M)

theorem isZero_localManifold_boundary_succ (hx : (𝓡∂ n).IsBoundaryPoint x) (q : ℕ) :
    IsZero (relativeHomology (TopCat.of M) ({x}ᶜ : Set M) R (q + 1)) := by
  let : T1Space (EuclideanHalfSpace n) := inferInstanceAs
    (T1Space {v : EuclideanSpace ℝ (Fin n) // 0 ≤ v 0})
  exact (isZero_localHalfSpace_succ R (chartAt (EuclideanHalfSpace n) x x)
    (chartAt_boundary_normal_eq_zero x hx) q).of_iso
    (chartLocalHomologyIso (X := TopCat.of M) (Y := TopCat.of (EuclideanHalfSpace n))
      (chartAt (EuclideanHalfSpace n) x) x (mem_chart_source _ x) R (q + 1))

theorem isZero_localManifold_of_gt (q : ℕ) (hq : n < q) :
    IsZero (relativeHomology (TopCat.of M) ({x}ᶜ : Set M) R q) := by
  rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · exact isZero_localManifold_interior_of_gt R (𝓡∂ n) x hx q hq
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact isZero_localManifold_boundary_succ R x hx q

end Boundary

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/Graded.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/NeighborhoodReduced.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set
namespace DifferentialGeometry.Homology
universe u
variable (X : TopCat.{u}) [T1Space X] [ContractibleSpace X]
  (U : Set X) [ContractibleSpace U] (x : X) (hx : x ∈ U) (hU : IsOpen U)
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)

def reducedPuncturedNeighborhoodHomologyIso (n : ℕ) :
    reducedSingularHomology R (TopCat.of ({(⟨x,hx⟩ : U)}ᶜ : Set U)) n ≅
      reducedSingularHomology R (TopCat.of ({x}ᶜ : Set X)) n :=
  (relativeReducedConnectingIso (TopCat.of U) ({(⟨x,hx⟩ : U)}ᶜ : Set U) R n).symm ≪≫
    puncturedNeighborhoodHomologyIso X U x hx R hU (n + 1) ≪≫
      relativeReducedConnectingIso X ({x}ᶜ : Set X) R n


@[simp]
theorem reducedPuncturedNeighborhoodHomologyIso_hom (n : ℕ) :
    (reducedPuncturedNeighborhoodHomologyIso X U x hx hU R n).hom =
      reducedSingularHomologyMap R
        (relativeSubspaceMap (X := TopCat.of U) (Y := X)
          (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)))
          (puncturedNeighborhood_mapsTo X U x hx)) n := by
  change (relativeReducedConnectingIso (TopCat.of U) ({(⟨x,hx⟩ : U)}ᶜ : Set U) R n).inv ≫
    ((puncturedNeighborhoodHomologyIso X U x hx R hU (n + 1)).hom ≫
      (relativeReducedConnectingIso X ({x}ᶜ : Set X) R n).hom) = _
  apply (Iso.inv_comp_eq _).mpr
  exact (relativeReducedConnectingIso_naturality R
    (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)))
    (puncturedNeighborhood_mapsTo X U x hx) n).symm
end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/NeighborhoodReduced.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/NeighborhoodSphere.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric
namespace DifferentialGeometry.Homology
universe u
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (x : E)

private def puncturedTranslationHomeomorph : ({x}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) :=
  (Homeomorph.subRight x).subtype (fun y => by
    change y ≠ x ↔ y - x ≠ 0
    exact sub_ne_zero.symm)


def puncturedRadialMap : C(({x}ᶜ : Set E), sphere (0 : E) 1) :=
  (puncturedSpaceSphereHomotopyEquiv E).toFun.comp (puncturedTranslationHomeomorph E x)


@[simp]
theorem puncturedRadialMap_apply (y : ({x}ᶜ : Set E)) :
    (puncturedRadialMap E x y : E) = ‖y.val - x‖⁻¹ • (y.val - x) :=
  puncturedSpaceSphereHomotopyEquiv_apply E _

variable (U : Set E) (hx : x ∈ U) (hU : IsOpen U)
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)


def puncturedNeighborhoodRadialMap :
    C(({(⟨x,hx⟩ : U)}ᶜ : Set U), sphere (0 : E) 1) :=
  (puncturedRadialMap E x).comp
    (relativeSubspaceMap (X := TopCat.of U) (Y := TopCat.of E)
      (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(U,E)))
      (puncturedNeighborhood_mapsTo (TopCat.of E) U x hx)).hom


@[simp]
theorem puncturedNeighborhoodRadialMap_apply (y : ({(⟨x,hx⟩ : U)}ᶜ : Set U)) :
    (puncturedNeighborhoodRadialMap E x U hx y : E) =
      ‖y.val.val - x‖⁻¹ • (y.val.val - x) :=
  puncturedRadialMap_apply E x _


def puncturedNeighborhoodSphereHomologyIso [ContractibleSpace U] (n : ℕ) :
    reducedSingularHomology R (TopCat.of ({(⟨x,hx⟩ : U)}ᶜ : Set U)) n ≅
      reducedSingularHomology R (TopCat.of (sphere (0 : E) 1)) n :=
  reducedPuncturedNeighborhoodHomologyIso (TopCat.of E) U x hx hU R n ≪≫
    reducedSingularHomologyIso R (X := TopCat.of ({x}ᶜ : Set E))
      (Y := TopCat.of ({0}ᶜ : Set E)) (puncturedTranslationHomeomorph E x).toHomotopyEquiv n ≪≫
      reducedSingularHomologyIso R (X := TopCat.of ({0}ᶜ : Set E))
        (Y := TopCat.of (sphere (0 : E) 1)) (puncturedSpaceSphereHomotopyEquiv E) n


@[simp]
theorem puncturedNeighborhoodSphereHomologyIso_hom [ContractibleSpace U] (n : ℕ) :
    (puncturedNeighborhoodSphereHomologyIso E x U hx hU R n).hom =
      reducedSingularHomologyMap R
        (TopCat.ofHom (puncturedNeighborhoodRadialMap E x U hx)) n := by
  simp only [puncturedNeighborhoodSphereHomologyIso, Iso.trans_hom,
    reducedPuncturedNeighborhoodHomologyIso_hom]
  change reducedSingularHomologyMap R _ n ≫
    (reducedSingularHomologyMap R _ n ≫ reducedSingularHomologyMap R _ n) = _
  rw [← reducedSingularHomologyMap_comp, ← reducedSingularHomologyMap_comp]
  rfl

variable {r : ℝ} (hr : 0 < r) (hs : sphere x r ⊆ U)


def puncturedNeighborhoodSphereSection :
    C(sphere (0 : E) 1, ({(⟨x,hx⟩ : U)}ᶜ : Set U)) := by
  have hnorm (v : sphere (0 : E) 1) : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hmem (v : sphere (0 : E) 1) : x + r • v.val ∈ U := hs (by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, hnorm, mul_one])
  have hne (v : sphere (0 : E) 1) : x + r • v.val ≠ x := by
    intro h
    have hz : r • v.val = 0 := add_left_cancel (h.trans (add_zero x).symm)
    have hn := congrArg norm hz
    rw [norm_smul, Real.norm_of_nonneg hr.le, hnorm, mul_one, norm_zero] at hn
    exact hr.ne' hn
  exact ⟨fun v => ⟨⟨x + r • v.val, hmem v⟩,
      fun he => hne v (congrArg Subtype.val he)⟩,
    ((continuous_const.add (continuous_const.smul continuous_subtype_val)).subtype_mk _).subtype_mk _⟩


@[simp]
theorem puncturedNeighborhoodSphereSection_apply (v : sphere (0 : E) 1) :
    (puncturedNeighborhoodSphereSection E x U hx hr hs v).val.val = x + r • v.val := rfl


theorem puncturedNeighborhoodRadialMap_comp_section :
    (puncturedNeighborhoodRadialMap E x U hx).comp
      (puncturedNeighborhoodSphereSection E x U hx hr hs) = ContinuousMap.id _ := by
  ext v
  change ((puncturedNeighborhoodRadialMap E x U hx)
    (puncturedNeighborhoodSphereSection E x U hx hr hs v) : E) = v.val
  rw [puncturedNeighborhoodRadialMap_apply, puncturedNeighborhoodSphereSection_apply,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    (show ‖v.val‖ = 1 from mem_sphere_zero_iff_norm.mp v.property), mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]


theorem puncturedNeighborhoodSphereHomologyIso_inv [ContractibleSpace U] (n : ℕ) :
    (puncturedNeighborhoodSphereHomologyIso E x U hx hU R n).inv =
      reducedSingularHomologyMap R
        (TopCat.ofHom (puncturedNeighborhoodSphereSection E x U hx hr hs)) n := by
  apply (cancel_mono (puncturedNeighborhoodSphereHomologyIso E x U hx hU R n).hom).mp
  rw [Iso.inv_hom_id, puncturedNeighborhoodSphereHomologyIso_hom,
    ← reducedSingularHomologyMap_comp]
  have he : (TopCat.ofHom (puncturedNeighborhoodSphereSection E x U hx hr hs)) ≫
      (TopCat.ofHom (puncturedNeighborhoodRadialMap E x U hx)) = 𝟙 (TopCat.of (sphere (0 : E) 1)) :=
    congrArg TopCat.ofHom (puncturedNeighborhoodRadialMap_comp_section E x U hx hr hs)
  rw [he, reducedSingularHomologyMap_id]
end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/NeighborhoodSphere.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/Generator.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric DifferentialGeometry.LocalDegree
namespace DifferentialGeometry.Homology
universe u
variable {d : ℕ}


def localBallSphereHomologyIso (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (r : ℝ) (hr : 0 < r) {k : Type u} [Ring k] (R : ModuleCat.{u} k) (n : ℕ) :
    relativeHomology (TopCat.of (ball x r))
      ({(⟨x,mem_ball_self hr⟩ : ball x r)}ᶜ : Set (ball x r)) R (n + 1) ≅
    reducedSingularHomology R (TopCat.of (sphere (0 : E) 1)) n := by
  let _ : ContractibleSpace (ball x r) := (convex_ball x r).contractibleSpace ⟨x,mem_ball_self hr⟩
  exact relativeReducedConnectingIso _ _ R n ≪≫
    puncturedNeighborhoodSphereHomologyIso E x (ball x r) (mem_ball_self hr) isOpen_ball R n


def euclideanBallLocalGenerator (x : EuclideanSpace ℝ (Fin (d + 1))) (R : ℝ) (hR : 0 < R) :
    relativeHomology (TopCat.of (ball x R))
      ({(⟨x,mem_ball_self hR⟩ : ball x R)}ᶜ : Set (ball x R)) (ModuleCat.of ℤ ℤ) (d + 1) :=
  (localBallSphereHomologyIso _ x R hR (ModuleCat.of ℤ ℤ) d).inv (euclideanSphereTopGenerator d)


def euclideanLocalGenerator (d : ℕ) :
    relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin (d + 1))))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) (ModuleCat.of ℤ ℤ) (d + 1) :=
  (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).inv (euclideanSphereTopGenerator d)


theorem euclideanLocalGenerator_ne_zero (d : ℕ) : euclideanLocalGenerator d ≠ 0 := by
  intro h
  have hh := congrArg (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom h
  have he := congrArg (fun g => g (euclideanSphereTopGenerator d))
    (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).inv_hom_id
  exact euclideanSphereTopGenerator_ne_zero d (he.symm.trans (hh.trans (map_zero _)))


theorem euclideanBallLocalGenerator_ne_zero (x : EuclideanSpace ℝ (Fin (d + 1)))
    (r : ℝ) (hr : 0 < r) : euclideanBallLocalGenerator x r hr ≠ 0 := by
  intro h
  have hh := congrArg (localBallSphereHomologyIso _ x r hr (ModuleCat.of ℤ ℤ) d).hom h
  have he := congrArg (fun g => g (euclideanSphereTopGenerator d))
    (localBallSphereHomologyIso _ x r hr (ModuleCat.of ℤ ℤ) d).inv_hom_id
  exact euclideanSphereTopGenerator_ne_zero d (he.symm.trans (hh.trans (map_zero _)))

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/Generator.lean ======
