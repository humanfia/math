import LeanPool.HopfProblem.HomologyTheory.SphereHomology3
import Submission.Lib.SphereRealization
import Submission.Obl.Configuration__existsPoweredPairDirection.Powers
import Submission.Obl.Configuration__existsPoweredPairDirection.Transfer

open CategoryTheory Convexity Function Topology Metric ContinuousMap
open Submission.Lib.SphereRealization
open private simplexSphereMap_eq_iff positiveSet from Submission.Lib.SphereRealization
open scoped unitInterval Quaternion

namespace Submission.Obl.Configuration__existsPoweredPairDirection

noncomputable section

theorem border_iff {n : ℕ} {p : Delta n} : p ∈ border n ↔ p ∉ positiveSet n := by
  change (∃ i, p.weights i = 0) ↔ ¬ ∀ i, 0 < p.weights i
  constructor
  · rintro ⟨i,hi⟩ h; exact (h i).ne' hi
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i,le_antisymm (not_lt.mp hi) (p.weights_nonneg i)⟩

/-- A relative homotopy descends through the simplex with its boundary collapsed. -/
theorem descend_simplex {Y : Type*} [TopologicalSpace Y] (n : ℕ) (f g : C(UnitSphere (n+1),Y))
    (H : (f.comp (simplexSphereMap _)).HomotopyRel (g.comp (simplexSphereMap _)) (border (n+1))) :
    f.Homotopic g := by
  let q := simplexSphereMap (n+1)
  let Q := (ContinuousMap.id I).prodMap q
  have hq := isQuotientMap_simplexSphereMap n
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous
    (Function.surjective_id.prodMap hq.surjective)
  let h := H.toHomotopy.toContinuousMap
  have hf : Function.FactorsThrough h Q := by
    rintro ⟨s,p⟩ ⟨t,v⟩ hp
    have ht : s = t := congrArg Prod.fst hp
    subst t
    have hv : q p = q v := congrArg Prod.snd hp
    rcases (simplexSphereMap_eq_iff _ p v).mp hv with rfl | ⟨h₁,h₂⟩
    · rfl
    · exact (H.eq_fst s (border_iff.mpr h₁)).trans
        ((congrArg f hv).trans (H.eq_fst s (border_iff.mpr h₂)).symm)
  let k := hQ.lift h hf
  have hk (t : I) (p) : k (t,q p) = h (t,p) := DFunLike.congr_fun (hQ.lift_comp h hf) (t,p)
  refine ⟨⟨k,?_,?_⟩⟩
  · intro x; obtain ⟨p,rfl⟩ := hq.surjective x
    exact (hk 0 p).trans (H.apply_zero p)
  · intro x; obtain ⟨p,rfl⟩ := hq.surjective x
    exact (hk 1 p).trans (H.apply_one p)

/-- The positive-power torsion criterion for maps from a sphere to a connected group. -/
theorem power_null_of_homology {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [PathConnectedSpace G] (n : ℕ) (hG : Subsingleton ↥(integralHomology G (n+1)))
    (f : C(UnitSphere (n+1),G)) : ∃ d : ℕ, 0 < d ∧ (f ^ d).Homotopic 1 := by
  let q := simplexSphereMap (n+1)
  let v := faceIn (0 : Fin (n+2)) (StdSimplex.single 0)
  let c := f (q v)
  have hc (p) (hp : p ∈ border (n+1)) : f.comp q p = c :=
    congrArg f ((simplexSphereMap_eq_iff _ _ _).mpr (.inr
      ⟨border_iff.mp hp, border_iff.mp (faceIn_border 0 _)⟩))
  obtain ⟨F⟩ := exists_facePairs G (f.comp q) c hc hG
  obtain ⟨d,hd,⟨H⟩⟩ := homotopic_power_of_facePairs F hc
  let C := ContinuousMap.const (UnitSphere (n+1)) (c ^ d)
  have h := descend_simplex n (f ^ d) C (H.cast rfl rfl)
  let path := PathConnectedSpace.somePath (c ^ d) (1 : G)
  let K : C.Homotopy 1 := {
    toFun := fun z ↦ path z.1
    continuous_toFun := path.continuous.comp continuous_fst
    map_zero_left := by simp [C,path]
    map_one_left := by simp [path] }
  exact ⟨d,hd,h.trans ⟨K⟩⟩

abbrev UnitQuaternion := Metric.sphere (0 : Quaternion ℝ) 1

def quatSphereHomeo : UnitQuaternion ≃ₜ UnitSphere 3 :=
  coord.toHomeomorph.subtype (fun x ↦ by
    change x ∈ sphere (0 : Quaternion ℝ) 1 ↔ coord x ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,coord.norm_map])

theorem quaternion_homology_zero (n : ℕ) (hn : 3 < n) :
    Subsingleton ↥(integralHomology UnitQuaternion n) := by
  have hz : Subsingleton ↥(integralHomology (UnitSphere 3) n) :=
    Mathoverflow1973.SphereHomology.unitSphere_homology_subsingleton 2 n (by omega) (by omega)
  let F := TopCat.toSSet ⋙ SSet.homologyFunctor (ModuleCat.of ℤ ℤ) n
  let e := F.mapIso (TopCat.isoOfHomeo (X := TopCat.of UnitQuaternion)
    (Y := TopCat.of (UnitSphere 3)) quatSphereHomeo)
  let : Subsingleton ↥(F.obj (TopCat.of (UnitSphere 3))) := hz
  exact e.toLinearEquiv.injective.subsingleton

theorem sphere_power_null (n : ℕ) (hn : 6 ≤ n) (f : C(UnitSphere n,UnitQuaternion)) :
    ∃ k : ℕ, 0 < k ∧ (f ^ k).Homotopic 1 := by
  have : PathConnectedSpace UnitQuaternion := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      norm_cast
      rw [Quaternion.finrank_eq_four]
      decide) _ zero_le_one)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact power_null_of_homology k (quaternion_homology_zero _ (by omega)) f

end
end Submission.Obl.Configuration__existsPoweredPairDirection
