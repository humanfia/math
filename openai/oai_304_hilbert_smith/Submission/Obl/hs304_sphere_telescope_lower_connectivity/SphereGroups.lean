import Submission.Obl.hs304_sphere_telescope_lower_connectivity.CubeSphere
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.Connectivity

/-!
# Lower homotopy groups of spheres

We convert the pinned sphere-map nullhomotopy theorem into a statement about
Mathlib's cubical homotopy groups. A free nullhomotopy descends from the cone
to the ball. Contraction inside the ball then gives a nullhomotopy fixing the
chosen sphere basepoint. The cone argument works for arbitrary target spaces.
-/

namespace Submission.Obl.hs304_sphere_telescope_lower_connectivity

open scoped unitInterval Topology

open Submission.Lib.HS304LocalInterfaces

noncomputable section

abbrev SphereBall (m : ℕ) :=
  ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

def sphereBallInclusion (m : ℕ) : C(Sphere m, SphereBall m) :=
  ⟨fun z => ⟨z.val, le_of_eq z.property⟩, by fun_prop⟩

def sphereConeProjection (m : ℕ) : C(I × Sphere m, SphereBall m) :=
  ⟨fun p => ⟨(p.1 : ℝ) • p.2.val, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      have hz : ‖p.2.val‖ = 1 := by simp
      rw [hz, mul_one, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
      exact p.1.property.2⟩, by fun_prop⟩

theorem sphereConeProjection_norm (m : ℕ) (p : I × Sphere m) :
    ‖(sphereConeProjection m p).val‖ = (p.1 : ℝ) := by
  change ‖(p.1 : ℝ) • p.2.val‖ = (p.1 : ℝ)
  have hz : ‖p.2.val‖ = 1 := by simp
  simp [norm_smul, hz, abs_of_nonneg p.1.property.1]

theorem sphereConeProjection_surjective (m : ℕ) :
    Function.Surjective (sphereConeProjection m) := by
  intro y
  by_cases hy : y.val = 0
  · refine ⟨(0, cubeSpherePoint m), ?_⟩
    apply Subtype.ext
    simpa [sphereConeProjection] using hy.symm
  · have hn : ‖y.val‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    let r : I := ⟨‖y.val‖, norm_nonneg _, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using y.property⟩
    let z : Sphere m := ⟨‖y.val‖⁻¹ • y.val, by
      simp [norm_smul, hn]⟩
    refine ⟨(r, z), ?_⟩
    apply Subtype.ext
    change ‖y.val‖ • (‖y.val‖⁻¹ • y.val) = y.val
    simp [smul_smul, hn]

theorem sphereConeProjection_isQuotientMap (m : ℕ) :
    Topology.IsQuotientMap (sphereConeProjection m) :=
  .of_surjective_continuous (sphereConeProjection_surjective m) (sphereConeProjection m).continuous

variable {X : Type*} [TopologicalSpace X]

theorem sphereMap_extends_ball_of_nullhomotopic {m : ℕ} (f : C(Sphere m, X))
    (hf : f.Nullhomotopic) :
    ∃ g : C(SphereBall m, X), ∀ z, g (sphereBallInclusion m z) = f z := by
  obtain ⟨c, ⟨H⟩⟩ := hf
  have hfib : ∀ a b : I × Sphere m,
      sphereConeProjection m a = sphereConeProjection m b → H.symm a = H.symm b := by
    rintro ⟨r, z⟩ ⟨s, w⟩ hab
    have hrs : r = s := by
      apply Subtype.ext
      have h := congrArg (fun y : SphereBall m => ‖y.val‖) hab
      simpa only [sphereConeProjection_norm] using h
    subst s
    by_cases hr : (r : ℝ) = 0
    · have hr₀ : r = 0 := Subtype.ext hr
      subst r
      exact (H.symm.apply_zero z).trans (H.symm.apply_zero w).symm
    · have hzw : (r : ℝ) • z.val = (r : ℝ) • w.val := congrArg Subtype.val hab
      have hzw' : z = w := by
        apply Subtype.ext
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => (r : ℝ)⁻¹ • v) hzw
        simpa [smul_smul, hr] using h
      subst w
      rfl
  let g := (sphereConeProjection_isQuotientMap m).lift H.symm.toContinuousMap hfib
  refine ⟨g, ?_⟩
  intro z
  have h := ContinuousMap.congr_fun
    ((sphereConeProjection_isQuotientMap m).lift_comp H.symm.toContinuousMap hfib) (1, z)
  have he : sphereConeProjection m (1, z) = sphereBallInclusion m z := by
    apply Subtype.ext
    simp [sphereConeProjection, sphereBallInclusion]
  exact (congrArg g he.symm).trans (h.trans (H.symm.apply_one z))

theorem sphereMap_homotopicRel_const_of_nullhomotopic {m : ℕ}
    (f : C(Sphere m, X)) (b : Sphere m) (hf : f.Nullhomotopic) :
    f.HomotopicRel (ContinuousMap.const (Sphere m) (f b)) {b} := by
  obtain ⟨g, hg⟩ := sphereMap_extends_ball_of_nullhomotopic f hf
  have hmem (t : I) (z : Sphere m) :
      (1 - (t : ℝ)) • (z : EuclideanSpace ℝ (Fin (m + 1))) +
        (t : ℝ) • (b : EuclideanSpace ℝ (Fin (m + 1))) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (le_of_eq z.property) (le_of_eq b.property)
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  refine ⟨{
    toFun p := g ⟨(1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • b.val, hmem p.1 p.2⟩
    continuous_toFun := g.continuous.comp (by fun_prop)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · intro z
    convert hg z using 1 <;> simp [sphereBallInclusion]
  · intro z
    change g _ = f b
    convert hg b using 1
    simp [sphereBallInclusion]
  · intro t z hz
    have hz : z = b := hz
    subst z
    change g ⟨(1 - (t : ℝ)) • b.val + (t : ℝ) • b.val, hmem t b⟩ = f b
    convert hg b using 1
    congr 1
    apply Subtype.ext
    simp [sphereBallInclusion, ← add_smul]

/-- A cubical loop factors continuously through the boundary-collapse sphere. -/
def genLoopSphereMap {m : ℕ} {x : X} (hm : 0 < m)
    (p : GenLoop (Fin m) X x) : C(Sphere m, X) :=
  (cubeSphereQuotient_isQuotientMap hm).lift p.val (by
    intro a b hab
    rcases (cubeSphereQuotient_eq_iff m a b).mp hab with rfl | ⟨ha, hb⟩
    · rfl
    · exact (p.property a ha).trans (p.property b hb).symm)

theorem genLoopSphereMap_comp {m : ℕ} {x : X} (hm : 0 < m)
    (p : GenLoop (Fin m) X x) :
    (genLoopSphereMap hm p).comp (cubeSphereQuotient m) = p.val :=
  (cubeSphereQuotient_isQuotientMap hm).lift_comp _ _

theorem genLoopSphereMap_point {m : ℕ} {x : X} (hm : 0 < m)
    (p : GenLoop (Fin m) X x) :
    genLoopSphereMap hm p (cubeSpherePoint m) = x := by
  have hzero : (0 : Fin m → I) ∈ Cube.boundary (Fin m) := ⟨⟨0, hm⟩, Or.inl rfl⟩
  rw [← cubeSphereQuotient_boundary m 0 hzero]
  exact (ContinuousMap.congr_fun (genLoopSphereMap_comp hm p) 0).trans (p.property 0 hzero)

theorem genLoop_homotopic_const_of_sphereMap_nullhomotopic {m : ℕ} {x : X}
    (hm : 0 < m) (p : GenLoop (Fin m) X x)
    (hp : (genLoopSphereMap hm p).Nullhomotopic) :
    GenLoop.Homotopic p GenLoop.const := by
  obtain ⟨H⟩ := sphereMap_homotopicRel_const_of_nullhomotopic (genLoopSphereMap hm p)
    (cubeSpherePoint m) hp
  refine ⟨{
    toContinuousMap := H.toHomotopy.toContinuousMap.comp
      ((ContinuousMap.id I).prodMap (cubeSphereQuotient m))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · intro z
    exact (H.apply_zero _).trans (ContinuousMap.congr_fun (genLoopSphereMap_comp hm p) z)
  · intro z
    exact (H.apply_one _).trans (genLoopSphereMap_point hm p)
  · intro t z hz
    change H (t, cubeSphereQuotient m z) = p z
    rw [cubeSphereQuotient_boundary m z hz]
    exact (H.eq_fst t (Set.mem_singleton _)).trans
      ((genLoopSphereMap_point hm p).trans (p.property z hz).symm)

theorem genLoop_lower_sphere_nullhomotopic {m n : ℕ} {x : Sphere n}
    (hm : 0 < m) (hmn : m < n) (p : GenLoop (Fin m) (Sphere n) x) :
    GenLoop.Homotopic p GenLoop.const :=
  genLoop_homotopic_const_of_sphereMap_nullhomotopic hm p
    (lowerSphereMap_nullhomotopic hmn (genLoopSphereMap hm p))

/-- The literal Mathlib homotopy groups of a sphere vanish below its dimension. -/
theorem sphere_lower_pi_subsingleton {m n : ℕ} (hmn : m < n) (x : Sphere n) :
    Subsingleton (HomotopyGroup.Pi m (Sphere n) x) := by
  by_cases hm : m = 0
  · subst m
    let := spherePathConnectedSpace n (by omega)
    exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
  · have hc : ∀ a : HomotopyGroup.Pi m (Sphere n) x,
        a = (⟦GenLoop.const⟧ : HomotopyGroup.Pi m (Sphere n) x) := by
      intro a
      induction a using Quotient.inductionOn with
      | h p => exact Quotient.sound (genLoop_lower_sphere_nullhomotopic (by omega) hmn p)
    exact ⟨fun a b => (hc a).trans (hc b).symm⟩

end

end Submission.Obl.hs304_sphere_telescope_lower_connectivity
