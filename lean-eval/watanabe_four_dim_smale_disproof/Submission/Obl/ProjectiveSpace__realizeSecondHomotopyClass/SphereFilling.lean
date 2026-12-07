import Submission.Obl.Configuration__existsPoweredPairDirection.BallFilling
import Submission.Obl.Sphere__orientationFiberConnectivity.Generator

/-! Filling sphere maps whose based cubical homotopy group vanishes. -/

namespace Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass

open Set Metric Topology Function Submodule
open scoped unitInterval OnePoint
open Submission.Lib.FixedDisk (V)
open Submission.Obl.Disk__framingKernelFromSixthHomotopy (exists_cube_disk)
open Submission.Obl.Sphere__orientationFiberConnectivity (collapseOpen)
open Submission.Obl.Configuration__existsPoweredPairDirection
  (SphereOf BallOf ballIncl normalizedEquivMap normalizedEquivMap_left extend_nullhomotopic)

noncomputable section

/-- The interior of a cube has Euclidean coordinates, with the boundary as its complement. -/
private theorem cube_interior_chart (n : ℕ) :
    ∃ U : Set (Fin n → I), IsOpen U ∧ (∀ x, x ∉ U ↔ x ∈ Cube.boundary (Fin n)) ∧
      Nonempty (U ≃ₜ V n) := by
  obtain ⟨d, hd⟩ := exists_cube_disk n
  let U : Set (Fin n → I) := {x | ‖(d x).val‖ < 1}
  let g : U ≃ₜ ball (0 : V n) 1 := {
    toFun x := ⟨(d x.val).val, mem_ball_zero_iff.mpr x.prop⟩
    invFun w := ⟨d.symm ⟨w.val, ball_subset_closedBall w.prop⟩, by
      change ‖(d (d.symm _)).val‖ < 1
      simpa using mem_ball_zero_iff.mp w.prop⟩
    left_inv x := Subtype.ext (d.symm_apply_apply x.val)
    right_inv w := Subtype.ext (congrArg (fun x : BallOf (V n) ↦ x.val)
      (d.apply_symm_apply ⟨w.val, ball_subset_closedBall w.prop⟩))
    continuous_toFun := ((continuous_subtype_val.comp d.continuous).comp
      continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact d.symm.continuous.comp (continuous_subtype_val.subtype_mk _) }
  refine ⟨U, isOpen_lt ((continuous_norm.comp continuous_subtype_val).comp d.continuous)
    continuous_const, ?_, ⟨g.trans Homeomorph.unitBall.symm⟩⟩
  intro x
  change ¬ ‖(d x).val‖ < 1 ↔ _
  rw [hd, not_lt]
  exact ⟨le_antisymm (mem_closedBall_zero_iff.mp (d x).prop), fun h ↦ h.ge⟩

/-- Collapsing the boundary gives a quotient map onto the sphere with any prescribed pole. -/
theorem exists_sphere_cube {n : ℕ} [NeZero n] (b : SphereOf (V (n+1))) :
    ∃ q : GenLoop (Fin n) (SphereOf (V (n+1))) b, IsQuotientMap q ∧
      ∀ x y, q x = q y → x = y ∨ x ∈ Cube.boundary (Fin n) ∧ y ∈ Cube.boundary (Fin n) := by
  classical
  obtain ⟨U,hU,hb,⟨d⟩⟩ := cube_interior_chart n
  let F := (ℝ ∙ b.val)ᗮ
  let : Fact (Module.finrank ℝ (V (n+1)) = n+1) := ⟨by simp [V]⟩
  have hdim : Module.finrank ℝ (V n) = Module.finrank ℝ F := by
    rw [show Module.finrank ℝ F = n from finrank_orthogonal_span_singleton
      (ne_of_mem_sphere b.prop one_ne_zero)]
    simp [V]
  let e : V n ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hdim
  let k := (d.trans e.toHomeomorph).onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere (mem_sphere_zero_iff_norm.mp b.prop))
  have hk : k ∞ = b := rfl
  let q := (ContinuousMap.ofClass k).comp (collapseOpen hU)
  have qout {x} (h : x ∉ U) : q x = b := by
    simpa [q, collapseOpen, h] using hk
  have qin {x} (h : x ∈ U) : q x = k (OnePoint.some ⟨x,h⟩) := by simp [q,collapseOpen,h]
  refine ⟨⟨q, fun x hx ↦ qout ((hb x).mpr hx)⟩,
    q.continuous.isClosedMap.isQuotientMap q.continuous ?_, ?_⟩
  · intro s
    obtain ⟨w,rfl⟩ := k.surjective s
    induction w using OnePoint.rec with
    | infty => exact ⟨0, (qout ((hb 0).mpr ⟨0, Or.inl rfl⟩)).trans hk.symm⟩
    | coe u => exact ⟨u.val,qin u.prop⟩
  · intro x y h
    apply or_iff_not_imp_left.mpr
    intro hne
    have hu : collapseOpen hU x = collapseOpen hU y := k.injective h
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · exact (hne (by simpa [collapseOpen,hx,hy] using hu)).elim
    · simp [collapseOpen,hx,hy] at hu
    · simp [collapseOpen,hx,hy] at hu
    · exact ⟨(hb _).mp hx,(hb _).mp hy⟩

/-- A relative nullhomotopy of the cube descends along the boundary quotient. -/
theorem sphere_null_of_pi {n : ℕ} [NeZero n] {Y : Type*} [TopologicalSpace Y]
    (b : SphereOf (V (n+1))) (f : C(SphereOf (V (n+1)), Y))
    (hpi : Subsingleton (HomotopyGroup.Pi n Y (f b))) :
    f.Homotopic (.const _ (f b)) := by
  obtain ⟨q,hq,he⟩ := exists_sphere_cube b
  let a : GenLoop (Fin n) Y (f b) := ⟨f.comp q.val, fun x hx ↦ congrArg f (q.prop x hx)⟩
  have h : (⟦a⟧ : HomotopyGroup.Pi n Y (f b)) = ⟦GenLoop.const⟧ := hpi.elim _ _
  obtain ⟨H⟩ := (Quotient.eq.mp h : GenLoop.Homotopic a GenLoop.const)
  let Q := (ContinuousMap.id I).prodMap q.val
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous
    (surjective_id.prodMap hq.surjective)
  let C := H.toHomotopy.toContinuousMap
  have fac : FactorsThrough C Q := by
    rintro ⟨r,x⟩ ⟨s,y⟩ eq
    obtain rfl : r = s := congrArg Prod.fst eq
    rcases he x y (congrArg Prod.snd eq) with rfl | ⟨hx,hy⟩
    · rfl
    · exact (H.eq_fst _ hx).trans ((a.prop _ hx).trans ((a.prop _ hy).symm.trans (H.eq_fst _ hy).symm))
  let G := hQ.lift C fac
  have hg (r : I) (x) : G (r,q x) = C (r,x) := DFunLike.congr_fun (hQ.lift_comp C fac) (r,x)
  refine ⟨⟨G, ?_, ?_⟩⟩ <;> intro u <;> obtain ⟨x,rfl⟩ := hq.surjective u
  · exact (hg 0 x).trans (H.apply_zero x)
  · exact (hg 1 x).trans (H.apply_one x)

/-- Fill a sphere in an arbitrary normed model of the correct real dimension.
The basepoint for the homotopy group can be chosen anywhere on that sphere. -/
theorem fill_of_pi {n : ℕ} [NeZero n] {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Y]
    (hdim : Module.finrank ℝ E = n+1) (b : SphereOf E) (f : C(SphereOf E, Y))
    (hpi : Subsingleton (HomotopyGroup.Pi n Y (f b))) :
    ∃ g : C(BallOf E, Y), ∀ u, g (ballIncl u) = f u := by
  let e : E ≃L[ℝ] V (n+1) := ContinuousLinearEquiv.ofFinrankEq (by simpa [V] using hdim)
  let h := normalizedEquivMap e
  let k := normalizedEquivMap e.symm
  have hk (u) : k (h u) = u := normalizedEquivMap_left e u
  have hb : f.comp k (h b) = f b := congrArg f (hk b)
  obtain ⟨H⟩ := sphere_null_of_pi (h b) (f.comp k) (hb.symm ▸ hpi)
  have h₁ : (f.comp k).comp h = f := ContinuousMap.ext fun u ↦ congrArg f (hk u)
  apply extend_nullhomotopic b (f b)
  exact ⟨(H.compContinuousMap h).cast h₁ (by ext; exact hb)⟩

end
end Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass
