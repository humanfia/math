import Submission.Obl.Sphere__orientationFiberConnectivity.Fiber
import Submission.Obl.Disk__framingKernelFromSixthHomotopy.Cube

/-! Representatives of homotopy classes by maps out of the based sphere. -/
namespace Submission.Obl.Sphere__orientationFiberConnectivity
open Set Metric Topology Submodule
open scoped unitInterval OnePoint
open Submission.Obl.Disk__framingKernelFromSixthHomotopy (exists_cube_disk)
open Submission.Obl.Frames__sixthHomotopyViaSpinCover (piMap mapLoop)
open Submission.Lib.FixedDisk (V)
noncomputable section

abbrev S3 := sphere (0 : V 4) 1

/-- Collapse the complement of an open subset to the point at infinity. -/
def collapseOpen {A : Type*} [TopologicalSpace A] [T2Space A] {U : Set A} (hU : IsOpen U) :
    C(A, OnePoint U) := by
  classical
  let q (a : A) : OnePoint U := if h : a ∈ U then ↑(⟨a, h⟩ : U) else ∞
  refine ⟨q, continuous_def.mpr fun S hS ↦ ?_⟩
  have hpre {T : Set (OnePoint U)} (h : ∞ ∉ T) :
      q ⁻¹' T = Subtype.val '' ((↑) ⁻¹' T : Set U) := by
    ext a
    by_cases ha : a ∈ U
    · simp [q, ha, mem_image]
    · simp [q, ha, h, mem_image]
  by_cases h : ∞ ∈ S
  · rw [← isClosed_compl_iff, ← preimage_compl, hpre (T := Sᶜ) (by simpa using h)]
    exact (((OnePoint.isOpen_def.mp hS).1 h).image continuous_subtype_val).isClosed
  · rw [hpre h]
    exact hU.isOpenMap_subtype_val _ (OnePoint.isOpen_def.mp hS).2

theorem cube_sphere_quotient (b : S3) :
    ∃ a : GenLoop (Fin 3) S3 b, IsQuotientMap a ∧ ∀ u v, a u = a v →
      u = v ∨ u ∈ Cube.boundary (Fin 3) ∧ v ∈ Cube.boundary (Fin 3) := by
  classical
  obtain ⟨d, hd⟩ := exists_cube_disk 3
  let D := ↥(Submission.Lib.FixedDisk.ball 3)
  let U : Set D := {v | ‖v.val‖ < 1}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  let e : U ≃ₜ ball (0 : V 3) 1 := {
    toFun := fun v ↦ ⟨v.val.val, mem_ball_zero_iff.mpr v.2⟩
    invFun := fun v ↦ ⟨⟨v.val, ball_subset_closedBall v.2⟩, mem_ball_zero_iff.mp v.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hb : ‖b.val‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
  have hb0 : b.val ≠ 0 := fun h ↦ by simp [h] at hb
  have : Fact (Module.finrank ℝ (V 4) = 3 + 1) := ⟨by simp [V]⟩
  let E := (ℝ ∙ b.val)ᗮ
  have hdim : Module.finrank ℝ (V 3) = Module.finrank ℝ E := by
    change Module.finrank ℝ (V 3) = Module.finrank ℝ (ℝ ∙ b.val)ᗮ
    rw [finrank_orthogonal_span_singleton (n := 3) hb0]
    simp [V]
  let L := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hdim).some
  let k : OnePoint U ≃ₜ S3 :=
    ((e.trans Homeomorph.unitBall.symm).trans L.toHomeomorph).onePointCongr.trans
      (onePointHyperplaneHomeoUnitSphere hb)
  have hk : k ∞ = b := rfl
  let q : C((Fin 3 → I), S3) := ((ContinuousMap.ofClass k).comp (collapseOpen hU)).comp (ContinuousMap.ofClass d)
  have hout (u) (hu : u ∈ Cube.boundary (Fin 3)) : d u ∉ U := by
    change ¬ ‖(d u).val‖ < 1
    rw [(hd u).mp hu]
    exact lt_irrefl _
  have hbound (u) (hu : d u ∉ U) : u ∈ Cube.boundary (Fin 3) := by
    apply (hd u).mpr
    exact le_antisymm (mem_closedBall_zero_iff.mp (d u).2) (le_of_not_gt hu)
  have qout (u) (hu : d u ∉ U) : q u = b := by
    change k (collapseOpen hU (d u)) = b
    simpa [collapseOpen, hu] using hk
  have qin (u) (hu : d u ∈ U) : q u = k (OnePoint.some ⟨d u, hu⟩) := by
    simp [q, collapseOpen, hu]
  refine ⟨⟨q, fun u hu ↦ qout u (hout u hu)⟩, q.continuous.isClosedMap.isQuotientMap q.continuous ?_, ?_⟩
  · intro y
    obtain ⟨v, rfl⟩ := k.surjective y
    induction v using OnePoint.rec with
    | infty => exact ⟨0, (qout _ (hout _ ⟨0, Or.inl rfl⟩)).trans hk.symm⟩
    | coe v =>
      have hv : d (d.symm v.val) ∈ U := by simp
      exact ⟨d.symm v.val, (qin _ hv).trans (congrArg (k ∘ OnePoint.some)
        (Subtype.ext (d.apply_symm_apply _)))⟩
  · intro u v huv
    change q u = q v at huv
    by_cases hu : d u ∈ U <;> by_cases hv : d v ∈ U
    · rw [qin _ hu, qin _ hv] at huv
      exact Or.inl (d.injective (congrArg Subtype.val (OnePoint.coe_injective (k.injective huv))))
    · rw [qin _ hu, qout _ hv, ← hk] at huv
      exact (OnePoint.coe_ne_infty _ (k.injective huv)).elim
    · rw [qout _ hu, qin _ hv, ← hk] at huv
      exact (OnePoint.infty_ne_coe _ (k.injective huv)).elim
    · exact Or.inr ⟨hbound _ hu, hbound _ hv⟩

/-- Every based three-cube factors through the sphere, by collapsing its boundary. -/
theorem factor_cube {Y : Type*} [TopologicalSpace Y] (y : Y) (b : S3) (p : GenLoop (Fin 3) Y y) :
    ∃ (f : C(S3, Y)) (hf : f b = y) (a : GenLoop (Fin 3) S3 b), mapLoop f hf a = p := by
  obtain ⟨a, ha, hsep⟩ := cube_sphere_quotient b
  let f := p ∘ Function.surjInv ha.surjective
  have he (u) : f (a u) = p u := by
    have hx := Function.rightInverse_surjInv ha.surjective (a u)
    rcases hsep _ _ hx with H | ⟨H, K⟩
    · exact congrArg p H
    · exact (p.2 _ H).trans (p.2 u K).symm
  have h0 : a 0 = b := a.2 _ ⟨0, Or.inl rfl⟩
  have hf : f b = y := (h0 ▸ he 0).trans (p.2 _ ⟨0, Or.inl rfl⟩)
  refine ⟨⟨f, ha.continuous_iff.mpr ?_⟩, hf, a, GenLoop.ext _ _ he⟩
  rw [show f ∘ a = p from funext he]
  exact p.val.continuous

/-- A homomorphism from a cyclic group to the integers is an isomorphism as
soon as its image contains the integer one. -/
theorem bijective_of_hits_generator {G : Type*} [Group G] [IsCyclic G]
    (F : G →* Multiplicative ℤ) (t : G) (ht : F t = Multiplicative.ofAdd 1) :
    Function.Bijective F := by
  obtain ⟨g, hg⟩ := exists_zpow_surjective G
  obtain ⟨k, hk⟩ := hg t
  have h : (F g).toAdd ≠ 0 := by
    rw [← hk, map_zpow] at ht
    have e := congrArg Multiplicative.toAdd ht
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at e
    intro hz
    simp [hz] at e
  constructor
  · rw [injective_iff_map_eq_one]
    intro z hz
    obtain ⟨l, rfl⟩ := hg z
    rw [map_zpow] at hz
    have e := congrArg Multiplicative.toAdd hz
    simp only [toAdd_zpow, toAdd_one, zsmul_eq_mul] at e
    have hl : l = 0 := by simpa using (mul_eq_zero.mp e).resolve_right h
    simp [hl]
  · intro m
    refine ⟨t ^ m.toAdd, ?_⟩
    apply Multiplicative.toAdd.injective
    simp [ht]

/-- Choosing a representative of the integer generator produces an orientation map. -/
theorem exists_orientation {B : Type*} [TopologicalSpace B] (b : S3) (y : B)
    [IsCyclic (π_ 3 S3 b)] (e : π_ 3 B y ≃* Multiplicative ℤ) :
    ∃ (u : C(S3, B)) (h : u b = y),
      Function.Bijective (piMap (N := Fin 3) u h) := by
  obtain ⟨⟨p⟩, hp⟩ := e.surjective (Multiplicative.ofAdd 1)
  obtain ⟨u, h, a, ha⟩ := factor_cube y b p
  refine ⟨u, h, ?_⟩
  let F := piMap (N := Fin 3) u h
  have eq : F ⟦a⟧ = ⟦p⟧ := congrArg Quotient.mk'' ha
  have hF := bijective_of_hits_generator (e.toMonoidHom.comp F) ⟦a⟧ ((congrArg e eq).trans hp)
  exact ⟨fun _ _ H ↦ hF.1 (congrArg e H), fun z ↦
    let ⟨a', ha'⟩ := hF.2 (e z)
    ⟨a', e.injective ha'⟩⟩

theorem orientation_of_cyclic_and_target (b : S3) [Subsingleton (π_ 1 S3 b)]
    [Subsingleton (π_ 2 S3 b)] [IsCyclic (π_ 3 S3 b)]
    (B : TopCat.{0}) (y : B) [SimplyConnectedSpace B]
    (e : π_ 3 B y ≃* Multiplicative ℤ)
    (hB : ∀ i : ℕ, 2 ≤ i → i ≠ 3 → Subsingleton (π_ i B y)) :
    ∃ u : C(S3, B), Nonempty (π_ 3 B (u b) ≃* Multiplicative ℤ) ∧
      (∀ i : ℕ, 2 ≤ i → i ≠ 3 → Subsingleton (π_ i B (u b))) ∧
      SimplyConnectedSpace (Submission.Lib.PathFiber.Space u (u b)) ∧
      (∀ i : ℕ, 2 ≤ i → i < 4 → Subsingleton (π_ i (Submission.Lib.PathFiber.Space u (u b))
          (Submission.Lib.PathFiber.basepoint u b))) ∧
      Nonempty (π_ 6 (Submission.Lib.PathFiber.Space u (u b)) (Submission.Lib.PathFiber.basepoint u b)
        ≃ π_ 6 S3 b) := by
  obtain ⟨u, rfl, h⟩ := exists_orientation b y e
  have : PathConnectedSpace S3 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [V])) 0 (by norm_num))
  exact ⟨u, ⟨e⟩, hB, orientation_fiber_of_piMap u b hB h⟩

end
end Submission.Obl.Sphere__orientationFiberConnectivity
