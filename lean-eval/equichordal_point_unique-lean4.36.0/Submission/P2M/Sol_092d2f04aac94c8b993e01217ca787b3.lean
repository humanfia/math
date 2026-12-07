import Submission.P2M.Context_221266d393ca4030842258d6a52f6b0a
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Tactic
                                                               
                                                                      
                     

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_092d2f04aac94c8b993e01217ca787b3.solution :
    ∃ J : CP2 ≃ₜ CP2,
      Function.Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
        (p : M → CP2), HasLocalHolomorphicProjectiveLifts 2 p →
          HasLocalHolomorphicProjectiveLifts 2 (J ∘ p) := by
  classical
  let V : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun v => ![-v 0, -v 1, v 2]
  have hVi : Function.Involutive V := by
    intro v
    funext i
    fin_cases i <;> simp [V]
  have hVn : ∀ v, ‖V v‖ = ‖v‖ := by
    intro v
    simp only [Pi.norm_def]
    congr 1
    apply Finset.sup_congr rfl
    intro i hi
    fin_cases i <;> simp [V]
  have hVs : ∀ (a : ℂ) v, V (a • v) = a • V v := by
    intro a v
    funext i
    fin_cases i <;> simp [V]
  let U : UnitVector 2 → UnitVector 2 := fun v => ⟨V v.val, (hVn _).trans v.property⟩
  have hUi : Function.Involutive U := fun v => Subtype.ext (hVi v.val)
  have hUc : Continuous U := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_subtype_val).neg
    · exact ((continuous_apply 1).comp continuous_subtype_val).neg
    · change Continuous (fun a : UnitVector 2 => a.val 2)
      exact (continuous_apply 2).comp continuous_subtype_val
  have hUr : ∀ v w, (unitComplexOrbitRel 2).r v w →
      (unitComplexOrbitRel 2).r (U v) (U w) := by
    intro v w h
    obtain ⟨a, ha⟩ := (MulAction.mem_orbit_iff.mp h)
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨a, ?_⟩
    apply Subtype.ext
    change ((a.val : ℂˣ) : ℂ) • V w.val = V v.val
    rw [← hVs]
    exact congrArg V (congrArg Subtype.val ha)
  let f : CP2 → CP2 := Quotient.map' U hUr
  have hfi : Function.Involutive f := by
    intro p
    induction p using Quotient.inductionOn with
    | h v => exact congrArg (Quotient.mk (unitComplexOrbitRel 2)) (hUi v)
  have hfc : Continuous f := hUc.quotient_map' hUr
  let J : CP2 ≃ₜ CP2 :=
    { toFun := f
      invFun := f
      left_inv := hfi
      right_inv := hfi
      continuous_toFun := hfc
      continuous_invFun := hfc }
  have hJi : Function.Involutive J := hfi
  have hJmk : ∀ v, J (Quotient.mk (unitComplexOrbitRel 2) v) =
      Quotient.mk (unitComplexOrbitRel 2) (U v) := fun _ => rfl
  have hJe : ∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p) := by
    intro p
    change Quotient.mk (unitComplexOrbitRel 2) (U (unitNormalize 2 ![p.1, p.2, 1] _)) =
      Quotient.mk (unitComplexOrbitRel 2) (unitNormalize 2 ![-p.1, -p.2, 1] _)
    congr 1
    apply Subtype.ext
    change V ((‖![p.1, p.2, (1 : ℂ)]‖ : ℂ)⁻¹ • ![p.1, p.2, 1]) =
      (‖![-p.1, -p.2, (1 : ℂ)]‖ : ℂ)⁻¹ • ![-p.1, -p.2, 1]
    have hv : V ![p.1, p.2, 1] = ![-p.1, -p.2, 1] := by ext i; fin_cases i <;> rfl
    rw [hVs, ← hv, hVn]
  have hVr : ∀ (b : ℂ) v w,
      CartesianHomogeneousEquationsOn b v w → CartesianHomogeneousEquationsOn b (V w) (V v) := by
    intro b v w h
    have hC : cartesianCircleForm (V w) (V v) = cartesianCircleForm v w := by
      dsimp [cartesianCircleForm, V]
      ring
    have hX : cartesianCrossForm b (V w) (V v) = -cartesianCrossForm b v w := by
      dsimp [cartesianCrossForm, V]
      ring
    exact ⟨hC.trans h.1, hX.trans (by rw [h.2, neg_zero])⟩
  have hJr : ∀ (b : ℂ) p q, CartesianProjectiveRelation b p q →
      CartesianProjectiveRelation b (J q) (J p) := by
    rintro b p q ⟨v, w, rfl, rfl, h⟩
    exact ⟨U w, U v, rfl, rfl, hVr b v.val w.val h⟩
  have hV0 (v : Fin 3 → ℂ) (hv : v ≠ 0) : V v ≠ 0 := by
    intro h
    apply hv
    apply norm_eq_zero.mp
    rw [← hVn, h, norm_zero]
  have hJV (v : Fin 3 → ℂ) (hv : v ≠ 0) :
      J (projectivizeVector 2 v hv) = projectivizeVector 2 (V v) (hV0 v hv) := by
    change Quotient.mk _ (U (unitNormalize 2 v hv)) =
      Quotient.mk _ (unitNormalize 2 (V v) (hV0 v hv))
    congr 1
    apply Subtype.ext
    change V ((‖v‖ : ℂ)⁻¹ • v) = (‖V v‖ : ℂ)⁻¹ • V v
    rw [hVs, hVn]
  refine ⟨J, hfi, hJe, ?_, ?_⟩
  · intro b p q
    refine ⟨hJr b p q, fun h => ?_⟩
    have hh := hJr b (J q) (J p) h
    rw [hJi p, hJi q] at hh
    exact hh
  · intro M _ _ p hp a
    obtain ⟨H, hH, hH0, hHp⟩ := hp a
    refine ⟨V ∘ H, ?_, hV0 _ hH0, ?_⟩
    · apply AnalyticAt.pi
      intro i
      fin_cases i
      · exact (analyticAt_pi_iff.mp hH 0).neg
      · exact (analyticAt_pi_iff.mp hH 1).neg
      · exact analyticAt_pi_iff.mp hH 2
    · filter_upwards [hHp] with z hz
      obtain ⟨hz, hpz⟩ := hz
      exact ⟨hV0 _ hz, by rw [Function.comp_apply, hpz, hJV]; rfl⟩

