import Submission.Obl.Sphere__orientationFiberLowHomology.SphereBase
import Submission.Obl.Sphere__orientationFiberLowHomology.PathCharts

/-! # Clutching description of a path fiber over a sphere -/

namespace Submission.Obl.Sphere__orientationFiberLowHomology
open scoped unitInterval ContinuousMap
open Submission.Lib.PathFiber
noncomputable section

variable {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y] {y : Y}

/-- A family acts on loops by concatenation. -/
def loopAction (τ : C(T, Path y y)) : C(T × Path y y, Path y y) :=
  ⟨fun z ↦ (τ z.1).trans z.2, (τ.continuous.comp continuous_fst).path_trans continuous_snd⟩

set_option maxHeartbeats 1200000 in
private theorem assoc_family {Z : Type*} [TopologicalSpace Z] {a c : Y} {v w : Z → Y}
    (p : ∀ z, Path a (v z)) (q : ∀ z, Path (v z) (w z)) (r : ∀ z, Path (w z) c)
    (hp : Continuous ↿p) (hq : Continuous ↿q) (hr : Continuous ↿r) :
    ∃ H : C(I × Z, Path a c), (∀ z, H (0, z) = (p z).trans ((q z).trans (r z))) ∧
      (∀ z, H (1, z) = ((p z).trans (q z)).trans (r z)) := by
  let h (z : Z) := Path.Homotopy.transAssoc (p z) (q z) (r z)
  refine ⟨⟨fun u ↦ (h u.2).symm.eval u.1, ?_⟩, fun z ↦ (h z).symm.eval_zero,
    fun z ↦ (h z).symm.eval_one⟩
  apply Path.continuous_uncurry_iff.mp
  have hall := Path.trans_continuous_family p hp _ (Path.trans_continuous_family q hq r hr)
  let θ (u : I × I) : I := ⟨_, Path.Homotopy.transAssocReparamAux_mem_I u.2⟩
  let blend (u : I × I) : I := ⟨(unitInterval.symm u.1 : ℝ) * u.2 + (u.1 : ℝ) * θ u,
    convex_Icc _ _ u.2.2 (θ u).2 (unitInterval.symm u.1).2.1 u.1.2.1 (by simp)⟩
  have hc : Continuous blend := by unfold blend θ; fun_prop
  change Continuous (fun u : (I × Z) × I ↦
    (p u.1.2).trans ((q u.1.2).trans (r u.1.2))
      (blend (unitInterval.symm (unitInterval.symm u.1.1), u.2)))
  exact hall.comp (show Continuous (fun u : (I × Z) × I ↦
    (u.1.2, blend (unitInterval.symm (unitInterval.symm u.1.1), u.2))) by fun_prop)

/-- The Mayer–Vietoris cover and both inclusion maps in loop-space coordinates. -/
theorem exists_pathFiber_cover (n : ℕ) (f : C(Sphere (n + 1), Y)) (y : Y)
    [PathConnectedSpace Y] :
    ∃ (U V : Set (Space f y)) (τ : C(Sphere n, Path y y))
      (eU : U ≃ₕ Path y y) (eV : V ≃ₕ Path y y)
      (eW : ↥(U ∩ V) ≃ₕ Sphere n × Path y y),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
        ((eU.toFun.comp (ContinuousMap.inclusion Set.inter_subset_left)).comp
          eW.invFun).Homotopic ContinuousMap.snd ∧
        ((eV.toFun.comp (ContinuousMap.inclusion Set.inter_subset_right)).comp
          eW.invFun).Homotopic (loopAction τ) := by
  obtain ⟨N, S, hN, hS, hcover, cN, cS, ⟨e⟩⟩ := sphere_charts n
  let fN : C(N, Y) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  let fS : C(S, Y) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨a, ha⟩ := exists_chart_paths fN y
  obtain ⟨b, hb⟩ := exists_chart_paths fS y
  let W := (N ∩ S : Set (Sphere (n + 1)))
  let iN : C(W, N) := ContinuousMap.inclusion Set.inter_subset_left
  let iS : C(W, S) := ContinuousMap.inclusion Set.inter_subset_right
  let U := fiberOver f y N
  let V := fiberOver f y S
  let G := Path y y
  let eU := (overChart f y N a ha).trans
    (contractibleProd N G)
  let eV := (overChart f y S b hb).trans
    (contractibleProd S G)
  have hW : Continuous ↿(fun x : W ↦ a (iN x)) :=
    ha.comp (show Continuous (fun u : W × I ↦ (iN u.1, u.2)) by fun_prop)
  let eW : ↥(U ∩ V) ≃ₕ Sphere n × G := (overChart f y W (fun x ↦ a (iN x)) hW).trans
    (e.prodCongr (ContinuousMap.HomotopyEquiv.refl G))
  let p := fun x : Sphere n ↦ b (iS (e.invFun x))
  let q := fun x : Sphere n ↦ (a (iN (e.invFun x))).symm
  have hp : Continuous ↿p := hb.comp (show Continuous (fun u : Sphere n × I ↦
    (iS (e.invFun u.1), u.2)) by fun_prop)
  have hq : Continuous ↿q := Path.symm_continuous_family _ (ha.comp
    (show Continuous (fun u : Sphere n × I ↦ (iN (e.invFun u.1), u.2)) by fun_prop))
  let τ : C(Sphere n, G) := ⟨fun x ↦ (p x).trans (q x),
    Path.continuous_uncurry_iff.mp (Path.trans_continuous_family p hp q hq)⟩
  have cont : Continuous (fun z : Space f y ↦ z.val.1) := continuous_fst.comp continuous_subtype_val
  refine ⟨U, V, τ, eU, eV, eW, hN.preimage cont, hS.preimage cont, ?_, ?_, ?_⟩
  · exact (Set.preimage_union ..).symm.trans ((congrArg (Set.preimage _) hcover).trans rfl)
  · exact ContinuousMap.Homotopic.comp (.refl (ContinuousMap.snd : C(Sphere n × G, G))) eW.right_inv
  · obtain ⟨H, h0, h1⟩ := assoc_family (fun z : Sphere n × G ↦ p z.1) (fun z ↦ q z.1)
      (fun z ↦ z.2) (hp.comp (show Continuous (fun u : (Sphere n × G) × I ↦ (u.1.1, u.2)) by fun_prop))
      (hq.comp (show Continuous (fun u : (Sphere n × G) × I ↦ (u.1.1, u.2)) by fun_prop))
      (show Continuous (fun u : (Sphere n × G) × I ↦ u.1.2 u.2) by fun_prop)
    exact ⟨⟨H, h0, h1⟩⟩

end
end Submission.Obl.Sphere__orientationFiberLowHomology
