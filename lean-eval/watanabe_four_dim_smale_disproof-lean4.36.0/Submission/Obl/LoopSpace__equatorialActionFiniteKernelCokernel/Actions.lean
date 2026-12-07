module

public import Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Projection
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology1
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CoherentHomotopies
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FourChains
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Triangles
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Grid
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Cups
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Shuffles

namespace Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

open Mathoverflow1973 FirstHurewicz SingularMayerVietoris PeriodTorusHigherHomology
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open SecondHurewicz.SimplyConnected
open CategoryTheory HomologicalComplex
open scoped ContinuousMap

noncomputable section

private abbrev Cyc (X : Type) [TopologicalSpace X] (n : ℕ) := ModuleHomology.Cycle (singularComplex X) n
private abbrev cls {X : Type} [TopologicalSpace X] {n : ℕ} (c : Cyc X n) :=
  ModuleHomology.cycleClass (singularComplex X) n c
private abbrev pushCyc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    {n : ℕ} (c : Cyc X n) := ModuleHomology.mapCycles (singularChainMap f) n c

private lemma push_val {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {n : ℕ} (c : Cyc X n) : (pushCyc f c).val = inducedChain f n c.val :=
  ModuleHomology.mapCycles_val _ _ _

private lemma push_cls {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {n : ℕ} (c : Cyc X n) : cls (pushCyc f c) = inducedAdd f n (cls c) :=
  (ModuleHomology.homologyMap_cycleClass _ _ _).symm

private lemma closed_evaluates {X : Type} [TopologicalSpace X] {n : ℕ}
    (φ : Chains X n →ₗ[ℤ] ℤ) (hφ : Closed φ) {c d : Cyc X n}
    (h : cls c = cls d) : φ c.val = φ d.val := by
  obtain ⟨b,hb⟩ := (ModuleHomology.cycleClass_eq_iff _ n c d).mp h
  exact sub_eq_zero.mp ((map_sub φ _ _).symm.trans ((congrArg φ hb).symm.trans (hφ b)))

private lemma eval_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (h : f.Homotopic g) (φ : Chains Y 2 →ₗ[ℤ] ℤ) (hφ : Closed φ) (c : Cyc X 2) :
    φ (inducedChain f 2 c.val) = φ (inducedChain g 2 c.val) := by
  rw [← push_val, ← push_val]
  apply closed_evaluates _ hφ
  rw [push_cls, push_cls]
  exact LinearMap.congr_fun (homotopic_homologyMap h 2) _

private def basedCycle {X : Type} [TopologicalSpace X] {x : X} (t : BasedTriangle x) :
    Cyc X 2 :=
  HigherHurewicz.correctedSimplexCycle 1 x t.val fun i ↦ by
    ext1 z
    exact t.prop _ ⟨i,simplexFace_apply_self 1 i z⟩

private lemma based_val {X : Type} [TopologicalSpace X] {x : X} (t : BasedTriangle x) :
    (basedCycle t).val = simplexChain X 2 t.val - simplexChain X 2 (ContinuousMap.const _ x) := rfl

private def tailMap (X : Type) [TopologicalSpace X] (k : ℕ) : C((Fin (k+1) → X), Fin k → X) :=
  ⟨fun v j ↦ v j.succ, continuous_pi fun j ↦ continuous_apply j.succ⟩

private def headMap (X : Type) [TopologicalSpace X] (k : ℕ) : C((Fin (k+1) → X), X) :=
  ⟨fun v ↦ v 0, continuous_apply _⟩

private lemma grid_tail {X : Type} [TopologicalSpace X] {x : X} (t : BasedTriangle x)
    (k n : ℕ) (v : Shuffle.Table) :
    (tailMap X k).comp (grid t (k+1) n v) = grid t k n v.tail := by
  ext1 s
  funext i
  change rowSimplex t n (v.getD i.succ.val none) s = rowSimplex t n (v.tail.getD i.val none) s
  simp [List.getD_eq_getElem?_getD]

private theorem top_tail_zero {X : Type} [TopologicalSpace X] {x : X} (t : BasedTriangle x)
    (k : ℕ) (hk : Shuffle.balanced (Shuffle.tails (k+1)) = true) :
    inducedChain (tailMap X k) _ (topChain t (k+1)) = 0 := by
  change (inducedChain _ _).toAddMonoidHom (Shuffle.eval _ _) = 0
  rw [Shuffle.eval_hom]
  simp only [LinearMap.toAddMonoidHom_coe, inducedChain_simplex, grid_tail]
  simpa only [Shuffle.eval, Shuffle.tails, List.map_map, Function.comp_def] using
    Shuffle.eval_zero_of_balanced hk (fun v ↦ simplexChain _ _ (grid t k (2*(k+1)) v))

private def word {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {y : B}
    (τ : C(T, Path y y)) : (k : ℕ) → C((Fin k → T), Path y y)
  | 0 => ContinuousMap.const _ (Path.refl y)
  | k+1 => HSpace.hmul.comp ((τ.comp (headMap T k)).prodMk ((word τ k).comp (tailMap T k)))

private def liftWord {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {y : B}
    (τ : C(T, Path y y)) (k : ℕ) : C((Fin (k+1) → T), T × Path y y) :=
  (headMap T k).prodMk ((word τ k).comp (tailMap T k))

private lemma const_loop_unit {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    [SimplyConnectedSpace B] {y : B} (p : Path y y) :
    (ContinuousMap.const T p).Homotopic (ContinuousMap.const T (Path.refl y)) := by
  obtain ⟨h⟩ := (simply_connected_iff_loops_nullhomotopic.mp ‹SimplyConnectedSpace B›).2 y p
  refine ⟨⟨⟨fun z ↦ h.eval z.1, ?_⟩,fun _ ↦ h.eval_zero, fun _ ↦ h.eval_one⟩⟩
  exact ((Path.continuous_uncurry_iff (g := h.eval)).mp h.continuous).comp continuous_fst

private lemma mul_const {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    [SimplyConnectedSpace B] {y : B} (f : C(T,Path y y)) (p : Path y y) :
    (HSpace.hmul.comp (f.prodMk (ContinuousMap.const _ p))).Homotopic f :=
  ((ContinuousMap.Homotopic.refl HSpace.hmul).comp
    ((ContinuousMap.Homotopic.refl f).prodMk (const_loop_unit p))).trans
    ⟨HSpace.hmulE.toHomotopy.compContinuousMap f⟩

private lemma const_mul {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    [SimplyConnectedSpace B] {y : B} (p : Path y y) (f : C(T,Path y y)) :
    (HSpace.hmul.comp ((ContinuousMap.const _ p).prodMk f)).Homotopic f :=
  ((ContinuousMap.Homotopic.refl HSpace.hmul).comp
    ((const_loop_unit p).prodMk (.refl f))).trans
    ⟨HSpace.eHmul.toHomotopy.compContinuousMap f⟩

private lemma word_axis {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    [SimplyConnectedSpace B] {y : B} (τ : C(T,Path y y)) (x : T) (k i : ℕ) (hi : i < k) :
    ((word τ k).comp (axisMap x k i)).Homotopic τ := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      convert mul_const τ (word τ k (fun _ ↦ x)) using 1
      ext1 z
      change (τ _).trans (word τ k _) = (τ z).trans _
      congr 2
    | succ i =>
      refine ContinuousMap.Homotopic.trans ?_ (ih i (by omega))
      convert const_mul (τ x) ((word τ k).comp (axisMap x k i)) using 1
      ext1 z
      change (τ _).trans (word τ k _) = (τ x).trans (word τ k _)
      congr 2
      funext j
      simp [axisMap, tailMap]

private theorem cup_witness {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    [SimplyConnectedSpace B] {y : B} (τ : C(T,Path y y)) {x : T} (t : BasedTriangle x)
    (φ : Chains (Path y y) 2 →ₗ[ℤ] ℤ) (hφ : Closed φ)
    (hm : φ (inducedChain τ 2 (basedCycle t).val) ≠ 0) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∃ z : H (T × Path y y) (2*(k+1)), inducedAdd ContinuousMap.snd _ z = 0 ∧
      inducedAdd (HSpace.hmul.comp (τ.prodMap (ContinuousMap.id _))) _ z ≠ 0 := by
  let K := k+1
  let n := 2*K
  have hK : K = 2 ∨ K = 3 := hk.imp (by omega) (by omega)
  have hw : Shuffle.windowsValid K = true ∧ Shuffle.balanced (Shuffle.tails K) = true := by
    rcases hK with h | h
    · rw [h]; exact ⟨Shuffle.square_data.1, Shuffle.square_data.2.2⟩
    · rw [h]; exact ⟨Shuffle.cube_data.1, Shuffle.cube_data.2.2⟩
  let c : Cyc (Fin K → T) n := ModuleHomology.mkCycle _ _ _ (top_cycle t K hK)
  let w := word τ K
  let m := φ (inducedChain τ 2 (basedCycle t).val)
  let a := w (fun _ ↦ x)
  let u := φ (simplexChain _ 2 (ContinuousMap.const _ a))
  let F := coVal φ u
  have ha (i : ℕ) : F ((w.comp (axisMap x K i)).comp t.val) = if i < K then m else 0 := by
    have hc : ((w.comp (axisMap x K i)).comp (ContinuousMap.const (Simplex 2) x)) =
        ContinuousMap.const _ a := by
      ext1 z
      apply congrArg w
      funext j
      simp [axisMap]
    by_cases hi : i < K
    · rw [ite_eq_left hi]
      have he := eval_homotopic (word_axis τ x K i hi) φ hφ (basedCycle t)
      rw [based_val, map_sub, inducedChain_simplex, inducedChain_simplex, hc, map_sub] at he
      exact he
    · rw [ite_eq_right hi]
      have hmap : (w.comp (axisMap x K i)).comp t.val = ContinuousMap.const _ a := by
        ext1 z
        apply congrArg w
        funext j
        simp [axisMap, show j.val ≠ i by omega]
      exact sub_eq_zero.mpr (congrArg (fun s ↦ φ (simplexChain _ 2 s)) hmap)
  let ψ := chainLift _ n (cupVal K F)
  have hψ := cupClosed K hK φ hφ u
  have ev := cup_grid t K hw.1 w F m ha
  have hwt : Shuffle.weight K ≠ 0 := by
    rcases hK with h | h
    · rw [h, Shuffle.square_data.2.1]; decide
    · rw [h, Shuffle.cube_data.2.1]; decide
  have wn : cls (pushCyc w c) ≠ 0 := by
    intro h
    have he := closed_evaluates ψ hψ (c := pushCyc w c) (d := 0)
      (h.trans (map_zero _).symm)
    rw [push_val] at he
    exact (mul_ne_zero hwt (pow_ne_zero K hm)) (ev.symm.trans (he.trans (map_zero ψ)))
  let l := liftWord τ k
  refine ⟨cls (pushCyc l c), ?_, ?_⟩
  · rw [← push_cls]
    have hval : (pushCyc ContinuousMap.snd (pushCyc l c)).val = 0 := by
      rw [push_val, push_val, ← LinearMap.comp_apply, ← inducedChain_comp]
      change inducedChain ((word τ k).comp (tailMap T k)) _ (topChain t K) = 0
      rw [inducedChain_comp, LinearMap.comp_apply, top_tail_zero t k hw.2, map_zero]
    exact (congrArg (ModuleHomology.cycleClass _ _) (show pushCyc ContinuousMap.snd (pushCyc l c) = 0
      from Subtype.ext hval)).trans (map_zero _)
  · rw [push_cls] at wn ⊢
    change singularHomologyMap _ n (singularHomologyMap l n _) ≠ 0
    rw [← LinearMap.comp_apply, ← singularHomologyMap_comp]
    exact wn

end
end Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel
