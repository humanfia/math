-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/IteratedDerivative/Regularity.lean, DifferentialGeometry/Analysis/Schauder/Holder/IteratedDerivative.lean, DifferentialGeometry/Analysis/Integration/Integral/LaplacianTests.lean, DifferentialGeometry/Analysis/Integration/Lp/Cutoff.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Laplacian/Calculus.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/WeakLaplacian/HolderRegularity.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/SemilinearRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.TangentCone.Real
import Submission.DG.Analysis.Schauder.Holder.Multilinear
import Submission.DG.Analysis.Schauder.Holder.Localization
import Submission.DG.Analysis.Schauder.Holder.HigherOrderComposition
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Submission.DG.Analysis.Integration.Convolution.Laplacian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence.Local
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Laplacian
import Submission.DG.Analysis.Sobolev.Tools.DiffQuotLocal
import Submission.DG.Analysis.Calculus.IteratedDerivative.DirectionalJets
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative
import Submission.DG.External.DeGiorgi.WeakFormulation.SmoothTests
import Submission.DG.Analysis.Schauder.Holder.Cutoff
import Submission.DG.Analysis.Elliptic.Euclidean.WeakLaplacianRegularity
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Classical

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/IteratedDerivative/Regularity.lean ======
section


noncomputable section
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem contDiffOn_clm_of_basis
    {ι : Type*} [Finite ι] (b : Module.Basis ι 𝕜 E)
    {s : Set D} {f : D → E →L[𝕜] F} {m : ℕ∞ω}
    (hf : ∀ i, ContDiffOn 𝕜 m (fun x => f x (b i)) s) : ContDiffOn 𝕜 m f s := by
  classical
  let := Fintype.ofFinite ι
  let e : (E →L[𝕜] F) ≃L[𝕜] (ι → F) :=
    (b.equivFunL.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F)).trans (ContinuousLinearEquiv.piRing ι)
  have he (A : E →L[𝕜] F) (i : ι) : e A i = A (b i) := by
    change A (b.equivFunL.symm (Pi.single i 1)) = A (b i)
    congr 1
    change b.equivFun.symm (Pi.single i 1) = b i
    simp
  have hc : ContDiffOn 𝕜 m (fun x => e (f x)) s :=
    contDiffOn_pi.mpr fun i => by simpa only [he] using hf i
  have hfinal : ContDiffOn 𝕜 m (fun x => e.symm (e (f x))) s :=
    e.symm.contDiff.comp_contDiffOn hc
  simpa only [e.symm_apply_apply] using hfinal

theorem contDiffOn_continuousMultilinearMap_of_basis
    {ι : Type*} [Finite ι] (b : Module.Basis ι 𝕜 E)
    {s : Set D} {n : ℕ} {m : ℕ∞ω} {f : D → E [×n]→L[𝕜] F}
    (hf : ∀ v : Fin n → ι, ContDiffOn 𝕜 m (fun x => f x (fun i => b (v i))) s) :
    ContDiffOn 𝕜 m f s := by
  induction n with
  | zero =>
      let e := continuousMultilinearCurryFin0 𝕜 E F
      have hc : ContDiffOn 𝕜 m (fun x => e (f x)) s := by
        simpa only [e, continuousMultilinearCurryFin0_apply,
          Subsingleton.elim (0 : Fin 0 → E) (fun i => b (Fin.elim0 i))] using
          hf (fun i => Fin.elim0 i)
      have hfinal : ContDiffOn 𝕜 m (fun x => e.symm (e (f x))) s :=
        e.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hc
      simpa only [e.symm_apply_apply] using hfinal
  | succ n ih =>
      let e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => E) F
      have hc : ContDiffOn 𝕜 m (fun x => e (f x)) s := by
        apply contDiffOn_clm_of_basis b
        intro i
        apply ih
        intro v
        simpa only [e, continuousMultilinearCurryLeftEquiv_apply,
          ContinuousMultilinearMap.curryLeft_apply, ← Function.comp_def, Fin.comp_cons] using
          hf (Fin.cons i v)
      have hfinal : ContDiffOn 𝕜 m (fun x => e.symm (e (f x))) s := by
        set_option backward.isDefEq.respectTransparency false in
          exact e.symm.contDiff.comp_contDiffOn hc
      simpa only [e.symm_apply_apply] using hfinal

omit [CompleteSpace 𝕜] in
theorem contDiffOn_succ_of_contDiffOn_iteratedFDeriv
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → F} {n : ℕ}
    (hu : ContDiffOn 𝕜 n u Ω) (hD : ContDiffOn 𝕜 1 (iteratedFDeriv 𝕜 n u) Ω) :
    ContDiffOn 𝕜 (n + 1 : ℕ) u Ω := by
  have hbase := (contDiffOn_nat_iff_continuousOn_differentiableOn hΩ.uniqueDiffOn).mp hu
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn hΩ.uniqueDiffOn).mpr
  constructor
  · intro k hk
    by_cases hkn : k ≤ n
    · exact hbase.1 k hkn
    · have heq : k = n + 1 := by omega
      subst k
      have hc : ContinuousOn (iteratedFDeriv 𝕜 (n + 1) u) Ω := by
        rw [iteratedFDeriv_succ_eq_comp_left]
        let e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => E) F
        apply e.symm.continuous.comp_continuousOn
        exact hD.continuousOn_fderiv_of_isOpen hΩ le_rfl
      exact hc.congr (iteratedFDerivWithin_of_isOpen (𝕜 := 𝕜) (n + 1) hΩ)
  · intro k hk
    by_cases hkn : k < n
    · exact hbase.2 k hkn
    · have heq : k = n := by omega
      subst k
      exact (hD.differentiableOn one_ne_zero).congr
        (iteratedFDerivWithin_of_isOpen (𝕜 := 𝕜) n hΩ)

omit [CompleteSpace 𝕜] in
theorem contDiffOn_add_two_of_contDiffOn_iteratedFDeriv
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → F} {n : ℕ}
    (hu : ContDiffOn 𝕜 n u Ω) (hD : ContDiffOn 𝕜 2 (iteratedFDeriv 𝕜 n u) Ω) :
    ContDiffOn 𝕜 (n + 2 : ℕ) u Ω := by
  have hu1 := contDiffOn_succ_of_contDiffOn_iteratedFDeriv hΩ hu (hD.of_le (by norm_num))
  have hD1 : ContDiffOn 𝕜 1 (iteratedFDeriv 𝕜 (n + 1) u) Ω := by
    rw [iteratedFDeriv_succ_eq_comp_left]
    let e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => E) F
    exact e.symm.contDiff.comp_contDiffOn (hD.fderiv_of_isOpen (m := 1) hΩ (by norm_num))
  exact contDiffOn_succ_of_contDiffOn_iteratedFDeriv hΩ hu1 hD1

end DifferentialGeometry.Analysis

end

noncomputable section
open Set
open scoped ContDiff NNReal

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem iteratedFDeriv_two_iteratedFDeriv_apply
    {f : E → F} {x : E} (n : ℕ) (a b : E) (v : Fin n → E) :
    iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ n f) x ![a, b] v =
      iteratedFDeriv ℝ (n + 2) f x (Fin.cons a (Fin.cons b v)) := by
  let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
  have heq : fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) x =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x) := by
    change fderiv ℝ (e ∘ fderiv ℝ (iteratedFDeriv ℝ n f)) x = _
    exact LinearIsometryEquiv.comp_fderiv
      (𝕜 := ℝ) (E := E →L[ℝ] E [×n]→L[ℝ] F) (F := E [×(n + 1)]→L[ℝ] F)
      (G := E) e (f := fderiv ℝ (iteratedFDeriv ℝ n f)) (x := x)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_succ_apply_left, heq]
  rfl

theorem iteratedFDeriv_two_apply_const
    {f : E → F} {x : E} {n : ℕ} (hf : ContDiffAt ℝ (n + 2) f x)
    (a b : E) (v : Fin n → E) :
    iteratedFDeriv ℝ 2 (fun y => iteratedFDeriv ℝ n f y v) x ![a, b] =
      iteratedFDeriv ℝ (n + 2) f x (Fin.cons a (Fin.cons b v)) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F v
  have hT : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
    hf.iteratedFDeriv_right (by norm_cast; omega)
  have h := congrArg (fun A => A ![a, b]) (L.iteratedFDeriv_comp_left hT le_rfl)
  exact h.trans (iteratedFDeriv_two_iteratedFDeriv_apply n a b v)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/IteratedDerivative/Regularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/IteratedDerivative.lean ======
section


noncomputable section
open Set
open scoped ContDiff NNReal

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_holderOnWith_clm_comp
    {X A B : Type*} [PseudoEMetricSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {s : Set X} {f : X → A}
    {K α : ℝ≥0} (hf : HolderOnWith K α f s) (L : A →L[ℝ] B) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun x => L (f x)) s := by
  have hh := L.lipschitzWith.holderWith.comp_holderOnWith hf
  refine ⟨‖L‖₊ * K, ?_⟩
  simpa only [Function.comp_def, NNReal.coe_one, NNReal.rpow_one, one_mul] using hh

theorem exists_holderOnWith_iteratedFDeriv_add_two_of_basis
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 2) f Ω) {α : ℝ≥0}
    (hH : ∀ v : Fin n → ι, ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ 2 (fun x =>
        iteratedFDeriv ℝ n f x (fun i => b (v i)))) Ω) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ (n + 2) f) Ω := by
  apply Schauder.exists_holderOnWith_continuousMultilinearMap_of_basis b
  intro v
  let w : Fin n → ι := Fin.tail (Fin.tail v)
  obtain ⟨K, hK⟩ := hH w
  obtain ⟨C, hC⟩ := exists_holderOnWith_clm_comp hK
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F ![b (v 0), b (v 1)])
  refine ⟨C, ?_⟩
  have heq (x : E) (hx : x ∈ Ω) :
      iteratedFDeriv ℝ 2 (fun x => iteratedFDeriv ℝ n f x (fun i => b (w i))) x
        ![b (v 0), b (v 1)] = iteratedFDeriv ℝ (n + 2) f x (fun i => b (v i)) := by
    rw [iteratedFDeriv_two_apply_const (hf.contDiffAt (hΩ.mem_nhds hx))]
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl
  intro x hx y hy
  have hh := hC x hx y hy
  change edist (iteratedFDeriv ℝ 2 _ x _) (iteratedFDeriv ℝ 2 _ y _) ≤ _ at hh
  rwa [heq x hx, heq y hy] at hh

end DifferentialGeometry.Analysis

end

noncomputable section
open Set
open scoped NNReal ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Schauder

variable {X V ι : Type*} [PseudoEMetricSpace X] [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => EuclideanSpace ℝ ι

theorem exists_holderOnWith_piLp_of_components
    {s : Set X} {f : X → F} {α : ℝ≥0}
    (hf : ∀ i, ∃ K : ℝ≥0, HolderOnWith K α (fun x => f x i) s) :
    ∃ K : ℝ≥0, HolderOnWith K α f s := by
  classical
  choose K hK using hf
  have hp : HolderOnWith (∑ i, K i) α (fun x i => f x i) s := by
    intro x hx y hy
    apply edist_pi_le_iff.mpr
    intro i
    apply (hK i x hx y hy).trans
    gcongr
    exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  have hh := e.lipschitzWith.holderWith.comp_holderOnWith hp
  refine ⟨‖e.toContinuousLinearMap‖₊ * ∑ i, K i, ?_⟩
  intro x hx y hy
  have he (x : X) : e (fun i => f x i) = f x := rfl
  simpa only [Function.comp_def, he, NNReal.coe_one, NNReal.rpow_one, one_mul] using hh x hx y hy

theorem exists_holderOnWith_iteratedFDeriv_of_components
    {Ω : Set V} (hΩ : IsOpen Ω) {f : V → F} {n : ℕ}
    (hf : ContDiffOn ℝ n f Ω) {α : ℝ≥0}
    (hH : ∀ i, ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ n (fun x => f x i)) Ω) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ n f) Ω := by
  classical
  let L (i : ι) : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  let S (i : ι) : ℝ →L[ℝ] F :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single i 1))
  have hcomp (i : ι) (x : V) (hx : x ∈ Ω) :
      iteratedFDeriv ℝ n (fun x => f x i) x =
        (L i).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) :=
    (L i).iteratedFDeriv_comp_left (hf.contDiffAt (hΩ.mem_nhds hx)) le_rfl
  have heq (x : V) : (∑ i, (S i).compContinuousMultilinearMap
      ((L i).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x))) = iteratedFDeriv ℝ n f x := by
    ext v k
    simp only [sum_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, S, L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      PiLp.proj_apply]
    simp [Pi.single_apply]
  have hterm (i : ι) : ∃ K : ℝ≥0,
      HolderOnWith K α (fun x => (S i).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n (fun x => f x i) x)) Ω := by
    obtain ⟨K, hK⟩ := hH i
    exact DifferentialGeometry.Analysis.exists_holderOnWith_clm_comp hK
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => V) ℝ F (S i))
  choose K hK using hterm
  refine ⟨∑ i, K i, ?_⟩
  have hh := holderWith_finset_sum Finset.univ (fun i _ => (hK i).holderWith)
  have hh' : HolderOnWith (∑ i, K i) α (fun x => ∑ i, (S i).compContinuousMultilinearMap
      (iteratedFDeriv ℝ n (fun x => f x i) x)) Ω :=
    HolderWith.restrict_iff.mp hh
  intro x hx y hy
  have he (x : V) (hx : x ∈ Ω) : (∑ i, (S i).compContinuousMultilinearMap
      (iteratedFDeriv ℝ n (fun x => f x i) x)) = iteratedFDeriv ℝ n f x := by
    simp only [hcomp _ x hx, heq]
  have ht := hh' x hx y hy
  change edist (∑ i, (S i).compContinuousMultilinearMap
      (iteratedFDeriv ℝ n (fun x => f x i) x))
    (∑ i, (S i).compContinuousMultilinearMap
      (iteratedFDeriv ℝ n (fun x => f x i) y)) ≤ _ at ht
  rwa [he x hx, he y hy] at ht

theorem exists_holderOnWith_iteratedFDeriv_clm_comp
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Ω s : Set V} (hΩ : IsOpen Ω) (hs : s ⊆ Ω) {f : V → A} {n : ℕ}
    (hf : ContDiffOn ℝ n f Ω) {K α : ℝ≥0}
    (hH : HolderOnWith K α (iteratedFDeriv ℝ n f) s) (L : A →L[ℝ] B) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ n (L ∘ f)) s := by
  obtain ⟨C, hC⟩ := DifferentialGeometry.Analysis.exists_holderOnWith_clm_comp hH
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => V) A B L)
  refine ⟨C, ?_⟩
  intro x hx y hy
  have he (x : V) (hx : x ∈ s) : iteratedFDeriv ℝ n (L ∘ f) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) :=
    L.iteratedFDeriv_comp_left (hf.contDiffAt (hΩ.mem_nhds (hs hx))) le_rfl
  rw [he x hx, he y hy]
  exact hC x hx y hy

end DifferentialGeometry.Analysis.Schauder

end

noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry.Analysis.Schauder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem exists_holderOnWith_iteratedFDeriv_firstJet_comp_on_closedBall
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → F} {n : ℕ}
    (hu : ContDiffOn ℝ (n + 1) u Ω) {c : E} {R : ℝ} (hR : 0 < R)
    (hball : closedBall c R ⊆ Ω) {K α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hjet : HolderOnWith K α (iteratedFDeriv ℝ (n + 1) u) (closedBall c R))
    {U : Set (E × F × (E →L[ℝ] F))} (hU : IsOpen U)
    (huU : MapsTo (fun x => (x, u x, fderiv ℝ u x)) (closedBall c R) U)
    {A : (E × F × (E →L[ℝ] F)) → G} (hA : ContDiffOn ℝ (n + 1) A U) :
    ∃ C : ℝ≥0, HolderOnWith C α
      (iteratedFDeriv ℝ n (fun x => A (x, u x, fderiv ℝ u x))) (closedBall c R) := by
  have hs : UniqueDiffOn ℝ (closedBall c R) :=
    uniqueDiffOn_convex (convex_closedBall c R)
      ⟨c, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds c hR)⟩
  have heD (x : E) (hx : x ∈ closedBall c R) :
      fderivWithin ℝ u (closedBall c R) x = fderiv ℝ u x :=
    (hu.contDiffAt (hΩ.mem_nhds (hball hx))).differentiableAt (by simp) |>.fderivWithin (hs x hx)
  have hJ : HolderOnWith K α (iteratedFDerivWithin ℝ (n + 1) u (closedBall c R))
      (closedBall c R) := by
    intro x hx y hy
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hu.contDiffAt (hΩ.mem_nhds (hball hx))) hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hs (hu.contDiffAt (hΩ.mem_nhds (hball hy))) hy]
    exact hjet x hx y hy
  have hf (x : E) (hx : x ∈ closedBall c R) :
      ContDiffAt ℝ n (fun x => A (x, u x, fderiv ℝ u x)) x := by
    have huc := hu.contDiffAt (hΩ.mem_nhds (hball hx))
    apply ((hA.of_le (by simp)).contDiffAt (hU.mem_nhds (huU hx))).comp x
    exact contDiffAt_id.prodMk ((huc.of_le (by simp)).prodMk
      (huc.fderiv_right (m := n) le_rfl))
  have heq : EqOn (fun x => A (x, u x, fderivWithin ℝ u (closedBall c R) x))
      (fun x => A (x, u x, fderiv ℝ u x)) (closedBall c R) := by
    intro x hx
    dsimp only
    rw [heD x hx]
  obtain ⟨C, hC⟩ := exists_holderOnWith_iteratedFDerivWithin_firstJet_comp
    (isCompact_closedBall c R) (convex_closedBall c R) hs (hu.mono hball) hα hα1 hJ hU
    (fun x hx => by dsimp only; rw [heD x hx]; exact huU hx) hA
  refine ⟨C, ?_⟩
  intro x hx y hy
  have ht := hC x hx y hy
  rw [iteratedFDerivWithin_congr heq hx, iteratedFDerivWithin_congr heq hy,
    iteratedFDerivWithin_eq_iteratedFDeriv hs (hf x hx) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hs (hf y hy) hy] at ht
  exact ht

end DifferentialGeometry.Analysis.Schauder

end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/IteratedDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/LaplacianTests.lean ======
section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution Pointwise

namespace DifferentialGeometry.Analysis

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_laplacian_smul_eq_of_smooth_test
    {u g : V → F} (hu : LocallyIntegrable u volume) (hg : LocallyIntegrable g volume)
    (hw : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, Laplacian.laplacian φ y • u y) = ∫ y, φ y • g y)
    {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ y, Laplacian.laplacian φ y • u y) = ∫ y, φ y • g y := by
  let β (n : ℕ) : ContDiffBump (0 : V) :=
    ⟨(1 / ((n : ℝ) + 1)) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  let φn := fun n => (β n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] φ
  have hφnc (n : ℕ) : ContDiff ℝ ∞ (φn n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed
      hφ.continuous.locallyIntegrable
  have hφncs (n : ℕ) : HasCompactSupport (φn n) :=
    (β n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
  have hLc : Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr fun _ => hφ.contDiffAt.continuousAt_laplacian
  have hLcs : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset _)
  have hlap (n : ℕ) : Laplacian.laplacian (φn n) =
      (β n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] Laplacian.laplacian φ := by
    funext y
    exact MeasureTheory.laplacian_convolution_right _
      ((β n).contDiff_normed (n := (⊤ : ℕ∞))).continuous.locallyIntegrable hc hφ y
  have hr : Tendsto (fun n => (β n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφlim (y : V) : Tendsto (fun n => φn n y) atTop (𝓝 (φ y)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hr hφ.continuous y
  have hLlim (y : V) : Tendsto (fun n => Laplacian.laplacian (φn n) y) atTop
      (𝓝 (Laplacian.laplacian φ y)) := by
    simpa only [hlap] using
      ContDiffBump.convolution_tendsto_right_of_continuous hr hLc y
  have hnorm {f : V → ℝ} {C : ℝ} (hf : Continuous f) (hC : ∀ y, ‖f y‖ ≤ C)
      (n : ℕ) (y : V) :
      ‖((β n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) y‖ ≤ C := by
    have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
    simpa only [dist_zero_right] using dist_convolution_le (x₀ := y) (z₀ := (0 : ℝ)) hC0
      (β n).support_normed_eq.subset (β n).nonneg_normed (β n).integral_normed
      hf.aestronglyMeasurable (fun z _ => by simpa only [dist_zero_right] using hC z)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := hLcs.exists_bound_of_continuous hLc
  let S : Set V := Metric.closedBall 0 1 + tsupport φ
  have hS : IsCompact S := (isCompact_closedBall (0 : V) 1).add hc
  have hSφ : Function.support φ ⊆ S := by
    intro x hx
    exact Set.mem_add.mpr ⟨0, by simp, x, subset_tsupport φ hx, zero_add x⟩
  have hSL : Function.support (Laplacian.laplacian φ) ⊆ S := by
    intro x hx
    exact Set.mem_add.mpr ⟨0, by simp, x, tsupport_laplacian_subset φ
      (subset_tsupport _ hx), zero_add x⟩
  have hSn {f : V → ℝ} (hf : Function.support f ⊆ tsupport φ) (n : ℕ) :
      Function.support ((β n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) ⊆ S := by
    apply (support_convolution_subset _).trans
    apply add_subset_add _ hf
    rw [(β n).support_normed_eq]
    apply Metric.ball_subset_closedBall.trans
    apply Metric.closedBall_subset_closedBall
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hSφn (n : ℕ) : Function.support (φn n) ⊆ S := hSn (subset_tsupport φ) n
  have hSLn (n : ℕ) : Function.support (Laplacian.laplacian (φn n)) ⊆ S := by
    rw [hlap n]
    exact hSn ((subset_tsupport _).trans (tsupport_laplacian_subset φ)) n
  have huint : Integrable u (volume.restrict S) := hu.integrableOn_isCompact hS
  have hgint : Integrable g (volume.restrict S) := hg.integrableOn_isCompact hS
  have hrestrict {a : V → ℝ} {b : V → F} (ha : Function.support a ⊆ S) :
      (∫ y in S, a y • b y) = ∫ y, a y • b y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [show a y = 0 from not_not.mp (fun h => hy (ha h)), zero_smul]
  have hleft : Tendsto (fun n => ∫ y in S, Laplacian.laplacian (φn n) y • u y) atTop
      (𝓝 (∫ y in S, Laplacian.laplacian φ y • u y)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => L * ‖u y‖)
      (fun n => ?_) (huint.norm.const_mul L) (fun n => ?_)
      (Eventually.of_forall fun y => (hLlim y).smul tendsto_const_nhds)
    · have hcont : Continuous (Laplacian.laplacian (φn n)) :=
        continuous_iff_continuousAt.mpr fun y =>
          ((hφnc n).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) :
            ContDiff ℝ 2 (φn n)).contDiffAt.continuousAt_laplacian
      exact (hcont.aestronglyMeasurable.restrict).smul huint.aestronglyMeasurable
    · filter_upwards with y
      rw [norm_smul, hlap n]
      exact mul_le_mul_of_nonneg_right (hnorm hLc hL n y) (norm_nonneg _)
  have hright : Tendsto (fun n => ∫ y in S, φn n y • g y) atTop
      (𝓝 (∫ y in S, φ y • g y)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => M * ‖g y‖)
      (fun n => ((hφnc n).continuous.aestronglyMeasurable.restrict).smul hgint.aestronglyMeasurable)
      (hgint.norm.const_mul M) (fun n => ?_)
      (Eventually.of_forall fun y => (hφlim y).smul tendsto_const_nhds)
    filter_upwards with y
    change ‖φn n y • g y‖ ≤ M * ‖g y‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hnorm hφ.continuous hM n y) (norm_nonneg _)
  rw [← hrestrict hSL, ← hrestrict hSφ]
  exact tendsto_nhds_unique hleft (hright.congr fun n => by
    rw [hrestrict (hSφn n), hrestrict (hSLn n)]
    exact (hw (φn n) (hφnc n) (hφncs n)).symm)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/LaplacianTests.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/Cutoff.lean ======
section


noncomputable section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {X 𝕜 E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedRing 𝕜] [NormedAddCommGroup E]
  [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]

theorem MemLp.continuous_smul_of_tsupport_subset
    {Ω : Set X} {μ : Measure X} {u : X → E} {η : X → 𝕜} {p : ℝ≥0∞}
    (hu : MemLp u p (μ.restrict Ω)) (hΩ : MeasurableSet Ω)
    (hη : Continuous η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) :
    MemLp (fun x => η x • u x) p μ := by
  have hm : MemLp (fun x => η x • u x) p (μ.restrict Ω) :=
    ((hη.memLp_top_of_hasCompactSupport hηc μ).restrict Ω).smul hu
  have hi := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hm
  have heq : Ω.indicator (fun x => η x • u x) = fun x => η x • u x := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun h => hx (hηs h)), zero_smul]
  rwa [heq] at hi

end MeasureTheory
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/Cutoff.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Laplacian/Calculus.lean ======
section


noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem integral_laplacian_mul_cutoff_eq_of_hasWeakDiv
    {Ω : Set E} (hΩ : IsOpen Ω) {u f η : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hf : MemLp f 2 (volume.restrict Ω))
    (hdiv : DeGiorgi.HasWeakDiv f hu.weakGrad Ω)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, Laplacian.laplacian φ x * (η x * u x)) =
      ∫ x, φ x * (η x * f x + 2 * (∑ j,
        fderiv ℝ η x (EuclideanSpace.single j 1) * hu.weakGrad x j) +
          Laplacian.laplacian η x * u x) := by
  let D (j : Fin d) (x : E) := fderiv ℝ η x (EuclideanSpace.single j 1)
  let DD (j : Fin d) (x : E) := fderiv ℝ (D j) x (EuclideanSpace.single j 1)
  have hD (j : Fin d) : ContDiff ℝ ∞ (D j) :=
    (hη.fderiv_right (by simp)).clm_apply contDiff_const
  have hDc (j : Fin d) : HasCompactSupport (D j) := hηc.fderiv_apply ℝ _
  have hDs (j : Fin d) : tsupport (D j) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans hηs
  have hDD (j : Fin d) : Continuous (DD j) :=
    ((hD j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDDc (j : Fin d) : HasCompactSupport (DD j) := (hDc j).fderiv_apply ℝ _
  have hDDs (j : Fin d) : tsupport (DD j) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans (hDs j)
  have hmul {a b : E → ℝ} (hb : MemLp b 2 (volume.restrict Ω))
      (ha : Continuous a) (hac : HasCompactSupport a) (has : tsupport a ⊆ Ω) :
      MemLp (fun x => a x * b x) 2 (volume.restrict univ) := by
    simpa only [Measure.restrict_univ, smul_eq_mul] using
      hb.continuous_smul_of_tsupport_subset hΩ.measurableSet ha hac has
  let P (x : E) : E := η x • hu.weakGrad x
  let Q (x : E) : E := WithLp.toLp 2 fun j => D j x * u x
  let A (x : E) := η x * f x + ∑ j, D j x * hu.weakGrad x j
  let B (x : E) := ∑ j, (D j x * hu.weakGrad x j + DD j x * u x)
  let H (x : E) : E := WithLp.toLp 2 fun j => D j x * hu.weakGrad x j + DD j x * u x
  have hP (j : Fin d) : MemLp (fun x => P x j) 2 (volume.restrict univ) :=
    hmul (hu.weakGrad_component_memLp j) hη.continuous hηc hηs
  have hQ (j : Fin d) : MemLp (fun x => Q x j) 2 (volume.restrict univ) :=
    hmul hu.memLp (hD j).continuous (hDc j) (hDs j)
  have hH (j : Fin d) : MemLp (fun x => H x j) 2 (volume.restrict univ) :=
    (hmul (hu.weakGrad_component_memLp j) (hD j).continuous (hDc j) (hDs j)).add
      (hmul hu.memLp (hDD j) (hDDc j) (hDDs j))
  have hA : MemLp A 2 (volume.restrict univ) :=
    (hmul hf hη.continuous hηc hηs).add
      (memLp_finsetSum _ fun j _ =>
        hmul (hu.weakGrad_component_memLp j) (hD j).continuous (hDc j) (hDs j))
  have hB : MemLp B 2 (volume.restrict univ) := memLp_finsetSum _ fun j _ => hH j
  have hdivP : DeGiorgi.HasWeakDiv A P univ :=
    hdiv.mul_cutoff_univ (fun j => (hu.weakGrad_component_memLp j).locallyIntegrable (by norm_num))
      (hf.locallyIntegrable (by norm_num)) hη hηc hηs
  have hparts (j : Fin d) : DeGiorgi.HasWeakPartialDeriv j (fun x => H x j) (fun x => Q x j) univ :=
    hasWeakPartialDeriv_mul_cutoff_univ hΩ hu.memLp (hu.weakGrad_component_memLp j) j
      (hu.isWeakGrad j) (hD j) (hDc j) (hDs j)
  have hdivQ : DeGiorgi.HasWeakDiv B Q univ :=
    DeGiorgi.hasWeakDiv_of_hasWeakPartialDeriv (H := H)
      (fun j => (hQ j).locallyIntegrable (by norm_num))
      (fun j => (hH j).locallyIntegrable (by norm_num)) hparts
  have hdivPQ := hdivP.add hdivQ
    (fun j => (hP j).locallyIntegrable (by norm_num))
    (fun j => (hQ j).locallyIntegrable (by norm_num))
    (hA.locallyIntegrable (by norm_num)) (hB.locallyIntegrable (by norm_num))
  have hgrad : DeGiorgi.HasWeakGrad (P + Q) (fun x => η x * u x) univ := by
    intro j
    exact hasWeakPartialDeriv_mul_cutoff_univ hΩ hu.memLp (hu.weakGrad_component_memLp j) j
      (hu.isWeakGrad j) hη hηc hηs
  have hmain := integral_mul_laplacian_eq_of_hasWeakDiv
    ((hmul hu.memLp hη.continuous hηc hηs).locallyIntegrable (by norm_num))
    (fun j => ((hP j).add (hQ j)).locallyIntegrable (by norm_num)) hgrad hdivPQ
    (show DeGiorgi.IsSmoothTestOn univ φ from ⟨hφ, hφc, subset_univ _⟩)
  simp only [Measure.restrict_univ] at hmain
  have hrhs (x : E) : (A + B) x = η x * f x + 2 * (∑ j, D j x * hu.weakGrad x j) +
      Laplacian.laplacian η x * u x := by
    rw [laplacian_eq_sum_euclidean_fderiv (hη.contDiffAt.of_le (by norm_cast)), Finset.sum_mul]
    simp only [Pi.add_apply, A, B, Finset.sum_add_distrib, DD, D]
    ring
  calc
    _ = ∫ x, (η x * u x) * Laplacian.laplacian φ x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    _ = ∫ x, (A + B) x * φ x := hmain
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
      change (A + B) x * φ x = _
      rw [hrhs x]
      ring)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem hasWeakDiv_partial_of_contDiffOn
    {Ω : Set V} (hΩ : IsOpen Ω) {u f : V → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hdiv : DeGiorgi.HasWeakDiv f (DeGiorgi.smoothGradField u) Ω) (l : Fin d) :
    DeGiorgi.HasWeakDiv (fun x => fderiv ℝ f x (EuclideanSpace.single l 1))
      (DeGiorgi.smoothGradField (fun x => fderiv ℝ u x (EuclideanSpace.single l 1))) Ω := by
  let D (j : Fin d) (x : V) := fderiv ℝ u x (EuclideanSpace.single j 1)
  have hD (j : Fin d) : ContDiffOn ℝ 1 (D j) Ω :=
    (hu.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).clm_apply contDiffOn_const
  let G (x : V) : V := WithLp.toLp 2 fun j => fderiv ℝ (D j) x (EuclideanSpace.single l 1)
  have hparts (j : Fin d) : DeGiorgi.HasWeakPartialDeriv l (fun x => G x j)
      (fun x => DeGiorgi.smoothGradField u x j) Ω :=
    hasWeakPartialDeriv_of_contDiffOn hΩ (hD j) l
  have hF (j : Fin d) : LocallyIntegrableOn (fun x => DeGiorgi.smoothGradField u x j) Ω volume :=
    (hD j).continuousOn.locallyIntegrableOn hΩ.measurableSet
  have hG (j : Fin d) : LocallyIntegrableOn (fun x => G x j) Ω volume := by
    have hc := ((hD j).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.single l 1))
    exact hc.locallyIntegrableOn hΩ.measurableSet
  have hh := hdiv.comm_of_locallyIntegrableOn (hasWeakPartialDeriv_of_contDiffOn hΩ hf l)
    hparts hF hG
  apply hh.congr_ae EventuallyEq.rfl
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  ext j
  change fderiv ℝ (D j) x (EuclideanSpace.single l 1) =
    fderiv ℝ (D l) x (EuclideanSpace.single j 1)
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  simp only [D, fderiv_clm_apply hdu (differentiableAt_const _), fderiv_const_apply,
    add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hu.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField])
    (EuclideanSpace.single l 1) (EuclideanSpace.single j 1)

theorem hasWeakDiv_iteratedFDeriv_apply_of_contDiffOn
    {Ω : Set V} (hΩ : IsOpen Ω) {u f : V → ℝ} {N : ℕ}
    (hu : ContDiffOn ℝ (N + 1 : ℕ) u Ω) (hf : ContDiffOn ℝ N f Ω)
    (hdiv : DeGiorgi.HasWeakDiv f (DeGiorgi.smoothGradField u) Ω)
    (v : Fin N → Fin d) :
    DeGiorgi.HasWeakDiv (fun x => iteratedFDeriv ℝ N f x
      (fun i => EuclideanSpace.single (v i) 1))
      (DeGiorgi.smoothGradField (fun x => iteratedFDeriv ℝ N u x
        (fun i => EuclideanSpace.single (v i) 1))) Ω := by
  induction N generalizing u f with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hdiv
  | succ N ih =>
      let Du (x : V) := fderiv ℝ u x (EuclideanSpace.single (v 0) 1)
      let Df (x : V) := fderiv ℝ f x (EuclideanSpace.single (v 0) 1)
      have hu2 : ContDiffOn ℝ 2 u Ω := hu.of_le (by exact_mod_cast (by omega : 2 ≤ N + 1 + 1))
      have hf1 : ContDiffOn ℝ 1 f Ω := hf.of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))
      have hDu : ContDiffOn ℝ (N + 1 : ℕ) Du Ω :=
        (hu.fderiv_of_isOpen (m := (N + 1 : ℕ)) hΩ (by norm_cast)).clm_apply contDiffOn_const
      have hDf : ContDiffOn ℝ N Df Ω :=
        (hf.fderiv_of_isOpen (m := (N : ℕ)) hΩ (by norm_cast)).clm_apply contDiffOn_const
      have hdivD : DeGiorgi.HasWeakDiv Df (DeGiorgi.smoothGradField Du) Ω :=
        hasWeakDiv_partial_of_contDiffOn hΩ hu2 hf1 hdiv (v 0)
      have hInd := ih hDu hDf hdivD (Fin.tail v)
      have hequ : EqOn (fun x => iteratedFDeriv ℝ N Du x
          (fun i => EuclideanSpace.single (Fin.tail v i) 1))
          (fun x => iteratedFDeriv ℝ (N + 1) u x
            (fun i => EuclideanSpace.single (v i) 1)) Ω := by
        intro x hx
        have huc : ContDiffAt ℝ (N + 1) u x :=
          (hu.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_cast; omega)
        dsimp only [Du]
        rw [← huc.fderiv_iteratedFDeriv_apply (EuclideanSpace.single (v 0) 1)]
        exact (iteratedFDeriv_succ_apply_left (fun i => EuclideanSpace.single (v i) 1)).symm
      have heqf : EqOn (fun x => iteratedFDeriv ℝ N Df x
          (fun i => EuclideanSpace.single (Fin.tail v i) 1))
          (fun x => iteratedFDeriv ℝ (N + 1) f x
            (fun i => EuclideanSpace.single (v i) 1)) Ω := by
        intro x hx
        dsimp only [Df]
        rw [← (hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_iteratedFDeriv_apply
          (EuclideanSpace.single (v 0) 1)]
        exact (iteratedFDeriv_succ_apply_left (fun i => EuclideanSpace.single (v i) 1)).symm
      apply hInd.congr_ae
      · exact (ae_restrict_mem hΩ.measurableSet).mono fun x hx => heqf hx
      · filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        have hgerm : (fun x => iteratedFDeriv ℝ N Du x
            (fun i => EuclideanSpace.single (Fin.tail v i) 1)) =ᶠ[𝓝 x]
            (fun x => iteratedFDeriv ℝ (N + 1) u x
              (fun i => EuclideanSpace.single (v i) 1)) := by
          filter_upwards [hΩ.mem_nhds hx] with y hy
          exact hequ hy
        ext j
        exact congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hgerm.fderiv_eq

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Laplacian/Calculus.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/WeakLaplacian/HolderRegularity.lean ======
section


noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian_on_concentric_balls
    {Ω : Set V} (hΩ : IsOpen Ω) {u f : V → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hdiv : DeGiorgi.HasWeakDiv f hu.weakGrad Ω)
    {G : V → V} (hG : G =ᵐ[volume.restrict Ω] hu.weakGrad)
    {c : V} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hball : closedBall c R ⊆ Ω)
    {α Ku Kf : ℝ≥0} {KG : Fin d → ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (huH : HolderOnWith Ku α u (closedBall c R))
    (hfH : HolderOnWith Kf α f (closedBall c R))
    (hGH : ∀ j, HolderOnWith (KG j) α (fun x => G x j) (closedBall c R)) :
    ∃ C : ℝ≥0, ContDiffOn ℝ 2 u (ball c r) ∧
      HolderOnWith C α (iteratedFDeriv ℝ 2 u) (ball c r) := by
  let β : ContDiffBump c := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hβs : tsupport β ⊆ ball c R := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (by dsimp only [β]; linarith)
  have hβΩ : tsupport β ⊆ Ω := hβs.trans (ball_subset_closedBall.trans hball)
  have hβ : ContDiff ℝ ∞ (β : V → ℝ) := β.contDiff
  let D (j : Fin d) (x : V) := fderiv ℝ β x (EuclideanSpace.single j 1)
  have hD (j : Fin d) : ContDiff ℝ ∞ (D j) :=
    (hβ.fderiv_right (by simp)).clm_apply contDiff_const
  have hDc (j : Fin d) : HasCompactSupport (D j) := β.hasCompactSupport.fderiv_apply ℝ _
  have hDs (j : Fin d) : tsupport (D j) ⊆ tsupport β := tsupport_fderiv_apply_subset ℝ _
  have hL : ContDiff ℝ ∞ (Laplacian.laplacian (β : V → ℝ)) := by
    have heq : Laplacian.laplacian (β : V → ℝ) = fun x => ∑ j : Fin d,
        fderiv ℝ (D j) x (EuclideanSpace.single j 1) := by
      funext x
      exact laplacian_eq_sum_euclidean_fderiv β.contDiff.contDiffAt
    rw [heq]
    exact ContDiff.sum fun j _ => ((hD j).fderiv_right (by simp)).clm_apply contDiff_const
  have hLc : HasCompactSupport (Laplacian.laplacian (β : V → ℝ)) :=
    β.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset _)
  have hLs : tsupport (Laplacian.laplacian (β : V → ℝ)) ⊆ tsupport β := tsupport_laplacian_subset _
  obtain ⟨Bf, Cf, hBf, hCf⟩ := exists_holderWith_smul_cutoff_of_holderOnWith
    (isCompact_closedBall c R) hα hα1.le hfH β.contDiff β.hasCompactSupport
    (hβs.trans ball_subset_closedBall)
  obtain ⟨Bu, Cu, hBu, hCu⟩ := exists_holderWith_smul_cutoff_of_holderOnWith
    (isCompact_closedBall c R) hα hα1.le huH
    (hL.of_le (by norm_cast)) hLc (hLs.trans (hβs.trans ball_subset_closedBall))
  choose BG CG hBG hCG using fun j => exists_holderWith_smul_cutoff_of_holderOnWith
    (isCompact_closedBall c R) hα hα1.le (hGH j)
    ((hD j).of_le (by norm_cast)) (hDc j) ((hDs j).trans (hβs.trans ball_subset_closedBall))
  let q : V → ℝ := fun x => β x * f x + 2 * (∑ j, D j x * G x j) +
    Laplacian.laplacian (β : V → ℝ) x * u x
  let B : ℝ≥0 := Bf + 2 * ∑ j, BG j + Bu
  have hqH : HolderWith (Cf + (∑ j, CG j) * ‖(2 : ℝ)‖₊ + Cu) α q := by
    have hh := (hCf.add ((holderWith_finset_sum Finset.univ fun j _ => hCG j).smul (2 : ℝ))).add hCu
    exact holderWith_congr hh (fun x => by rfl)
  have hqB (x : V) : ‖q x‖ ≤ B := by
    have hsum : ‖∑ j, D j x * G x j‖ ≤ ∑ j, (BG j : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hBG j x)
    dsimp only [q, B]
    push_cast
    apply (norm_add_le _ _).trans
    apply add_le_add _ (hBu x)
    apply (norm_add_le _ _).trans
    apply add_le_add (hBf x)
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hzero (x : V) (hx : x ∉ tsupport β) : β x = 0 ∧
      Laplacian.laplacian (β : V → ℝ) x = 0 ∧ ∀ j, D j x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport (fun ht => hx (hLs ht)),
      fun j => image_eq_zero_of_notMem_tsupport (fun ht => hx (hDs j ht))⟩
  let u₁ : V → ℝ := fun x => β x * u x
  have hu₁ : Continuous u₁ := by
    have hh := β.continuous.continuousOn.mul
      ((huH.continuousOn hα).mono ball_subset_closedBall)
    exact hh.continuous_of_tsupport_subset isOpen_ball (tsupport_mul_subset_left.trans hβs)
  have hu₁c : HasCompactSupport u₁ := β.hasCompactSupport.mul_right
  have hw (φ : V → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      (∫ x, Laplacian.laplacian φ x • u₁ x) = ∫ x, φ x • q x := by
    have hh := integral_laplacian_mul_cutoff_eq_of_hasWeakDiv hΩ hu hf hdiv
      β.contDiff β.hasCompactSupport hβΩ hφ hφc
    simp only [smul_eq_mul, u₁]
    apply hh.trans
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hG] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [q, D, hx hxΩ]
    · have hn : x ∉ tsupport β := fun ht => hxΩ (hβΩ ht)
      rcases hzero x hn with ⟨h1, h2, h3⟩
      simp only [q, h1, h2, h3, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, D]
  have hw2 (φ : V → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
      (∫ x, Laplacian.laplacian φ x • u₁ x) = ∫ x, φ x • q x :=
    integral_laplacian_smul_eq_of_smooth_test hu₁.locallyIntegrable
      (hqH.continuous hα).locallyIntegrable hw hφ hφc
  obtain ⟨C, hu₂, hHess⟩ :=
    DifferentialGeometry.Analysis.exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian
      hu₁ hu₁c hqB hw2 hα hα1 hqH
  have heq (x : V) (hx : x ∈ ball c r) : u₁ =ᶠ[𝓝 x] u := by
    filter_upwards [β.eventuallyEq_one_of_mem_ball hx] with y hy
    simp only [u₁, hy, Pi.one_apply, one_mul]
  refine ⟨C, hu₂.contDiffOn.congr (fun x hx => (heq x hx).self_of_nhds.symm), ?_⟩
  intro x hx y hy
  rw [← ((heq x hx).iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds,
    ← ((heq y hy).iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds]
  exact hHess x y

theorem exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian_on_ball
    {Ω : Set V} (hΩ : IsOpen Ω) {u f : V → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hdiv : DeGiorgi.HasWeakDiv f hu.weakGrad Ω)
    {G : V → V} (hG : G =ᵐ[volume.restrict Ω] hu.weakGrad)
    {c : V} {R : ℝ} (hR : 0 < R) (hball : closedBall c R ⊆ Ω)
    {α Ku Kf : ℝ≥0} {KG : Fin d → ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (huH : HolderOnWith Ku α u (closedBall c R))
    (hfH : HolderOnWith Kf α f (closedBall c R))
    (hGH : ∀ j, HolderOnWith (KG j) α (fun x => G x j) (closedBall c R)) :
    ∃ C : ℝ≥0, ContDiffOn ℝ 2 u (ball c (R / 2)) ∧
      HolderOnWith C α (iteratedFDeriv ℝ 2 u) (ball c (R / 2)) := by
  exact exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian_on_concentric_balls
      hΩ hu hf hdiv hG (half_pos hR) (half_lt_self hR) hball hα hα1 huH hfH hGH

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem contDiffOn_iteratedFDeriv_apply
    {Ω : Set V} (hΩ : IsOpen Ω) {u : V → ℝ} {n m : ℕ}
    (hu : ContDiffOn ℝ (n + m : ℕ) u Ω) (v : Fin n → V) :
    ContDiffOn ℝ m (fun x => iteratedFDeriv ℝ n u x v) Ω := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V) ℝ v
  intro x hx
  exact (L.contDiff.contDiffAt.comp x
    ((hu.contDiffAt (hΩ.mem_nhds hx)).iteratedFDeriv_right (by norm_cast; omega))).contDiffWithinAt

theorem exists_holder_iteratedFDeriv_add_two_of_weak_laplacian
    {Ω : Set V} (hΩ : IsOpen Ω) {u f : V → ℝ} {n : ℕ}
    (hu : ContDiffOn ℝ (n + 1 : ℕ) u Ω) (hf : ContDiffOn ℝ n f Ω)
    (hdiv : DeGiorgi.HasWeakDiv f (DeGiorgi.smoothGradField u) Ω)
    {c : V} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hball : closedBall c R ⊆ Ω)
    {α Ku Kf : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (huH : HolderOnWith Ku α (iteratedFDeriv ℝ (n + 1) u) (closedBall c R))
    (hfH : HolderOnWith Kf α (iteratedFDeriv ℝ n f) (closedBall c R)) :
    ∃ C : ℝ≥0, ContDiffOn ℝ (n + 2 : ℕ) u (ball c r) ∧
      HolderOnWith C α (iteratedFDeriv ℝ (n + 2) u) (ball c r) := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp only [s]; linarith
  have hsR : s < R := by dsimp only [s]; linarith
  have hsmall : closedBall c s ⊆ ball c R := closedBall_subset_ball hsR
  have hsmallR : closedBall c s ⊆ closedBall c R := hsmall.trans ball_subset_closedBall
  have hBΩ : ball c R ⊆ Ω := ball_subset_closedBall.trans hball
  have hresult (v : Fin n → Fin d) : ∃ K : ℝ≥0,
      ContDiffOn ℝ 2 (fun x => iteratedFDeriv ℝ n u x
        (fun i => EuclideanSpace.single (v i) 1)) (ball c r) ∧
      HolderOnWith K α (iteratedFDeriv ℝ 2 (fun x => iteratedFDeriv ℝ n u x
        (fun i => EuclideanSpace.single (v i) 1))) (ball c r) := by
    let w (x : V) := iteratedFDeriv ℝ n u x (fun i => EuclideanSpace.single (v i) 1)
    let g (x : V) := iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.single (v i) 1)
    have hw1 : ContDiffOn ℝ 1 w Ω := contDiffOn_iteratedFDeriv_apply hΩ hu _
    have hg0 : ContDiffOn ℝ 0 g Ω :=
      contDiffOn_iteratedFDeriv_apply hΩ (by simpa only [Nat.add_zero] using hf) _
    obtain ⟨hw, hDw⟩ := exists_memW1pWitness_of_contDiffOn_closedBall hΩ hw1 hball 2
    let G := DeGiorgi.smoothGradField w
    have hGeq : G = (hw.weakGrad) := by
      funext x
      ext j
      exact (hDw x j).symm
    let : IsFiniteMeasure (volume.restrict (ball c R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hgLp : MemLp g 2 (volume.restrict (ball c R)) := by
      have hc := hg0.continuousOn.mono hball
      obtain ⟨B, hB⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hc
      apply MemLp.of_bound ((hc.mono ball_subset_closedBall).aestronglyMeasurable
        isOpen_ball.measurableSet) B
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      exact hB x (ball_subset_closedBall hx)
    have hdivw : DeGiorgi.HasWeakDiv g hw.weakGrad (ball c R) := by
      have hh := (hasWeakDiv_iteratedFDeriv_apply_of_contDiffOn hΩ hu hf hdiv v).restrict hBΩ
      exact hh.congr_ae EventuallyEq.rfl (Eventually.of_forall fun x => congrFun hGeq x)
    obtain ⟨Kw, hKw⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
      (isCompact_closedBall c s) (convex_closedBall _ _) (hw1.mono (hsmallR.trans hball)) hα1.le
    obtain ⟨Kg, hKg⟩ := exists_holderOnWith_clm_comp (hfH.mono hsmallR)
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V) ℝ
        (fun i => EuclideanSpace.single (v i) 1))
    have hGholder (j : Fin d) : ∃ K : ℝ≥0,
        HolderOnWith K α (fun x => G x j) (closedBall c s) := by
      let t : Fin (n + 1) → V := Fin.cons (EuclideanSpace.single j 1)
        (fun i => EuclideanSpace.single (v i) 1)
      obtain ⟨K, hK⟩ := exists_holderOnWith_clm_comp (huH.mono hsmallR)
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => V) ℝ t)
      have heq (x : V) (hx : x ∈ closedBall c s) : G x j = iteratedFDeriv ℝ (n + 1) u x t := by
        have hxΩ := hball (hsmallR hx)
        have hd := (hu.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt_iteratedFDeriv
          (m := n) (by norm_cast; omega)
        change fderiv ℝ w x (EuclideanSpace.single j 1) = _
        exact (hd.iteratedFDeriv_succ_apply_left' (m := t)).symm
      refine ⟨K, ?_⟩
      intro x hx y hy
      change edist (G x j) (G y j) ≤ _
      rw [heq x hx, heq y hy]
      exact hK x hx y hy
    choose KG hKG using hGholder
    exact exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian_on_concentric_balls
      isOpen_ball hw hgLp hdivw (Eventually.of_forall fun x => congrFun hGeq x)
      hr hrs hsmall hα hα1 (HolderWith.restrict_iff.mp hKw) hKg hKG
  choose K hK hKH using hresult
  have hJ : ContDiffOn ℝ 2 (iteratedFDeriv ℝ n u) (ball c r) := by
    apply contDiffOn_continuousMultilinearMap_of_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    intro v
    simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hK v
  have hu2 : ContDiffOn ℝ (n + 2 : ℕ) u (ball c r) :=
    contDiffOn_add_two_of_contDiffOn_iteratedFDeriv isOpen_ball
      ((hu.of_le (by norm_cast; omega)).mono ((ball_subset_ball hrR.le).trans hBΩ)) hJ
  obtain ⟨C, hC⟩ := exists_holderOnWith_iteratedFDeriv_add_two_of_basis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis isOpen_ball hu2 (by
      intro v
      refine ⟨K v, ?_⟩
      simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hKH v)
  exact ⟨C, hu2, hC⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/WeakLaplacian/HolderRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/SemilinearRegularity.lean ======
section


noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Schauder

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem contDiffOn_of_semilinear_weak_laplacian
    {u : V → F} {c : V} {R : ℝ}
    (hu : ContDiffOn ℝ 2 u (ball c R)) {K α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith K α (iteratedFDeriv ℝ 2 u) (ball c R))
    {U : Set (V × F × (V →L[ℝ] F))} (hU : IsOpen U)
    (huU : MapsTo (fun x => (x, u x, fderiv ℝ u x)) (ball c R) U)
    {A : (V × F × (V →L[ℝ] F)) → F} (hA : ContDiffOn ℝ ∞ A U)
    (hdiv : ∀ i, DeGiorgi.HasWeakDiv (fun x => A (x, u x, fderiv ℝ u x) i)
      (DeGiorgi.smoothGradField (fun x => u x i)) (ball c R)) :
    ContDiffOn ℝ ∞ u (ball c R) := by
  let f (x : V) := A (x, u x, fderiv ℝ u x)
  have hreg (n : ℕ) : ∀ r : ℝ, 0 < r → r < R →
      ContDiffOn ℝ (n + 2 : ℕ) u (ball c r) ∧
        ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ (n + 2) u) (ball c r) := by
    intro r hr hrR
    induction n generalizing r with
    | zero =>
        exact ⟨hu.mono (ball_subset_ball hrR.le), K, hH.mono (ball_subset_ball hrR.le)⟩
    | succ n ih =>
        let s := (r + R) / 2
        have hrs : r < s := by dsimp only [s]; linarith
        have hsR : s < R := by dsimp only [s]; linarith
        have hs : 0 < s := hr.trans hrs
        obtain ⟨huS, Cu, hCu⟩ := ih s hs hsR
        let t := (r + s) / 2
        have hrt : r < t := by dsimp only [t]; linarith
        have hts : t < s := by dsimp only [t]; linarith
        have ht : 0 < t := hr.trans hrt
        have hclosed : closedBall c t ⊆ ball c s := closedBall_subset_ball hts
        have hsmall : ball c s ⊆ ball c R := ball_subset_ball hsR.le
        have huN : ContDiffOn ℝ ((n + 1 : ℕ) + 1) u (ball c s) := by
          convert huS using 1
          congr 1
        have hAfinite : ContDiffOn ℝ ((n + 1 : ℕ) + 1) A U :=
          hA.of_le (by exact_mod_cast (le_top : ((n + 1 + 1 : ℕ) : ℕ∞) ≤ ⊤))
        have hfN : ContDiffOn ℝ (n + 1 : ℕ) f (ball c s) := by
          apply (hAfinite.of_le (by simp)).comp _ (fun x hx => huU (hsmall hx))
          exact contDiffOn_id.prodMk ((huN.of_le (by simp)).prodMk
            (huN.fderiv_of_isOpen (m := (n + 1 : ℕ)) isOpen_ball le_rfl))
        have hCu' : HolderOnWith Cu α (iteratedFDeriv ℝ ((n + 1) + 1) u) (closedBall c t) := by
          exact hCu.mono hclosed
        obtain ⟨Cf, hCf⟩ := exists_holderOnWith_iteratedFDeriv_firstJet_comp_on_closedBall
          isOpen_ball huN ht hclosed hα hα1.le hCu' hU
          (fun x hx => huU (hsmall (hclosed hx))) hAfinite
        have hcomponent (i : ι) : ∃ C : ℝ≥0,
            ContDiffOn ℝ (n + 1 + 2 : ℕ) (fun x => u x i) (ball c r) ∧
            HolderOnWith C α (iteratedFDeriv ℝ (n + 1 + 2) (fun x => u x i)) (ball c r) := by
          let L : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
          have hui : ContDiffOn ℝ ((n + 1) + 1 : ℕ) (fun x => u x i) (ball c s) :=
            L.contDiff.comp_contDiffOn huN
          have hfi : ContDiffOn ℝ (n + 1 : ℕ) (fun x => f x i) (ball c s) :=
            L.contDiff.comp_contDiffOn hfN
          obtain ⟨Kui, hKui⟩ := exists_holderOnWith_iteratedFDeriv_clm_comp isOpen_ball
            hclosed huN hCu' L
          obtain ⟨Kfi, hKfi⟩ := exists_holderOnWith_iteratedFDeriv_clm_comp isOpen_ball
            hclosed hfN hCf L
          exact exists_holder_iteratedFDeriv_add_two_of_weak_laplacian isOpen_ball hui hfi
            ((hdiv i).restrict hsmall) hr hrt hclosed hα hα1 hKui hKfi
        choose C hC hHC using hcomponent
        have huNew : ContDiffOn ℝ (n + 1 + 2 : ℕ) u (ball c r) := contDiffOn_piLp' 2 hC
        exact ⟨huNew, exists_holderOnWith_iteratedFDeriv_of_components isOpen_ball huNew
          (fun i => ⟨C i, hHC i⟩)⟩
  rw [contDiffOn_infty]
  intro n x hx
  have hxR : dist x c < R := mem_ball.mp hx
  let r := (dist x c + R) / 2
  have hr : 0 < r := by dsimp only [r]; linarith [dist_nonneg (x := x) (y := c)]
  have hrR : r < R := by dsimp only [r]; linarith
  have hxr : x ∈ ball c r := mem_ball.mpr (by dsimp only [r]; linarith)
  exact (((hreg n r hr hrR).1.of_le (by exact_mod_cast (by omega : n ≤ n + 2))).contDiffAt
    (isOpen_ball.mem_nhds hxr)).contDiffWithinAt

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/SemilinearRegularity.lean ======
