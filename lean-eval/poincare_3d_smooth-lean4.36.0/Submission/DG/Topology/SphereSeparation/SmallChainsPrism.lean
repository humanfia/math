-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/LocallyNilpotentHomotopy.lean, DifferentialGeometry/Topology/SphereSeparation/SubdivisionSmallness.lean, DifferentialGeometry/Topology/SphereSeparation/SubdivisionPrism.lean, DifferentialGeometry/Topology/SphereSeparation/SmallChainsPrism.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Topology.SphereSeparation.SubdivisionOperator
import Submission.DG.Topology.SphereSeparation.SpecializedDuality
import Mathlib.Analysis.Convex.Contractible

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/LocallyNilpotentHomotopy.lean ======
section


set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits

namespace DifferentialGeometry.Topology.SphereSeparation

variable {R : Type*} [CommRing R]

def ModuleEndomorphism.IsLocallyNilpotent {M : ModuleCat R} (f : M ⟶ M) : Prop :=
  ∀ x : M, ∃ k : ℕ, (f^[k]) x = 0

namespace ModuleEndomorphism

theorem IsLocallyNilpotent.congr {M : ModuleCat R} {f g : M ⟶ M}
    (hf : IsLocallyNilpotent f) (hfg : f = g) : IsLocallyNilpotent g := by
  subst hfg
  exact hf

theorem iterate_zero {M : ModuleCat R} (f : M ⟶ M) (k : ℕ) :
    (f^[k]) (0 : M) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem iterate_add {M : ModuleCat R} (f : M ⟶ M) (k : ℕ) (x y : M) :
    (f^[k]) (x + y) = (f^[k]) x + (f^[k]) y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, map_add, ih,
        Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem iterate_smul {M : ModuleCat R} (f : M ⟶ M) (k : ℕ) (r : R) (x : M) :
    (f^[k]) (r • x) = r • (f^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, map_smul, ih,
        Function.iterate_succ_apply]

def locallyNilpotentSubmodule {M : ModuleCat R} (f : M ⟶ M) :
    Submodule R M where
  carrier := {x | ∃ k : ℕ, (f^[k]) x = 0}
  zero_mem' := ⟨0, rfl⟩
  add_mem' {x y} hx hy := by
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨k + l, ?_⟩
    rw [iterate_add]
    have hx' : (f^[k + l]) x = 0 := by
      rw [Nat.add_comm, Function.iterate_add_apply, hk,
        iterate_zero]
    have hy' : (f^[k + l]) y = 0 := by
      rw [Function.iterate_add_apply, hl, iterate_zero]
    rw [hx', hy', add_zero]
  smul_mem' r x hx := by
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, ?_⟩
    rw [iterate_smul, hk, smul_zero]

@[simp]
theorem mem_locallyNilpotentSubmodule_iff {M : ModuleCat R} (f : M ⟶ M)
    (x : M) :
    x ∈ locallyNilpotentSubmodule f ↔ ∃ k : ℕ, (f^[k]) x = 0 :=
  Iff.rfl


theorem isLocallyNilpotent_of_span
    {M : ModuleCat R} (f : M ⟶ M) (S : Set M)
    (hspan : Submodule.span R S = ⊤)
    (hS : ∀ x ∈ S, ∃ k : ℕ, (f^[k]) x = 0) :
    IsLocallyNilpotent f := by
  intro x
  have hle : Submodule.span R S ≤ locallyNilpotentSubmodule f :=
    Submodule.span_le.2 (fun y hy ↦ hS y hy)
  exact hle (by rw [hspan]; exact Submodule.mem_top)

end ModuleEndomorphism

variable {K : ChainComplex (ModuleCat R) ℕ}

theorem locallyNilpotent_cyclesMap_of_f
    (T : K ⟶ K) (n : ℕ)
    (hT : ModuleEndomorphism.IsLocallyNilpotent (T.f n)) :
    ModuleEndomorphism.IsLocallyNilpotent
      (HomologicalComplex.cyclesMap T n) := by
  intro z
  obtain ⟨k, hk⟩ := hT (K.iCycles n z)
  refine ⟨k, ?_⟩
  apply ((ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance)
  rw [map_zero]
  have hiterate : ∀ (j : ℕ) (w : K.cycles n),
      K.iCycles n (((HomologicalComplex.cyclesMap T n)^[j]) w) =
        ((T.f n)^[j]) (K.iCycles n w) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
        intro w
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
        congr 1
        exact DFunLike.congr_fun
          (congrArg ModuleCat.Hom.hom
            (HomologicalComplex.cyclesMap_i (K := K) (L := K)
              (i := n) (φ := T))) w
  rw [hiterate, hk]


theorem locallyNilpotent_homologyMap_of_cyclesMap
    (T : K ⟶ K) (n : ℕ)
    (hT : ModuleEndomorphism.IsLocallyNilpotent
      (HomologicalComplex.cyclesMap T n)) :
    ModuleEndomorphism.IsLocallyNilpotent
      (HomologicalComplex.homologyMap T n) := by
  intro x
  obtain ⟨z, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance x
  obtain ⟨k, hk⟩ := hT z
  refine ⟨k, ?_⟩
  have hiterate : ∀ (j : ℕ) (w : K.cycles n),
      ((HomologicalComplex.homologyMap T n)^[j]) (K.homologyπ n w) =
        K.homologyπ n (((HomologicalComplex.cyclesMap T n)^[j]) w) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
        intro w
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        rw [show HomologicalComplex.homologyMap T n (K.homologyπ n w) =
            K.homologyπ n (HomologicalComplex.cyclesMap T n w) by
          exact DFunLike.congr_fun
            (congrArg ModuleCat.Hom.hom
              (HomologicalComplex.homologyπ_naturality (φ := T) (i := n))) w]
        exact ih _
  rw [hiterate, hk, map_zero]

theorem locallyNilpotent_homologyMap_of_f
    (T : K ⟶ K) (n : ℕ)
    (hT : ModuleEndomorphism.IsLocallyNilpotent (T.f n)) :
    ModuleEndomorphism.IsLocallyNilpotent
      (HomologicalComplex.homologyMap T n) :=
  locallyNilpotent_homologyMap_of_cyclesMap T n
    (locallyNilpotent_cyclesMap_of_f T n hT)

theorem exactAt_of_homotopic_id_of_locallyNilpotent
    (T : K ⟶ K) (h : _root_.Homotopy T (𝟙 K)) (n : ℕ)
    (hT : ModuleEndomorphism.IsLocallyNilpotent (T.f n)) :
    K.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y ↦ ?_⟩
  have hmap : HomologicalComplex.homologyMap T n = 𝟙 _ := by
    simpa using h.homologyMap_eq n
  have hnil := locallyNilpotent_homologyMap_of_f T n hT
  have hx : x = 0 := by
    obtain ⟨k, hk⟩ := hnil x
    simpa [hmap] using hk
  have hy : y = 0 := by
    obtain ⟨k, hk⟩ := hnil y
    simpa [hmap] using hk
  rw [hx, hy]

theorem exact_of_homotopic_id_of_degreewiseLocallyNilpotent
    (T : K ⟶ K) (h : _root_.Homotopy T (𝟙 K))
    (hT : ∀ n : ℕ, ModuleEndomorphism.IsLocallyNilpotent (T.f n)) :
    ∀ n : ℕ, K.ExactAt n :=
  fun n ↦ exactAt_of_homotopic_id_of_locallyNilpotent T h n (hT n)



noncomputable def chainCokernelSequence
    {A B : ChainComplex (ModuleCat R) ℕ} (i : A ⟶ B) :
    ShortComplex (ChainComplex (ModuleCat R) ℕ) :=
  ShortComplex.mk i (cokernel.π i) (cokernel.condition i)

theorem chainCokernelSequence_shortExact
    {A B : ChainComplex (ModuleCat R) ℕ} (i : A ⟶ B) [Mono i] :
    (chainCokernelSequence i).ShortExact := by
  change (ShortComplex.cokernelSequence i).ShortExact
  apply ShortComplex.ShortExact.mk'
  · exact ShortComplex.cokernelSequence_exact i
  · change Mono i
    infer_instance
  · infer_instance

noncomputable def chainCokernelEndomorphism
    {A B : ChainComplex (ModuleCat R) ℕ} (i : A ⟶ B)
    (TA : A ⟶ A) (TB : B ⟶ B) (h : i ≫ TB = TA ≫ i) :
    cokernel i ⟶ cokernel i :=
  cokernel.map i i TA TB h

@[reassoc (attr := simp)]
theorem chainCokernelProjection_naturality
    {A B : ChainComplex (ModuleCat R) ℕ} (i : A ⟶ B)
    (TA : A ⟶ A) (TB : B ⟶ B) (h : i ≫ TB = TA ≫ i) :
    cokernel.π i ≫ chainCokernelEndomorphism i TA TB h =
      TB ≫ cokernel.π i := by
  simp [chainCokernelEndomorphism]

theorem locallyNilpotent_chainCokernelEndomorphism
    {A B : ChainComplex (ModuleCat R) ℕ} (i : A ⟶ B)
    (TA : A ⟶ A) (TB : B ⟶ B) (h : i ≫ TB = TA ≫ i)
    (n : ℕ)
    (heventual : ∀ x : B.X n, ∃ k : ℕ,
      (cokernel.π i).f n (((TB.f n)^[k]) x) = 0) :
    ModuleEndomorphism.IsLocallyNilpotent
      ((chainCokernelEndomorphism i TA TB h).f n) := by
  intro y
  obtain ⟨x, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((cokernel.π i).f n)).1 inferInstance y
  obtain ⟨k, hk⟩ := heventual x
  refine ⟨k, ?_⟩
  have hbase : ∀ w : B.X n,
      (chainCokernelEndomorphism i TA TB h).f n ((cokernel.π i).f n w) =
        (cokernel.π i).f n (TB.f n w) := by
    intro w
    exact DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.congr_hom
          (chainCokernelProjection_naturality i TA TB h) n)) w
  have hiterate : ∀ (j : ℕ) (w : B.X n),
      (((chainCokernelEndomorphism i TA TB h).f n)^[j])
          ((cokernel.π i).f n w) =
        (cokernel.π i).f n (((TB.f n)^[j]) w) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
        intro w
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          hbase, ih]
  rw [hiterate, hk]

theorem quasiIso_of_cokernel_acyclic
    {A B : ChainComplex (ModuleCat R) ℕ} (i : A ⟶ B) [Mono i]
    (hQ : ∀ n : ℕ, (cokernel i).ExactAt n) :
    QuasiIso i := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (HomologicalComplex.homologyMap i n) := by
    have hzero := (hQ (n + 1)).isZero_homology
    apply ((chainCokernelSequence_shortExact i).homology_exact₁
      (n + 1) n (by simp)).mono_g
    exact hzero.eq_of_src _ _
  have hepi : Epi (HomologicalComplex.homologyMap i n) := by
    have hzero := (hQ n).isZero_homology
    apply ((chainCokernelSequence_shortExact i).homology_exact₂ n).epi_f
    exact hzero.eq_of_tgt _ _
  let _ : Mono (HomologicalComplex.homologyMap i n) := hmono
  let _ : Epi (HomologicalComplex.homologyMap i n) := hepi
  exact isIso_of_mono_of_epi _

theorem quasiIso_of_cokernel_locallyNilpotent_homotopic_id
    {A B : ChainComplex (ModuleCat R) ℕ} (i : A ⟶ B) [Mono i]
    (T : cokernel i ⟶ cokernel i)
    (h : _root_.Homotopy T (𝟙 (cokernel i)))
    (hT : ∀ n : ℕ, ModuleEndomorphism.IsLocallyNilpotent (T.f n)) :
    QuasiIso i :=
  quasiIso_of_cokernel_acyclic i
    (exact_of_homotopic_id_of_degreewiseLocallyNilpotent T h hT)

theorem quasiIso_of_cokernelSubdivision_eventually_zero
    {A B : ChainComplex (ModuleCat R) ℕ} (i : A ⟶ B) [Mono i]
    (TA : A ⟶ A) (TB : B ⟶ B) (hcomm : i ≫ TB = TA ≫ i)
    (hhom : _root_.Homotopy
      (chainCokernelEndomorphism i TA TB hcomm) (𝟙 (cokernel i)))
    (heventual : ∀ (n : ℕ) (x : B.X n), ∃ k : ℕ,
      (cokernel.π i).f n (((TB.f n)^[k]) x) = 0) :
    QuasiIso i :=
  quasiIso_of_cokernel_locallyNilpotent_homotopic_id i
    (chainCokernelEndomorphism i TA TB hcomm) hhom
    (fun n ↦ locallyNilpotent_chainCokernelEndomorphism
      i TA TB hcomm n (heventual n))

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/LocallyNilpotentHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SubdivisionSmallness.lean ======
section


set_option autoImplicit false

open CategoryTheory
open Convexity.StdSimplex
open CategoryTheory.Limits
open Simplicial
open scoped Simplicial

namespace DifferentialGeometry.Topology.SphereSeparation




abbrev BarycentricWord (n k : ℕ) :=
  Fin k → Equiv.Perm (Fin (n + 1))

noncomputable def iteratedBarycentricSimplexMap (n : ℕ) :
    (k : ℕ) → BarycentricWord n k →
      C(coordinateSet ℝ (Fin (n + 1)), coordinateSet ℝ (Fin (n + 1))) :=
  Nat.rec (motive := fun k ↦ BarycentricWord n k →
      C(coordinateSet ℝ (Fin (n + 1)), coordinateSet ℝ (Fin (n + 1))))
    (fun _ ↦ ContinuousMap.id _)
    (fun k previous w ↦
      (previous (fun i ↦ w i.castSucc)).comp
        (barycentricPermutationSimplexMap (w (Fin.last k))))

@[simp]
theorem iteratedBarycentricSimplexMap_zero
    (n : ℕ) (w : BarycentricWord n 0) :
    iteratedBarycentricSimplexMap n 0 w = ContinuousMap.id _ :=
  rfl

theorem iteratedBarycentricSimplexMap_succ
    (n k : ℕ) (w : BarycentricWord n (k + 1)) :
    iteratedBarycentricSimplexMap n (k + 1) w =
      (iteratedBarycentricSimplexMap n k (fun i ↦ w i.castSucc)).comp
        (barycentricPermutationSimplexMap (w (Fin.last k))) :=
  rfl

theorem range_iteratedBarycentricSimplexMap_succ_subset
    (n k : ℕ) (w : BarycentricWord n (k + 1)) :
    Set.range (iteratedBarycentricSimplexMap n (k + 1) w) ⊆
      Set.range (iteratedBarycentricSimplexMap n k
        (fun i ↦ w i.castSucc)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨barycentricPermutationSimplexMap (w (Fin.last k)) x, rfl⟩


noncomputable def singularSimplexIteratedBarycentricPiece
    {X : Type} [TopologicalSpace X] {n k : ℕ}
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X))
    (w : BarycentricWord n k) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) :=
  s.comp ((toContinuousMap (coordinateHomeomorph ℝ (Fin (n + 1))).symm).comp
    ((iteratedBarycentricSimplexMap n k w).comp
      (toContinuousMap (coordinateHomeomorph ℝ (Fin (n + 1))))))

theorem range_singularSimplexIteratedBarycentricPiece_subset
    {X : Type} [TopologicalSpace X] {n k : ℕ}
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X))
    (w : BarycentricWord n k) :
    Set.range (singularSimplexIteratedBarycentricPiece s w) ⊆
      Set.range s := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(coordinateHomeomorph ℝ (Fin (n + 1))).symm
    (iteratedBarycentricSimplexMap n k w (coordinateHomeomorph ℝ (Fin (n + 1)) x)), rfl⟩

theorem singularSimplexIteratedBarycentricPiece_smallFor_twoSets
    {X : Type} [TopologicalSpace X] {n k : ℕ}
    (V W : Set X) (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X))
    (w : BarycentricWord n k)
    (hs : SingularSimplexSmallFor V W s) :
    SingularSimplexSmallFor V W
      (singularSimplexIteratedBarycentricPiece s w) :=
  hs.imp
    ((range_singularSimplexIteratedBarycentricPiece_subset s w).trans)
    ((range_singularSimplexIteratedBarycentricPiece_subset s w).trans)



noncomputable def barycentricResidual {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    coordinateSet ℝ (Fin (n + 1)) := by
  let b := nonemptyFaceBarycenter (barycentricPrefix σ k)
    (barycentricPrefix_nonempty σ k)
  let e : coordinateSet ℝ (Fin (n + 1)) :=
    coordinateSingle (S := ℝ) (σ 0)
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  let q : ℝ := barycentricContractionFactor n
  have hq : 0 < q := div_pos (Nat.cast_pos.2 hn) (by positivity)
  refine ⟨fun i ↦ (b i - a * e i) / q, ?_⟩
  constructor
  · intro i
    apply div_nonneg _ hq.le
    by_cases hi : i = σ 0
    · subst i
      simp only [b, a, barycentricPrefixBarycenter_apply,
        Equiv.symm_apply_apply, Fin.zero_le, ↓reduceIte]
      have he : e (σ 0) = 1 := by
        change (Pi.single (σ 0) 1 : Fin (n + 1) → ℝ) (σ 0) = 1
        simp
      rw [he, mul_one]
      apply sub_nonneg.2
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ k.isLt) 1
    · have hvertex : e i = 0 := by
        change (Pi.single (σ 0) 1 : Fin (n + 1) → ℝ) i = 0
        simp [hi]
      rw [hvertex, mul_zero, sub_zero]
      exact b.property.1 i
  · simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ((∑ i, b.val i) - a * ∑ i, e.val i) * q⁻¹ = 1
    rw [b.property.2, e.property.2, mul_one]
    dsimp only [q, a, barycentricContractionFactor]
    field_simp
    ring

theorem barycentricPrefixBarycenter_eq_common_add_residual
    {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    (nonemptyFaceBarycenter (barycentricPrefix σ k)
        (barycentricPrefix_nonempty σ k) : Fin (n + 1) → ℝ) =
      fun i ↦ ((n : ℝ) + 1)⁻¹ * coordinateSingle (σ 0) i +
        barycentricContractionFactor n * barycentricResidual hn σ k i := by
  funext i
  change _ = ((n : ℝ) + 1)⁻¹ * coordinateSingle (σ 0) i +
    barycentricContractionFactor n *
      ((nonemptyFaceBarycenter (barycentricPrefix σ k)
        (barycentricPrefix_nonempty σ k) i -
          ((n : ℝ) + 1)⁻¹ * coordinateSingle (σ 0) i) /
            barycentricContractionFactor n)
  have hq : barycentricContractionFactor n ≠ 0 :=
    ne_of_gt (div_pos (Nat.cast_pos.2 hn) (by positivity))
  field_simp
  ring

theorem affineStandardSimplexMap_barycentricPrefixBarycenter
    {n : ℕ} (hn : 0 < n)
    (v : Fin (n + 1) → coordinateSet ℝ (Fin (n + 1)))
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (affineStandardSimplexMap v
      (nonemptyFaceBarycenter (barycentricPrefix σ k)
        (barycentricPrefix_nonempty σ k)) : Fin (n + 1) → ℝ) =
      fun i ↦ ((n : ℝ) + 1)⁻¹ * v (σ 0) i +
        barycentricContractionFactor n *
          affineStandardSimplexMap v (barycentricResidual hn σ k) i := by
  classical
  funext i
  rw [affineStandardSimplexMap_apply]
  have hb (j : Fin (n + 1)) :
      (nonemptyFaceBarycenter (barycentricPrefix σ k)
        (barycentricPrefix_nonempty σ k)).val j =
      ((n : ℝ) + 1)⁻¹ * coordinateSingle (σ 0) j +
        barycentricContractionFactor n * barycentricResidual hn σ k j :=
    congr_fun (barycentricPrefixBarycenter_eq_common_add_residual hn σ k) j
  simp_rw [hb]
  calc
    (∑ j, (((n : ℝ) + 1)⁻¹ * coordinateSingle (σ 0) j +
        barycentricContractionFactor n * barycentricResidual hn σ k j) *
          v j i) =
      ((n : ℝ) + 1)⁻¹ *
          ∑ j, coordinateSingle (σ 0) j * v j i +
        barycentricContractionFactor n *
          ∑ j, barycentricResidual hn σ k j * v j i := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            ring
    _ = ((n : ℝ) + 1)⁻¹ * v (σ 0) i +
        barycentricContractionFactor n *
          affineStandardSimplexMap v (barycentricResidual hn σ k) i := by
      change ((n : ℝ) + 1)⁻¹ *
          affineStandardSimplexMap v (coordinateSingle (σ 0)) i +
        barycentricContractionFactor n *
          affineStandardSimplexMap v (barycentricResidual hn σ k) i = _
      rw [affineStandardSimplexMap_vertex]

theorem dist_affineStandardSimplexMap_barycentricVertices_le
    {n : ℕ} (hn : 0 < n)
    (v : Fin (n + 1) → coordinateSet ℝ (Fin (n + 1)))
    (σ : Equiv.Perm (Fin (n + 1))) (k l : Fin (n + 1)) :
    dist
        (affineStandardSimplexMap v
          (nonemptyFaceBarycenter (barycentricPrefix σ k)
            (barycentricPrefix_nonempty σ k)))
        (affineStandardSimplexMap v
          (nonemptyFaceBarycenter (barycentricPrefix σ l)
            (barycentricPrefix_nonempty σ l))) ≤
      barycentricContractionFactor n *
        Metric.diam (Set.range (affineStandardSimplexMap v)) := by
  let f := affineStandardSimplexMap v
  let q := barycentricContractionFactor n
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  let zk := barycentricResidual hn σ k
  let zl := barycentricResidual hn σ l
  have hq : 0 ≤ q := barycentricContractionFactor_nonneg n
  have hk := affineStandardSimplexMap_barycentricPrefixBarycenter hn v σ k
  have hl := affineStandardSimplexMap_barycentricPrefixBarycenter hn v σ l
  have hdist : dist (f zk) (f zl) ≤ Metric.diam (Set.range f) :=
    Metric.dist_le_diam_of_mem (isCompact_range f.continuous).isBounded
      ⟨zk, rfl⟩ ⟨zl, rfl⟩
  rw [Subtype.dist_eq]
  change dist
    (affineStandardSimplexMap v
      (nonemptyFaceBarycenter (barycentricPrefix σ k)
        (barycentricPrefix_nonempty σ k)) : Fin (n + 1) → ℝ)
    (affineStandardSimplexMap v
      (nonemptyFaceBarycenter (barycentricPrefix σ l)
        (barycentricPrefix_nonempty σ l)) : Fin (n + 1) → ℝ) ≤ _
  rw [hk, hl]
  change dist (fun i ↦ a * v (σ 0) i + q * f zk i)
      (fun i ↦ a * v (σ 0) i + q * f zl i) ≤ q * Metric.diam (Set.range f)
  have heq : dist (fun i ↦ a * v (σ 0) i + q * f zk i)
      (fun i ↦ a * v (σ 0) i + q * f zl i) = q * dist (f zk) (f zl) := by
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have hfun :
        (fun i ↦ a * v (σ 0) i + q * f zk i -
          (a * v (σ 0) i + q * f zl i)) =
        q • ((f zk : Fin (n + 1) → ℝ) - (f zl : Fin (n + 1) → ℝ)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    change ‖(fun i ↦ a * v (σ 0) i + q * f zk i -
      (a * v (σ 0) i + q * f zl i))‖ =
        q * ‖(f zk : Fin (n + 1) → ℝ) - (f zl : Fin (n + 1) → ℝ)‖
    rw [hfun, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hdist hq

theorem affineStandardSimplexMap_comp
    {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : κ → coordinateSet ℝ μ) (u : ι → coordinateSet ℝ κ) :
    (affineStandardSimplexMap v).comp (affineStandardSimplexMap u) =
      affineStandardSimplexMap (fun i ↦ affineStandardSimplexMap v (u i)) := by
  classical
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext a
  simp only [ContinuousMap.comp_apply]
  calc
    (∑ j, (∑ i, x i * u i j) * v j a) =
        ∑ j, ∑ i, (x i * u i j) * v j a := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, (x i * u i j) * v j a := Finset.sum_comm
    _ = ∑ i, x i * ∑ j, u i j * v j a := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring


theorem affineStandardSimplexMap_vertex_eq_id
    {ι : Type} [Fintype ι] [DecidableEq ι] :
    affineStandardSimplexMap
        (fun i : ι ↦ coordinateSingle (S := ℝ) i) =
      ContinuousMap.id (coordinateSet ℝ ι) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext a
  change (∑ i, x.val i * (Pi.single i 1 : ι → ℝ) a) = x.val a
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Ne.symm hba]
  · simp


theorem exists_affineStandardSimplexMap_eq_iterated
    (n k : ℕ) (w : BarycentricWord n k) :
    ∃ v : Fin (n + 1) → coordinateSet ℝ (Fin (n + 1)),
      iteratedBarycentricSimplexMap n k w = affineStandardSimplexMap v := by
  induction k with
  | zero =>
      refine ⟨fun i ↦ coordinateSingle (S := ℝ) i, ?_⟩
      rw [iteratedBarycentricSimplexMap_zero,
        affineStandardSimplexMap_vertex_eq_id]
  | succ k ih =>
      obtain ⟨v, hv⟩ := ih (fun i ↦ w i.castSucc)
      refine ⟨fun i ↦ affineStandardSimplexMap v
        (nonemptyFaceBarycenter
          (barycentricPrefix (w (Fin.last k)) i)
          (barycentricPrefix_nonempty (w (Fin.last k)) i)), ?_⟩
      rw [iteratedBarycentricSimplexMap_succ, hv]
      change (affineStandardSimplexMap v).comp
          (affineStandardSimplexMap (fun i ↦
            nonemptyFaceBarycenter
              (barycentricPrefix (w (Fin.last k)) i)
              (barycentricPrefix_nonempty (w (Fin.last k)) i))) = _
      rw [affineStandardSimplexMap_comp]

theorem diam_range_affineStandardSimplexMap_comp_barycentric_le
    {n : ℕ} (hn : 0 < n)
    (v : Fin (n + 1) → coordinateSet ℝ (Fin (n + 1)))
    (σ : Equiv.Perm (Fin (n + 1))) :
    Metric.diam (Set.range ((affineStandardSimplexMap v).comp
      (barycentricPermutationSimplexMap σ))) ≤
        barycentricContractionFactor n *
          Metric.diam (Set.range (affineStandardSimplexMap v)) := by
  let r := barycentricContractionFactor n *
    Metric.diam (Set.range (affineStandardSimplexMap v))
  have hr : 0 ≤ r := mul_nonneg (barycentricContractionFactor_nonneg n)
    Metric.diam_nonneg
  rw [show barycentricPermutationSimplexMap σ =
      affineStandardSimplexMap (fun k ↦
        nonemptyFaceBarycenter (barycentricPrefix σ k)
          (barycentricPrefix_nonempty σ k)) by rfl,
    affineStandardSimplexMap_comp]
  apply Metric.diam_le_of_forall_dist_le hr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  apply dist_affineStandardSimplexMap_le_of_pairwise _ hr
  intro k l i
  have hkl := dist_affineStandardSimplexMap_barycentricVertices_le
    hn v σ k l
  rw [Subtype.dist_eq] at hkl
  exact (dist_pi_le_iff hr).1 hkl i

private theorem diam_univ_stdSimplex_le (ι : Type) [Fintype ι] :
    Metric.diam (Set.univ : Set (coordinateSet ℝ ι)) ≤ 1 := by
  apply Metric.diam_le_of_forall_dist_le zero_le_one
  intro x _ y _
  rw [Subtype.dist_eq]
  exact (Metric.dist_le_diam_of_mem (isCompact_coordinateSet ℝ ι).isBounded
    x.property y.property).trans (by
      simpa only [range_weights_eq_coordinateSet] using
        diam_range_toFun_comp_weights_subset_closedBall ι)

theorem diam_range_iteratedBarycentricSimplexMap_le
    (n k : ℕ) (w : BarycentricWord n k) :
    Metric.diam (Set.range (iteratedBarycentricSimplexMap n k w)) ≤
      barycentricContractionFactor n ^ k := by
  by_cases hn : n = 0
  · subst n
    rw [Metric.diam_subsingleton (s :=
      Set.range (iteratedBarycentricSimplexMap 0 k w)) (by
        intro x _ y _
        exact (coordinateEquiv ℝ (Fin 1)).symm.injective (Subsingleton.elim _ _))]
    exact pow_nonneg (barycentricContractionFactor_nonneg 0) k
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    induction k with
    | zero =>
        rw [pow_zero]
        exact (Metric.diam_mono (Set.subset_univ _)
          isCompact_univ.isBounded).trans
            (diam_univ_stdSimplex_le (Fin (n + 1)))
    | succ k ih =>
        let w' : BarycentricWord n k := fun i ↦ w i.castSucc
        obtain ⟨v, hv⟩ :=
          exists_affineStandardSimplexMap_eq_iterated n k w'
        rw [iteratedBarycentricSimplexMap_succ, hv]
        calc
          Metric.diam (Set.range ((affineStandardSimplexMap v).comp
              (barycentricPermutationSimplexMap (w (Fin.last k))))) ≤
              barycentricContractionFactor n *
                Metric.diam (Set.range (affineStandardSimplexMap v)) :=
            diam_range_affineStandardSimplexMap_comp_barycentric_le
              hnpos v _
          _ ≤ barycentricContractionFactor n *
                barycentricContractionFactor n ^ k := by
            apply mul_le_mul_of_nonneg_left _
              (barycentricContractionFactor_nonneg n)
            rw [← hv]
            exact ih w'
          _ = barycentricContractionFactor n ^ (k + 1) := by
            rw [pow_succ]
            ring

theorem exists_pow_barycentricContractionFactor_lt
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, barycentricContractionFactor n ^ k < ε :=
  exists_pow_lt_of_lt_one hε (barycentricContractionFactor_lt_one n)

theorem standardSimplex_openCover_lebesgueNumber
    {n : ℕ} {ι : Sort*} (U : ι → Set (coordinateSet ℝ (Fin (n + 1))))
    (hUopen : ∀ i, IsOpen (U i))
    (hUcover : Set.univ ⊆ ⋃ i, U i) :
    ∃ δ > 0, ∀ x : coordinateSet ℝ (Fin (n + 1)),
      ∃ i, Metric.ball x δ ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hUopen hUcover
  exact ⟨δ, hδ, fun x ↦ hball x (Set.mem_univ x)⟩

theorem subset_openCover_of_diam_lt_lebesgueNumber
    {Y : Type} [PseudoMetricSpace Y] {ι : Sort*}
    (U : ι → Set Y) {K : Set Y} (hK : K.Nonempty)
    (hKbounded : Bornology.IsBounded K)
    {δ : ℝ} (_hδ : 0 < δ)
    (hball : ∀ x ∈ K, ∃ i, Metric.ball x δ ⊆ U i)
    (hdiam : Metric.diam K < δ) :
    ∃ i, K ⊆ U i := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨i, hi⟩ := hball x hx
  refine ⟨i, fun y hy ↦ hi ?_⟩
  rw [Metric.mem_ball]
  rw [dist_comm]
  exact (Metric.dist_le_diam_of_mem hKbounded hx hy).trans_lt hdiam


theorem isCompact_range_iteratedBarycentricSimplexMap
    (n k : ℕ) (w : BarycentricWord n k) :
    IsCompact (Set.range (iteratedBarycentricSimplexMap n k w)) :=
  isCompact_range (iteratedBarycentricSimplexMap n k w).continuous

theorem iteratedBarycentricSimplexMap_subordinate_of_diam_lt
    {n k : ℕ} {ι : Sort*}
    (U : ι → Set (coordinateSet ℝ (Fin (n + 1))))
    (w : BarycentricWord n k) {δ : ℝ} (_hδ : 0 < δ)
    (hball : ∀ x : coordinateSet ℝ (Fin (n + 1)),
      ∃ i, Metric.ball x δ ⊆ U i)
    (hdiam : Metric.diam
      (Set.range (iteratedBarycentricSimplexMap n k w)) < δ) :
    ∃ i, Set.range (iteratedBarycentricSimplexMap n k w) ⊆ U i := by
  apply subset_openCover_of_diam_lt_lebesgueNumber
    (K := Set.range (iteratedBarycentricSimplexMap n k w)) U
    ⟨_, ⟨coordinateSingle (0 : Fin (n + 1)), rfl⟩⟩
    (isCompact_range_iteratedBarycentricSimplexMap n k w).isBounded
    _hδ (fun x _ ↦ hball x) hdiam

theorem singularSimplexIteratedBarycentricPiece_subordinate_of_diam_lt
    {X : Type} [TopologicalSpace X] {n : ℕ} {ι : Sort*}
    (U : ι → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hUcover : Set.univ ⊆ ⋃ i, U i)
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ δ > 0, ∀ (k : ℕ) (w : BarycentricWord n k),
      Metric.diam (Set.range (iteratedBarycentricSimplexMap n k w)) < δ →
        ∃ i, Set.range (singularSimplexIteratedBarycentricPiece s w) ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ := standardSimplex_openCover_lebesgueNumber
    (fun i ↦ (fun x => s ((coordinateHomeomorph ℝ (Fin (n + 1))).symm x)) ⁻¹' U i)
    (fun i ↦ (hUopen i).preimage
      (s.continuous.comp (coordinateHomeomorph ℝ (Fin (n + 1))).symm.continuous)) (by
      intro x _
      have hx : s ((coordinateHomeomorph ℝ (Fin (n + 1))).symm x) ∈ ⋃ i, U i :=
        hUcover (Set.mem_univ _)
      simpa only [Set.mem_iUnion, Set.mem_preimage] using hx)
  refine ⟨δ, hδ, fun k w hdiam ↦ ?_⟩
  obtain ⟨i, hi⟩ := iteratedBarycentricSimplexMap_subordinate_of_diam_lt
    (fun i ↦ (fun x => s ((coordinateHomeomorph ℝ (Fin (n + 1))).symm x)) ⁻¹' U i)
    w hδ hball hdiam
  refine ⟨i, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hi ⟨coordinateHomeomorph ℝ (Fin (n + 1)) x, rfl⟩

theorem exists_iterate_singularSimplex_subordinate_openCover
    {X : Type} [TopologicalSpace X] {n : ℕ} {ι : Sort*}
    (U : ι → Set X) (hUopen : ∀ i, IsOpen (U i))
    (hUcover : Set.univ ⊆ ⋃ i, U i)
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ k : ℕ, ∀ w : BarycentricWord n k,
      ∃ i, Set.range (singularSimplexIteratedBarycentricPiece s w) ⊆ U i := by
  obtain ⟨δ, hδ, hsubordinate⟩ :=
    singularSimplexIteratedBarycentricPiece_subordinate_of_diam_lt
      U hUopen hUcover s
  obtain ⟨k, hk⟩ := exists_pow_barycentricContractionFactor_lt n hδ
  refine ⟨k, fun w ↦ hsubordinate k w ?_⟩
  exact (diam_range_iteratedBarycentricSimplexMap_le n k w).trans_lt hk

theorem exists_iterate_singularSimplex_smallFor_twoSetCover
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (V W : Set X) (hV : IsOpen V) (hW : IsOpen W)
    (hcover : V ∪ W = Set.univ)
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ k : ℕ, ∀ w : BarycentricWord n k,
      SingularSimplexSmallFor V W
        (singularSimplexIteratedBarycentricPiece s w) := by
  let U : Fin 2 → Set X := Fin.cases V (fun _ ↦ W)
  have hUopen : ∀ i, IsOpen (U i) := by
    intro i
    fin_cases i
    · exact hV
    · exact hW
  have hUcover : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    have hx : x ∈ V ∪ W := by rw [hcover]; exact Set.mem_univ x
    rcases hx with hx | hx
    · exact Set.mem_iUnion.2 ⟨0, hx⟩
    · exact Set.mem_iUnion.2 ⟨1, hx⟩
  obtain ⟨k, hk⟩ := exists_iterate_singularSimplex_subordinate_openCover
    U hUopen hUcover s
  refine ⟨k, fun w ↦ ?_⟩
  obtain ⟨i, hi⟩ := hk w
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi



noncomputable def iteratedBarycentricPieceOfSingularSimplex
    (X : TopCat) {n k : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (w : BarycentricWord n k) :
    (TopCat.toSSet.obj X) _⦋n⦌ :=
  (X.toSSetObjEquiv _).symm
    (singularSimplexIteratedBarycentricPiece (X.toSSetObjEquiv _ s) w)

@[simp]
theorem toSSetObjEquiv_iteratedBarycentricPieceOfSingularSimplex
    (X : TopCat) {n k : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (w : BarycentricWord n k) :
    X.toSSetObjEquiv _
        (iteratedBarycentricPieceOfSingularSimplex X s w) =
      singularSimplexIteratedBarycentricPiece (X.toSSetObjEquiv _ s) w :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem iteratedBarycentricPieceOfSingularSimplex_zero
    (X : TopCat) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (w : BarycentricWord n 0) :
    iteratedBarycentricPieceOfSingularSimplex X s w = s := by
  apply (X.toSSetObjEquiv _).injective
  simp [iteratedBarycentricPieceOfSingularSimplex,
    singularSimplexIteratedBarycentricPiece]

theorem iteratedBarycentricPieceOfSingularSimplex_succ
    (X : TopCat) {n k : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (w : BarycentricWord n (k + 1)) :
    iteratedBarycentricPieceOfSingularSimplex X s w =
      barycentricPieceOfSingularSimplex X
        (iteratedBarycentricPieceOfSingularSimplex X s
          (fun i ↦ w i.castSucc)) (w (Fin.last k)) := by
  apply (X.toSSetObjEquiv _).injective
  simp only [iteratedBarycentricPieceOfSingularSimplex,
    Equiv.apply_symm_apply, singularSimplexIteratedBarycentricPiece,
    iteratedBarycentricSimplexMap_succ,
    toSSetObjEquiv_barycentricPieceOfSingularSimplex,
    ContinuousMap.comp_assoc]
  ext x
  simp only [ContinuousMap.comp_apply]
  apply congrArg (X.toSSetObjEquiv _ s)
  apply (coordinateHomeomorph ℝ (Fin (n + 1))).injective
  change iteratedBarycentricSimplexMap n k (fun i ↦ w i.castSucc)
      (barycentricPermutationSimplexMap (w (Fin.last k))
        (coordinateHomeomorph ℝ (Fin (n + 1)) x)) =
    iteratedBarycentricSimplexMap n k (fun i ↦ w i.castSucc)
      (coordinateHomeomorph ℝ (Fin (n + 1))
        ((coordinateHomeomorph ℝ (Fin (n + 1))).symm
          (barycentricPermutationSimplexMap (w (Fin.last k))
            (coordinateHomeomorph ℝ (Fin (n + 1)) x))))
  rw [Homeomorph.apply_symm_apply]

def barycentricWordSign {n k : ℕ} (w : BarycentricWord n k) : ℤ :=
  ∏ i, (Equiv.Perm.sign (w i) : ℤ)

@[simp]
theorem barycentricWordSign_zero {n : ℕ} (w : BarycentricWord n 0) :
    barycentricWordSign w = 1 := by
  simp [barycentricWordSign]

theorem barycentricWordSign_snoc {n k : ℕ}
    (w : BarycentricWord n k) (σ : Equiv.Perm (Fin (n + 1))) :
    barycentricWordSign (Fin.snoc w σ) =
      barycentricWordSign w * (Equiv.Perm.sign σ : ℤ) := by
  simp [barycentricWordSign, Fin.prod_univ_castSucc]

theorem ιChainComplex_singularBarycentricSubdivisionIterate
    (X : TopCat) {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (k : ℕ) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s ≫
        (singularBarycentricSubdivisionIterate X k).f n =
      ∑ w : BarycentricWord n k,
        barycentricWordSign w •
          (TopCat.toSSet.obj X).ιChainComplex
            (R := ModuleCat.of ℤ ℤ)
            (iteratedBarycentricPieceOfSingularSimplex X s w) := by
  classical
  induction k with
  | zero =>
      rw [singularBarycentricSubdivisionIterate_zero]
      simp only [HomologicalComplex.id_f,
        Fintype.sum_unique, barycentricWordSign_zero, one_smul,
        iteratedBarycentricPieceOfSingularSimplex_zero]
      exact Category.comp_id _
  | succ k ih =>
      rw [singularBarycentricSubdivisionIterate_succ,
        HomologicalComplex.comp_f]
      erw [← Category.assoc, ih]
      change (∑ w : BarycentricWord n k,
          barycentricWordSign w •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              (iteratedBarycentricPieceOfSingularSimplex X s w)) ≫
            barycentricSubdivisionDegreeMap X n =
        ∑ w : BarycentricWord n (k + 1),
          barycentricWordSign w •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              (iteratedBarycentricPieceOfSingularSimplex X s w)
      rw [Preadditive.sum_comp]
      simp only [Preadditive.zsmul_comp,
        ιChainComplex_barycentricSubdivisionDegreeMap]
      rw [← Equiv.sum_comp
        (Fin.snocEquiv (fun _ : Fin (k + 1) ↦
          Equiv.Perm (Fin (n + 1)))), Fintype.sum_prod_type,
        Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      have hsnoc :
          (Fin.snocEquiv (fun _ : Fin (k + 1) ↦
            Equiv.Perm (Fin (n + 1)))) (σ, w) = Fin.snoc w σ := by
        rfl
      rw [smul_smul, hsnoc, barycentricWordSign_snoc,
        iteratedBarycentricPieceOfSingularSimplex_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem mem_smallSingularSubcomplex_of_smallFor
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (hs : SingularSimplexSmallFor V W (X.toSSetObjEquiv _ s)) :
    s ∈ (smallSingularSubcomplex X V W).obj
      (Opposite.op (SimplexCategory.mk n)) := by
  rcases hs with hs | hs
  · apply Or.inl
    let t := topologicalSingularSimplexLift (X.toSSetObjEquiv _ s) V hs
    let u := ((TopCat.of V).toSSetObjEquiv _).symm t
    refine ⟨u, ?_⟩
    apply (X.toSSetObjEquiv _).injective
    ext x
    rfl
  · apply Or.inr
    let t := topologicalSingularSimplexLift (X.toSSetObjEquiv _ s) W hs
    let u := ((TopCat.of W).toSSetObjEquiv _).symm t
    refine ⟨u, ?_⟩
    apply (X.toSSetObjEquiv _).injective
    ext x
    rfl

theorem smallFor_of_mem_smallSingularSubcomplex
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (hs : s ∈ (smallSingularSubcomplex X V W).obj
      (Opposite.op (SimplexCategory.mk n))) :
    SingularSimplexSmallFor V W (X.toSSetObjEquiv _ s) := by
  rcases hs with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · left
    rintro _ ⟨x, rfl⟩
    change (((TopCat.of V).toSSetObjEquiv _ u x : V) : X) ∈ V
    exact ((TopCat.of V).toSSetObjEquiv _ u x).property
  · right
    rintro _ ⟨x, rfl⟩
    change (((TopCat.of W).toSSetObjEquiv _ u x : W) : X) ∈ W
    exact ((TopCat.of W).toSSetObjEquiv _ u x).property

noncomputable def smallIteratedBarycentricSimplex
    (X : TopCat) (V W : Set X) {n k : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (w : BarycentricWord n k)
    (hw : SingularSimplexSmallFor V W
      (singularSimplexIteratedBarycentricPiece (X.toSSetObjEquiv _ s) w)) :
    (smallSingularSubcomplex X V W : SSet) _⦋n⦌ :=
  ⟨iteratedBarycentricPieceOfSingularSimplex X s w,
    mem_smallSingularSubcomplex_of_smallFor X V W _ (by
      simpa only [toSSetObjEquiv_iteratedBarycentricPieceOfSingularSimplex]
        using hw)⟩

noncomputable def smallChainLiftOfSubdivisionGenerator
    (X : TopCat) (V W : Set X) {n k : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (hsmall : ∀ w : BarycentricWord n k,
      SingularSimplexSmallFor V W
        (singularSimplexIteratedBarycentricPiece (X.toSSetObjEquiv _ s) w)) :
    ModuleCat.of ℤ ℤ ⟶ (smallSingularChainComplex X V W).X n :=
  ∑ w : BarycentricWord n k,
    barycentricWordSign w •
      (smallSingularSubcomplex X V W : SSet).ιChainComplex
        (R := ModuleCat.of ℤ ℤ)
        (smallIteratedBarycentricSimplex X V W s w (hsmall w))

theorem smallChainLiftOfSubdivisionGenerator_comp_inclusion
    (X : TopCat) (V W : Set X) {n k : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (hsmall : ∀ w : BarycentricWord n k,
      SingularSimplexSmallFor V W
        (singularSimplexIteratedBarycentricPiece (X.toSSetObjEquiv _ s) w)) :
    smallChainLiftOfSubdivisionGenerator X V W s hsmall ≫
        (smallSingularChainInclusion X V W).f n =
      (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s ≫
        (singularBarycentricSubdivisionIterate X k).f n := by
  rw [ιChainComplex_singularBarycentricSubdivisionIterate]
  unfold smallChainLiftOfSubdivisionGenerator
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  rw [Preadditive.zsmul_comp]
  change barycentricWordSign w •
      ((smallSingularSubcomplex X V W : SSet).ιChainComplex
          (R := ModuleCat.of ℤ ℤ)
          (smallIteratedBarycentricSimplex X V W s w (hsmall w)) ≫
        (SSet.chainComplexMap (smallSingularSubcomplex X V W).ι
          (ModuleCat.of ℤ ℤ)).f n) = _
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem exists_iterate_generator_factors_smallSingularChainInclusion
    (X : TopCat) (V W : Set X) (hV : IsOpen V) (hW : IsOpen W)
    (hcover : V ∪ W = Set.univ) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    ∃ (k : ℕ)
      (lift : ModuleCat.of ℤ ℤ ⟶ (smallSingularChainComplex X V W).X n),
      lift ≫ (smallSingularChainInclusion X V W).f n =
        (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s ≫
          (singularBarycentricSubdivisionIterate X k).f n := by
  obtain ⟨k, hsmall⟩ := exists_iterate_singularSimplex_smallFor_twoSetCover
    V W hV hW hcover (X.toSSetObjEquiv _ s)
  exact ⟨k, smallChainLiftOfSubdivisionGenerator X V W s hsmall,
    smallChainLiftOfSubdivisionGenerator_comp_inclusion X V W s hsmall⟩

theorem exists_iterate_generator_factors_largerSmallSingularChainInclusion
    (X : TopCat) {V₀ W₀ V W : Set X}
    (hV₀ : IsOpen V₀) (hW₀ : IsOpen W₀)
    (hcover : V₀ ∪ W₀ = Set.univ)
    (hV : V₀ ⊆ V) (hW : W₀ ⊆ W) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    ∃ (k : ℕ)
      (lift : ModuleCat.of ℤ ℤ ⟶ (smallSingularChainComplex X V W).X n),
      lift ≫ (smallSingularChainInclusion X V W).f n =
        (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s ≫
          (singularBarycentricSubdivisionIterate X k).f n := by
  obtain ⟨k, hsmall₀⟩ :=
    exists_iterate_singularSimplex_smallFor_twoSetCover
      V₀ W₀ hV₀ hW₀ hcover (X.toSSetObjEquiv _ s)
  have hsmall : ∀ w : BarycentricWord n k,
      SingularSimplexSmallFor V W
        (singularSimplexIteratedBarycentricPiece
          (X.toSSetObjEquiv _ s) w) := fun w ↦
    (hsmall₀ w).imp (fun h ↦ h.trans hV) (fun h ↦ h.trans hW)
  exact ⟨k, smallChainLiftOfSubdivisionGenerator X V W s hsmall,
    smallChainLiftOfSubdivisionGenerator_comp_inclusion X V W s hsmall⟩

noncomputable def singularChainGeneratorSet (X : TopCat) (n : ℕ) :
    Set ((((TopCat.toSSet.obj X).chainComplex
      (ModuleCat.of ℤ ℤ)).X n) : Type) :=
  Set.range fun s : (TopCat.toSSet.obj X) _⦋n⦌ ↦
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s (1 : ℤ)

theorem span_singularChainGeneratorSet_eq_top (X : TopCat) (n : ℕ) :
    Submodule.span ℤ (singularChainGeneratorSet X n) = ⊤ := by
  let M : ModuleCat ℤ :=
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n
  let P : Submodule ℤ M := Submodule.span ℤ (singularChainGeneratorSet X n)
  apply top_unique
  intro x _
  let _ : Module ℤ (M ⧸ P) := Submodule.Quotient.module P
  have hzero : ModuleCat.ofHom P.mkQ = 0 := by
    apply SSet.chainComplex_hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change P.mkQ
      ((TopCat.toSSet.obj X).ιChainComplex
        (R := ModuleCat.of ℤ ℤ) s z) = 0
    have hz :
        (TopCat.toSSet.obj X).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) s z =
          (show ℤ from z) • (TopCat.toSSet.obj X).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) s (1 : ℤ) := by
      change
        ((TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s).hom z =
          (show ℤ from z) • ((TopCat.toSSet.obj X).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) s).hom (1 : ℤ)
      simpa using
        ((TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s).hom.toAddMonoidHom.map_zsmul z (1 : ℤ)
    rw [hz]
    have hgen :
        P.mkQ ((TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s (1 : ℤ)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨s, rfl⟩
    have hgen' :
        P.mkQ.toAddMonoidHom ((TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s (1 : ℤ)) = 0 := hgen
    exact (P.mkQ.toAddMonoidHom.map_zsmul
      z ((TopCat.toSSet.obj X).ιChainComplex
        (R := ModuleCat.of ℤ ℤ) s (1 : ℤ))).trans (by
          rw [hgen']
          exact zsmul_zero z)
  rw [← Submodule.Quotient.mk_eq_zero (p := P)]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hzero) x

theorem singularBarycentricSubdivisionIterate_f_apply
    (X : TopCat) (n k : ℕ)
    (x : (integerSingularChainComplex X).X n) :
    (singularBarycentricSubdivisionIterate X k).f n x =
      (((singularBarycentricSubdivision X).f n)^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [singularBarycentricSubdivisionIterate_succ,
        HomologicalComplex.comp_f]
      change
        (singularBarycentricSubdivision X).f n
            ((singularBarycentricSubdivisionIterate X k).f n x) = _
      rw [Function.iterate_succ_apply', ih]



theorem kernel_persists_under_iterate
    {M Q : ModuleCat ℤ} (f : M ⟶ M) (q : M ⟶ Q)
    (hstable : ∀ x : M, q x = 0 → q (f x) = 0) :
    ∀ (k : ℕ) (x : M), q x = 0 → q ((f^[k]) x) = 0 := by
  intro k
  induction k with
  | zero =>
      intro x hx
      exact hx
  | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hstable _ (ih x hx)

theorem ModuleEndomorphism.iterate_zsmul
    {M : ModuleCat ℤ} (f : M ⟶ M) (k : ℕ) (r : ℤ) (x : M) :
    (f^[k]) (r • x) = r • (f^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      calc
        (f^[k + 1]) (r • x) = f ((f^[k]) (r • x)) :=
          Function.iterate_succ_apply' f k (r • x)
        _ = f (r • (f^[k]) x) := congrArg (fun y ↦ f y) (ih x)
        _ = r • f ((f^[k]) x) :=
          f.hom.toAddMonoidHom.map_zsmul r _
        _ = r • (f^[k + 1]) x := congrArg (fun y ↦ r • y)
          (Function.iterate_succ_apply' f k x).symm

def eventuallyKernelSubmodule
    {M Q : ModuleCat ℤ} (f : M ⟶ M) (q : M ⟶ Q)
    (hstable : ∀ x : M, q x = 0 → q (f x) = 0) :
    Submodule ℤ M where
  carrier := {x | ∃ k : ℕ, q ((f^[k]) x) = 0}
  zero_mem' := by
    refine ⟨0, ?_⟩
    exact q.hom.map_zero
  add_mem' {x y} hx hy := by
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨k + l, ?_⟩
    rw [ModuleEndomorphism.iterate_add, map_add]
    have hx' : q ((f^[k + l]) x) = 0 := by
      rw [Nat.add_comm, Function.iterate_add_apply]
      exact kernel_persists_under_iterate f q hstable l _ hk
    have hy' : q ((f^[k + l]) y) = 0 := by
      rw [Function.iterate_add_apply]
      exact kernel_persists_under_iterate f q hstable k _ hl
    rw [hx', hy', add_zero]
  smul_mem' r x hx := by
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, ?_⟩
    have hiter := ModuleEndomorphism.iterate_zsmul f k r x
    have hz : q ((f^[k]) (r • x)) = 0 := by
      calc
        q ((f^[k]) (r • x)) = q (r • (f^[k]) x) :=
          congrArg (fun y ↦ q y) hiter
        _ = r • q ((f^[k]) x) := q.hom.toAddMonoidHom.map_zsmul r _
        _ = r • 0 := congrArg (fun y ↦ r • y) hk
        _ = 0 := zsmul_zero r
    exact (congrArg (fun y : M ↦ q ((f^[k]) y))
      (int_smul_eq_zsmul (by infer_instance : Module ℤ M) r x)).trans hz

@[simp]
theorem mem_eventuallyKernelSubmodule_iff
    {M Q : ModuleCat ℤ} (f : M ⟶ M) (q : M ⟶ Q)
    (hstable : ∀ x : M, q x = 0 → q (f x) = 0) (x : M) :
    x ∈ eventuallyKernelSubmodule f q hstable ↔
      ∃ k : ℕ, q ((f^[k]) x) = 0 :=
  Iff.rfl

theorem eventually_kernel_of_span
    {M Q : ModuleCat ℤ} (f : M ⟶ M) (q : M ⟶ Q)
    (hstable : ∀ x : M, q x = 0 → q (f x) = 0)
    (S : Set M) (hspan : Submodule.span ℤ S = ⊤)
    (hS : ∀ x ∈ S, ∃ k : ℕ, q ((f^[k]) x) = 0) :
    ∀ x : M, ∃ k : ℕ, q ((f^[k]) x) = 0 := by
  intro x
  have hle : Submodule.span ℤ S ≤
      eventuallyKernelSubmodule f q hstable :=
    Submodule.span_le.2 (fun y hy ↦ hS y hy)
  exact hle (by rw [hspan]; exact Submodule.mem_top)

theorem subdivision_eventually_maps_chain_to_zero
    (X : TopCat) {V₀ W₀ V W : Set X}
    (hV₀ : IsOpen V₀) (hW₀ : IsOpen W₀)
    (hcover : V₀ ∪ W₀ = Set.univ)
    (hV : V₀ ⊆ V) (hW : W₀ ⊆ W) (n : ℕ)
    {Q : ModuleCat ℤ}
    (q : (integerSingularChainComplex X).X n ⟶ Q)
    (hq : (smallSingularChainInclusion X V W).f n ≫ q = 0)
    (hstable : ∀ x : (integerSingularChainComplex X).X n,
      q x = 0 → q ((singularBarycentricSubdivision X).f n x) = 0) :
    ∀ x : (integerSingularChainComplex X).X n, ∃ k : ℕ,
      q ((((singularBarycentricSubdivision X).f n)^[k]) x) = 0 := by
  apply eventually_kernel_of_span
    ((singularBarycentricSubdivision X).f n) q hstable
    (singularChainGeneratorSet X n)
    (span_singularChainGeneratorSet_eq_top X n)
  intro x hx
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨k, lift, hfactor⟩ :=
    exists_iterate_generator_factors_largerSmallSingularChainInclusion
      X hV₀ hW₀ hcover hV hW s
  refine ⟨k, ?_⟩
  have hfactorApply := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom hfactor) (1 : ℤ)
  have hfactorAfterQ := congrArg (fun y ↦ q y) hfactorApply
  have hleft :
      q ((smallSingularChainInclusion X V W).f n (lift (1 : ℤ))) = 0 := by
    simpa using DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hq)
      (lift (1 : ℤ))
  have hright :
      q ((singularBarycentricSubdivisionIterate X k).f n
        ((TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s (1 : ℤ))) = 0 :=
    hfactorAfterQ.symm.trans hleft
  let g : (integerSingularChainComplex X).X n :=
    (TopCat.toSSet.obj X).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) s (1 : ℤ)
  have hrightG :
      q ((singularBarycentricSubdivisionIterate X k).f n g) = 0 := by
    simpa [g] using hright
  rw [singularBarycentricSubdivisionIterate_f_apply X n k g] at hrightG
  exact hrightG

theorem subdivision_eventually_zero_in_smallChainCokernel
    (X : TopCat) {V₀ W₀ V W : Set X}
    (hV₀ : IsOpen V₀) (hW₀ : IsOpen W₀)
    (hcover : V₀ ∪ W₀ = Set.univ)
    (hV : V₀ ⊆ V) (hW : W₀ ⊆ W) (n : ℕ)
    (hstable : ∀ x : (integerSingularChainComplex X).X n,
      (cokernel.π (smallSingularChainInclusion X V W)).f n x = 0 →
        (cokernel.π (smallSingularChainInclusion X V W)).f n
          ((singularBarycentricSubdivision X).f n x) = 0) :
    ∀ x : (integerSingularChainComplex X).X n, ∃ k : ℕ,
      (cokernel.π (smallSingularChainInclusion X V W)).f n
        ((((singularBarycentricSubdivision X).f n)^[k]) x) = 0 := by
  apply subdivision_eventually_maps_chain_to_zero X
    hV₀ hW₀ hcover hV hW n
    ((cokernel.π (smallSingularChainInclusion X V W)).f n)
    (HomologicalComplex.congr_hom
      (cokernel.condition (smallSingularChainInclusion X V W)) n)
    hstable

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SubdivisionSmallness.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SubdivisionPrism.lean ======
section


set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits
open Simplicial
open scoped Simplicial

namespace DifferentialGeometry.Topology.SphereSeparation

private noncomputable abbrev PrismChains (X : TopCat) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj X

noncomputable def signedBarycentricSubdivisionChainEndomorphism (X : TopCat) :
    PrismChains X ⟶ PrismChains X :=
  barycentricSubdivisionChainEndomorphism X
    (barycentricSubdivisionBoundaryCompatible X)

private noncomputable def prismChainHomotopyEquivOfHomotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    HomotopyEquiv (PrismChains (TopCat.of X))
      (PrismChains (TopCat.of Y)) where
  hom := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom e.toFun)
  inv := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    rw [← Functor.map_comp]
    let H := Classical.choice e.left_inv
    let H' : TopCat.Homotopy
        (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
        (𝟙 (TopCat.of X)) := H
    exact (TopCat.Homotopy.singularChainComplexFunctorObjMap H'
      (ModuleCat.of ℤ ℤ)).trans (_root_.Homotopy.ofEq
        (CategoryTheory.Functor.map_id
          ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
            (ModuleCat.of ℤ ℤ)) (TopCat.of X)))
  homotopyInvHomId := by
    rw [← Functor.map_comp]
    let H := Classical.choice e.right_inv
    let H' : TopCat.Homotopy
        (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun)
        (𝟙 (TopCat.of Y)) := H
    exact (TopCat.Homotopy.singularChainComplexFunctorObjMap H'
      (ModuleCat.of ℤ ℤ)).trans (_root_.Homotopy.ofEq
        (CategoryTheory.Functor.map_id
          ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
            (ModuleCat.of ℤ ℤ)) (TopCat.of Y)))

private noncomputable def prismChainsPUnitHomotopyEquivSingleZero :
    HomotopyEquiv (PrismChains (TopCat.of PUnit))
      ((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℕ) 0).obj
        (ModuleCat.of ℤ ℤ)) :=
  (HomotopyEquiv.ofIso
    ((AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
      (ModuleCat ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of PUnit)) ≪≫
      ChainComplex.alternatingConst.mapIso
        (coproductUniqueIso (fun _ : PUnit => ModuleCat.of ℤ ℤ)))).trans
    (ChainComplex.alternatingConstHomotopyEquiv (ModuleCat.of ℤ ℤ))

noncomputable def standardSimplexChainsHomotopyEquivSingleZero (n : ℕ) :
    HomotopyEquiv
      (PrismChains (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1)))))
      ((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.down ℕ) 0).obj
        (ModuleCat.of ℤ ℤ)) := by
  let e : ContinuousMap.HomotopyEquiv
      (Convexity.StdSimplex ℝ (Fin (n + 1))) PUnit :=
    (Classical.choice
      (ContractibleSpace.hequiv_unit (Convexity.StdSimplex ℝ (Fin (n + 1))))).trans
      (Homeomorph.homeomorphOfUnique Unit PUnit).toHomotopyEquiv
  exact (prismChainHomotopyEquivOfHomotopyEquiv e).trans
    prismChainsPUnitHomotopyEquivSingleZero

noncomputable def standardSimplexPositiveContraction (n : ℕ) :
    _root_.Homotopy
      (𝟙 (PrismChains (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))))
      ((standardSimplexChainsHomotopyEquivSingleZero n).hom ≫
        (standardSimplexChainsHomotopyEquivSingleZero n).inv) :=
  (standardSimplexChainsHomotopyEquivSingleZero n).homotopyHomInvId.symm

theorem standardSimplexProjection_f_succ (n k : ℕ) :
    (((standardSimplexChainsHomotopyEquivSingleZero n).hom ≫
      (standardSimplexChainsHomotopyEquivSingleZero n).inv).f (k + 1)) = 0 := by
  change (standardSimplexChainsHomotopyEquivSingleZero n).hom.f (k + 1) ≫
    (standardSimplexChainsHomotopyEquivSingleZero n).inv.f (k + 1) = 0
  rw [show (standardSimplexChainsHomotopyEquivSingleZero n).hom.f (k + 1) = 0 by
    apply (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.down ℕ) 0 (ModuleCat.of ℤ ℤ) (k + 1) (by omega)).eq_of_tgt]
  simp

theorem standardSimplexPositiveContraction_fillsCycle
    (n k : ℕ)
    (z : ModuleCat.of ℤ ℤ ⟶
      (PrismChains (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).X (k + 1))
    (hz : z ≫
      (PrismChains (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).d
        (k + 1) k = 0) :
    z ≫ (standardSimplexPositiveContraction n).hom (k + 1) (k + 2) ≫
        (PrismChains (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).d
          (k + 2) (k + 1) = z := by
  have h := congr_arg (fun q => z ≫ q)
    ((standardSimplexPositiveContraction n).comm (k + 1))
  rw [Homotopy.dNext_succ_chainComplex,
    Homotopy.prevD_chainComplex,
    standardSimplexProjection_f_succ] at h
  simp only [HomologicalComplex.id_f, Category.comp_id,
    Preadditive.comp_add, add_zero] at h
  rw [← Category.assoc, hz, zero_comp, zero_add] at h
  simpa only [Category.assoc, Nat.add_comm] using h.symm



noncomputable def standardSimplexIdentitySingularSimplex (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))) _⦋n⦌ :=
  ((TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1)))).toSSetObjEquiv _).symm
    (ContinuousMap.id _)


noncomputable def singularSimplexRealizationMap
    (X : TopCat) {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))) ⟶ X :=
  TopCat.ofHom (X.toSSetObjEquiv _ s)

@[simp]
theorem toSSet_map_standardSimplexIdentitySingularSimplex
    (X : TopCat) {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.map (singularSimplexRealizationMap X s)).app _
        (standardSimplexIdentitySingularSimplex n) = s := by
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro x
  rfl

theorem singularSimplexRealizationMap_naturality
    {X Y : TopCat} (f : X ⟶ Y) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularSimplexRealizationMap Y ((TopCat.toSSet.map f).app _ s) =
      singularSimplexRealizationMap X s ≫ f := by
  ext x
  rfl

theorem chainComplexMap_singularSimplexRealizationMap_naturality
    {X Y : TopCat} (f : X ⟶ Y) {n q : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (SSet.chainComplexMap
        (TopCat.toSSet.map (singularSimplexRealizationMap X s))
        (ModuleCat.of ℤ ℤ)).f q ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f)
        (ModuleCat.of ℤ ℤ)).f q =
      (SSet.chainComplexMap
        (TopCat.toSSet.map (singularSimplexRealizationMap Y
          ((TopCat.toSSet.map f).app _ s)))
        (ModuleCat.of ℤ ℤ)).f q := by
  rw [singularSimplexRealizationMap_naturality]
  rw [← HomologicalComplex.comp_f, ← Functor.map_comp,
    ← Functor.map_comp]

@[reassoc]
theorem ι_standardSimplex_comp_singularSimplexRealizationMap
    (X : TopCat) {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj
      (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).ιChainComplex
        (R := ModuleCat.of ℤ ℤ)
          (standardSimplexIdentitySingularSimplex n) ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (singularSimplexRealizationMap X s))
        (ModuleCat.of ℤ ℤ)).f n =
      (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s := by
  rw [SSet.ι_chainComplexMap_f,
    toSSet_map_standardSimplexIdentitySingularSimplex]


noncomputable def signedBarycentricSubdivisionDifference (X : TopCat) :
    PrismChains X ⟶ PrismChains X :=
  signedBarycentricSubdivisionChainEndomorphism X - 𝟙 _

theorem signedBarycentricSubdivisionDifference_naturality
    {X Y : TopCat} (f : X ⟶ Y) :
    signedBarycentricSubdivisionDifference X ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f ≫
        signedBarycentricSubdivisionDifference Y := by
  rw [signedBarycentricSubdivisionDifference,
    signedBarycentricSubdivisionDifference,
    Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id]
  congr 1
  exact barycentricSubdivisionChainEndomorphism_naturality f
    (barycentricSubdivisionBoundaryCompatible X)
    (barycentricSubdivisionBoundaryCompatible Y)

private noncomputable def successorPrismModelError
    (k : ℕ)
    (previous : ∀ X : TopCat, (PrismChains X).X k ⟶
      (PrismChains X).X (k + 1)) :
    ModuleCat.of ℤ ℤ ⟶
      (PrismChains
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (k + 2))))).X (k + 1) :=
  let Δ := TopCat.of (Convexity.StdSimplex ℝ (Fin (k + 2)))
  (TopCat.toSSet.obj Δ).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      (standardSimplexIdentitySingularSimplex (k + 1)) ≫
        (signedBarycentricSubdivisionDifference Δ).f (k + 1) -
    ((TopCat.toSSet.obj Δ).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        (standardSimplexIdentitySingularSimplex (k + 1)) ≫
      (PrismChains Δ).d (k + 1) k ≫ previous Δ)

noncomputable def barycentricSubdivisionPrismComponent :
    (n : ℕ) → (X : TopCat) →
      (PrismChains X).X n ⟶ (PrismChains X).X (n + 1) :=
  fun n => match n with
  | 0 => fun _ => 0
  | k + 1 => fun X =>
      Sigma.desc fun s =>
        successorPrismModelError k (barycentricSubdivisionPrismComponent k) ≫
          (standardSimplexPositiveContraction (k + 1)).hom
            (k + 1) (k + 2) ≫
          (SSet.chainComplexMap
            (TopCat.toSSet.map (singularSimplexRealizationMap X s))
            (ModuleCat.of ℤ ℤ)).f (k + 2)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem ι_barycentricSubdivisionPrismComponent_zero
    (X : TopCat) (s : (TopCat.toSSet.obj X) _⦋0⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s ≫
      barycentricSubdivisionPrismComponent 0 X = 0 := by
  change _ ≫ (0 : (PrismChains X).X 0 ⟶ (PrismChains X).X 1) = 0
  rw [comp_zero]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem ι_barycentricSubdivisionPrismComponent_succ
    (X : TopCat) (k : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s ≫
        barycentricSubdivisionPrismComponent (k + 1) X =
      successorPrismModelError k (barycentricSubdivisionPrismComponent k) ≫
        (standardSimplexPositiveContraction (k + 1)).hom
          (k + 1) (k + 2) ≫
        (SSet.chainComplexMap
          (TopCat.toSSet.map (singularSimplexRealizationMap X s))
          (ModuleCat.of ℤ ℤ)).f (k + 2) := by
  dsimp [barycentricSubdivisionPrismComponent, SSet.ιChainComplex]
  rw [Sigma.ι_comp_desc]

set_option backward.isDefEq.respectTransparency false in
theorem barycentricSubdivisionPrismComponent_naturality
    (n : ℕ) {X Y : TopCat} (f : X ⟶ Y) :
    barycentricSubdivisionPrismComponent n X ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f)
          (ModuleCat.of ℤ ℤ)).f (n + 1) =
      (SSet.chainComplexMap (TopCat.toSSet.map f)
          (ModuleCat.of ℤ ℤ)).f n ≫
        barycentricSubdivisionPrismComponent n Y := by
  induction n with
  | zero =>
      simp [barycentricSubdivisionPrismComponent]
  | succ k ih =>
      apply SSet.chainComplex_hom_ext
      intro s
      rw [← Category.assoc,
        ι_barycentricSubdivisionPrismComponent_succ]
      conv_rhs =>
        rw [← Category.assoc, SSet.ι_chainComplexMap_f,
          ι_barycentricSubdivisionPrismComponent_succ]
      simp only [Category.assoc]
      rw [chainComplexMap_singularSimplexRealizationMap_naturality]

set_option backward.isDefEq.respectTransparency false in
theorem ι_map_barycentricSubdivisionPrismComponent
    {A X : TopCat} (f : A ⟶ X) (n : ℕ)
    (t : (TopCat.toSSet.obj A) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.map f).app _ t) ≫
        barycentricSubdivisionPrismComponent n X =
      ((TopCat.toSSet.obj A).ιChainComplex (R := ModuleCat.of ℤ ℤ) t ≫
          barycentricSubdivisionPrismComponent n A) ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f)
          (ModuleCat.of ℤ ℤ)).f (n + 1) := by
  rw [← SSet.ι_chainComplexMap_f]
  simp only [Category.assoc]
  rw [← barycentricSubdivisionPrismComponent_naturality n f]

private noncomputable def barycentricSubdivisionPrismHomOfRel
    (X : TopCat) (i j : ℕ) (hji : (ComplexShape.down ℕ).Rel j i) :
    (PrismChains X).X i ⟶ (PrismChains X).X j := by
  have h : i + 1 = j := by simpa using hji
  subst j
  exact barycentricSubdivisionPrismComponent i X

@[simp]
private theorem barycentricSubdivisionPrismHomOfRel_succ
    (X : TopCat) (i : ℕ)
    (h : (ComplexShape.down ℕ).Rel (i + 1) i) :
    barycentricSubdivisionPrismHomOfRel X i (i + 1) h =
      barycentricSubdivisionPrismComponent i X := by
  unfold barycentricSubdivisionPrismHomOfRel
  rfl

noncomputable def barycentricSubdivisionPrismNullMap (X : TopCat) :
    PrismChains X ⟶ PrismChains X :=
  Homotopy.nullHomotopicMap'
    (barycentricSubdivisionPrismHomOfRel X)

theorem barycentricSubdivisionPrismNullMap_f_zero (X : TopCat) :
    (barycentricSubdivisionPrismNullMap X).f 0 = 0 := by
  rw [barycentricSubdivisionPrismNullMap,
    Homotopy.nullHomotopicMap'_f_of_not_rel_left
      (show (ComplexShape.down ℕ).Rel 1 0 by simp)
      (show ∀ l : ℕ, ¬(ComplexShape.down ℕ).Rel 0 l by simp)]
  rw [barycentricSubdivisionPrismHomOfRel_succ]
  change (0 : (PrismChains X).X 0 ⟶ (PrismChains X).X 1) ≫
    (PrismChains X).d 1 0 = 0
  simp

theorem barycentricSubdivisionPrismNullMap_f_succ
    (X : TopCat) (k : ℕ) :
    (barycentricSubdivisionPrismNullMap X).f (k + 1) =
      (PrismChains X).d (k + 1) k ≫
          barycentricSubdivisionPrismComponent k X +
        barycentricSubdivisionPrismComponent (k + 1) X ≫
          (PrismChains X).d (k + 2) (k + 1) := by
  rw [barycentricSubdivisionPrismNullMap,
    Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) by simp)
      (show (ComplexShape.down ℕ).Rel (k + 1) k by simp)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem successorPrismModelError_comp_d_eq_zero
    (k : ℕ)
    (ih : ∀ X : TopCat,
      (signedBarycentricSubdivisionDifference X).f k =
        (barycentricSubdivisionPrismNullMap X).f k) :
    successorPrismModelError k (barycentricSubdivisionPrismComponent k) ≫
      (PrismChains
        (TopCat.of (Convexity.StdSimplex ℝ (Fin (k + 2))))).d (k + 1) k = 0 := by
  let Δ := TopCat.of (Convexity.StdSimplex ℝ (Fin (k + 2)))
  let ιΔ : ModuleCat.of ℤ ℤ ⟶ (PrismChains Δ).X (k + 1) :=
    (TopCat.toSSet.obj Δ).ιChainComplex
      (R := ModuleCat.of ℤ ℤ)
      (standardSimplexIdentitySingularSimplex (k + 1))
  change ((ιΔ ≫ (signedBarycentricSubdivisionDifference Δ).f (k + 1)) -
      (ιΔ ≫ (PrismChains Δ).d (k + 1) k ≫
        barycentricSubdivisionPrismComponent k Δ)) ≫
        (PrismChains Δ).d (k + 1) k = 0
  rw [Preadditive.sub_comp]
  simp only [Category.assoc]
  rw [(signedBarycentricSubdivisionDifference Δ).comm (k + 1) k,
    ih Δ]
  rw [← (barycentricSubdivisionPrismNullMap Δ).comm (k + 1) k]
  rw [barycentricSubdivisionPrismNullMap_f_succ]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [(PrismChains Δ).d_comp_d]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem signedBarycentricSubdivisionDifference_f_eq_prismNullMap_f
    (n : ℕ) (X : TopCat) :
    (signedBarycentricSubdivisionDifference X).f n =
      (barycentricSubdivisionPrismNullMap X).f n := by
  induction n generalizing X with
  | zero =>
      rw [barycentricSubdivisionPrismNullMap_f_zero]
      simp [signedBarycentricSubdivisionDifference,
        signedBarycentricSubdivisionChainEndomorphism,
        barycentricSubdivisionChainEndomorphism_f_zero]
  | succ k ih =>
      rw [barycentricSubdivisionPrismNullMap_f_succ]
      apply SSet.chainComplex_hom_ext
      intro s
      rw [Preadditive.comp_add]
      let Δ := TopCat.of (Convexity.StdSimplex ℝ (Fin (k + 1 + 1)))
      let F : PrismChains Δ ⟶ PrismChains X :=
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map (singularSimplexRealizationMap X s)
      let ιΔ : ModuleCat.of ℤ ℤ ⟶ (PrismChains Δ).X (k + 1) :=
        (TopCat.toSSet.obj Δ).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          (standardSimplexIdentitySingularSimplex (k + 1))
      let z : ModuleCat.of ℤ ℤ ⟶ (PrismChains Δ).X (k + 1) :=
        successorPrismModelError k
          (barycentricSubdivisionPrismComponent k)
      have hι : ιΔ ≫ F.f (k + 1) =
          (TopCat.toSSet.obj X).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) s := by
        exact ι_standardSimplex_comp_singularSimplexRealizationMap X s
      have hdiff :
          (signedBarycentricSubdivisionDifference Δ).f (k + 1) ≫
              F.f (k + 1) =
            F.f (k + 1) ≫
              (signedBarycentricSubdivisionDifference X).f (k + 1) := by
        have h := congr_arg (fun q => q.f (k + 1))
          (signedBarycentricSubdivisionDifference_naturality
            (singularSimplexRealizationMap X s))
        simpa only [HomologicalComplex.comp_f] using h
      have hlower :
          (TopCat.toSSet.obj X).ιChainComplex
                (R := ModuleCat.of ℤ ℤ) s ≫
              (PrismChains X).d (k + 1) k ≫
              barycentricSubdivisionPrismComponent k X =
            (ιΔ ≫ (PrismChains Δ).d (k + 1) k ≫
                barycentricSubdivisionPrismComponent k Δ) ≫
              F.f (k + 1) := by
        have hnat :
            F.f k ≫ barycentricSubdivisionPrismComponent k X =
              barycentricSubdivisionPrismComponent k Δ ≫ F.f (k + 1) := by
          change
            (SSet.chainComplexMap
                (TopCat.toSSet.map (singularSimplexRealizationMap X s))
                (ModuleCat.of ℤ ℤ)).f k ≫
                  barycentricSubdivisionPrismComponent k X =
              barycentricSubdivisionPrismComponent k
                  (TopCat.of (Convexity.StdSimplex ℝ (Fin (k + 1 + 1)))) ≫
                (SSet.chainComplexMap
                  (TopCat.toSSet.map (singularSimplexRealizationMap X s))
                  (ModuleCat.of ℤ ℤ)).f (k + 1)
          exact (barycentricSubdivisionPrismComponent_naturality k
            (singularSimplexRealizationMap X s)).symm
        calc
          _ = (ιΔ ≫ F.f (k + 1)) ≫
                (PrismChains X).d (k + 1) k ≫
                barycentricSubdivisionPrismComponent k X := by rw [hι]
          _ = ιΔ ≫ (F.f (k + 1) ≫
                (PrismChains X).d (k + 1) k) ≫
                barycentricSubdivisionPrismComponent k X := by
              simp only [Category.assoc]
          _ = ιΔ ≫ ((PrismChains Δ).d (k + 1) k ≫ F.f k) ≫
                barycentricSubdivisionPrismComponent k X := by
              rw [F.comm (k + 1) k]
          _ = ιΔ ≫ (PrismChains Δ).d (k + 1) k ≫
                (F.f k ≫ barycentricSubdivisionPrismComponent k X) := by
              simp only [Category.assoc]
          _ = (ιΔ ≫ (PrismChains Δ).d (k + 1) k ≫
                barycentricSubdivisionPrismComponent k Δ) ≫
                F.f (k + 1) := by rw [hnat]; simp only [Category.assoc]
      have hz : z ≫ (PrismChains Δ).d (k + 1) k = 0 := by
        exact successorPrismModelError_comp_d_eq_zero k ih
      have hfillF :
          z ≫ (standardSimplexPositiveContraction (k + 1)).hom
                (k + 1) (k + 2) ≫
              (PrismChains Δ).d (k + 2) (k + 1) ≫ F.f (k + 1) =
            z ≫ F.f (k + 1) := by
        have h := congr_arg (fun q => q ≫ F.f (k + 1))
          (standardSimplexPositiveContraction_fillsCycle (k + 1) k z hz)
        simpa only [Category.assoc] using h
      have hupper :
          (TopCat.toSSet.obj X).ιChainComplex
                (R := ModuleCat.of ℤ ℤ) s ≫
              barycentricSubdivisionPrismComponent (k + 1) X ≫
              (PrismChains X).d (k + 2) (k + 1) =
            z ≫ F.f (k + 1) := by
        have hprism :
            (TopCat.toSSet.obj X).ιChainComplex
                  (R := ModuleCat.of ℤ ℤ) s ≫
                barycentricSubdivisionPrismComponent (k + 1) X =
              z ≫ (standardSimplexPositiveContraction (k + 1)).hom
                    (k + 1) (k + 2) ≫ F.f (k + 2) := by
          exact ι_barycentricSubdivisionPrismComponent_succ X k s
        calc
          _ = ((TopCat.toSSet.obj X).ιChainComplex
                    (R := ModuleCat.of ℤ ℤ) s ≫
                  barycentricSubdivisionPrismComponent (k + 1) X) ≫
                (PrismChains X).d (k + 2) (k + 1) := by
              simp only [Category.assoc]
          _ = (z ≫ (standardSimplexPositiveContraction (k + 1)).hom
                    (k + 1) (k + 2) ≫ F.f (k + 2)) ≫
                (PrismChains X).d (k + 2) (k + 1) := by rw [hprism]
          _ = z ≫ (standardSimplexPositiveContraction (k + 1)).hom
                    (k + 1) (k + 2) ≫
                (F.f (k + 2) ≫
                  (PrismChains X).d (k + 2) (k + 1)) := by
              simp only [Category.assoc]
          _ = z ≫ (standardSimplexPositiveContraction (k + 1)).hom
                    (k + 1) (k + 2) ≫
                ((PrismChains Δ).d (k + 2) (k + 1) ≫ F.f (k + 1)) := by
              rw [F.comm (k + 2) (k + 1)]
          _ = z ≫ F.f (k + 1) := hfillF
      have hdecomp :
          ιΔ ≫ (signedBarycentricSubdivisionDifference Δ).f (k + 1) =
            (ιΔ ≫ (PrismChains Δ).d (k + 1) k ≫
                barycentricSubdivisionPrismComponent k Δ) + z := by
        dsimp [z, successorPrismModelError]
        abel
      calc
        (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) s ≫
            (signedBarycentricSubdivisionDifference X).f (k + 1) =
          (ιΔ ≫ (signedBarycentricSubdivisionDifference Δ).f (k + 1)) ≫
            F.f (k + 1) := by
              rw [Category.assoc, hdiff, ← Category.assoc, hι]
        _ = ((ιΔ ≫ (PrismChains Δ).d (k + 1) k ≫
                barycentricSubdivisionPrismComponent k Δ) + z) ≫
              F.f (k + 1) := by rw [hdecomp]
        _ = (ιΔ ≫ (PrismChains Δ).d (k + 1) k ≫
                barycentricSubdivisionPrismComponent k Δ) ≫ F.f (k + 1) +
              z ≫ F.f (k + 1) := by rw [Preadditive.add_comp]
        _ = (TopCat.toSSet.obj X).ιChainComplex
                (R := ModuleCat.of ℤ ℤ) s ≫
              (PrismChains X).d (k + 1) k ≫
                barycentricSubdivisionPrismComponent k X +
            (TopCat.toSSet.obj X).ιChainComplex
                (R := ModuleCat.of ℤ ℤ) s ≫
              barycentricSubdivisionPrismComponent (k + 1) X ≫
                (PrismChains X).d (k + 2) (k + 1) := by
          rw [hlower, hupper]

theorem signedBarycentricSubdivisionDifference_eq_prismNullMap
    (X : TopCat) :
    signedBarycentricSubdivisionDifference X =
      barycentricSubdivisionPrismNullMap X := by
  apply HomologicalComplex.hom_ext
  intro n
  exact signedBarycentricSubdivisionDifference_f_eq_prismNullMap_f n X

noncomputable def signedBarycentricSubdivisionDifferenceNullHomotopy
    (X : TopCat) :
    _root_.Homotopy (signedBarycentricSubdivisionDifference X) 0 :=
  (_root_.Homotopy.ofEq
      (signedBarycentricSubdivisionDifference_eq_prismNullMap X)).trans
    (_root_.Homotopy.nullHomotopy'
      (barycentricSubdivisionPrismHomOfRel X))

noncomputable def signedBarycentricSubdivisionChainHomotopy
    (X : TopCat) :
    _root_.Homotopy (signedBarycentricSubdivisionChainEndomorphism X)
      (𝟙 (PrismChains X)) :=
  _root_.Homotopy.equivSubZero.symm
    (signedBarycentricSubdivisionDifferenceNullHomotopy X)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SubdivisionPrism.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SmallChainsPrism.lean ======
section


set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits
open Simplicial
open scoped Simplicial

namespace DifferentialGeometry.Topology.SphereSeparation

private noncomputable abbrev AmbientChains (X : TopCat) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  integerSingularChainComplex X

noncomputable def leftToSmallSingularSubcomplex
    (X : TopCat) (V W : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ⟶ (smallSingularSubcomplex X V W : SSet) :=
  SSet.Subcomplex.lift
    (TopCat.toSSet.map (topologicalSubspaceInclusion V))
    (show SSet.Subcomplex.range
          (TopCat.toSSet.map (topologicalSubspaceInclusion V)) ≤
        smallSingularSubcomplex X V W by
      exact le_sup_left)

noncomputable def rightToSmallSingularSubcomplex
    (X : TopCat) (V W : Set X) :
    TopCat.toSSet.obj (TopCat.of W) ⟶ (smallSingularSubcomplex X V W : SSet) :=
  SSet.Subcomplex.lift
    (TopCat.toSSet.map (topologicalSubspaceInclusion W))
    (show SSet.Subcomplex.range
          (TopCat.toSSet.map (topologicalSubspaceInclusion W)) ≤
        smallSingularSubcomplex X V W by
      exact le_sup_right)

@[reassoc (attr := simp)]
theorem leftToSmallSingularSubcomplex_comp_inclusion
    (X : TopCat) (V W : Set X) :
    leftToSmallSingularSubcomplex X V W ≫
        (smallSingularSubcomplex X V W).ι =
      TopCat.toSSet.map (topologicalSubspaceInclusion V) := by
  exact SSet.Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem rightToSmallSingularSubcomplex_comp_inclusion
    (X : TopCat) (V W : Set X) :
    rightToSmallSingularSubcomplex X V W ≫
        (smallSingularSubcomplex X V W).ι =
      TopCat.toSSet.map (topologicalSubspaceInclusion W) := by
  exact SSet.Subcomplex.lift_ι _ _


noncomputable def smallBarycentricPiece
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (smallSingularSubcomplex X V W : SSet) _⦋n⦌ := by
  refine ⟨barycentricPieceOfSingularSimplex X s.1 σ, ?_⟩
  rcases s.2 with hs | hs
  · rcases hs with ⟨t, ht⟩
    apply Or.inl
    refine ⟨barycentricPieceOfSingularSimplex (TopCat.of V) t σ, ?_⟩
    rw [barycentricPieceOfSingularSimplex_naturality, ht]
  · rcases hs with ⟨t, ht⟩
    apply Or.inr
    refine ⟨barycentricPieceOfSingularSimplex (TopCat.of W) t σ, ?_⟩
    rw [barycentricPieceOfSingularSimplex_naturality, ht]

@[simp]
theorem smallBarycentricPiece_val
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (smallBarycentricPiece X V W s σ).1 =
      barycentricPieceOfSingularSimplex X s.1 σ :=
  rfl

noncomputable def smallBarycentricSubdivisionDegreeMap
    (X : TopCat) (V W : Set X) (n : ℕ) :
    (smallSingularChainComplex X V W).X n ⟶
      (smallSingularChainComplex X V W).X n :=
  Sigma.desc fun s =>
    ∑ σ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign σ : ℤ) •
        (smallSingularSubcomplex X V W : SSet).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) (smallBarycentricPiece X V W s σ)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem ιChainComplex_smallBarycentricSubdivisionDegreeMap
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌) :
    (smallSingularSubcomplex X V W : SSet).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s ≫
        smallBarycentricSubdivisionDegreeMap X V W n =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          (smallSingularSubcomplex X V W : SSet).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) (smallBarycentricPiece X V W s σ) := by
  dsimp [smallBarycentricSubdivisionDegreeMap, SSet.ιChainComplex]
  rw [Sigma.ι_comp_desc]

set_option backward.isDefEq.respectTransparency false in
theorem smallBarycentricSubdivisionDegreeMap_comp_inclusion
    (X : TopCat) (V W : Set X) (n : ℕ) :
    smallBarycentricSubdivisionDegreeMap X V W n ≫
        (smallSingularChainInclusion X V W).f n =
      (smallSingularChainInclusion X V W).f n ≫
        (signedBarycentricSubdivisionChainEndomorphism X).f n := by
  change smallBarycentricSubdivisionDegreeMap X V W n ≫
        (SSet.chainComplexMap (smallSingularSubcomplex X V W).ι
          (ModuleCat.of ℤ ℤ)).f n =
      (SSet.chainComplexMap (smallSingularSubcomplex X V W).ι
          (ModuleCat.of ℤ ℤ)).f n ≫
        barycentricSubdivisionDegreeMap X n
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc,
    ιChainComplex_smallBarycentricSubdivisionDegreeMap,
    Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f]
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  rw [ιChainComplex_barycentricSubdivisionDegreeMap]
  apply Finset.sum_congr rfl
  intro σ _
  congr 2

noncomputable def smallBarycentricSubdivisionChainEndomorphism
    (X : TopCat) (V W : Set X) :
    smallSingularChainComplex X V W ⟶
      smallSingularChainComplex X V W where
  f n := smallBarycentricSubdivisionDegreeMap X V W n
  comm' i j hij := by
    obtain rfl : i = j + 1 := by simpa using hij.symm
    let _ : Mono (smallSingularChainInclusion X V W) :=
      mono_smallSingularChainInclusion X V W
    apply (cancel_mono ((smallSingularChainInclusion X V W).f j)).1
    calc
      (smallBarycentricSubdivisionDegreeMap X V W (j + 1) ≫
          (smallSingularChainComplex X V W).d (j + 1) j) ≫
            (smallSingularChainInclusion X V W).f j =
        smallBarycentricSubdivisionDegreeMap X V W (j + 1) ≫
          ((smallSingularChainComplex X V W).d (j + 1) j ≫
            (smallSingularChainInclusion X V W).f j) := by
              simp only [Category.assoc]
      _ = smallBarycentricSubdivisionDegreeMap X V W (j + 1) ≫
          ((smallSingularChainInclusion X V W).f (j + 1) ≫
            (integerSingularChainComplex X).d (j + 1) j) := by
              rw [← (smallSingularChainInclusion X V W).comm (j + 1) j]
      _ = (smallBarycentricSubdivisionDegreeMap X V W (j + 1) ≫
            (smallSingularChainInclusion X V W).f (j + 1)) ≫
          (integerSingularChainComplex X).d (j + 1) j := by
              simp only [Category.assoc]
      _ = ((smallSingularChainInclusion X V W).f (j + 1) ≫
            (signedBarycentricSubdivisionChainEndomorphism X).f (j + 1)) ≫
          (integerSingularChainComplex X).d (j + 1) j := by
              rw [smallBarycentricSubdivisionDegreeMap_comp_inclusion]
      _ = (smallSingularChainInclusion X V W).f (j + 1) ≫
          ((signedBarycentricSubdivisionChainEndomorphism X).f (j + 1) ≫
            (integerSingularChainComplex X).d (j + 1) j) := by
              simp only [Category.assoc]
      _ = (smallSingularChainInclusion X V W).f (j + 1) ≫
          ((integerSingularChainComplex X).d (j + 1) j ≫
            (signedBarycentricSubdivisionChainEndomorphism X).f j) := by
              rw [(signedBarycentricSubdivisionChainEndomorphism X).comm
                (j + 1) j]
      _ = ((smallSingularChainInclusion X V W).f (j + 1) ≫
            (integerSingularChainComplex X).d (j + 1) j) ≫
          (signedBarycentricSubdivisionChainEndomorphism X).f j := by
              simp only [Category.assoc]
      _ = ((smallSingularChainComplex X V W).d (j + 1) j ≫
            (smallSingularChainInclusion X V W).f j) ≫
          (signedBarycentricSubdivisionChainEndomorphism X).f j := by
              rw [(smallSingularChainInclusion X V W).comm (j + 1) j]
      _ = (smallSingularChainComplex X V W).d (j + 1) j ≫
          ((smallSingularChainInclusion X V W).f j ≫
            (signedBarycentricSubdivisionChainEndomorphism X).f j) := by
              simp only [Category.assoc]
      _ = (smallSingularChainComplex X V W).d (j + 1) j ≫
          (smallBarycentricSubdivisionDegreeMap X V W j ≫
            (smallSingularChainInclusion X V W).f j) := by
              rw [smallBarycentricSubdivisionDegreeMap_comp_inclusion]
      _ = ((smallSingularChainComplex X V W).d (j + 1) j ≫
            smallBarycentricSubdivisionDegreeMap X V W j) ≫
          (smallSingularChainInclusion X V W).f j := by
              simp only [Category.assoc]

theorem smallBarycentricSubdivisionChainEndomorphism_comp_inclusion
    (X : TopCat) (V W : Set X) :
    smallBarycentricSubdivisionChainEndomorphism X V W ≫
        smallSingularChainInclusion X V W =
      smallSingularChainInclusion X V W ≫
        signedBarycentricSubdivisionChainEndomorphism X := by
  apply HomologicalComplex.hom_ext
  intro n
  exact smallBarycentricSubdivisionDegreeMap_comp_inclusion X V W n



noncomputable def leftToSmallSingularChainMap
    (X : TopCat) (V W : Set X) :
    AmbientChains (TopCat.of V) ⟶ smallSingularChainComplex X V W :=
  SSet.chainComplexMap (leftToSmallSingularSubcomplex X V W)
    (ModuleCat.of ℤ ℤ)

noncomputable def rightToSmallSingularChainMap
    (X : TopCat) (V W : Set X) :
    AmbientChains (TopCat.of W) ⟶ smallSingularChainComplex X V W :=
  SSet.chainComplexMap (rightToSmallSingularSubcomplex X V W)
    (ModuleCat.of ℤ ℤ)

@[reassoc (attr := simp)]
theorem leftToSmallSingularChainMap_comp_inclusion
    (X : TopCat) (V W : Set X) :
    leftToSmallSingularChainMap X V W ≫
        smallSingularChainInclusion X V W =
      integerSingularChainMap (topologicalSubspaceInclusion V) := by
  change ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map
        (leftToSmallSingularSubcomplex X V W) ≫
      ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map
        (smallSingularSubcomplex X V W).ι =
    ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj
      (ModuleCat.of ℤ ℤ)).map
      (TopCat.toSSet.map (topologicalSubspaceInclusion V))
  rw [← Functor.map_comp, leftToSmallSingularSubcomplex_comp_inclusion]

@[reassoc (attr := simp)]
theorem rightToSmallSingularChainMap_comp_inclusion
    (X : TopCat) (V W : Set X) :
    rightToSmallSingularChainMap X V W ≫
        smallSingularChainInclusion X V W =
      integerSingularChainMap (topologicalSubspaceInclusion W) := by
  change ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map
        (rightToSmallSingularSubcomplex X V W) ≫
      ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map
        (smallSingularSubcomplex X V W).ι =
    ((SSet.chainComplexFunctor (ModuleCat ℤ)).obj
      (ModuleCat.of ℤ ℤ)).map
      (TopCat.toSSet.map (topologicalSubspaceInclusion W))
  rw [← Functor.map_comp, rightToSmallSingularSubcomplex_comp_inclusion]

private def SmallSimplexFactorsLeftOf
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌) : Prop :=
  ∃ t : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌,
    (TopCat.toSSet.map (topologicalSubspaceInclusion V)).app _ t = s.1

private def SmallSimplexFactorsRightOf
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌) : Prop :=
  ∃ t : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌,
    (TopCat.toSSet.map (topologicalSubspaceInclusion W)).app _ t = s.1

private theorem smallSimplex_factors_left_or_right
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌) :
    SmallSimplexFactorsLeftOf X V W s ∨
      SmallSimplexFactorsRightOf X V W s :=
  s.2

noncomputable def smallBarycentricSubdivisionPrismGenerator
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (smallSingularChainComplex X V W).X (n + 1) := by
  classical
  exact if hV : SmallSimplexFactorsLeftOf X V W s then
    let t := Classical.choose hV
    (TopCat.toSSet.obj (TopCat.of V)).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) t ≫
      barycentricSubdivisionPrismComponent n (TopCat.of V) ≫
      (leftToSmallSingularChainMap X V W).f (n + 1)
  else
    let hW : SmallSimplexFactorsRightOf X V W s := by
      rcases smallSimplex_factors_left_or_right X V W s with h | h
      · exact False.elim (hV h)
      · exact h
    let t := Classical.choose hW
    (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) t ≫
      barycentricSubdivisionPrismComponent n (TopCat.of W) ≫
      (rightToSmallSingularChainMap X V W).f (n + 1)

set_option backward.isDefEq.respectTransparency false in
theorem smallBarycentricSubdivisionPrismGenerator_comp_inclusion
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌) :
    smallBarycentricSubdivisionPrismGenerator X V W s ≫
        (smallSingularChainInclusion X V W).f (n + 1) =
      (TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s.1 ≫
        barycentricSubdivisionPrismComponent n X := by
  classical
  by_cases hV : SmallSimplexFactorsLeftOf X V W s
  · rw [smallBarycentricSubdivisionPrismGenerator, dite_eq_left hV]
    have ht :
        (TopCat.toSSet.map (topologicalSubspaceInclusion V)).app _
            (Classical.choose hV) =
          s.1 := Classical.choose_spec hV
    have hcomp := HomologicalComplex.congr_hom
      (leftToSmallSingularChainMap_comp_inclusion X V W) (n + 1)
    have hcomp' :
        (leftToSmallSingularChainMap X V W).f (n + 1) ≫
            (smallSingularChainInclusion X V W).f (n + 1) =
          (integerSingularChainMap
            (topologicalSubspaceInclusion V)).f (n + 1) := by
      simpa only [HomologicalComplex.comp_f] using hcomp
    calc
      _ = ((TopCat.toSSet.obj (TopCat.of V)).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) (Classical.choose hV) ≫
            barycentricSubdivisionPrismComponent n (TopCat.of V)) ≫
          ((leftToSmallSingularChainMap X V W).f (n + 1) ≫
            (smallSingularChainInclusion X V W).f (n + 1)) := by
              simp only [Category.assoc]
      _ = ((TopCat.toSSet.obj (TopCat.of V)).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) (Classical.choose hV) ≫
            barycentricSubdivisionPrismComponent n (TopCat.of V)) ≫
          (integerSingularChainMap
            (topologicalSubspaceInclusion V)).f (n + 1) := by rw [hcomp']
      _ = (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
                ((TopCat.toSSet.map
                  (topologicalSubspaceInclusion V)).app _
                    (Classical.choose hV)) ≫
            barycentricSubdivisionPrismComponent n X :=
          (ι_map_barycentricSubdivisionPrismComponent
            (topologicalSubspaceInclusion V) n (Classical.choose hV)).symm
      _ = _ := by rw [ht]
  · rw [smallBarycentricSubdivisionPrismGenerator, dite_eq_right hV]
    let hW : SmallSimplexFactorsRightOf X V W s := by
      rcases smallSimplex_factors_left_or_right X V W s with h | h
      · exact False.elim (hV h)
      · exact h
    have ht :
        (TopCat.toSSet.map (topologicalSubspaceInclusion W)).app _
            (Classical.choose hW) =
          s.1 := Classical.choose_spec hW
    have hcomp := HomologicalComplex.congr_hom
      (rightToSmallSingularChainMap_comp_inclusion X V W) (n + 1)
    have hcomp' :
        (rightToSmallSingularChainMap X V W).f (n + 1) ≫
            (smallSingularChainInclusion X V W).f (n + 1) =
          (integerSingularChainMap
            (topologicalSubspaceInclusion W)).f (n + 1) := by
      simpa only [HomologicalComplex.comp_f] using hcomp
    calc
      _ = ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) (Classical.choose hW) ≫
            barycentricSubdivisionPrismComponent n (TopCat.of W)) ≫
          ((rightToSmallSingularChainMap X V W).f (n + 1) ≫
            (smallSingularChainInclusion X V W).f (n + 1)) := by
              simp only [Category.assoc]
      _ = ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) (Classical.choose hW) ≫
            barycentricSubdivisionPrismComponent n (TopCat.of W)) ≫
          (integerSingularChainMap
            (topologicalSubspaceInclusion W)).f (n + 1) := by rw [hcomp']
      _ = (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
                ((TopCat.toSSet.map
                  (topologicalSubspaceInclusion W)).app _
                    (Classical.choose hW)) ≫
            barycentricSubdivisionPrismComponent n X :=
          (ι_map_barycentricSubdivisionPrismComponent
            (topologicalSubspaceInclusion W) n (Classical.choose hW)).symm
      _ = _ := by rw [ht]

noncomputable def smallBarycentricSubdivisionPrismComponent
    (X : TopCat) (V W : Set X) (n : ℕ) :
    (smallSingularChainComplex X V W).X n ⟶
      (smallSingularChainComplex X V W).X (n + 1) :=
  Sigma.desc fun s =>
    smallBarycentricSubdivisionPrismGenerator X V W s

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem ι_smallBarycentricSubdivisionPrismComponent
    (X : TopCat) (V W : Set X) {n : ℕ}
    (s : (smallSingularSubcomplex X V W : SSet) _⦋n⦌) :
    (smallSingularSubcomplex X V W : SSet).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s ≫
        smallBarycentricSubdivisionPrismComponent X V W n =
      smallBarycentricSubdivisionPrismGenerator X V W s := by
  dsimp [smallBarycentricSubdivisionPrismComponent, SSet.ιChainComplex]
  rw [Sigma.ι_comp_desc]

set_option backward.isDefEq.respectTransparency false in
theorem smallBarycentricSubdivisionPrismComponent_comp_inclusion
    (X : TopCat) (V W : Set X) (n : ℕ) :
    smallBarycentricSubdivisionPrismComponent X V W n ≫
        (smallSingularChainInclusion X V W).f (n + 1) =
      (smallSingularChainInclusion X V W).f n ≫
        barycentricSubdivisionPrismComponent n X := by
  apply SSet.chainComplex_hom_ext
  intro s
  have hι :
      (smallSingularSubcomplex X V W : SSet).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) s ≫
          (smallSingularChainInclusion X V W).f n =
        (TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ) s.1 := by
    change (smallSingularSubcomplex X V W : SSet).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) s ≫
          (SSet.chainComplexMap (smallSingularSubcomplex X V W).ι
            (ModuleCat.of ℤ ℤ)).f n = _
    rw [SSet.ι_chainComplexMap_f]
    rfl
  rw [← Category.assoc, ι_smallBarycentricSubdivisionPrismComponent,
    smallBarycentricSubdivisionPrismGenerator_comp_inclusion]
  rw [← Category.assoc, hι]

private noncomputable def smallBarycentricSubdivisionPrismHomOfRel
    (X : TopCat) (V W : Set X) (i j : ℕ)
    (hji : (ComplexShape.down ℕ).Rel j i) :
    (smallSingularChainComplex X V W).X i ⟶
      (smallSingularChainComplex X V W).X j := by
  have h : i + 1 = j := by simpa using hji
  subst j
  exact smallBarycentricSubdivisionPrismComponent X V W i

@[simp]
private theorem smallBarycentricSubdivisionPrismHomOfRel_succ
    (X : TopCat) (V W : Set X) (i : ℕ)
    (h : (ComplexShape.down ℕ).Rel (i + 1) i) :
    smallBarycentricSubdivisionPrismHomOfRel X V W i (i + 1) h =
      smallBarycentricSubdivisionPrismComponent X V W i := by
  unfold smallBarycentricSubdivisionPrismHomOfRel
  rfl

noncomputable def smallBarycentricSubdivisionPrismNullMap
    (X : TopCat) (V W : Set X) :
    smallSingularChainComplex X V W ⟶
      smallSingularChainComplex X V W :=
  _root_.Homotopy.nullHomotopicMap'
    (smallBarycentricSubdivisionPrismHomOfRel X V W)

private noncomputable def ambientBarycentricSubdivisionPrismHomOfRel
    (X : TopCat) (i j : ℕ)
    (hji : (ComplexShape.down ℕ).Rel j i) :
    (AmbientChains X).X i ⟶ (AmbientChains X).X j := by
  have h : i + 1 = j := by simpa using hji
  subst j
  exact barycentricSubdivisionPrismComponent i X

@[simp]
private theorem ambientBarycentricSubdivisionPrismHomOfRel_succ
    (X : TopCat) (i : ℕ)
    (h : (ComplexShape.down ℕ).Rel (i + 1) i) :
    ambientBarycentricSubdivisionPrismHomOfRel X i (i + 1) h =
      barycentricSubdivisionPrismComponent i X := by
  unfold ambientBarycentricSubdivisionPrismHomOfRel
  rfl

private noncomputable def ambientBarycentricSubdivisionPrismNullMap
    (X : TopCat) : AmbientChains X ⟶ AmbientChains X :=
  _root_.Homotopy.nullHomotopicMap'
    (ambientBarycentricSubdivisionPrismHomOfRel X)

set_option backward.isDefEq.respectTransparency false in
private theorem ambientBarycentricSubdivisionPrismComponent_zero
    (X : TopCat) : barycentricSubdivisionPrismComponent 0 X = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [ι_barycentricSubdivisionPrismComponent_zero]
  rw [comp_zero]

private theorem ambientBarycentricSubdivisionPrismNullMap_f_zero
    (X : TopCat) :
    (ambientBarycentricSubdivisionPrismNullMap X).f 0 = 0 := by
  rw [ambientBarycentricSubdivisionPrismNullMap,
    _root_.Homotopy.nullHomotopicMap'_f_of_not_rel_left
      (show (ComplexShape.down ℕ).Rel 1 0 by simp)
      (show ∀ l : ℕ, ¬(ComplexShape.down ℕ).Rel 0 l by simp)]
  rw [ambientBarycentricSubdivisionPrismHomOfRel_succ,
    ambientBarycentricSubdivisionPrismComponent_zero]
  simp

private theorem ambientBarycentricSubdivisionPrismNullMap_f_succ
    (X : TopCat) (k : ℕ) :
    (ambientBarycentricSubdivisionPrismNullMap X).f (k + 1) =
      (AmbientChains X).d (k + 1) k ≫
          barycentricSubdivisionPrismComponent k X +
        barycentricSubdivisionPrismComponent (k + 1) X ≫
          (AmbientChains X).d (k + 2) (k + 1) := by
  rw [ambientBarycentricSubdivisionPrismNullMap,
    _root_.Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) by simp)
      (show (ComplexShape.down ℕ).Rel (k + 1) k by simp)]
  rfl

private theorem ambientBarycentricSubdivisionPrismNullMap_eq
    (X : TopCat) :
    ambientBarycentricSubdivisionPrismNullMap X =
      barycentricSubdivisionPrismNullMap X := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero =>
      rw [ambientBarycentricSubdivisionPrismNullMap_f_zero,
        barycentricSubdivisionPrismNullMap_f_zero]
  | succ k =>
      rw [ambientBarycentricSubdivisionPrismNullMap_f_succ,
        barycentricSubdivisionPrismNullMap_f_succ]

set_option backward.isDefEq.respectTransparency false in
private theorem smallBarycentricSubdivisionPrismHomOfRel_comp_inclusion
    (X : TopCat) (V W : Set X) (i j : ℕ)
    (hji : (ComplexShape.down ℕ).Rel j i) :
    smallBarycentricSubdivisionPrismHomOfRel X V W i j hji ≫
        (smallSingularChainInclusion X V W).f j =
      (smallSingularChainInclusion X V W).f i ≫
        ambientBarycentricSubdivisionPrismHomOfRel X i j hji := by
  have h : i + 1 = j := by simpa using hji
  subst j
  change smallBarycentricSubdivisionPrismComponent X V W i ≫
      (smallSingularChainInclusion X V W).f (i + 1) =
    (smallSingularChainInclusion X V W).f i ≫
      barycentricSubdivisionPrismComponent i X
  exact smallBarycentricSubdivisionPrismComponent_comp_inclusion X V W i

theorem smallBarycentricSubdivisionPrismNullMap_comp_inclusion
    (X : TopCat) (V W : Set X) :
    smallBarycentricSubdivisionPrismNullMap X V W ≫
        smallSingularChainInclusion X V W =
      smallSingularChainInclusion X V W ≫
        barycentricSubdivisionPrismNullMap X := by
  rw [← ambientBarycentricSubdivisionPrismNullMap_eq]
  rw [smallBarycentricSubdivisionPrismNullMap,
    ambientBarycentricSubdivisionPrismNullMap,
    _root_.Homotopy.nullHomotopicMap'_comp,
    _root_.Homotopy.comp_nullHomotopicMap']
  congr
  funext i j hji
  exact smallBarycentricSubdivisionPrismHomOfRel_comp_inclusion
    X V W i j hji


noncomputable def smallBarycentricSubdivisionDifference
    (X : TopCat) (V W : Set X) :
    smallSingularChainComplex X V W ⟶
      smallSingularChainComplex X V W :=
  smallBarycentricSubdivisionChainEndomorphism X V W - 𝟙 _

theorem smallBarycentricSubdivisionDifference_comp_inclusion
    (X : TopCat) (V W : Set X) :
    smallBarycentricSubdivisionDifference X V W ≫
        smallSingularChainInclusion X V W =
      smallSingularChainInclusion X V W ≫
        signedBarycentricSubdivisionDifference X := by
  rw [smallBarycentricSubdivisionDifference,
    signedBarycentricSubdivisionDifference,
    Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id,
    smallBarycentricSubdivisionChainEndomorphism_comp_inclusion]

theorem smallBarycentricSubdivisionDifference_eq_prismNullMap
    (X : TopCat) (V W : Set X) :
    smallBarycentricSubdivisionDifference X V W =
      smallBarycentricSubdivisionPrismNullMap X V W := by
  let _ : Mono (smallSingularChainInclusion X V W) :=
    mono_smallSingularChainInclusion X V W
  apply (cancel_mono (smallSingularChainInclusion X V W)).1
  rw [smallBarycentricSubdivisionDifference_comp_inclusion,
    smallBarycentricSubdivisionPrismNullMap_comp_inclusion,
    signedBarycentricSubdivisionDifference_eq_prismNullMap]

noncomputable def smallBarycentricSubdivisionDifferenceNullHomotopy
    (X : TopCat) (V W : Set X) :
    _root_.Homotopy (smallBarycentricSubdivisionDifference X V W) 0 :=
  (_root_.Homotopy.ofEq
      (smallBarycentricSubdivisionDifference_eq_prismNullMap X V W)).trans
    (_root_.Homotopy.nullHomotopy'
      (smallBarycentricSubdivisionPrismHomOfRel X V W))

noncomputable def smallBarycentricSubdivisionChainHomotopy
    (X : TopCat) (V W : Set X) :
    _root_.Homotopy
      (smallBarycentricSubdivisionChainEndomorphism X V W)
      (𝟙 (smallSingularChainComplex X V W)) :=
  _root_.Homotopy.equivSubZero.symm
    (smallBarycentricSubdivisionDifferenceNullHomotopy X V W)



noncomputable def smallChainsCokernelSubdivision
    (X : TopCat) (V W : Set X) :
    cokernel (smallSingularChainInclusion X V W) ⟶
      cokernel (smallSingularChainInclusion X V W) :=
  chainCokernelEndomorphism
    (smallSingularChainInclusion X V W)
    (smallBarycentricSubdivisionChainEndomorphism X V W)
    (signedBarycentricSubdivisionChainEndomorphism X)
    (smallBarycentricSubdivisionChainEndomorphism_comp_inclusion
      X V W).symm


noncomputable def smallChainsCokernelSubdivisionPrismComponent
    (X : TopCat) (V W : Set X) (n : ℕ) :
    (cokernel (smallSingularChainInclusion X V W)).X n ⟶
      (cokernel (smallSingularChainInclusion X V W)).X (n + 1) :=
  (PreservesCokernel.iso
      (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n)
      (smallSingularChainInclusion X V W)).hom ≫
    cokernel.desc ((smallSingularChainInclusion X V W).f n)
      (barycentricSubdivisionPrismComponent n X ≫
        (cokernel.π (smallSingularChainInclusion X V W)).f (n + 1))
      (by
      have hzero :
          (smallSingularChainInclusion X V W).f (n + 1) ≫
              (cokernel.π
                (smallSingularChainInclusion X V W)).f (n + 1) = 0 := by
        have h := HomologicalComplex.congr_hom
          (cokernel.condition (smallSingularChainInclusion X V W)) (n + 1)
        simpa only [HomologicalComplex.comp_f,
          HomologicalComplex.zero_f_apply] using h
      calc
        (smallSingularChainInclusion X V W).f n ≫
              (barycentricSubdivisionPrismComponent n X ≫
                (cokernel.π
                  (smallSingularChainInclusion X V W)).f (n + 1)) =
            ((smallSingularChainInclusion X V W).f n ≫
                barycentricSubdivisionPrismComponent n X) ≫
              (cokernel.π
                (smallSingularChainInclusion X V W)).f (n + 1) := by
                  simp only [Category.assoc]
        _ = (smallBarycentricSubdivisionPrismComponent X V W n ≫
                (smallSingularChainInclusion X V W).f (n + 1)) ≫
              (cokernel.π
                (smallSingularChainInclusion X V W)).f (n + 1) := by
                  rw [smallBarycentricSubdivisionPrismComponent_comp_inclusion]
        _ = smallBarycentricSubdivisionPrismComponent X V W n ≫
              ((smallSingularChainInclusion X V W).f (n + 1) ≫
                (cokernel.π
                  (smallSingularChainInclusion X V W)).f (n + 1)) := by
                  simp only [Category.assoc]
        _ = 0 := by rw [hzero, comp_zero])

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem smallChainsCokernelProjection_comp_subdivisionPrismComponent
    (X : TopCat) (V W : Set X) (n : ℕ) :
    (cokernel.π (smallSingularChainInclusion X V W)).f n ≫
        smallChainsCokernelSubdivisionPrismComponent X V W n =
      barycentricSubdivisionPrismComponent n X ≫
        (cokernel.π
          (smallSingularChainInclusion X V W)).f (n + 1) := by
  have hπ :
      (cokernel.π (smallSingularChainInclusion X V W)).f n ≫
          (PreservesCokernel.iso
            (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n)
            (smallSingularChainInclusion X V W)).hom =
        cokernel.π ((smallSingularChainInclusion X V W).f n) := by
    exact PreservesCokernel.π_iso_hom
      (G := HomologicalComplex.eval
        (ModuleCat ℤ) (ComplexShape.down ℕ) n)
      (f := smallSingularChainInclusion X V W)
  change (cokernel.π (smallSingularChainInclusion X V W)).f n ≫
      ((PreservesCokernel.iso
          (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n)
          (smallSingularChainInclusion X V W)).hom ≫
        cokernel.desc ((smallSingularChainInclusion X V W).f n)
          (barycentricSubdivisionPrismComponent n X ≫
            (cokernel.π
              (smallSingularChainInclusion X V W)).f (n + 1)) _) = _
  rw [← Category.assoc, hπ, cokernel.π_desc]

private noncomputable def smallChainsCokernelSubdivisionPrismHomOfRel
    (X : TopCat) (V W : Set X) (i j : ℕ)
    (hji : (ComplexShape.down ℕ).Rel j i) :
    (cokernel (smallSingularChainInclusion X V W)).X i ⟶
      (cokernel (smallSingularChainInclusion X V W)).X j := by
  have h : i + 1 = j := by simpa using hji
  subst j
  exact smallChainsCokernelSubdivisionPrismComponent X V W i

set_option backward.isDefEq.respectTransparency false in
private theorem smallChainsCokernelSubdivisionPrismHomOfRel_succ
    (X : TopCat) (V W : Set X) (i : ℕ)
    (h : (ComplexShape.down ℕ).Rel (i + 1) i) :
    smallChainsCokernelSubdivisionPrismHomOfRel X V W i (i + 1) h =
      smallChainsCokernelSubdivisionPrismComponent X V W i := by
  unfold smallChainsCokernelSubdivisionPrismHomOfRel
  rfl

noncomputable def smallChainsCokernelSubdivisionPrismNullMap
    (X : TopCat) (V W : Set X) :
    cokernel (smallSingularChainInclusion X V W) ⟶
      cokernel (smallSingularChainInclusion X V W) :=
  _root_.Homotopy.nullHomotopicMap'
    (smallChainsCokernelSubdivisionPrismHomOfRel X V W)

set_option backward.isDefEq.respectTransparency false in
private theorem smallChainsCokernelSubdivisionPrismHomOfRel_projection
    (X : TopCat) (V W : Set X) (i j : ℕ)
    (hji : (ComplexShape.down ℕ).Rel j i) :
    (cokernel.π (smallSingularChainInclusion X V W)).f i ≫
        smallChainsCokernelSubdivisionPrismHomOfRel X V W i j hji =
      ambientBarycentricSubdivisionPrismHomOfRel X i j hji ≫
        (cokernel.π (smallSingularChainInclusion X V W)).f j := by
  have h : i + 1 = j := by simpa using hji
  subst j
  change (cokernel.π (smallSingularChainInclusion X V W)).f i ≫
      smallChainsCokernelSubdivisionPrismComponent X V W i =
    barycentricSubdivisionPrismComponent i X ≫
      (cokernel.π (smallSingularChainInclusion X V W)).f (i + 1)
  exact smallChainsCokernelProjection_comp_subdivisionPrismComponent X V W i

theorem smallChainsCokernelProjection_comp_subdivisionPrismNullMap
    (X : TopCat) (V W : Set X) :
    cokernel.π (smallSingularChainInclusion X V W) ≫
        smallChainsCokernelSubdivisionPrismNullMap X V W =
      barycentricSubdivisionPrismNullMap X ≫
        cokernel.π (smallSingularChainInclusion X V W) := by
  rw [← ambientBarycentricSubdivisionPrismNullMap_eq]
  rw [smallChainsCokernelSubdivisionPrismNullMap,
    ambientBarycentricSubdivisionPrismNullMap,
    _root_.Homotopy.comp_nullHomotopicMap',
    _root_.Homotopy.nullHomotopicMap'_comp]
  congr
  funext i j hji
  exact smallChainsCokernelSubdivisionPrismHomOfRel_projection
    X V W i j hji

@[reassoc (attr := simp)]
theorem smallChainsCokernelProjection_comp_subdivision
    (X : TopCat) (V W : Set X) :
    cokernel.π (smallSingularChainInclusion X V W) ≫
        smallChainsCokernelSubdivision X V W =
      signedBarycentricSubdivisionChainEndomorphism X ≫
        cokernel.π (smallSingularChainInclusion X V W) := by
  exact chainCokernelProjection_naturality
    (smallSingularChainInclusion X V W)
    (smallBarycentricSubdivisionChainEndomorphism X V W)
    (signedBarycentricSubdivisionChainEndomorphism X)
    (smallBarycentricSubdivisionChainEndomorphism_comp_inclusion
      X V W).symm


noncomputable def smallChainsCokernelSubdivisionDifference
    (X : TopCat) (V W : Set X) :
    cokernel (smallSingularChainInclusion X V W) ⟶
      cokernel (smallSingularChainInclusion X V W) :=
  smallChainsCokernelSubdivision X V W - 𝟙 _

theorem smallChainsCokernelProjection_comp_subdivisionDifference
    (X : TopCat) (V W : Set X) :
    cokernel.π (smallSingularChainInclusion X V W) ≫
        smallChainsCokernelSubdivisionDifference X V W =
      signedBarycentricSubdivisionDifference X ≫
        cokernel.π (smallSingularChainInclusion X V W) := by
  rw [smallChainsCokernelSubdivisionDifference,
    signedBarycentricSubdivisionDifference,
    Preadditive.comp_sub, Preadditive.sub_comp,
    Category.comp_id, Category.id_comp,
    smallChainsCokernelProjection_comp_subdivision]

theorem smallChainsCokernelSubdivisionDifference_eq_prismNullMap
    (X : TopCat) (V W : Set X) :
    smallChainsCokernelSubdivisionDifference X V W =
      smallChainsCokernelSubdivisionPrismNullMap X V W := by
  apply (cancel_epi
    (cokernel.π (smallSingularChainInclusion X V W))).1
  rw [smallChainsCokernelProjection_comp_subdivisionDifference,
    smallChainsCokernelProjection_comp_subdivisionPrismNullMap,
    signedBarycentricSubdivisionDifference_eq_prismNullMap]

noncomputable def smallChainsCokernelSubdivisionDifferenceNullHomotopy
    (X : TopCat) (V W : Set X) :
    _root_.Homotopy
      (smallChainsCokernelSubdivisionDifference X V W) 0 :=
  (_root_.Homotopy.ofEq
      (smallChainsCokernelSubdivisionDifference_eq_prismNullMap X V W)).trans
    (_root_.Homotopy.nullHomotopy'
      (smallChainsCokernelSubdivisionPrismHomOfRel X V W))

noncomputable def smallChainsCokernelSubdivisionHomotopy
    (X : TopCat) (V W : Set X) :
    _root_.Homotopy (smallChainsCokernelSubdivision X V W)
      (𝟙 (cokernel (smallSingularChainInclusion X V W))) :=
  _root_.Homotopy.equivSubZero.symm
    (smallChainsCokernelSubdivisionDifferenceNullHomotopy X V W)



theorem smallChainsCokernelSubdivision_eventually_zero
    (X : TopCat) {V₀ W₀ V W : Set X}
    (hV₀ : IsOpen V₀) (hW₀ : IsOpen W₀)
    (hcover : V₀ ∪ W₀ = Set.univ)
    (hV : V₀ ⊆ V) (hW : W₀ ⊆ W) (n : ℕ) :
    ∀ x : (integerSingularChainComplex X).X n, ∃ k : ℕ,
      (cokernel.π (smallSingularChainInclusion X V W)).f n
        ((((signedBarycentricSubdivisionChainEndomorphism X).f n)^[k]) x) =
          0 := by
  apply subdivision_eventually_zero_in_smallChainCokernel X
    hV₀ hW₀ hcover hV hW n
  intro x hx
  have hmap := HomologicalComplex.congr_hom
    (smallChainsCokernelProjection_comp_subdivision X V W) n
  have happly := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hmap) x
  calc
    (cokernel.π (smallSingularChainInclusion X V W)).f n
        ((singularBarycentricSubdivision X).f n x) =
      (smallChainsCokernelSubdivision X V W).f n
        ((cokernel.π (smallSingularChainInclusion X V W)).f n x) :=
          happly.symm
    _ = (smallChainsCokernelSubdivision X V W).f n 0 := by rw [hx]
    _ = 0 := map_zero _

theorem quasiIso_smallSingularChainInclusion
    (X : TopCat) (V W : Set X)
    (hV : IsOpen V) (hW : IsOpen W)
    (hcover : V ∪ W = Set.univ) :
    QuasiIso (smallSingularChainInclusion X V W) := by
  let _ : Mono (smallSingularChainInclusion X V W) :=
    mono_smallSingularChainInclusion X V W
  apply quasiIso_of_cokernelSubdivision_eventually_zero
    (smallSingularChainInclusion X V W)
    (smallBarycentricSubdivisionChainEndomorphism X V W)
    (signedBarycentricSubdivisionChainEndomorphism X)
    (smallBarycentricSubdivisionChainEndomorphism_comp_inclusion X V W).symm
    (smallChainsCokernelSubdivisionHomotopy X V W)
  intro n x
  exact smallChainsCokernelSubdivision_eventually_zero X
    hV hW hcover (fun _ h ↦ h) (fun _ h ↦ h) n x

theorem quasiIso_smallSingularChainInclusion_of_openCover_refines
    (X : TopCat) {V₀ W₀ V W : Set X}
    (hV₀ : IsOpen V₀) (hW₀ : IsOpen W₀)
    (hcover : V₀ ∪ W₀ = Set.univ)
    (hV : V₀ ⊆ V) (hW : W₀ ⊆ W) :
    QuasiIso (smallSingularChainInclusion X V W) := by
  let _ : Mono (smallSingularChainInclusion X V W) :=
    mono_smallSingularChainInclusion X V W
  apply quasiIso_of_cokernelSubdivision_eventually_zero
    (smallSingularChainInclusion X V W)
    (smallBarycentricSubdivisionChainEndomorphism X V W)
    (signedBarycentricSubdivisionChainEndomorphism X)
    (smallBarycentricSubdivisionChainEndomorphism_comp_inclusion X V W).symm
    (smallChainsCokernelSubdivisionHomotopy X V W)
  intro n x
  exact smallChainsCokernelSubdivision_eventually_zero X
    hV₀ hW₀ hcover hV hW n x

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SmallChainsPrism.lean ======
