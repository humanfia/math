-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/FillingChains.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.ExcisionBasic

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
namespace CyclicBranchDiskNeighborhoods
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_cyclic_branch_disk_neighborhoods.exists_pointed_chart_subset, obligation o041, Submission/Obl/hs_cyclic_branch_disk_neighborhoods/LocalChart.lean:7-36, lib 73afa41051ce.
/-- A chart can be shrunk inside a prescribed open neighborhood, with its
whole source homeomorphic to the model space and its marked point at zero. -/
theorem exists_pointed_chart_subset
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (x : M) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (V : Set M) (hxV : x ∈ V), IsOpen V ∧ V ⊆ O ∧
      ∃ e : V ≃ₜ E, e ⟨x, hxV⟩ = 0 := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  have hcx : c x ∈ c.target ∩ c.symm ⁻¹' O :=
    ⟨c.map_source hx, by simpa only [mem_preimage, c.left_inv hx] using hxO⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (c.isOpen_inter_preimage_symm hO) (c x) hcx
  have hbt : Metric.ball (c x) r ⊆ c.target := fun _ hy => (hball hy).1
  let V := c.symm '' Metric.ball (c x) r
  have hxV : x ∈ V := ⟨c x, Metric.mem_ball_self hr, c.left_inv hx⟩
  have hVo : IsOpen V := c.isOpen_image_symm_of_subset_target Metric.isOpen_ball hbt
  have hVO : V ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).2
  let b : E ≃ₜ Metric.ball (c x) r :=
    Homeomorph.unitBall.trans
      (OpenPartialHomeomorph.unitBallBall (c x) r hr).toHomeomorphSourceTarget
  let d : V ≃ₜ E :=
    (c.symm.homeomorphOfImageSubsetSource hbt rfl).symm.trans b.symm
  let e : V ≃ₜ E := d.trans (Homeomorph.addRight (-d ⟨x, hxV⟩))
  refine ⟨V, hxV, hVo, hVO, e, ?_⟩
  change d ⟨x, hxV⟩ + -d ⟨x, hxV⟩ = 0
  exact add_neg_cancel _

end CyclicBranchDiskNeighborhoods
end

section
namespace SupportedHomology
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.cocycle_coboundary_of_doubleCover_sections, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/DoubleCoverCocycles.lean:13-70, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, session x0653, commit a1cdd7b, DoubleCoverCocycles.lean,
--     as announced in the 2026-10-15T08:19Z API post.
/-- A continuous mod-two cocycle on any open cover is a coboundary when every
double cover of the base has a section. No finiteness or connectedness is needed. -/
theorem cocycle_coboundary_of_doubleCover_sections
    {X : Type} [TopologicalSpace X] {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (g : ι → ι → X → ZMod 2)
    (hg : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
    (hself : ∀ i x, x ∈ U i → g i i x = 0)
    (hcoc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      g i j x + g j k x = g i k x)
    (hsec : ∀ (W : Type) [TopologicalSpace W] (p : W → X), IsCoveringMap p →
      (∀ x, Nat.card (p ⁻¹' {x}) = 2) →
      ∃ s : X → W, Continuous s ∧ ∀ x, p (s x) = x) :
    ∃ b : ι → X → ZMod 2, (∀ i, ContinuousOn (b i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → g i j x = b i x + b j x := by
  classical
  let Z : FiberBundleCore ι X (ZMod 2) :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := fun x => (hcover x).choose
      mem_baseSet_at := fun x => (hcover x).choose_spec
      coordChange := fun i j x v => v + g i j x
      coordChange_self := fun i x hx v => by simp [hself i x hx]
      continuousOn_coordChange := fun i j => by
        exact (continuous_snd : Continuous (fun p : X × ZMod 2 => p.2)).continuousOn.add
          ((hg i j).comp continuous_fst.continuousOn (fun _ h => h.1))
      coordChange_comp := fun i j k x hx v => by
        rw [add_assoc, hcoc i j k x hx.1.1 hx.1.2 hx.2] }
  have hcov : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap fun x => ⟨Z.localTrivAt x, Z.mem_localTrivAt_baseSet x⟩
  have hcard (x : X) : Nat.card (Z.proj ⁻¹' {x}) = 2 := by
    let h := IsEvenlyCovered.of_trivialization (Z.mem_localTrivAt_baseSet x)
    exact (Nat.card_congr h.fiberHomeomorph.symm.toEquiv).trans (by simp)
  obtain ⟨s, hs, hps⟩ := hsec Z.TotalSpace Z.proj hcov hcard
  let b (i : ι) (x : X) := (Z.localTriv i (s x)).2
  refine ⟨b, ?_, ?_⟩
  · intro i
    apply ContinuousOn.snd
    apply (Z.localTriv i).continuousOn_toFun.comp hs.continuousOn
    intro x hx
    apply (Z.localTriv i).mem_source.mpr
    change Z.proj (s x) ∈ U i
    simpa only [hps x] using hx
  · intro i j x hi hj
    have hi' : (s x).proj ∈ U i := by simpa only [show (s x).proj = x from hps x] using hi
    have hj' : (s x).proj ∈ U j := by simpa only [show (s x).proj = x from hps x] using hj
    let v : ZMod 2 := (s x).snd
    have hb : b i x + g i j x = b j x := by
      dsimp only [b]
      rw [Z.localTriv_apply, Z.localTriv_apply]
      change (v + g (Z.indexAt (s x).proj) i (s x).proj) + g i j x =
        v + g (Z.indexAt (s x).proj) j (s x).proj
      have hgx : g i j x = g i j (s x).proj := congrArg (g i j) (hps x).symm
      rw [hgx, add_assoc,
        hcoc _ i j _ (Z.mem_baseSet_at (s x).proj) hi' hj']
    calc g i j x = b i x + (b i x + g i j x) := by
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
         _ = b i x + b j x := by rw [hb]

end SupportedHomology
end

section
open CategoryTheory Function
open Mathoverflow1973 SingularMayerVietoris
namespace SupportedHomology
namespace Fillings

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.submoduleModule, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:27-28, lib 73afa41051ce.
local instance submoduleModule {M : Type} [AddCommGroup M] [Module ℤ M]
    (p : Submodule ℤ M) : Module ℤ p := p.module

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.quotientModule, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:29-30, lib 73afa41051ce.
local instance quotientModule {M : Type} [AddCommGroup M] [Module ℤ M]
    (p : Submodule ℤ M) : Module ℤ (M ⧸ p) := Submodule.Quotient.module p

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.Complex, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:32-32, lib 73afa41051ce.
abbrev Complex := ChainComplex (ModuleCat.{0} ℤ) ℕ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.Cycle, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:34-35, lib 73afa41051ce.
/-- The cycle module, in the concrete module category. -/
abbrev Cycle (C : Complex) (n : ℕ) := LinearMap.ker (C.sc n).g.hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.cycleClass, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:39-41, lib 73afa41051ce.
-- The concrete cycle map is the one from LeanPool.HopfProblem,
-- HomologyTheory/SingularMayerVietoris.lean (private ModuleHomology API).
def cycleClass (C : Complex) (n : ℕ) : Cycle C n →ₗ[ℤ] C.homology n :=
  (C.sc n).moduleCatHomologyIso.inv.hom.comp
    (LinearMap.range (C.sc n).moduleCatToCycles).mkQ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.mkCycle, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:43-48, lib 73afa41051ce.
def mkCycle (C : Complex) (n : ℕ) (z : C.X n)
    (hz : (C.d n (n - 1)).hom z = 0) : Cycle C n :=
  ⟨z, by
    change (C.d n ((ComplexShape.down ℕ).next n)).hom z = 0
    rw [ModuleHomology.next_nat]
    exact hz⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.cycleClass_surjective, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:50-51, lib 73afa41051ce.
theorem cycleClass_surjective (C : Complex) (n : ℕ) : Surjective (cycleClass C n) := by
  exact ModuleHomology.cycleClass_surjective C n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.cycle_condition, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:57-59, lib 73afa41051ce.
theorem cycle_condition (C : Complex) (n : ℕ) (z : Cycle C n) :
    (C.d n (n - 1)).hom z.val = 0 :=
  ModuleHomology.cycle_condition C n z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.Opchains, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:61-62, lib 73afa41051ce.
/-- Three-chains modulo boundaries of four-chains. -/
abbrev Opchains (C : Complex) := C.X 3 ⧸ LinearMap.range (C.d 4 3).hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.chainClass, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:64-66, lib 73afa41051ce.
/-- The class of a three-chain, without a cycle condition. -/
def chainClass (C : Complex) : C.X 3 →ₗ[ℤ] Opchains C :=
  (LinearMap.range (C.d 4 3).hom).mkQ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.chainClass_surjective, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:68-69, lib 73afa41051ce.
theorem chainClass_surjective (C : Complex) : Surjective (chainClass C) :=
  Submodule.mkQ_surjective _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.boundary, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:75-79, lib 73afa41051ce.
/-- Boundary is well-defined on chains modulo boundaries. -/
def boundary (C : Complex) : Opchains C →ₗ[ℤ] C.X 2 :=
  (LinearMap.range (C.d 4 3).hom).liftQ (C.d 3 2).hom (by
    rintro _ ⟨z, rfl⟩
    exact congrArg (fun f : C.X 4 ⟶ C.X 2 => f.hom z) (C.d_comp_d 4 3 2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.boundary_chainClass, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:81-82, lib 73afa41051ce.
@[local simp] theorem boundary_chainClass (C : Complex) (z : C.X 3) :
    boundary C (chainClass C z) = (C.d 3 2).hom z := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.Filling, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:84-85, lib 73afa41051ce.
/-- Fillings of a prescribed two-chain, modulo four-boundaries. -/
abbrev Filling (C : Complex) (c : C.X 2) := {b : Opchains C // boundary C b = c}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.opchainsEquiv, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:87-93, lib 73afa41051ce.
/-- The generic short-complex chain quotient agrees with the concrete degrees. -/
def opchainsEquiv (C : Complex) :
    ((C.sc 3).X₂ ⧸ LinearMap.range (C.sc 3).f.hom) ≃ₗ[ℤ] Opchains C :=
  Submodule.quotEquivOfEq _ _ (by
    change LinearMap.range (C.d ((ComplexShape.down ℕ).prev 3) 3).hom = _
    rw [ChainComplex.prev]
    rfl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.homologyClass, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:95-98, lib 73afa41051ce.
/-- Third homology embeds into three-chains modulo boundaries. -/
def homologyClass (C : Complex) : C.homology 3 →ₗ[ℤ] Opchains C :=
  (opchainsEquiv C).toLinearMap.comp
    ((C.sc 3).homologyι ≫ (C.sc 3).moduleCatOpcyclesIso.hom).hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.homologyClass_injective, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:100-102, lib 73afa41051ce.
theorem homologyClass_injective (C : Complex) : Injective (homologyClass C) :=
  (opchainsEquiv C).injective.comp
    (FirstHurewicz.ChainHomology.shortHomologyToChainClass_injective (C.sc 3))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.homologyClass_cycleClass, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:104-110, lib 73afa41051ce.
@[local simp] theorem homologyClass_cycleClass (C : Complex) (z : Cycle C 3) :
    homologyClass C (cycleClass C 3 z) = chainClass C z.val := by
  change opchainsEquiv C
    (FirstHurewicz.ChainHomology.shortHomologyToChainClass (C.sc 3)
      (FirstHurewicz.ChainHomology.shortCycleClass (C.sc 3) z)) = _
  rw [FirstHurewicz.ChainHomology.shortHomologyToChainClass_cycleClass]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.boundary_homologyClass, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:112-116, lib 73afa41051ce.
@[local simp] theorem boundary_homologyClass (C : Complex) (a : C.homology 3) :
    boundary C (homologyClass C a) = 0 := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective C 3 a
  rw [homologyClass_cycleClass, boundary_chainClass]
  exact ModuleHomology.cycle_condition C 3 z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.range_homologyClass, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:118-127, lib 73afa41051ce.
theorem range_homologyClass (C : Complex) :
    LinearMap.range (homologyClass C) = LinearMap.ker (boundary C) := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    exact boundary_homologyClass C a
  · intro hq
    obtain ⟨z, rfl⟩ := chainClass_surjective C q
    refine ⟨cycleClass C 3 (mkCycle C 3 z hq), ?_⟩
    exact homologyClass_cycleClass C _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.equivHomology, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:129-144, lib 73afa41051ce.
/-- Choosing one filling identifies all fillings with third homology. -/
def equivHomology (C : Complex) {c : C.X 2} (b : Filling C c) :
    C.homology 3 ≃ Filling C c :=
  Equiv.ofBijective (fun a => ⟨homologyClass C a + b.val, by
    rw [map_add, boundary_homologyClass, zero_add, b.property]⟩) (by
    constructor
    · intro a a' h
      apply homologyClass_injective C
      exact add_right_cancel (congrArg Subtype.val h)
    · intro b'
      have hd : b'.val - b.val ∈ LinearMap.range (homologyClass C) := by
        rw [range_homologyClass]
        change boundary C (b'.val - b.val) = 0
        rw [map_sub, b'.property, b.property, sub_self]
      obtain ⟨a, ha⟩ := hd
      exact ⟨a, Subtype.ext (by simp [ha])⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.nonempty_of_class_zero, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:146-150, lib 73afa41051ce.
/-- A cycle has a filling when its second homology class is zero. -/
theorem nonempty_of_class_zero (C : Complex) (z : Cycle C 2)
    (hz : cycleClass C 2 z = 0) : Nonempty (Filling C z.val) := by
  obtain ⟨b, hb⟩ := (ModuleHomology.cycleClass_eq_zero_iff C 2 z).mp hz
  exact ⟨⟨chainClass C b, hb⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.class_zero_of_nonempty, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:152-157, lib 73afa41051ce.
theorem class_zero_of_nonempty (C : Complex) (z : Cycle C 2)
    (h : Nonempty (Filling C z.val)) : cycleClass C 2 z = 0 := by
  obtain ⟨b⟩ := h
  obtain ⟨a, ha⟩ := chainClass_surjective C b.val
  apply (ModuleHomology.cycleClass_eq_zero_iff C 2 z).mpr
  exact ⟨a, by simpa only [← ha, boundary_chainClass] using b.property⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.nonempty_of_subsingleton, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:159-161, lib 73afa41051ce.
theorem nonempty_of_subsingleton (C : Complex) (z : Cycle C 2)
    [Subsingleton (C.homology 2)] : Nonempty (Filling C z.val) :=
  nonempty_of_class_zero C z (Subsingleton.elim _ _)

end Fillings
end SupportedHomology
end

section
open CategoryTheory Function
open Mathoverflow1973 SingularMayerVietoris
namespace SupportedHomology
namespace Fillings
attribute [local instance] submoduleModule quotientModule
variable {C D E : Complex}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.mapOpchains, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:165-170, lib 73afa41051ce.
/-- A chain map induces a map on chains modulo boundaries. -/
def mapOpchains (f : C ⟶ D) : Opchains C →ₗ[ℤ] Opchains D :=
  Submodule.mapQ _ _ (f.f 3).hom (by
    rintro _ ⟨z, rfl⟩
    refine ⟨(f.f 4).hom z, ?_⟩
    exact (congrArg (fun g : C.X 4 ⟶ D.X 3 => g.hom z) (f.comm 4 3)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.mapOpchains_chainClass, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:172-173, lib 73afa41051ce.
@[local simp] theorem mapOpchains_chainClass (f : C ⟶ D) (z : C.X 3) :
    mapOpchains f (chainClass C z) = chainClass D ((f.f 3).hom z) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.boundary_mapOpchains, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:175-179, lib 73afa41051ce.
theorem boundary_mapOpchains (f : C ⟶ D) (q : Opchains C) :
    boundary D (mapOpchains f q) = (f.f 2).hom (boundary C q) := by
  obtain ⟨z, rfl⟩ := chainClass_surjective C q
  simp only [mapOpchains_chainClass, boundary_chainClass]
  exact (congrArg (fun g : C.X 3 ⟶ D.X 2 => g.hom z) (f.comm 3 2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.mapOpchains_id, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:181-183, lib 73afa41051ce.
@[local simp] theorem mapOpchains_id (q : Opchains C) : mapOpchains (𝟙 C) q = q := by
  obtain ⟨z, rfl⟩ := chainClass_surjective C q
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.mapOpchains_comp, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:185-188, lib 73afa41051ce.
@[local simp] theorem mapOpchains_comp (f : C ⟶ D) (g : D ⟶ E) (q : Opchains C) :
    mapOpchains g (mapOpchains f q) = mapOpchains (f ≫ g) q := by
  obtain ⟨z, rfl⟩ := chainClass_surjective C q
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.homologyClass_natural, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:190-202, lib 73afa41051ce.
/-- Naturality of the inclusion of homology in chains modulo boundaries. -/
theorem homologyClass_natural (f : C ⟶ D) (a : C.homology 3) :
    mapOpchains f (homologyClass C a) =
      homologyClass D ((HomologicalComplex.homologyMap f 3).hom a) := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective C 3 a
  change mapOpchains f (homologyClass C (ModuleHomology.cycleClass C 3 z)) =
    homologyClass D ((HomologicalComplex.homologyMap f 3).hom
      (ModuleHomology.cycleClass C 3 z))
  rw [ModuleHomology.homologyMap_cycleClass]
  change mapOpchains f (homologyClass C (cycleClass C 3 z)) =
    homologyClass D (cycleClass D 3 (ModuleHomology.mapCycles f 3 z))
  rw [homologyClass_cycleClass, homologyClass_cycleClass, mapOpchains_chainClass,
    ModuleHomology.mapCycles_val]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.map, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:204-207, lib 73afa41051ce.
/-- Transport a filling along a chain map. -/
def map (f : C ⟶ D) {c : C.X 2} {d : D.X 2}
    (h : (f.f 2).hom c = d) (b : Filling C c) : Filling D d :=
  ⟨mapOpchains f b.val, by rw [boundary_mapOpchains, b.property, h]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.map_injective, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:212-229, lib 73afa41051ce.
theorem map_injective (f : C ⟶ D) {c : C.X 2} {d : D.X 2}
    (h : (f.f 2).hom c = d)
    (hf : Injective (HomologicalComplex.homologyMap f 3).hom) :
    Injective (map f h) := by
  intro b b' hb
  have hd : b.val - b'.val ∈ LinearMap.range (homologyClass C) := by
    rw [range_homologyClass]
    change boundary C (b.val - b'.val) = 0
    rw [map_sub, b.property, b'.property, sub_self]
  obtain ⟨a, ha⟩ := hd
  have hz : (HomologicalComplex.homologyMap f 3).hom a = 0 := by
    apply homologyClass_injective D
    rw [map_zero, ← homologyClass_natural, ha, map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hb)
  have ha0 : a = 0 := hf (hz.trans (map_zero _).symm)
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [← ha, ha0, map_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.map_surjective, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:231-244, lib 73afa41051ce.
theorem map_surjective (f : C ⟶ D) {c : C.X 2} {d : D.X 2}
    (h : (f.f 2).hom c = d)
    (hf : Surjective (HomologicalComplex.homologyMap f 3).hom)
    (hc : Nonempty (Filling C c)) : Surjective (map f h) := by
  obtain ⟨b⟩ := hc
  intro b'
  obtain ⟨a, ha⟩ := (equivHomology D (map f h b)).surjective b'
  obtain ⟨a', rfl⟩ := hf a
  refine ⟨equivHomology C b a', ?_⟩
  apply Subtype.ext
  have ht := congrArg Subtype.val ha
  change mapOpchains f (homologyClass C a' + b.val) = b'.val
  rw [map_add, homologyClass_natural]
  exact ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.map_bijective, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:246-250, lib 73afa41051ce.
theorem map_bijective (f : C ⟶ D) {c : C.X 2} {d : D.X 2}
    (h : (f.f 2).hom c = d)
    (hf : Bijective (HomologicalComplex.homologyMap f 3).hom)
    (hc : Nonempty (Filling C c)) : Bijective (map f h) :=
  ⟨map_injective f h hf.1, map_surjective f h hf.2 hc⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.chainClass_boundary, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:252-255, lib 73afa41051ce.
/-- Boundaries represent zero even before imposing the cycle condition. -/
@[local simp] theorem chainClass_boundary (C : Complex) (z : C.X 4) :
    chainClass C ((C.d 4 3).hom z) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.mapOpchains_zero, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:257-261, lib 73afa41051ce.
@[local simp] theorem mapOpchains_zero (q : Opchains C) :
    mapOpchains (0 : C ⟶ D) q = 0 := by
  obtain ⟨z, rfl⟩ := chainClass_surjective C q
  change chainClass D (0 : D.X 3) = 0
  exact map_zero _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.mapOpchains_eq_zero_of_injective, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:263-273, lib 73afa41051ce.
/-- Injectivity on homology detects zero for a chain class with zero boundary. -/
theorem mapOpchains_eq_zero_of_injective (f : C ⟶ D)
    (hf : Injective (HomologicalComplex.homologyMap f 3).hom)
    (q : Opchains C) (hq : boundary C q = 0) (h : mapOpchains f q = 0) : q = 0 := by
  obtain ⟨a, rfl⟩ : q ∈ LinearMap.range (homologyClass C) := by
    rw [range_homologyClass]
    exact hq
  rw [homologyClass_natural] at h
  have ha : (HomologicalComplex.homologyMap f 3).hom a = 0 :=
    homologyClass_injective D (h.trans (map_zero _).symm)
  rw [hf (ha.trans (map_zero _).symm), map_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.shortExact_lift, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Fillings.lean:275-319, lib 73afa41051ce.
/-- The affine version of exactness: a filling in the middle complex whose
image is zero modulo boundaries lifts to a filling in the first complex. -/
theorem shortExact_lift (S : ShortComplex Complex) (hS : S.ShortExact)
    (c : S.X₁.X 2) (b : Filling S.X₂ ((S.f.f 2).hom c))
    (hb : mapOpchains S.g b.val = 0) :
    ∃ a : Filling S.X₁ c, map S.f rfl a = b := by
  have hs (n : ℕ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n
  have hfi : Injective (S.f.f 2).hom := by
    have : Mono (S.f.f 2) := (hs 2).mono_f
    exact (ModuleCat.mono_iff_injective _).mp this
  have hgs : Surjective (S.g.f 4).hom := by
    have : Epi (S.g.f 4) := (hs 4).epi_g
    exact (ModuleCat.epi_iff_surjective _).mp this
  obtain ⟨z, hz⟩ := chainClass_surjective S.X₂ b.val
  have hgz : chainClass S.X₃ ((S.g.f 3).hom z) = 0 := by
    rw [← mapOpchains_chainClass, hz, hb]
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero
    (LinearMap.range (S.X₃.d 4 3).hom)).mp hgz
  obtain ⟨w', hw'⟩ := hgs w
  have he : z - (S.X₂.d 4 3).hom w' ∈ LinearMap.range (S.f.f 3).hom := by
    have hex := (hs 3).exact.moduleCat_range_eq_ker
    change LinearMap.range (S.f.f 3).hom = LinearMap.ker (S.g.f 3).hom at hex
    rw [hex]
    change (S.g.f 3).hom (z - (S.X₂.d 4 3).hom w') = 0
    rw [map_sub]
    have hcomm := congrArg (fun f => f.hom w') (S.g.comm 4 3)
    change (S.X₃.d 4 3).hom ((S.g.f 4).hom w') =
      (S.g.f 3).hom ((S.X₂.d 4 3).hom w') at hcomm
    rw [← hcomm, hw', hw, sub_self]
  obtain ⟨a, ha⟩ := he
  have hda : (S.X₁.d 3 2).hom a = c := by
    apply hfi
    have hcomm := congrArg (fun f => f.hom a) (S.f.comm 3 2)
    change (S.X₂.d 3 2).hom ((S.f.f 3).hom a) =
      (S.f.f 2).hom ((S.X₁.d 3 2).hom a) at hcomm
    rw [← hcomm, ha, map_sub]
    have hdd := congrArg (fun f => f.hom w') (S.X₂.d_comp_d 4 3 2)
    change (S.X₂.d 3 2).hom ((S.X₂.d 4 3).hom w') = 0 at hdd
    rw [hdd, sub_zero]
    have hc := b.property
    rw [← hz, boundary_chainClass] at hc
    exact hc
  refine ⟨⟨chainClass S.X₁ a, hda⟩, Subtype.ext ?_⟩
  change chainClass S.X₂ ((S.f.f 3).hom a) = b.val
  rw [ha, map_sub, chainClass_boundary, sub_zero, hz]

end Fillings
end SupportedHomology
end

section
open CategoryTheory HomologicalComplex
namespace DyadicCubicalAlexanderDuality

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_dyadic_cubical_alexander_duality.formalComplex, obligation o093, Submission/Obl/hs_dyadic_cubical_alexander_duality/ProjectiveHomology.lean:11-15, lib 73afa41051ce.
/-- The complex with the homology of `K` as terms and zero differential. -/
abbrev formalComplex (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ where
  X n := K.homology n
  d _ _ := 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_dyadic_cubical_alexander_duality.formalComparison, obligation o093, Submission/Obl/hs_dyadic_cubical_alexander_duality/ProjectiveHomology.lean:17-21, lib 73afa41051ce.
/-- Projectivity of homology allows every homology class to be lifted to a cycle. -/
def formalComparison (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    [∀ n, Projective (K.homology n)] : formalComplex K ⟶ K where
  f n := Projective.factorThru (𝟙 (K.homology n)) (K.homologyπ n) ≫ K.iCycles n
  comm' i j hij := by simp [formalComplex]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_dyadic_cubical_alexander_duality.formalComparison_quasiIso, obligation o093, Submission/Obl/hs_dyadic_cubical_alexander_duality/ProjectiveHomology.lean:23-41, lib 73afa41051ce.
/-- The chosen cycle representatives induce the identity on homology. -/
theorem formalComparison_quasiIso (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    [∀ n, Projective (K.homology n)] : QuasiIso (formalComparison K) := by
  constructor
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  have hπ := (formalComplex K).isIso_homologyπ ((ComplexShape.down ℕ).prev n) n rfl rfl
  have hi := (formalComplex K).isIso_iCycles n ((ComplexShape.down ℕ).next n) rfl rfl
  have h : (formalComplex K).homologyπ n ≫ homologyMap (formalComparison K) n =
      (formalComplex K).iCycles n := by
    rw [homologyπ_naturality]
    have he : cyclesMap (formalComparison K) n = (formalComplex K).iCycles n ≫
        Projective.factorThru (𝟙 (K.homology n)) (K.homologyπ n) := by
      apply (cancel_mono (K.iCycles n)).mp
      simp [cyclesMap_i, formalComparison, Category.assoc]
    rw [he, Category.assoc, Projective.factorThru_comp, Category.comp_id]
  have : IsIso ((formalComplex K).homologyπ n ≫ homologyMap (formalComparison K) n) :=
    by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left ((formalComplex K).homologyπ n) _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_dyadic_cubical_alexander_duality.homologyIsoOfZeroDifferentials, obligation o093, Submission/Obl/hs_dyadic_cubical_alexander_duality/ProjectiveHomology.lean:43-48, lib 73afa41051ce.
/-- A complex with zero differential has its terms as homology. -/
def homologyIsoOfZeroDifferentials {c : ComplexShape ℕ}
    (K : HomologicalComplex (ModuleCat.{0} ℤ) c) (n : ℕ)
    (h : ∀ i j, K.d i j = 0) : K.homology n ≅ K.X n :=
  (K.isoHomologyπ (c.prev n) n rfl (h _ _)).symm ≪≫
    K.iCyclesIso n (c.next n) rfl (h _ _)

end DyadicCubicalAlexanderDuality
end

section
open CategoryTheory CategoryTheory.Limits Mathoverflow1973
open Set Function
namespace Newman.Cyclic.Relative
variable {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainSupport, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:32-34, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
/-- Chains supported in a subspace, expressed as the range of its inclusion. -/
def chainSupport (U : Set X) (n : ℕ) : Submodule ℤ ((chains X).X n) :=
  LinearMap.range ((inclusion U).f n).hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainQuotientModule, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:36-38, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
local instance chainQuotientModule (U : Set X) (n : ℕ) :
    Module ℤ ((chains X).X n ⧸ chainSupport U n) :=
  Submodule.Quotient.module _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainQuotient, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:40-42, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
/-- The quotient chain module with its quotient module structure. -/
def chainQuotient (U : Set X) (n : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ ((chains X).X n ⧸ chainSupport U n)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainQuotientEquiv, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:44-49, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
/-- Evaluation of the relative chain cokernel is the quotient module. -/
def chainQuotientEquiv (U : Set X) (n : ℕ) :
    (complex U).X n ≃ₗ[ℤ] chainQuotient U n :=
  ((asIso (cokernelComparison (inclusion U)
      (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n))).symm ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((inclusion U).f n)).toLinearEquiv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainQuotientEquiv_projection, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:51-61, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
theorem chainQuotientEquiv_projection (U : Set X) (n : ℕ) (c : (chains X).X n) :
    chainQuotientEquiv U n (((projection U).f n).hom c) =
      (chainSupport U n).mkQ c := by
  let F := HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have h : F.map (cokernel.π (inclusion U)) ≫
      inv (cokernelComparison (inclusion U) F) ≫
        (ModuleCat.cokernelIsoRangeQuotient ((inclusion U).f n)).hom =
      ModuleCat.ofHom (chainSupport U n).mkQ := by
    rw [← π_comp_cokernelComparison, Category.assoc, IsIso.hom_inv_id_assoc]
    exact ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom ((inclusion U).f n)
  exact congrArg (fun f => f.hom c) h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection_surjective, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:63-69, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
/-- Every relative chain has an absolute chain representative. -/
theorem projection_surjective (U : Set X) (n : ℕ) :
    Surjective ((projection U).f n).hom := by
  intro a
  obtain ⟨c, hc⟩ := (chainSupport U n).mkQ_surjective (chainQuotientEquiv U n a)
  refine ⟨c, (chainQuotientEquiv U n).injective ?_⟩
  rw [chainQuotientEquiv_projection, hc]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection_eq_zero_iff, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:71-76, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
/-- A chain vanishes in the relative quotient exactly when it is supported in
its subspace. -/
theorem projection_eq_zero_iff (U : Set X) (n : ℕ) (c : (chains X).X n) :
    ((projection U).f n).hom c = 0 ↔ c ∈ chainSupport U n := by
  rw [← (chainQuotientEquiv U n).map_eq_zero_iff, chainQuotientEquiv_projection]
  exact Submodule.Quotient.mk_eq_zero _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainSupport_eq, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:78-80, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
private theorem chainSupport_eq (U : Set X) (n : ℕ) :
    chainSupport U n = SingularMayerVietoris.supportedChainSubmodule U n :=
  SingularMayerVietoris.subtypeInclusion_chain_range U n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainSupport_inter, obligation o001, Submission/Obl/hs_newman/Cyclic/Chains.lean:90-94, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
/-- A chain supported in two subspaces is supported in their intersection. -/
theorem chainSupport_inter (U V : Set X) (n : ℕ) :
    chainSupport (U ∩ V) n = chainSupport U n ⊓ chainSupport V n := by
  simp only [chainSupport_eq]
  exact (SingularMayerVietoris.supportedChainSubmodule_inf U V n).symm

end Newman.Cyclic.Relative
end

section
open CategoryTheory Set Function Topology
namespace Newman.Cyclic.Relative

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.exists_closedBalls_cover, obligation o001, Submission/Obl/hs_newman/Cyclic/CompactLocal.lean:34-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, CompactLocal.lean.
/-- Finitely many small closed balls about points of a compact set `K` cover `K` and avoid a
compact set `T` disjoint from `K`. -/
theorem exists_closedBalls_cover {K T : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hT : IsCompact T) (hTK : T ⊆ Kᶜ) :
    ∃ (F : Finset (EuclideanSpace ℝ (Fin 3))) (r : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ x ∈ F, x ∈ K ∧ 0 < r x) ∧ K ⊆ ⋃ x ∈ F, Metric.closedBall x (r x) ∧
        T ⊆ (⋃ x ∈ F, Metric.closedBall x (r x))ᶜ := by
  -- about each point of `K` a closed ball missing `T`
  have h : ∀ x, ∃ ε > 0, x ∈ K → Metric.closedBall x ε ⊆ Tᶜ := by
    intro x
    by_cases hx : x ∈ K
    · have hxT : x ∉ T := fun h => hTK h hx
      obtain ⟨ε, hε, hεT⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (hT.isClosed.isOpen_compl.mem_nhds hxT)
      exact ⟨ε, hε, fun _ => hεT⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr0 hr using h
  -- finitely many of the open balls cover `K`
  obtain ⟨F, hFK, hKF⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (r x))
    (fun x _ => Metric.ball_mem_nhds x (hr0 x))
  refine ⟨F, r, fun x hx => ⟨hFK x hx, hr0 x⟩, ?_, ?_⟩
  · exact hKF.trans (iUnion₂_mono fun x _ => Metric.ball_subset_closedBall)
  · intro t ht hmem
    obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp hmem
    exact hr x (hFK x hx) htx ht

end Newman.Cyclic.Relative
end

section
open CategoryTheory Set Function
namespace Newman.Cyclic.Relative
variable {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.subset_compl_singleton_of_notMem, obligation o001, Submission/Obl/hs_newman/Cyclic/Good.lean:32-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, Good.lean.
theorem subset_compl_singleton_of_notMem {U : Set X} {x : X} (hx : x ∉ U) :
    U ⊆ ({x}ᶜ : Set X) := fun _ hy hyx => hx (hyx ▸ hy)

end Newman.Cyclic.Relative
end

section
open CategoryTheory CategoryTheory.Limits Mathoverflow1973
open Set Function
namespace Newman.Cyclic.Relative
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.homology, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:73-74, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- Integral homology of a pair. -/
abbrev homology (U : Set X) (n : ℕ) := (complex U).homology n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toRelative, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:76-79, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- The absolute-to-relative homology map. -/
def toRelative (U : Set X) (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n →ₗ[ℤ] homology U n :=
  (HomologicalComplex.homologyMap (projection U) n).hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.boundary, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:81-84, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- The boundary map in the long exact sequence of a pair. -/
def boundary (U : Set X) (n : ℕ) :
    homology U (n + 1) →ₗ[ℤ] SingularMayerVietoris.SingularHomology U n :=
  SingularMayerVietoris.connectingMap (sequence_shortExact U) n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.boundary_range, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:86-90, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
theorem boundary_range (U : Set X) (n : ℕ) :
    LinearMap.range (boundary U n) =
      LinearMap.ker (SingularMayerVietoris.singularHomologyMap
        (subtypeMap U) n) :=
  SingularMayerVietoris.exact_at_leftHomology (sequence_shortExact U) n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toRelative_range, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:92-94, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
theorem toRelative_range (U : Set X) (n : ℕ) :
    LinearMap.range (toRelative U (n + 1)) = LinearMap.ker (boundary U n) :=
  SingularMayerVietoris.exact_at_rightHomology (sequence_shortExact U) n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toRelative_ker, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:96-100, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
theorem toRelative_ker (U : Set X) (n : ℕ) :
    LinearMap.ker (toRelative U n) =
      LinearMap.range (SingularMayerVietoris.singularHomologyMap
        (subtypeMap U) n) :=
  (SingularMayerVietoris.exact_at_middleHomology (sequence_shortExact U) n).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.homologyMap, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:135-138, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- The homomorphism induced on relative homology. -/
def homologyMap (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) (n : ℕ) :
    homology U n →ₗ[ℤ] homology V n :=
  (HomologicalComplex.homologyMap (map f U V hf) n).hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.sequenceMap, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:153-160, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- A map of pairs induces a morphism between their exact sequences. -/
def sequenceMap (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    sequence U ⟶ sequence V where
  τ₁ := chainMap (restrict f U V hf)
  τ₂ := chainMap f
  τ₃ := map f U V hf
  comm₁₂ := (inclusion_naturality f U V hf).symm
  comm₂₃ := (projection_map f U V hf).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.boundary_naturality, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:162-167, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
theorem boundary_naturality (f : C(X, Y)) (U : Set X) (V : Set Y)
    (hf : MapsTo f U V) (n : ℕ) :
    (SingularMayerVietoris.singularHomologyMap (restrict f U V hf) n).comp (boundary U n) =
      (boundary V n).comp (homologyMap f U V hf (n + 1)) :=
  SingularMayerVietoris.connectingMap_naturality (sequence_shortExact U)
    (sequenceMap f U V hf) (sequence_shortExact V) n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.boundary_bijective, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:169-180, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
/-- For a contractible ambient space, the relative boundary is an isomorphism
in positive degrees. -/
theorem boundary_bijective [ContractibleSpace X] (U : Set X) (n : ℕ) (hn : 0 < n) :
    Bijective (boundary U n) := by
  let := PeriodTorusHigherHomology.contractible_homology_subsingleton X n hn.ne'
  let := PeriodTorusHigherHomology.contractible_homology_subsingleton X (n + 1)
    (Nat.succ_ne_zero n)
  constructor
  · rw [← LinearMap.ker_eq_bot, ← toRelative_range]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  · rw [← LinearMap.range_eq_top, boundary_range]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.boundaryEquiv, obligation o001, Submission/Obl/hs_newman/Cyclic/Relative.lean:182-184, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008/x0017 commit ced747d, Relative.lean.
--     public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
--     This uses the pinned `LeanPool.HopfProblem` singular chain and long exact sequence
--     APIs. The chain quotient is the categorical cokernel of the inclusion of a
--     subspace. No assumptions about a fiber being finite or discrete are made.
def boundaryEquiv [ContractibleSpace X] (U : Set X) (n : ℕ) (hn : 0 < n) :
    homology U (n + 1) ≃ₗ[ℤ] SingularMayerVietoris.SingularHomology U n :=
  LinearEquiv.ofBijective (boundary U n) (boundary_bijective U n hn)

end Newman.Cyclic.Relative
end

section
open CategoryTheory CategoryTheory.Limits
open Set Function
namespace OpenPair
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.pairMap_ext, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:43-51, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
/-- For subspace pairs, the ambient map determines the entire morphism. -/
theorem pairMap_ext {P Q : SSetPair} {f g : P ⟶ Q}
    (h : (SSetPair.forget.map f).right = (SSetPair.forget.map g).right) : f = g := by
  have : Mono (SSetPair.forget.obj Q).hom := Q.prop
  apply SSetPair.forget.map_injective
  apply Arrow.hom_ext
  · apply (cancel_mono (SSetPair.forget.obj Q).hom).mp
    rw [(SSetPair.forget.map f).w, (SSetPair.forget.map g).w, h]
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.pairMap_id, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:53-57, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
@[local simp] theorem pairMap_id (U : Set X) :
    pairMap (ContinuousMap.id X) U U (fun _ h => h) = 𝟙 (pair U) := by
  apply pairMap_ext
  change TopCat.toSSet.map (𝟙 (TopCat.of X)) = 𝟙 _
  exact TopCat.toSSet.map_id _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.pairMap_comp, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:59-65, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
theorem pairMap_comp (f : C(X, Y)) (g : C(Y, Z))
    (U : Set X) (V : Set Y) (W : Set Z) (hf : MapsTo f U V) (hg : MapsTo g V W) :
    pairMap f U V hf ≫ pairMap g V W hg = pairMap (g.comp f) U W (hg.comp hf) := by
  apply pairMap_ext
  change TopCat.toSSet.map (TopCat.ofHom f) ≫ TopCat.toSSet.map (TopCat.ofHom g) = _
  rw [← Functor.map_comp]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.relativeMap, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:70-73, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
abbrev relativeMap (A : ModuleCat.{0} ℤ) (f : C(X, Y))
    (U : Set X) (V : Set Y) (hf : MapsTo f U V) (n : ℕ) :
    relativeHomology A U n →ₗ[ℤ] relativeHomology A V n :=
  (SSetPair.homologyMap (pairMap f U V hf) A n).hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.restrictHomology, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:75-76, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
abbrev restrictHomology (A : ModuleCat.{0} ℤ) {U V : Set X} (h : U ⊆ V) (n : ℕ) :=
  relativeMap A (ContinuousMap.id X) U V h n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.restrictHomology_trans, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:78-85, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
theorem restrictHomology_trans (A : ModuleCat.{0} ℤ) {U V W : Set X}
    (h : U ⊆ V) (h' : V ⊆ W) (n : ℕ) (a : relativeHomology A U n) :
    restrictHomology A h' n (restrictHomology A h n a) =
      restrictHomology A (h.trans h') n a := by
  have he := SSetPair.homologyMap_comp (pairMap (ContinuousMap.id X) U V h)
    (pairMap (ContinuousMap.id X) V W h') A n
  erw [pairMap_comp] at he
  exact congrArg (fun f => f.hom a) he.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.pointRestriction, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/Basic.lean:87-89, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, Basic.lean.
abbrev pointRestriction (A : ModuleCat.{0} ℤ) {K : Set X} {x : X}
    (hx : x ∈ K) (n : ℕ) :=
  restrictHomology A (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) n

end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits Simplicial Set Function
namespace OpenPair
namespace CompactChains
variable (A : ModuleCat.{0} ℤ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.simplex_compact, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:23-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
local instance simplex_compact (n : ℕ) : CompactSpace (SimplexCategory.toTop.{0}.obj ⦋n⦌) :=
  inferInstanceAs (CompactSpace (ULift (Convexity.StdSimplex ℝ (Fin (n + 1)))))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.chainEquiv, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:26-30, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
/-- Simplicial chains are finitely supported coefficient functions. -/
def chainEquiv (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex A).X n ≃ₗ[ℤ] (X _⦋n⦌ →₀ A) :=
  ((X.isColimitChainComplexXCofan A n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ A (X _⦋n⦌))).toLinearEquiv.toAddEquiv.toIntLinearEquiv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.chainEquiv_generator, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:32-36, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
theorem chainEquiv_generator (X : SSet.{0}) (n : ℕ) (σ : X _⦋n⦌) (a : A) :
    chainEquiv A X n ((X.ιChainComplex (R := A) σ).hom a) = Finsupp.single σ a := by
  have h := (X.isColimitChainComplexXCofan A n).comp_coconePointUniqueUpToIso_hom
    (ModuleCat.finsuppCoconeIsColimit ℤ A (X _⦋n⦌)) (Discrete.mk σ)
  exact congrArg (fun k => k.hom a) h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.chainEquiv_symm_single, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:38-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
theorem chainEquiv_symm_single (X : SSet.{0}) (n : ℕ) (σ : X _⦋n⦌) (a : A) :
    (chainEquiv A X n).symm (Finsupp.single σ a) = (X.ιChainComplex (R := A) σ).hom a := by
  apply (chainEquiv A X n).injective
  rw [LinearEquiv.apply_symm_apply, chainEquiv_generator]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.induction, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:43-53, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
/-- An induction principle that exposes the finite simplex support. -/
theorem induction (X : SSet.{0}) (n : ℕ) {p : (X.chainComplex A).X n → Prop}
    (zero : p 0) (add : ∀ a b, p a → p b → p (a + b))
    (generator : ∀ (σ : X _⦋n⦌) (a : A), p ((X.ιChainComplex (R := A) σ).hom a))
    (c : (X.chainComplex A).X n) : p c := by
  obtain ⟨d, rfl⟩ := (chainEquiv A X n).symm.surjective c
  induction d using Finsupp.induction with
  | zero => simpa only [map_zero] using zero
  | single_add σ a d _ _ ih =>
    rw [map_add, chainEquiv_symm_single]
    exact add _ _ (generator σ a) ih

end CompactChains
end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits Simplicial Set Function
namespace OpenPair
namespace CompactChains
variable (A : ModuleCat.{0} ℤ)
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.singular, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:57-57, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
abbrev singular (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.chains, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:58-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
abbrev chains (X : Type) [TopologicalSpace X] := (singular X).chainComplex A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.chainMap, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:59-59, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
abbrev chainMap (f : C(X, Y)) := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.inclusion, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:60-60, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
abbrev inclusion (U : Set X) := chainMap A (ContinuousMap.subtypeVal U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.chainMap_comp, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:62-65, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
theorem chainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    chainMap A (g.comp f) = chainMap A f ≫ chainMap A g :=
  (TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj A).map_comp
    (TopCat.ofHom f) (TopCat.ofHom g)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.chainMap_generator, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:67-71, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
theorem chainMap_generator (f : C(X, Y)) (n : ℕ) (σ : singular X _⦋n⦌) (a : A) :
    ((chainMap A f).f n).hom (((singular X).ιChainComplex (R := A) σ).hom a) =
      ((singular Y).ιChainComplex (R := A) ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ)).hom a :=
  congrArg (fun k => k.hom a) (SSet.ι_chainComplexMap_f (singular X) (singular Y)
    (TopCat.toSSet.map (TopCat.ofHom f)) A σ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.support, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:73-75, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
/-- Chains lying in the image of the subspace chain complex. -/
def support (U : Set X) (n : ℕ) : Submodule ℤ ((chains A X).X n) :=
  LinearMap.range ((inclusion A U).f n).hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.support_mono, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:77-82, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
theorem support_mono {U V : Set X} (h : U ⊆ V) (n : ℕ) : support A U n ≤ support A V n := by
  rintro _ ⟨c, rfl⟩
  let i : C(U, V) := ⟨fun u => ⟨u.val, h u.property⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨((chainMap A i).f n).hom c, ?_⟩
  have he := chainMap_comp A i (ContinuousMap.subtypeVal V)
  exact (congrArg (fun k => (k.f n).hom c) he).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.generator_supported, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:84-92, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
/-- A simplex with coefficient is carried by its compact image. -/
theorem generator_supported (n : ℕ) (σ : singular X _⦋n⦌) (a : A) :
    ((singular X).ιChainComplex (R := A) σ).hom a ∈ support A (range σ.down.hom) n := by
  let τ : singular (range σ.down.hom) _⦋n⦌ :=
    ULift.up (TopCat.ofHom ⟨fun t => ⟨σ.down.hom t, ⟨t, rfl⟩⟩,
      σ.down.hom.continuous.subtype_mk _⟩)
  refine ⟨((singular (range σ.down.hom)).ιChainComplex (R := A) τ).hom a, ?_⟩
  rw [chainMap_generator]
  congr 2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.CompactChains.exists_compact_support, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/CompactChains.lean:94-119, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, CompactChains.lean.
/-- Every supported chain is carried by a compact subset of its subspace. -/
theorem exists_compact_support (U : Set X) (n : ℕ) (c : (chains A X).X n)
    (hc : c ∈ support A U n) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ c ∈ support A K n := by
  classical
  obtain ⟨b, rfl⟩ := hc
  refine induction A (singular U) n (p := fun b =>
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ((inclusion A U).f n).hom b ∈ support A K n) ?_ ?_ ?_ b
  · exact ⟨∅, isCompact_empty, empty_subset _, by simp only [map_zero]; exact Submodule.zero_mem _⟩
  · intro a b ha hb
    obtain ⟨K, hK, hKU, ha⟩ := ha
    obtain ⟨L, hL, hLU, hb⟩ := hb
    refine ⟨K ∪ L, hK.union hL, union_subset hKU hLU, ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (support_mono A subset_union_left n ha)
      (support_mono A subset_union_right n hb)
  · intro σ a
    have : CompactSpace ↑(Opposite.unop (SimplexCategory.toTop.{0}.op.obj
        (Opposite.op (SimplexCategory.mk n)))) := simplex_compact n
    let τ := (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))).app _ σ
    refine ⟨range τ.down.hom, isCompact_range τ.down.hom.continuous, ?_, ?_⟩
    · rintro x ⟨t, rfl⟩
      exact (σ.down.hom t).property
    · rw [chainMap_generator]
      exact generator_supported A n τ a

end CompactChains
end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits
open Set Function
namespace ProperCurveTopLocalVanishing
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.subtype_mono, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:22-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
local instance subtype_mono (U : Set X) :
    Mono (TopCat.ofHom (ContinuousMap.subtypeVal U)) :=
  (TopCat.mono_iff_injective _).2 Subtype.val_injective

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pair, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:26-28, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
/-- The singular pair of a space and one of its subsets. -/
abbrev pair (U : Set X) : SSetPair :=
  SSetPair.of (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pairMap, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:30-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
/-- The canonical map of singular pairs induced by a continuous map. -/
def pairMap (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    pair U ⟶ pair V :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom
      ⟨fun x => ⟨f x, hf x.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (TopCat.toSSet.map (TopCat.ofHom f)) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
        TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pairMap_ext, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:43-51, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
/-- For subspace pairs, the ambient map determines the entire morphism. -/
theorem pairMap_ext {P Q : SSetPair} {f g : P ⟶ Q}
    (h : (SSetPair.forget.map f).right = (SSetPair.forget.map g).right) : f = g := by
  have : Mono (SSetPair.forget.obj Q).hom := Q.prop
  apply SSetPair.forget.map_injective
  apply Arrow.hom_ext
  · apply (cancel_mono (SSetPair.forget.obj Q).hom).mp
    rw [(SSetPair.forget.map f).w, (SSetPair.forget.map g).w, h]
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pairMap_id, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:53-57, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
@[local simp] theorem pairMap_id (U : Set X) :
    pairMap (ContinuousMap.id X) U U (fun _ h => h) = 𝟙 (pair U) := by
  apply pairMap_ext
  change TopCat.toSSet.map (𝟙 (TopCat.of X)) = 𝟙 _
  exact TopCat.toSSet.map_id _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pairMap_comp, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:59-65, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
theorem pairMap_comp (f : C(X, Y)) (g : C(Y, Z))
    (U : Set X) (V : Set Y) (W : Set Z) (hf : MapsTo f U V) (hg : MapsTo g V W) :
    pairMap f U V hf ≫ pairMap g V W hg = pairMap (g.comp f) U W (hg.comp hf) := by
  apply pairMap_ext
  change TopCat.toSSet.map (TopCat.ofHom f) ≫ TopCat.toSSet.map (TopCat.ofHom g) = _
  rw [← Functor.map_comp]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.relativeHomology, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:67-68, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
abbrev relativeHomology (A : ModuleCat.{0} ℤ) (U : Set X) (n : ℕ) : ModuleCat.{0} ℤ :=
  (pair U).homology A n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.relativeMap, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:70-73, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
abbrev relativeMap (A : ModuleCat.{0} ℤ) (f : C(X, Y))
    (U : Set X) (V : Set Y) (hf : MapsTo f U V) (n : ℕ) :
    relativeHomology A U n →ₗ[ℤ] relativeHomology A V n :=
  (SSetPair.homologyMap (pairMap f U V hf) A n).hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.restrictHomology, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:75-76, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
abbrev restrictHomology (A : ModuleCat.{0} ℤ) {U V : Set X} (h : U ⊆ V) (n : ℕ) :=
  relativeMap A (ContinuousMap.id X) U V h n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pointRestriction, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:87-89, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
abbrev pointRestriction (A : ModuleCat.{0} ℤ) {K : Set X} {x : X}
    (hx : x ∈ K) (n : ℕ) :=
  restrictHomology A (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pairChain_projective, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Basic.lean:91-102, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Basic.lean.
/-- Relative singular chains have projective terms when their coefficients do. -/
theorem pairChain_projective (P : SSetPair.{0}) (A : ModuleCat.{0} ℤ) [Projective A]
    (n : ℕ) : Projective ((P.chainComplex A).X n) := by
  let f := P.hom.app (Opposite.op (SimplexCategory.mk n))
  let c := sigmaConstCokernelCofork A f
  have hc : IsColimit c := isColimitSigmaConstCokernelCofork A f
  let e : (P.chainComplex A).X n ≅ c.pt :=
    (P.isColimitCokernelCoforkChainComplexX A n).coconePointUniqueUpToIso hc
  have hcP : Projective c.pt := by
    change Projective (∐ fun _ : ((range f)ᶜ : Set _) => A)
    infer_instance
  exact Projective.of_iso e.symm hcP

end ProperCurveTopLocalVanishing
end

section
namespace BicollarIsolatedNormalChart
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_isolated_normal_chart.exists_centered_open_embedding, obligation o266, Submission/Obl/hs_bicollar_isolated_normal_chart.lean:17-31, lib 73afa41051ce.
/-- A centered chart, expressed as an open embedding of the whole model space. -/
theorem exists_centered_open_embedding
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (x : M) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ d : ContinuousMap E M, IsOpenEmbedding d ∧ d 0 = x ∧ Set.range d ⊆ U := by
  obtain ⟨V, hxV, hVo, hVU, e, he⟩ :=
    CyclicBranchDiskNeighborhoods.exists_pointed_chart_subset (E := E) x hU hxU
  let d : ContinuousMap E M :=
    (ContinuousMap.subtypeVal V).comp ⟨e.symm, e.symm.continuous⟩
  refine ⟨d, hVo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding, ?_, ?_⟩
  · change (e.symm 0 : M) = x
    rw [← he, e.symm_apply_apply]
  · rintro _ ⟨v, rfl⟩
    exact hVU (e.symm v).property

end BicollarIsolatedNormalChart
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
