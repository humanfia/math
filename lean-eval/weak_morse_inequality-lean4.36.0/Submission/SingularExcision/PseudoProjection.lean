import Submission.SingularExcision.Subcomplexes

/-!
# A pseudo-projection criterion for subcomplex quasi-isomorphisms

Homological algebra for proving that a subcomplex inclusion is a quasi-isomorphism from an
eventual projection and a chain homotopy.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u v w

/-! ## A pseudo-projection criterion for subcomplex quasi-isomorphisms -/

lemma exists_dFrom_of_homologyπ_eq_zero
    {R : Type u} [Ring R] (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (n : ℕ) (z : (K.sc n).cycles) (hz : (K.sc n).homologyπ z = 0) :
    ∃ y : K.xPrev n, K.dTo n y = (K.sc n).iCycles z := by
  have hq :
      (K.sc n).moduleCatLeftHomologyData.π
          ((K.sc n).moduleCatCyclesIso.hom z) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← (K.sc n).π_moduleCatCyclesIso_hom,
      ConcreteCategory.comp_apply, hz, map_zero]
  change Submodule.Quotient.mk
      ((K.sc n).moduleCatCyclesIso.hom z) = 0 at hq
  have hmem := (Submodule.Quotient.mk_eq_zero
    (LinearMap.range (K.sc n).moduleCatToCycles)).mp hq
  rcases hmem with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have hy' := congrArg Subtype.val hy
  change K.dTo n y =
    (K.sc n).moduleCatLeftHomologyData.i
      ((K.sc n).moduleCatCyclesIso.hom z) at hy'
  exact hy'.trans ((K.sc n).moduleCatCyclesIso_hom_i_apply z)

lemma homologyπ_eq_zero_of_exists_dTo
    {R : Type u} [Ring R] (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (n : ℕ) (z : (K.sc n).cycles) (y : K.xPrev n)
    (hy : K.dTo n y = (K.sc n).iCycles z) :
    (K.sc n).homologyπ z = 0 := by
  apply (ModuleCat.mono_iff_injective
    (K.sc n).moduleCatHomologyIso.hom).mp inferInstance
  rw [map_zero, ← ConcreteCategory.comp_apply, (K.sc n).π_moduleCatCyclesIso_hom,
    ConcreteCategory.comp_apply]
  change Submodule.Quotient.mk
      ((K.sc n).moduleCatCyclesIso.hom z) = 0
  apply (Submodule.Quotient.mk_eq_zero
    (LinearMap.range (K.sc n).moduleCatToCycles)).mpr
  refine ⟨y, ?_⟩
  apply Subtype.ext
  exact hy.trans ((K.sc n).moduleCatCyclesIso_hom_i_apply z).symm

def restrictEndomorphismToSubcomplex
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ∀ n, Submodule R (C.X n))
    (hcompat : ∀ i j, (ComplexShape.down ℕ).Rel i j →
      Submodule.map (C.d i j).hom (M i) ≤ M j)
    (p : C ⟶ C)
    (hp : ∀ i, Submodule.map (p.f i).hom (M i) ≤ M i) :
    ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat ⟶
      ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat where
  f i := ModuleCat.ofHom <|
    ((p.f i).hom.domRestrict (M i)).codRestrict (M i) (by
      intro x
      exact hp i (Submodule.mem_map_of_mem x.property))
  comm' i j _ := by
    ext x
    apply Subtype.ext
    exact congrArg (fun q : C.X i ⟶ C.X j ↦ q.hom x.1)
      (p.comm i j)

def restrictHomotopyToSubcomplex
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ∀ n, Submodule R (C.X n))
    (hcompat : ∀ i j, (ComplexShape.down ℕ).Rel i j → Submodule.map (C.d i j).hom (M i) ≤ M j)
    (p : C ⟶ C) (s : Homotopy (𝟙 C) p)
    (hp : ∀ i, Submodule.map (p.f i).hom (M i) ≤ M i)
    (hs : ∀ i j, Submodule.map (s.hom i j).hom (M i) ≤ M j) :
    Homotopy
      (𝟙 (ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat))
      (restrictEndomorphismToSubcomplex C M hcompat p hp) where
  hom i j := ModuleCat.ofHom <|
    ((s.hom i j).hom.domRestrict (M i)).codRestrict (M j) (by
      intro x
      exact hs i j (Submodule.mem_map_of_mem x.property))
  zero i j hij := by
    ext x
    change (s.hom i j).hom x.1 = 0
    rw [s.zero i j hij]
    rfl
  comm i := by
    ext x
    apply Subtype.ext
    simp only [dNext, prevD, AddMonoidHom.mk'_apply, ModuleCat.hom_add, LinearMap.add_apply]
    simp only [ModuleCat.subcomplexOfCompatibleSubmodules, restrictEndomorphismToSubcomplex]
    exact congrArg (fun q : C.X i ⟶ C.X i ↦ q.hom x.1) (s.comm i)

def iterateEndomorphism
    {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ}
    (p : C ⟶ C) (k : ℕ) : C ⟶ C :=
  match k with
  | 0 => 𝟙 C
  | k + 1 => iterateEndomorphism p k ≫ p
termination_by k

lemma homologyMap_iterateEndomorphism_eq_id
    {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ}
    (p : C ⟶ C) (s : Homotopy (𝟙 C) p) (k n : ℕ) :
    HomologicalComplex.homologyMap (iterateEndomorphism p k) n =
      𝟙 (C.homology n) := by
  induction k with
  | zero => simp [iterateEndomorphism]
  | succ k ih =>
      rw [iterateEndomorphism, HomologicalComplex.homologyMap_comp,
        ← s.homologyMap_eq, HomologicalComplex.homologyMap_id, ih,
        Category.comp_id]

lemma iterateEndomorphism_f_apply
    {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ}
    (p : C ⟶ C) (k n : ℕ) (x : C.X n) :
    ((iterateEndomorphism p k).f n).hom x = (p.f n).hom^[k] x := by
  induction k with
  | zero => simp [iterateEndomorphism]
  | succ k ih =>
      rw [iterateEndomorphism]
      change (p.f n).hom (((iterateEndomorphism p k).f n).hom x) = _
      rw [ih, Function.iterate_succ_apply']

lemma restrictEndomorphism_comp_inclusion
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ∀ n, Submodule R (C.X n))
    (hcompat : ∀ i j, (ComplexShape.down ℕ).Rel i j →
      Submodule.map (C.d i j).hom (M i) ≤ M j)
    (p : C ⟶ C)
    (hp : ∀ i, Submodule.map (p.f i).hom (M i) ≤ M i) :
    restrictEndomorphismToSubcomplex C M hcompat p hp ≫
        ModuleCat.subcomplexOfCompatibleSubmodulesInclusion C M hcompat =
      ModuleCat.subcomplexOfCompatibleSubmodulesInclusion C M hcompat ≫ p := by
  ext n : 2
  ext x
  rfl

lemma iterateRestrictEndomorphism_comp_inclusion
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ∀ n, Submodule R (C.X n))
    (hcompat : ∀ i j, (ComplexShape.down ℕ).Rel i j →
      Submodule.map (C.d i j).hom (M i) ≤ M j)
    (p : C ⟶ C)
    (hp : ∀ i, Submodule.map (p.f i).hom (M i) ≤ M i)
    (k : ℕ) :
    iterateEndomorphism
        (restrictEndomorphismToSubcomplex C M hcompat p hp) k ≫
        ModuleCat.subcomplexOfCompatibleSubmodulesInclusion C M hcompat =
      ModuleCat.subcomplexOfCompatibleSubmodulesInclusion C M hcompat ≫
        iterateEndomorphism p k := by
  induction k with
  | zero => simp [iterateEndomorphism]
  | succ k ih =>
      rw [iterateEndomorphism, iterateEndomorphism]
      simp only [Category.assoc]
      rw [restrictEndomorphism_comp_inclusion, ← Category.assoc, ih,
        Category.assoc]

lemma iterateRestrictEndomorphism_val
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ∀ n, Submodule R (C.X n))
    (hcompat : ∀ i j, (ComplexShape.down ℕ).Rel i j →
      Submodule.map (C.d i j).hom (M i) ≤ M j)
    (p : C ⟶ C)
    (hp : ∀ i, Submodule.map (p.f i).hom (M i) ≤ M i)
    (k n : ℕ)
    (x : (ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat).X n) :
    (((iterateEndomorphism
      (restrictEndomorphismToSubcomplex C M hcompat p hp) k).f n).hom x).1 =
      ((iterateEndomorphism p k).f n).hom x.1 := by
  have h := congrArg
    (fun q :
      ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat ⟶ C ↦
        (q.f n).hom x)
    (iterateRestrictEndomorphism_comp_inclusion C M hcompat p hp k)
  exact h

def subcomplexCycleOfCycleMem
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ∀ n, Submodule R (C.X n))
    (hcompat : ∀ i j, (ComplexShape.down ℕ).Rel i j →
      Submodule.map (C.d i j).hom (M i) ≤ M j)
    (n : ℕ) (z : (C.sc n).cycles)
    (hz : C.iCycles n z ∈ M n) :
    ((ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat).sc n).cycles := by
  let D := ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat
  let xD : D.X n := ⟨C.iCycles n z, hz⟩
  let xker : LinearMap.ker (D.dFrom n).hom :=
    ⟨xD, by
      apply Subtype.ext
      change C.dFrom n (C.iCycles n z) = 0
      have h := congrArg (fun q : C.cycles n ⟶ C.xNext n ↦ q.hom z)
        (C.sc n).iCycles_g
      change C.dFrom n (C.iCycles n z) = 0 at h
      exact h⟩
  exact (D.sc n).moduleCatCyclesIso.inv xker

lemma subcomplexCycleOfCycleMem_iCycles_val
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ∀ n, Submodule R (C.X n))
    (hcompat : ∀ i j, (ComplexShape.down ℕ).Rel i j →
      Submodule.map (C.d i j).hom (M i) ≤ M j)
    (n : ℕ) (z : (C.sc n).cycles)
    (hz : C.iCycles n z ∈ M n) :
    (((ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat).iCycles n)
      (subcomplexCycleOfCycleMem C M hcompat n z hz)).1 =
      C.iCycles n z := by
  let D := ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat
  let xD : D.X n := ⟨C.iCycles n z, hz⟩
  let xker : LinearMap.ker (D.dFrom n).hom :=
    ⟨xD, by
      apply Subtype.ext
      change C.dFrom n (C.iCycles n z) = 0
      have h := congrArg (fun q : C.cycles n ⟶ C.xNext n ↦ q.hom z)
        (C.sc n).iCycles_g
      change C.dFrom n (C.iCycles n z) = 0 at h
      exact h⟩
  have h := congrArg
    (fun q : (D.sc n).moduleCatLeftHomologyData.K ⟶ D.X n ↦
      q.hom xker)
    (D.sc n).moduleCatCyclesIso_inv_iCycles
  exact congrArg Subtype.val h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma subcomplexOfCompatibleSubmodulesInclusion_quasiIso_of_pseudoProjection
    {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (M : ∀ n, Submodule R (C.X n))
    (hcompat : ∀ i j, (ComplexShape.down ℕ).Rel i j →
      Submodule.map (C.d i j).hom (M i) ≤ M j)
    (p : C ⟶ C) (s : Homotopy (𝟙 C) p)
    (hp_eventual : ∀ i x, ∃ k, (p.f i).hom^[k] x ∈ M i)
    (hp : ∀ i, Submodule.map (p.f i).hom (M i) ≤ M i)
    (hs : ∀ i j, Submodule.map (s.hom i j).hom (M i) ≤ M j) :
    QuasiIso (ModuleCat.subcomplexOfCompatibleSubmodulesInclusion C M hcompat) := by
  let D := ModuleCat.subcomplexOfCompatibleSubmodules C M hcompat
  let ι : D ⟶ C :=
    ModuleCat.subcomplexOfCompatibleSubmodulesInclusion C M hcompat
  let pD : D ⟶ D :=
    restrictEndomorphismToSubcomplex C M hcompat p hp
  let sD : Homotopy (𝟙 D) pD :=
    restrictHomotopyToSubcomplex C M hcompat p s hp hs
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap,
    ConcreteCategory.isIso_iff_bijective]
  constructor
  · have hinjZero : ∀ z : D.homology n, HomologicalComplex.homologyMap ι n z = 0 → z = 0 := by
      intro z hz
      obtain ⟨zc, rfl⟩ : ∃ zc : D.cycles n, D.homologyπ n zc = z := by
        exact (ModuleCat.epi_iff_surjective (D.homologyπ n)).mp inferInstance z
      have hzC : C.homologyπ n (HomologicalComplex.cyclesMap ι n zc) = 0 := by
        have hnat := congrArg (fun q : D.cycles n ⟶ C.homology n ↦ q.hom zc)
          (HomologicalComplex.homologyπ_naturality ι n)
        simpa only [ConcreteCategory.comp_apply] using hnat.symm.trans hz
      rcases exists_dFrom_of_homologyπ_eq_zero C n
        (HomologicalComplex.cyclesMap ι n zc) hzC with ⟨y, hy⟩
      change C.dTo n y =
        C.iCycles n (HomologicalComplex.cyclesMap ι n zc) at hy
      rcases hp_eventual ((ComplexShape.down ℕ).prev n) y with ⟨k, hky⟩
      let yD : D.xPrev n :=
        ⟨((iterateEndomorphism p k).prev n).hom y, by
          simpa [D, iterateEndomorphism_f_apply] using hky⟩
      let zck : D.cycles n :=
        HomologicalComplex.cyclesMap (iterateEndomorphism pD k) n zc
      have hboundary : D.dTo n yD = D.iCycles n zck := by
        apply Subtype.ext
        calc
        _ = ((iterateEndomorphism p k).f n).hom (C.dTo n y) :=
          congrArg (fun q : C.xPrev n ⟶ C.X n ↦ q.hom y) ((iterateEndomorphism p k).comm_to n)
        _ = (((iterateEndomorphism pD k).f n).hom (D.iCycles n zc)).1 := by
          rw [hy, iterateRestrictEndomorphism_val C M hcompat p hp]
          congr 2
          exact congrArg (fun q : D.cycles n ⟶ C.X n ↦ q.hom zc)
            (HomologicalComplex.cyclesMap_i ι n)
        _ = ((D.iCycles n) zck).1 := by
          have h := congrArg
            (fun q : D.cycles n ⟶ D.X n ↦ q.hom zc)
            (HomologicalComplex.cyclesMap_i
              (iterateEndomorphism pD k) n)
          exact congrArg Subtype.val h.symm
      have hzck : D.homologyπ n zck = 0 :=
        homologyπ_eq_zero_of_exists_dTo D n zck yD hboundary
      have hiter := homologyMap_iterateEndomorphism_eq_id pD sD k n
      have hiterApp := congrArg
        (fun q : D.homology n ⟶ D.homology n ↦ q.hom (D.homologyπ n zc)) hiter
      have hnat := congrArg
        (fun q : D.cycles n ⟶ D.homology n ↦ q.hom zc)
        (HomologicalComplex.homologyπ_naturality
          (iterateEndomorphism pD k) n)
      exact hiterApp.symm.trans (hnat.trans hzck)
    intro a b hab
    rw [← sub_eq_zero]
    apply hinjZero (a - b)
    rw [map_sub, hab, sub_self]
  · intro z
    obtain ⟨zc, rfl⟩ : ∃ zc : C.cycles n, C.homologyπ n zc = z := by
      exact (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance z
    rcases hp_eventual n (C.iCycles n zc) with ⟨k, hk⟩
    let zck : C.cycles n :=
      HomologicalComplex.cyclesMap (iterateEndomorphism p k) n zc
    have hzckMem : C.iCycles n zck ∈ M n := by
      have h := congrArg
        (fun q : C.cycles n ⟶ C.X n ↦ q.hom zc)
        (HomologicalComplex.cyclesMap_i (iterateEndomorphism p k) n)
      change C.iCycles n zck =
        ((iterateEndomorphism p k).f n).hom (C.iCycles n zc) at h
      rw [h]
      simpa [iterateEndomorphism_f_apply] using hk
    let zD : D.cycles n :=
      subcomplexCycleOfCycleMem C M hcompat n zck hzckMem
    refine ⟨D.homologyπ n zD, ?_⟩
    have hnatι := congrArg
      (fun q : D.cycles n ⟶ C.homology n ↦ q.hom zD)
      (HomologicalComplex.homologyπ_naturality ι n)
    change (HomologicalComplex.homologyMap ι n).hom
        (D.homologyπ n zD) =
      C.homologyπ n (HomologicalComplex.cyclesMap ι n zD) at hnatι
    have hcyc : HomologicalComplex.cyclesMap ι n zD = zck := by
      apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
      have hι := congrArg
        (fun q : D.cycles n ⟶ C.X n ↦ q.hom zD) (HomologicalComplex.cyclesMap_i ι n)
      change C.iCycles n (HomologicalComplex.cyclesMap ι n zD) =
        (D.iCycles n zD).1 at hι
      rw [hι]
      exact subcomplexCycleOfCycleMem_iCycles_val C M hcompat n zck hzckMem
    rw [hcyc] at hnatι
    have hiter := homologyMap_iterateEndomorphism_eq_id p s k n
    have hiterApp := congrArg
      (fun q : C.homology n ⟶ C.homology n ↦ q.hom (C.homologyπ n zc)) hiter
    have hnat := congrArg
      (fun q : C.cycles n ⟶ C.homology n ↦ q.hom zc)
      (HomologicalComplex.homologyπ_naturality
        (iterateEndomorphism p k) n)
    exact hnatι.trans (hnat.symm.trans hiterApp)

end

end Submission.SingularExcision
