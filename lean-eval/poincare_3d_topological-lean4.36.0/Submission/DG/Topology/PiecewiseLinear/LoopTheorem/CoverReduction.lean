-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/HomologyCocycle.lean, DifferentialGeometry/Topology/PiecewiseLinear/DoubleCoverExistence.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CoverReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyClasses
import Submission.DG.Topology.PiecewiseLinear.DoubleCoverComplex
import Submission.DG.Topology.PiecewiseLinear.HandleCount
import Submission.DG.Topology.PiecewiseLinear.CoveringTriangulation
import Submission.DG.Topology.PiecewiseLinear.Orientation
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CoverNormalSystem
import Submission.DG.Topology.PiecewiseLinear.OrientationCocycle
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodPolygon

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HomologyCocycle.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private def zmodTwoOfBool : Bool → ZMod 2
  | false => 0
  | true => 1

private def boolOfZModTwo (x : ZMod 2) : Bool :=
  match x.val with
  | 0 => false
  | _ + 1 => true

private theorem zmodTwoOfBool_injective : Function.Injective zmodTwoOfBool := by
  intro a b
  cases a <;> cases b <;> simp [zmodTwoOfBool]

private theorem zmodTwoOfBool_boolOfZModTwo (x : ZMod 2) :
    zmodTwoOfBool (boolOfZModTwo x) = x := by
  fin_cases x
  · rfl
  · rfl

private theorem zmodTwoOfBool_xor (a b : Bool) :
    zmodTwoOfBool (Bool.xor a b) = zmodTwoOfBool a + zmodTwoOfBool b := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · change (0 : ZMod 2) = 2
    exact (ZMod.natCast_self 2).symm

private theorem exists_edgeFunctional_of_nontrivial_homology
    {k : Type} [Field k] (S : ShortComplex (ModuleCat k))
    [Nontrivial S.homology] :
    ∃ φ : Module.Dual k S.X₂,
      (∀ b : S.X₁, φ (S.f b) = 0) ∧
      ∃ z : LinearMap.ker S.g.hom, φ z.1 ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : S.homology)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k ha
  obtain ⟨z, hz⟩ := moduleHomologyClass_surjective S a
  let φZ : Module.Dual k (LinearMap.ker S.g.hom) :=
    ψ.comp (moduleHomologyClass S)
  let φ : Module.Dual k S.X₂ := Subspace.dualLift (LinearMap.ker S.g.hom) φZ
  refine ⟨φ, ?_, ?_⟩
  · intro b
    have hmem : S.f b ∈ LinearMap.ker S.g.hom := by
      change S.g (S.f b) = 0
      have h := congrArg (fun q : S.X₁ ⟶ S.X₃ => q b) S.zero
      change S.g (S.f b) = 0 at h
      exact h
    rw [show φ (S.f b) = φZ ⟨S.f b, hmem⟩ from Subspace.dualLift_of_mem hmem]
    have hz0 : moduleHomologyClass S ⟨S.f b, hmem⟩ = 0 :=
      (moduleHomologyClass_eq_zero_iff S _).2 ⟨b, rfl⟩
    simp [φZ, hz0]
  · refine ⟨z, ?_⟩
    rw [show φ z.1 = φZ z from Subspace.dualLift_of_subtype z]
    simpa [φZ, hz] using hψ

private theorem simplexBoundaryCoefficient_mod_two
    {E : Type} (r : LinearOrder E) {s t : Finset E}
    (hcard : t.card + 1 = s.card) :
    (simplexBoundaryCoefficient r s t : ZMod 2) = if t ⊆ s then 1 else 0 := by
  classical
  by_cases hts : t ⊆ s
  · rw [ite_eq_left hts]
    rcases simplexBoundaryCoefficient_eq_one_or_neg_one r hts hcard with h | h
    · simp [h]
    · rw [h]
      simpa only [Int.cast_neg, Int.cast_one] using
        ZMod.neg_eq_self_mod_two (1 : ZMod 2)
  · rw [ite_eq_right hts]
    have hzero : simplexBoundaryCoefficient r s t = 0 := by
      rw [simplexBoundaryCoefficient]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : s.erase v ≠ t := by
        intro h
        apply hts
        rw [← h]
        exact Finset.erase_subset v s
      simp [hne]
    simp [hzero]

private theorem eq_pair_or_pair_or_pair_of_card_two_subset_triple
    {E : Type} [DecidableEq E] {s : Finset E} {a b c : E}
    (hs : s.card = 2) (hsub : s ⊆ {a, b, c}) :
    s = {a, b} ∨ s = {b, c} ∨ s = {a, c} := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  have hx : x = a ∨ x = b ∨ x = c := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub (by simp)
  have hy : y = a ∨ y = b ∨ y = c := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub (by simp)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [Finset.pair_comm]

private noncomputable def pairChain
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a b : E) :
    {s : Finset E // s ∈ K.faces ∧ s.card = 2} → ZMod 2 :=
  by
    classical
    exact if h : {a, b} ∈ K.faces ∧ ({a, b} : Finset E).card = 2 then
      Pi.single ⟨{a, b}, h⟩ 1
    else 0

private theorem pairChain_self
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a : E) : pairChain K a a = 0 := by
  simp [pairChain]

private theorem pairChain_symm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a b : E) : pairChain K a b = pairChain K b a := by
  unfold pairChain
  rw [Finset.pair_comm a b]

private theorem pairChain_of_face
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    {a b : E} (hab : {a, b} ∈ K.faces) (hne : a ≠ b) :
    pairChain K a b = Pi.single ⟨{a, b}, hab, Finset.card_pair hne⟩ 1 := by
  simp [pairChain, hab, Finset.card_pair hne]

private theorem orderedNormalizedBoundary_triangle_mod_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {a b c : E} (habc : {a, b, c} ∈ K.faces)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
        K.toPreAbstractSimplicialComplex 1
        (Pi.single ⟨{a, b, c}, habc, by simp [hab, hbc, hac]⟩ 1) =
      pairChain K a b + pairChain K b c + pairChain K a c := by
  classical
  have habFace : {a, b} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  have hbcFace : {b, c} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  have hacFace : {a, c} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  let eab : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{a, b}, habFace, Finset.card_pair hab⟩
  let ebc : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{b, c}, hbcFace, Finset.card_pair hbc⟩
  let eac : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{a, c}, hacFace, Finset.card_pair hac⟩
  have eabNeEbc : eab ≠ ebc := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({a, b} : Finset E) = {b, c} at hsets
    have haMem : a ∈ ({b, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at haMem
    exact haMem.elim hab hac
  have eabNeEac : eab ≠ eac := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({a, b} : Finset E) = {a, c} at hsets
    have hbMem : b ∈ ({a, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbMem
    exact hbMem.elim (Ne.symm hab) hbc
  have ebcNeEac : ebc ≠ eac := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({b, c} : Finset E) = {a, c} at hsets
    have hbMem : b ∈ ({a, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbMem
    exact hbMem.elim (Ne.symm hab) hbc
  rw [show pairChain K a b = Pi.single eab 1 by
      simpa only [eab] using pairChain_of_face K habFace hab,
    show pairChain K b c = Pi.single ebc 1 by
      simpa only [ebc] using pairChain_of_face K hbcFace hbc,
    show pairChain K a c = Pi.single eac 1 by
      simpa only [eac] using pairChain_of_face K hacFace hac]
  funext t
  rw [SimplicialComplex.orderedNormalizedBoundary_single_apply]
  rw [simplexBoundaryCoefficient_mod_two (hcard := by
    rw [t.2.2]
    dsimp
    simp [hab, hbc, hac])]
  by_cases hsub : t.1 ⊆ {a, b, c}
  · rw [ite_eq_left hsub]
    rcases eq_pair_or_pair_or_pair_of_card_two_subset_triple t.2.2 hsub with h | h | h
    · have ht : t = eab := Subtype.ext h
      subst t
      simp [eabNeEbc, eabNeEac]
    · have ht : t = ebc := Subtype.ext h
      subst t
      simp [eabNeEbc, ebcNeEac]
    · have ht : t = eac := Subtype.ext h
      subst t
      simp [eabNeEac, ebcNeEac]
  · rw [ite_eq_right hsub]
    have habNe : t ≠ eab := by
      intro h
      apply hsub
      rw [h]
      simp [eab]
    have hbcNe : t ≠ ebc := by
      intro h
      apply hsub
      rw [h]
      simp [ebc]
    have hacNe : t ≠ eac := by
      intro h
      apply hsub
      rw [h]
      simp [eac]
    simp [habNe, hbcNe, hacNe]

private def singletonVertex
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    {K : Geometry.SimplicialComplex ℝ E}
    (v : {s : Finset E // s ∈ K.faces ∧ s.card = 1}) : E :=
  v.1.min' (Finset.card_pos.mp (by rw [v.2.2]; decide))

private theorem singletonVertex_singleton
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    {K : Geometry.SimplicialComplex ℝ E}
    {a : E} (ha : {a} ∈ K.faces) :
    singletonVertex (K := K) ⟨{a}, ha, Finset.card_singleton a⟩ = a := by
  simp [singletonVertex]

private noncomputable def vertexFunctional
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (δ : E → Bool) :
    ({s : Finset E // s ∈ K.faces ∧ s.card = 1} → ZMod 2) →ₗ[ZMod 2] ZMod 2 := by
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Finite.of_injective
    (fun s => (⟨s.1, s.2.1⟩ : K.faces))
    (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Fintype.ofFinite _
  exact {
    toFun := fun x => ∑ v, zmodTwoOfBool (δ (singletonVertex v)) * x v
    map_add' := by
      intro x y
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring }

private theorem vertexFunctional_single
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (δ : E → Bool) (v : {s : Finset E // s ∈ K.faces ∧ s.card = 1}) :
    vertexFunctional K δ (Pi.single v 1) = zmodTwoOfBool (δ (singletonVertex v)) := by
  classical
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Finite.of_injective
    (fun s => (⟨s.1, s.2.1⟩ : K.faces))
    (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Fintype.ofFinite _
  change (∑ w, zmodTwoOfBool (δ (singletonVertex w)) *
      ((Pi.single v (1 : ZMod 2) :
        {s : Finset E // s ∈ K.faces ∧ s.card = 1} → ZMod 2) w)) =
    zmodTwoOfBool (δ (singletonVertex v))
  rw [Finset.sum_eq_single v]
  · simp
  · intro w hw hwv
    simp [Pi.single, hwv]
  · simp

private theorem eq_singleton_or_singleton_of_card_one_subset_pair
    {E : Type} [DecidableEq E] {s : Finset E} {a b : E}
    (hs : s.card = 1) (hsub : s ⊆ {a, b}) : s = {a} ∨ s = {b} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
  subst s
  have hxmem : x = a ∨ x = b := by
    simpa only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] using hsub
  rcases hxmem with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem orderedNormalizedBoundary_pair_mod_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {a b : E} (habFace : {a, b} ∈ K.faces) (hab : a ≠ b) :
    SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
        K.toPreAbstractSimplicialComplex 0
        (Pi.single ⟨{a, b}, habFace, Finset.card_pair hab⟩ 1) =
      Pi.single ⟨{a}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton a⟩ 1 +
      Pi.single ⟨{b}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton b⟩ 1 := by
  classical
  let va : {s : Finset E // s ∈ K.faces ∧ s.card = 1} :=
    ⟨{a}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton a⟩
  let vb : {s : Finset E // s ∈ K.faces ∧ s.card = 1} :=
    ⟨{b}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton b⟩
  have vaNeVb : va ≠ vb := by
    intro h
    have hsets := congrArg
      (fun v : {s : Finset E // s ∈ K.faces ∧ s.card = 1} => v.1) h
    change ({a} : Finset E) = {b} at hsets
    exact hab (Finset.singleton_inj.mp hsets)
  change SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
      K.toPreAbstractSimplicialComplex 0
      (Pi.single ⟨{a, b}, habFace, Finset.card_pair hab⟩ 1) =
    Pi.single va 1 + Pi.single vb 1
  funext t
  rw [SimplicialComplex.orderedNormalizedBoundary_single_apply]
  rw [simplexBoundaryCoefficient_mod_two (hcard := by
    rw [t.2.2]
    dsimp
    simp [hab])]
  by_cases hsub : t.1 ⊆ {a, b}
  · rw [ite_eq_left hsub]
    rcases eq_singleton_or_singleton_of_card_one_subset_pair t.2.2 hsub with h | h
    · have ht : t = va := Subtype.ext h
      subst t
      simp [vaNeVb]
    · have ht : t = vb := Subtype.ext h
      subst t
      simp [vaNeVb]
  · rw [ite_eq_right hsub]
    have hva : t ≠ va := by
      intro h
      apply hsub
      rw [h]
      simp [va]
    have hvb : t ≠ vb := by
      intro h
      apply hsub
      rw [h]
      simp [vb]
    simp [hva, hvb]

namespace SimplicialBoolCocycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem exists_not_isCoboundary_of_bettiNumber_one_pos
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hbettiPos : 0 < Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1) :
    ∃ ε : SimplicialBoolCocycle K, ¬ ε.IsCoboundary := by
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let R := ModuleCat.of (ZMod 2) (ZMod 2)
  let C := X.normalizedChainComplex R
  let e₀ := SimplicialComplex.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 0
  let e₁ := SimplicialComplex.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 1
  let e₂ := SimplicialComplex.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 2
  have hnorm := (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) 1).toLinearEquiv.finrank_eq
  change Module.finrank (ZMod 2) ((X.chainComplex R).homology 1) =
    Module.finrank (ZMod 2) (C.homology 1) at hnorm
  have hreal := (DifferentialGeometry.SSet.realizationHomologyIso R X 1).toLinearEquiv.finrank_eq
  let F := (singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R
  let e : _root_.SSet.toTop.obj X ≅ TopCat.of K.space :=
    TopCat.isoOfHomeo (by simpa [X] using
      SimplicialComplex.geometricRealizationHomeomorphism K)
  have hhomeo := (F.mapIso e).toLinearEquiv.finrank_eq
  have hbetti : Module.finrank (ZMod 2) (C.homology 1) =
      Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 := by
    calc
      Module.finrank (ZMod 2) (C.homology 1) =
          Module.finrank (ZMod 2) ((X.chainComplex R).homology 1) := hnorm.symm
      _ = Module.finrank (ZMod 2)
          (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R).obj
            (_root_.SSet.toTop.obj X)) := hreal
      _ = Module.finrank (ZMod 2)
          (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R).obj
            (TopCat.of K.space)) := by simpa [F, X] using hhomeo
      _ = Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 := rfl
  let _ : Nontrivial (C.homology 1) :=
    Module.nontrivial_of_finrank_pos (hbetti ▸ hbettiPos)
  let S := C.sc' 2 1 0
  let eh := C.homologyIsoSc' 2 1 0 (by simp) (by simp)
  let _ : Nontrivial S.homology := by
    change Nontrivial ((C.sc' 2 1 0).homology)
    exact eh.symm.toLinearEquiv.toEquiv.nontrivial
  obtain ⟨φ, hφBoundary, z, hφz⟩ :=
    exists_edgeFunctional_of_nontrivial_homology S
  let φC : Module.Dual (ZMod 2) (C.X 1) := φ
  have hφBoundaryC (b : C.X 2) : φC (C.d 2 1 b) = 0 := by
    exact hφBoundary b
  let zC : LinearMap.ker (C.d 1 0).hom := ⟨z.1, z.2⟩
  have hφzC : φC zC.1 ≠ 0 := hφz
  let ω : E → E → ZMod 2 := fun a b => φC (e₁.symm (pairChain K a b))
  let ε : SimplicialBoolCocycle K := {
    parity := fun a b => boolOfZModTwo (ω a b)
    symm := by
      intro a b _
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_boolOfZModTwo]
      simp only [ω]
      rw [pairChain_symm K a b]
    self := by
      intro a _
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_boolOfZModTwo]
      change φC (e₁.symm (pairChain K a a)) = 0
      rw [pairChain_self K a]
      rw [map_zero e₁.symm]
      exact map_zero φC
    cocycle := by
      intro a b c habc
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_xor, zmodTwoOfBool_boolOfZModTwo,
        zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_boolOfZModTwo]
      by_cases hab : a = b
      · subst b
        have haa : ω a a = 0 := by
          simp only [ω]
          rw [pairChain_self K a]
          rw [map_zero e₁.symm]
          exact map_zero φC
        rw [haa, zero_add]
      by_cases hbc : b = c
      · subst c
        have hbb : ω b b = 0 := by
          simp only [ω]
          rw [pairChain_self K b]
          rw [map_zero e₁.symm]
          exact map_zero φC
        rw [hbb, add_zero]
      by_cases hac : a = c
      · subst c
        rw [show ω b a = ω a b by simp only [ω]; rw [pairChain_symm K b a]]
        rw [show ω a a = 0 by
          simp only [ω]
          rw [pairChain_self K a]
          rw [map_zero e₁.symm]
          exact map_zero φC]
        exact CharTwo.add_self_eq_zero _
      have habcOrder : ({a, b, c} : Finset E) ∈ K.faces := by
        convert habc using 1
        ext x
        simp
      let q : {s : Finset E // s ∈ K.faces ∧ s.card = 3} :=
        ⟨{a, b, c}, habcOrder, by simp [hab, hbc, hac]⟩
      have hcoord := orderedNormalizedBoundary_triangle_mod_two K habcOrder hab hbc hac
      have hchain : C.d 2 1 (e₂.symm (Pi.single q 1)) =
          e₁.symm (pairChain K a b + pairChain K b c + pairChain K a c) := by
        apply e₁.injective
        rw [e₁.apply_symm_apply]
        simpa [SimplicialComplex.orderedNormalizedBoundary, C, X, e₁, e₂, q] using hcoord
      have hzero := hφBoundaryC (e₂.symm (Pi.single q 1))
      rw [hchain] at hzero
      simp only [map_add] at hzero
      change (ω a b + ω b c) + ω a c = 0 at hzero
      have hneg : ω a b + ω b c = -(ω a c) :=
        eq_neg_of_add_eq_zero_left hzero
      simpa only [ZMod.neg_eq_self_mod_two] using hneg }
  refine ⟨ε, ?_⟩
  intro hε
  obtain ⟨δ, hδ⟩ := hε
  let gCoord := vertexFunctional K δ
  let g : Module.Dual (ZMod 2) (C.X 0) := gCoord.comp e₀.toLinearMap
  have hbasis (s : {s : Finset E // s ∈ K.faces ∧ s.card = 2}) :
      φC (e₁.symm (Pi.single s 1)) =
        g (C.d 1 0 (e₁.symm (Pi.single s 1))) := by
    rcases s with ⟨s, hsFace, hsCard⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsCard
    have hsCardEq : hsCard = Finset.card_pair hab := Subsingleton.elim _ _
    cases hsCardEq
    have hδBool : ε.parity a b = Bool.xor (δ a) (δ b) := hδ a b (by
      convert hsFace using 1
      ext x
      simp)
    change boolOfZModTwo (ω a b) = Bool.xor (δ a) (δ b) at hδBool
    have hδZ := congrArg zmodTwoOfBool hδBool
    rw [zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_xor] at hδZ
    have haFace : {a} ∈ K.faces := K.down_closed hsFace (by simp) (by simp)
    have hbFace : {b} ∈ K.faces := K.down_closed hsFace (by simp) (by simp)
    have hcoord := orderedNormalizedBoundary_pair_mod_two K hsFace hab
    have hdcoord : e₀ (C.d 1 0
          (e₁.symm (Pi.single ⟨{a, b}, hsFace, Finset.card_pair hab⟩ 1))) =
        Pi.single
            ⟨{a}, haFace, Finset.card_singleton a⟩ 1 +
          Pi.single
            ⟨{b}, hbFace, Finset.card_singleton b⟩ 1 := by
      simpa [SimplicialComplex.orderedNormalizedBoundary, C, X, e₀, e₁] using hcoord
    dsimp only [g, LinearMap.comp_apply]
    change _ = gCoord (e₀ (C.d 1 0
      (e₁.symm (Pi.single ⟨{a, b}, hsFace, Finset.card_pair hab⟩ 1))))
    rw [hdcoord, map_add, vertexFunctional_single, vertexFunctional_single,
      singletonVertex_singleton (K := K) haFace,
      singletonVertex_singleton (K := K) hbFace]
    rw [← pairChain_of_face K hsFace hab]
    simpa only [ω] using hδZ
  have hall (x : C.X 1) : φC x = g (C.d 1 0 x) := by
    let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 2} := Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun y : K.faces => y.1) h))
    let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 2} := Fintype.ofFinite _
    have hx : x = ∑ s, (e₁ x s) • e₁.symm (Pi.single s 1) := by
      apply e₁.injective
      rw [map_sum]
      funext t
      simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      symm
      convert Fintype.sum_pi_single t (e₁ x) using 1
      apply Finset.sum_congr rfl
      intro s hs
      by_cases hst : s = t <;> simp [hst]
    rw [hx]
    rw [map_sum φC, map_sum (C.d 1 0).hom, map_sum g]
    simp only [map_smul]
    apply Finset.sum_congr rfl
    intro s hs
    exact congrArg ((e₁ x s) • ·) (hbasis s)
  have hcycle := hall zC.1
  rw [show C.d 1 0 zC.1 = 0 from zC.2, map_zero] at hcycle
  exact hφzC hcycle

end SimplicialBoolCocycle

end DifferentialGeometry.Topology.PiecewiseLinear
end
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HomologyCocycle.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DoubleCoverExistence.lean ======
section


noncomputable section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SimplicialBoolCocycle

variable {K : Geometry.SimplicialComplex ℝ E}

open Classical in
theorem finite_fiber [Finite K.faces] (ε : SimplicialBoolCocycle K) (x : K.space) :
    (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}).Finite := by
  rw [← Set.finite_coe_iff]
  apply Nat.finite_of_card_ne_zero
  rw [ε.card_fiber]
  decide

open Classical in
theorem exists_lift_simplicialComplex [FiniteDimensional ℝ E] [Finite K.faces]
    (ε : SimplicialBoolCocycle K) :
    ∃ (N : ℕ)
      (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (e : K'.space ≃ₜ ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      K'.faces.Finite ∧
      (∀ q, ∀ hq : q ∈ K'.faces,
        ∃ t ∈ K.faces,
        ∃ A : EuclideanSpace ℝ (Fin N) →ᵃ[ℝ] E,
          (∀ x (hx : x ∈ convexHull ℝ (q : Set _)),
            ((ε.toBoolCocycle.toFiberBundleCore.proj
              (e ⟨x, K'.convexHull_subset_space hq hx⟩) : K.space) : E) = A x) ∧
          A '' convexHull ℝ (q : Set _) = convexHull ℝ (t : Set E)) ∧
      ∀ n, IsCombinatorialManifoldWithBoundary n K →
        IsCombinatorialManifoldWithBoundary n K' :=
  PiecewiseLinear.exists_lift_simplicialComplex K ε.isCoveringMap ε.finite_fiber

open Classical in
theorem exists_connected_double_cover_complex [FiniteDimensional ℝ E]
    [Finite K.faces] [ConnectedSpace K.space]
    (ε : SimplicialBoolCocycle K) (hε : ¬ ε.IsCoboundary)
    {n : ℕ} (hK : IsCombinatorialManifoldWithBoundary n K) :
    ∃ (N : ℕ)
      (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : K'.space ≃ₜ ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      K'.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary n K' ∧
      IsCoveringMap ε.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x, Nat.card (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace := by
  obtain ⟨N, K', e, hfinite, -, hmanifold⟩ := ε.exists_lift_simplicialComplex
  exact ⟨N, K', e, hfinite, hmanifold n hK, ε.isCoveringMap,
    ε.card_fiber, ε.connectedSpace_iff.mpr hε⟩

end SimplicialBoolCocycle

open Classical in
theorem exists_connected_double_cover_complex_of_isOrientable_of_boundary_component_not_sphere
    {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (K : Geometry.SimplicialComplex ℝ E₀) [Finite K.faces] [ConnectedSpace K.space]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hor : IsOrientable 3 K)
    (c : ConnectedComponents (boundaryComplex 3 K).space)
    (hnot : ¬ IsPLSphere 2
      (connectedComponentComplex (boundaryComplex 3 K) c).space) :
    ∃ (ε : SimplicialBoolCocycle K)
      (N : ℕ)
      (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : K'.space ≃ₜ ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      ¬ ε.IsCoboundary ∧
      K'.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 K' ∧
      IsCoveringMap ε.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x, Nat.card (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace := by
  have hconnected : IsConnected K.space :=
    isConnected_iff_connectedSpace.mpr inferInstance
  have hbetti := bettiNumber_one_pos_of_boundary_component_not_sphere
    (ZMod 2) K hK hor hconnected c hnot
  obtain ⟨ε, hε⟩ :=
    SimplicialBoolCocycle.exists_not_isCoboundary_of_bettiNumber_one_pos K hbetti
  obtain ⟨N, K', e, hfinite, hmanifold, hcover, hfiber, hconnected'⟩ :=
    ε.exists_connected_double_cover_complex hε hK
  exact ⟨ε, N, K', e, hε, hfinite, hmanifold, hcover, hfiber, hconnected'⟩

open Classical in
theorem exists_connected_double_cover_complex_of_not_isOrientable
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [ConnectedSpace K.space]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hI4 : ¬ IsOrientable 3 K →
      ∃ ε : SimplicialBoolCocycle (barycentricSubdivision K), ¬ ε.IsCoboundary)
    (hnot : ¬ IsOrientable 3 K) :
    ∃ (ε : SimplicialBoolCocycle (barycentricSubdivision K))
      (N : ℕ)
      (K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : K'.space ≃ₜ ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
      ¬ ε.IsCoboundary ∧
      K'.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 K' ∧
      IsCoveringMap ε.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x, Nat.card (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace := by
  let _ : ConnectedSpace (barycentricSubdivision K).space := by
    rw [(barycentricSubdivision_isSubdivision K).space_eq]
    infer_instance
  obtain ⟨ε, hε⟩ := hI4 hnot
  obtain ⟨N, K', e, hfinite, hmanifold, hcover, hfiber, hconnected⟩ :=
    ε.exists_connected_double_cover_complex hε hK.barycentricSubdivision
  exact ⟨ε, N, K', e, hε, hfinite, hmanifold, hcover, hfiber, hconnected⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DoubleCoverExistence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CoverReduction.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem isConnected_manifoldComplex_space (S : NormalSystem E) :
    IsConnected S.manifoldComplex.space := by
  let _ : Finite S.ambientComplex.faces := S.finite_ambient.to_subtype
  let _ : Finite S.sourceComplex.faces := S.finite_source.to_subtype
  let _ : Finite S.imageComplex.faces :=
    (S.finite_ambient.subset S.image_faces_subset_ambient).to_subtype
  rw [S.manifold_space]
  apply isConnected_derivedNeighborhood_space S.image_faces_subset_ambient
  rw [S.image_space]
  exact S.source_isPLBall.isConnected.image _
    (isPiecewiseAffineOn_simplicialMap S.sourceComplex S.vertexMap).continuousOn

variable [FiniteDimensional ℝ E]

open Classical in
theorem exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isOrientable
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬S.IsOrientableManifold) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      ∀ x ∈ T.boundaryNeighborhood.space,
        S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x) := by
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : ConnectedSpace K.space :=
    isConnected_iff_connectedSpace.mp S.isConnected_manifoldComplex_space
  let e : (barycentricSubdivision K).space ≃ₜ K.space :=
    Homeomorph.setCongr (barycentricSubdivision_isSubdivision K).space_eq
  let _ : ConnectedSpace (barycentricSubdivision K).space :=
    e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨ε, hε⟩ := exists_orientationCocycle_of_not_isOrientable (K := K) S.isManifold hnot
  let p := e ∘ ε.toBoolCocycle.toFiberBundleCore.proj
  let _ : ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ε.connectedSpace_iff.mpr hε
  apply S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isCoveringMap hproper hbase p
    (ε.isCoveringMap.homeomorph_comp e)
  intro y
  have hfiber : p ⁻¹' {y} =
      ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {e.symm y} := by
    ext z
    exact e.toEquiv.eq_symm_apply.symm
  rw [hfiber, ← (ε.finite_fiber (e.symm y)).cast_ncard_eq,
    ← Nat.card_coe_set_eq, ε.card_fiber]
  rfl

open Classical in
theorem exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isOrientable_of_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hor : S.IsOrientableManifold) (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      ∀ x ∈ T.boundaryNeighborhood.space,
        S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x) := by
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : Finite S.boundaryComplex.faces := S.boundaryComplex_faces_finite.to_subtype
  let _ : ConnectedSpace K.space :=
    isConnected_iff_connectedSpace.mp S.isConnected_manifoldComplex_space
  have hx : (S.boundaryLoop 0 : E) ∈ (PiecewiseLinear.boundaryComplex 3 K).space :=
    derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex (S.boundaryLoop 0).2
  let c := ConnectedComponents.mk
    (⟨(S.boundaryLoop 0 : E), hx⟩ : (PiecewiseLinear.boundaryComplex 3 K).space)
  have hc : (connectedComponentComplex (PiecewiseLinear.boundaryComplex 3 K) c).space =
      S.boundaryComponent := by
    dsimp only [c]
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    rfl
  obtain ⟨ε, -, -, -, hε, -, -, -, -, -⟩ :=
    exists_connected_double_cover_complex_of_isOrientable_of_boundary_component_not_sphere
      K S.isManifold hor c (hc ▸ hnot)
  let _ : ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ε.connectedSpace_iff.mpr hε
  apply S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isCoveringMap hproper hbase
    ε.toBoolCocycle.toFiberBundleCore.proj ε.isCoveringMap
  intro y
  rw [← (ε.finite_fiber y).cast_ncard_eq, ← Nat.card_coe_set_eq, ε.card_fiber]
  rfl

open Classical in
theorem exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N)))
      (R : DoubleCoverReduction S T),
      T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space ∧
      ∀ x ∈ T.boundaryNeighborhood.space,
        S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x) := by
  by_cases hor : S.IsOrientableManifold
  · exact S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isOrientable_of_not_isPLSphere
      hproper hbase hor hnot
  · exact S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isOrientable
      hproper hbase hor

open Classical in
theorem exists_doubleCoverReduction_of_not_isOrientable
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬S.IsOrientableManifold) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N))),
      Nonempty (DoubleCoverReduction S T) ∧ T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space := by
  obtain ⟨N, T, R, hbaseT, hproperT, -⟩ :=
    S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isOrientable
      hproper hbase hnot
  exact ⟨N, T, ⟨R⟩, hbaseT, hproperT⟩

open Classical in
theorem exists_doubleCoverReduction_of_isOrientable_of_boundaryComponent_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hor : S.IsOrientableManifold) (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N))),
      Nonempty (DoubleCoverReduction S T) ∧ T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space := by
  obtain ⟨N, T, R, hbaseT, hproperT, -⟩ :=
    S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_isOrientable_of_not_isPLSphere
      hproper hbase hor hnot
  exact ⟨N, T, ⟨R⟩, hbaseT, hproperT⟩

open Classical in
theorem exists_doubleCoverReduction_of_boundaryComponent_not_isPLSphere
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space)
    (hbase : S.basepoint = S.boundaryLoop 0)
    (hnot : ¬IsPLSphere 2 S.boundaryComponent) :
    ∃ (N : ℕ) (T : NormalSystem (EuclideanSpace ℝ (Fin N))),
      Nonempty (DoubleCoverReduction S T) ∧ T.basepoint = T.boundaryLoop 0 ∧
      T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
        frontier T.sourceComplex.space := by
  obtain ⟨N, T, R, hbaseT, hproperT, -⟩ :=
    S.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere
      hproper hbase hnot
  exact ⟨N, T, ⟨R⟩, hbaseT, hproperT⟩

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/CoverReduction.lean ======
