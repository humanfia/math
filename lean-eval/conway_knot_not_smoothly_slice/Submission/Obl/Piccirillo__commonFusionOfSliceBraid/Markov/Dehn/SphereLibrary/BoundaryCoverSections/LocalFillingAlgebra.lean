-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/LocalFillingAlgebra.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all LeanPool.HopfProblem.HomologyOfX.SmallChainBiprod
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.TerminalRadial
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.ExcisionBasic
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.FillingChains

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
open CategoryTheory CategoryTheory.Limits Function
namespace SupportedHomology
namespace Fillings
variable {I C D Q R : Complex}

attribute [local instance] submoduleModule quotientModule
attribute [local simp] mapOpchains_chainClass mapOpchains_comp mapOpchains_id mapOpchains_zero

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.mapOpchains_neg, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/AlgebraicGluing.lean:23-27, lib 73afa41051ce.
@[local simp] theorem mapOpchains_neg (f : C ⟶ D) (q : Opchains C) :
    mapOpchains (-f) q = -mapOpchains f q := by
  obtain ⟨z, rfl⟩ := chainClass_surjective C q
  change chainClass D (-(f.f 3).hom z) = _
  exact map_neg _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.squareSequence, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/AlgebraicGluing.lean:29-33, lib 73afa41051ce.
/-- The difference sequence associated to a commutative square. -/
def squareSequence (l : I ⟶ C) (r : I ⟶ D) (u : C ⟶ Q) (v : D ⟶ Q)
    (h : l ≫ u = r ≫ v) : ShortComplex Complex :=
  ShortComplex.mk (biprod.lift l (-r)) (biprod.desc u v) (by
    simp only [biprod.lift_desc, Preadditive.neg_comp, h, add_neg_cancel])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.square_glue, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/AlgebraicGluing.lean:35-62, lib 73afa41051ce.
/-- Matching fillings glue across a degreewise exact Mayer--Vietoris square. -/
theorem square_glue (l : I ⟶ C) (r : I ⟶ D) (u : C ⟶ Q) (v : D ⟶ Q)
    (h : l ≫ u = r ≫ v) (hS : (squareSequence l r u v h).ShortExact)
    (c : I.X 2) (a : Filling C ((l.f 2).hom c))
    (b : Filling D ((r.f 2).hom c))
    (hab : mapOpchains u a.val = mapOpchains v b.val) :
    ∃ d : Filling I c, map l rfl d = a ∧ map r rfl d = b := by
  let q : Opchains (C ⊞ D) :=
    mapOpchains biprod.inl a.val - mapOpchains biprod.inr b.val
  have hq : boundary (C ⊞ D) q = ((squareSequence l r u v h).f.f 2).hom c := by
    change boundary (C ⊞ D)
      (mapOpchains biprod.inl a.val - mapOpchains biprod.inr b.val) =
      ((biprod.lift l (-r)).f 2).hom c
    rw [map_sub, boundary_mapOpchains, boundary_mapOpchains, a.property, b.property]
    simp [biprod.lift_eq, sub_eq_add_neg]
  have hq0 : mapOpchains (squareSequence l r u v h).g q = 0 := by
    change mapOpchains (biprod.desc u v)
      (mapOpchains biprod.inl a.val - mapOpchains biprod.inr b.val) = 0
    simp only [map_sub, mapOpchains_comp, biprod.inl_desc, biprod.inr_desc, hab, sub_self]
  obtain ⟨d, hd⟩ := shortExact_lift (squareSequence l r u v h) hS c ⟨q, hq⟩ hq0
  have hd' := congrArg Subtype.val hd
  change mapOpchains (biprod.lift l (-r)) d.val = q at hd'
  refine ⟨d, Subtype.ext ?_, Subtype.ext ?_⟩
  · have hf := congrArg (mapOpchains (biprod.fst : C ⊞ D ⟶ C)) hd'
    erw [mapOpchains_comp (biprod.lift l (-r)) biprod.fst, biprod.lift_fst] at hf
    change mapOpchains l d.val = a.val
    simpa [q] using hf
  · have hf := congrArg (mapOpchains (biprod.snd : C ⊞ D ⟶ D)) hd'
    erw [mapOpchains_comp (biprod.lift l (-r)) biprod.snd, biprod.lift_snd] at hf
    erw [mapOpchains_neg] at hf
    change mapOpchains r d.val = b.val
    have : -mapOpchains r d.val = -b.val := by simpa [q] using hf
    exact neg_injective this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.Fillings.square_glue_of_comparison, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/AlgebraicGluing.lean:64-78, lib 73afa41051ce.
/-- It is enough that the fillings agree after a homology-injective comparison. -/
theorem square_glue_of_comparison (l : I ⟶ C) (r : I ⟶ D)
    (u : C ⟶ Q) (v : D ⟶ Q) (h : l ≫ u = r ≫ v)
    (hS : (squareSequence l r u v h).ShortExact)
    (t : Q ⟶ R) (ht : Injective (HomologicalComplex.homologyMap t 3).hom)
    (c : I.X 2) (a : Filling C ((l.f 2).hom c))
    (b : Filling D ((r.f 2).hom c))
    (hab : mapOpchains (u ≫ t) a.val = mapOpchains (v ≫ t) b.val) :
    ∃ d : Filling I c, map l rfl d = a ∧ map r rfl d = b := by
  apply square_glue l r u v h hS c a b
  apply sub_eq_zero.mp
  apply mapOpchains_eq_zero_of_injective t ht
  · rw [map_sub, boundary_mapOpchains, boundary_mapOpchains, a.property, b.property]
    exact sub_eq_zero.mpr (congrArg (fun f : I ⟶ Q => (f.f 2).hom c) h)
  · simpa only [map_sub, mapOpchains_comp, hab, sub_self]

end Fillings
end SupportedHomology
end

section
open Set Topology Filter
namespace SupportedHomology
namespace LocalDoubleSystems

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.LocalDoubleSystems.equiv_shift, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalDoubleSystems.lean:13-20, lib 73afa41051ce.
private theorem equiv_shift (e : ZMod 2 ≃ ZMod 2) (a : ZMod 2) : e a = e 0 + a := by
  have hz (v : ZMod 2) : v = 0 ∨ v = 1 := by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hn : e 1 ≠ e 0 := e.injective.ne (by decide)
  rcases hz (e 0) with h0 | h0 <;> rcases hz (e 1) with h1 | h1 <;>
    rcases hz a with rfl | rfl <;> simp_all <;> decide

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.LocalDoubleSystems.exists_section, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalDoubleSystems.lean:22-86, lib 73afa41051ce.
/-- A locally constant system of pairs has a locally constant section when every
actual double cover of the base has a section. -/
theorem exists_section {X : Type} [TopologicalSpace X] {ι : Type*}
    (F : X → Type) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i)
    (e : ∀ i x, x ∈ U i → ZMod 2 ≃ F x)
    (hloc : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) a b,
      e i x hi a = e j x hj b →
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∀ y (hyI : y ∈ U i) (hyJ : y ∈ U j), y ∈ W →
          e i y hyI a = e j y hyJ b)
    (hsec : ∀ (W : Type) [TopologicalSpace W] (p : W → X), IsCoveringMap p →
      (∀ x, Nat.card (p ⁻¹' {x}) = 2) →
      ∃ s : X → W, Continuous s ∧ ∀ x, p (s x) = x) :
    ∃ s : ∀ x, F x, ∀ x, ∃ (i : ι) (a : ZMod 2) (W : Set X),
      IsOpen W ∧ x ∈ W ∧ ∃ hWI : W ⊆ U i,
      ∀ y (hy : y ∈ W), s y = e i y (hWI hy) a := by
  classical
  let g (i j : ι) (x : X) : ZMod 2 :=
    if h : x ∈ U i ∩ U j then (e i x h.1).symm (e j x h.2 0) else 0
  have hcoord (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (a : ZMod 2) :
      (e i x hi).symm (e j x hj a) = g i j x + a := by
    simpa only [g, dif_pos (show x ∈ U i ∩ U j from ⟨hi, hj⟩), Equiv.trans_apply]
      using equiv_shift ((e j x hj).trans (e i x hi).symm) a
  have hrel (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (a : ZMod 2) :
      e i x hi (g i j x + a) = e j x hj a := by
    rw [← hcoord i j x hi hj a, Equiv.apply_symm_apply]
  have hzero (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      e i x hi (g i j x) = e j x hj 0 := by simpa only [add_zero] using hrel i j x hi hj 0
  have hg : ∀ i j, ContinuousOn (g i j) (U i ∩ U j) := by
    intro i j x hx
    obtain ⟨W, hW, hxW, heq⟩ := hloc i j x hx.1 hx.2 (g i j x) 0
      (hzero i j x hx.1 hx.2)
    apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hW.mem_nhds hxW)] with y hy hyW
    apply (e i y hy.1).injective
    exact (hzero i j y hy.1 hy.2).trans (heq y hy.1 hy.2 hyW).symm
  have hself : ∀ i x, x ∈ U i → g i i x = 0 := by
    intro i x hx
    simp only [g, dif_pos (show x ∈ U i ∩ U i from ⟨hx, hx⟩), Equiv.symm_apply_apply]
  have hcoc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      g i j x + g j k x = g i k x := by
    intro i j k x hi hj hk
    apply (e i x hi).injective
    rw [hrel i j x hi hj, hzero j k x hj hk, hzero i k x hi hk]
  obtain ⟨b, hb, hgb⟩ := cocycle_coboundary_of_doubleCover_sections
    U hU hcover g hg hself hcoc hsec
  choose ix hix using hcover
  let s (x : X) : F x := e (ix x) x (hix x) (b (ix x) x)
  have hs (i : ι) (x : X) (hi : x ∈ U i) : s x = e i x hi (b i x) := by
    have h := hrel i (ix x) x hi (hix x) (b (ix x) x)
    rw [hgb i (ix x) x hi (hix x), add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
    exact h.symm
  refine ⟨s, fun x => ?_⟩
  let i := ix x
  have hi : x ∈ U i := hix x
  have hcont : ContinuousAt (b i) x := (hb i).continuousAt ((hU i).mem_nhds hi)
  have hbnhds : {y : X | b i y = b i x} ∈ 𝓝 x :=
    hcont (isOpen_discrete ({b i x} : Set (ZMod 2)) |>.mem_nhds rfl)
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp
    (inter_mem hbnhds ((hU i).mem_nhds hi))
  refine ⟨i, b i x, W, hW, hxW, fun y hy => (hWsub hy).2, ?_⟩
  intro y hy
  rw [hs i y ((hWsub hy).2), (hWsub hy).1]

end LocalDoubleSystems
end SupportedHomology
end

section
open Set Function Mathoverflow1973
namespace Newman.Cyclic.Relative

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.punctureCenter, obligation o001, Submission/Obl/hs_newman/Cyclic/Local.lean:29-32, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Local.lean.
--     come from `LeanPool.HopfProblem.Recognition.Smale9` and
--     `LeanPool.HopfProblem.HomologyTheory.SphereHomology2`.
/-- Translation identifies a puncture at any point with the puncture at zero. -/
def punctureCenter {E : Type} [NormedAddCommGroup E] (x : E) :
    ↥({x}ᶜ : Set E) ≃ₜ {u : E // u ≠ 0} :=
  (Homeomorph.subRight x).subtype (fun y => by
    change y ≠ x ↔ y - x ≠ 0
    exact sub_ne_zero.symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.pointEquiv, obligation o001, Submission/Obl/hs_newman/Cyclic/Local.lean:34-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o008 branch, commit ced747d, Local.lean.
--     come from `LeanPool.HopfProblem.Recognition.Smale9` and
--     `LeanPool.HopfProblem.HomologyTheory.SphereHomology2`.
/-- Top-dimensional integral local homology of Euclidean space of dimension at
least two, with a consistent coordinate choice obtained by translation. -/
def pointEquiv (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) ≃ₗ[ℤ] ℤ :=
  (boundaryEquiv ({x}ᶜ) (n + 1) (Nat.succ_pos n)).trans
    ((PeriodTorusHigherHomology.homeomorphHomologyEquiv (punctureCenter x) (n + 1)).trans
      ((PeriodTorusHigherHomology.homotopyEquivHomologyEquiv
          (PuncturedRadial.sphereHomotopyEquiv
            (N := EuclideanSpace ℝ (Fin (n + 2))) 1 zero_lt_one) (n + 1)).symm.trans
        (SphereHomology.unitSphereHomologyTopEquiv n)))

end Newman.Cyclic.Relative
end

section
open CategoryTheory CategoryTheory.Limits Mathoverflow1973 Set Function
namespace Newman.Cyclic.Relative
variable {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvShortExact_module, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:44-63, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mvShortExact_module {A B I S : ModuleCat.{0} ℤ} (a : I ⟶ A) (b : I ⟶ B)
    (u : A ⟶ S) (v : B ⟶ S) (w : a ≫ u = b ≫ v)
    (hinj : ∀ z : I, a.hom z = 0 → b.hom z = 0 → z = 0)
    (hjoint : ∀ s : S, ∃ x : A, ∃ y : B, u.hom x + v.hom y = s)
    (hoverlap : ∀ (x : A) (y : B), u.hom x = v.hom y → ∃ z : I, a.hom z = x ∧ b.hom z = y) :
    (SmallChainBiprod.shortComplex a b u v w).ShortExact where
  exact := SmallChainBiprod.exact a b u v w hoverlap
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    change Injective (biprod.lift a (-b)).hom
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply hinj z
    · have h := congrArg (biprod.fst : A ⊞ B ⟶ A).hom hz
      rwa [SmallChainBiprod.fst_lift_apply, map_zero] at h
    · have h := congrArg (biprod.snd : A ⊞ B ⟶ B).hom hz
      rw [SmallChainBiprod.snd_lift_apply, map_zero] at h
      have h' : -(b.hom z) = 0 := h
      exact neg_eq_zero.mp h'
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (SmallChainBiprod.right_surjective u v hjoint)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvShortExact, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:65-77, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mvShortExact {K L J T : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (a : J ⟶ K) (b : J ⟶ L) (u : K ⟶ T) (v : L ⟶ T) (w : a ≫ u = b ≫ v)
    (hinj : ∀ (n : ℕ) (z : J.X n), (a.f n).hom z = 0 → (b.f n).hom z = 0 → z = 0)
    (hjoint : ∀ (n : ℕ) (s : T.X n), ∃ x : K.X n, ∃ y : L.X n, (u.f n).hom x + (v.f n).hom y = s)
    (hoverlap : ∀ (n : ℕ) (x : K.X n) (y : L.X n),
        (u.f n).hom x = (v.f n).hom y → ∃ z : J.X n, (a.f n).hom z = x ∧ (b.f n).hom z = y) :
    (SmallChainBiprod.shortComplexOfComplexes a b u v w).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ShortComplex.shortExact_of_iso
    (SmallChainBiprod.shortComplexOfComplexesEvalIso a b u v w n).symm
    (mvShortExact_module (a.f n) (b.f n) (u.f n) (v.f n)
      (SmallChainBiprod.square_f a b u v w n) (hinj n) (hjoint n) (hoverlap n))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvQuot, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:81-83, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- Chains of `X` modulo the small chains of the pair `U, V`. -/
private abbrev mvQuot (U V : Set X) : ChainComplex (ModuleCat ℤ) ℕ :=
  cokernel (SingularMayerVietoris.smallInclusion U V)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvQuotSeq, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:85-87, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private def mvQuotSeq (U V : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (SingularMayerVietoris.smallInclusion U V) (cokernel.π _)
    (cokernel.condition _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvQuotSeq_shortExact, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:89-92, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mvQuotSeq_shortExact (U V : Set X) : (mvQuotSeq U V).ShortExact where
  mono_f := by change Mono (SingularMayerVietoris.smallInclusion U V); infer_instance
  epi_g := by change Epi (cokernel.π (SingularMayerVietoris.smallInclusion U V)); infer_instance
  exact := ShortComplex.exact_cokernel _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvQuot_π_surjective, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:94-99, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mvQuot_π_surjective (U V : Set X) (n : ℕ) :
    Surjective ((cokernel.π (SingularMayerVietoris.smallInclusion U V)).f n).hom := by
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (mvQuotSeq_shortExact U V) n
  have := h.epi_g
  exact (ModuleCat.epi_iff_surjective _).mp this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvQuot_π_eq_zero_iff, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:101-110, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mvQuot_π_eq_zero_iff (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((cokernel.π (SingularMayerVietoris.smallInclusion U V)).f n).hom c = 0 ↔
      c ∈ SingularMayerVietoris.smallChainSubmodule U V n := by
  have h := ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (mvQuotSeq_shortExact U V) n).exact.moduleCat_range_eq_ker
  have h' : LinearMap.range ((SingularMayerVietoris.smallInclusion U V).f n).hom =
      LinearMap.ker ((cokernel.π (SingularMayerVietoris.smallInclusion U V)).f n).hom := h
  rw [← LinearMap.mem_ker, ← h']
  change c ∈ LinearMap.range (SingularMayerVietoris.smallChainSubmodule U V n).subtype ↔ _
  rw [Submodule.range_subtype]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.chainSupport_eq_supported, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:112-114, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem chainSupport_eq_supported (U : Set X) (n : ℕ) :
    chainSupport U n = SingularMayerVietoris.supportedChainSubmodule U n :=
  SingularMayerVietoris.subtypeInclusion_chain_range U n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toMvQuotL, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:116-122, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- `C(X)/C(U) → C(X)/(C(U) + C(V))`. -/
private def toMvQuotL (U V : Set X) : complex U ⟶ mvQuot U V :=
  cokernel.desc (inclusion U) (cokernel.π (SingularMayerVietoris.smallInclusion U V)) (by
    have h : inclusion U =
        SingularMayerVietoris.toSmallLeft U V ≫ SingularMayerVietoris.smallInclusion U V :=
      (SingularMayerVietoris.toSmallLeft_inclusion U V).symm
    rw [h, Category.assoc, cokernel.condition, comp_zero])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toMvQuotR, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:124-130, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- `C(X)/C(V) → C(X)/(C(U) + C(V))`. -/
private def toMvQuotR (U V : Set X) : complex V ⟶ mvQuot U V :=
  cokernel.desc (inclusion V) (cokernel.π (SingularMayerVietoris.smallInclusion U V)) (by
    have h : inclusion V =
        SingularMayerVietoris.toSmallRight U V ≫ SingularMayerVietoris.smallInclusion U V :=
      (SingularMayerVietoris.toSmallRight_inclusion U V).symm
    rw [h, Category.assoc, cokernel.condition, comp_zero])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection_toMvQuotL, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:132-134, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem projection_toMvQuotL (U V : Set X) :
    projection U ≫ toMvQuotL U V = cokernel.π (SingularMayerVietoris.smallInclusion U V) :=
  cokernel.π_desc _ _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection_toMvQuotR, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:136-138, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem projection_toMvQuotR (U V : Set X) :
    projection V ≫ toMvQuotR U V = cokernel.π (SingularMayerVietoris.smallInclusion U V) :=
  cokernel.π_desc _ _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toMvQuotL_apply, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:140-143, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem toMvQuotL_apply (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((toMvQuotL U V).f n).hom (((projection U).f n).hom c) =
      ((cokernel.π (SingularMayerVietoris.smallInclusion U V)).f n).hom c :=
  congrArg (fun f => (f.f n).hom c) (projection_toMvQuotL U V)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toMvQuotR_apply, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:145-148, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem toMvQuotR_apply (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((toMvQuotR U V).f n).hom (((projection V).f n).hom c) =
      ((cokernel.π (SingularMayerVietoris.smallInclusion U V)).f n).hom c :=
  congrArg (fun f => (f.f n).hom c) (projection_toMvQuotR U V)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection_mapId, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:150-152, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem projection_mapId {U₁ U₂ : Set X} (h : MapsTo (ContinuousMap.id X) U₁ U₂) :
    projection U₁ ≫ map (ContinuousMap.id X) U₁ U₂ h = projection U₂ := by
  rw [projection_map, chainMap_id, Category.id_comp]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mapId_apply, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:154-158, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mapId_apply {U₁ U₂ : Set X} (h : MapsTo (ContinuousMap.id X) U₁ U₂) (n : ℕ)
    (c : (chains X).X n) :
    ((map (ContinuousMap.id X) U₁ U₂ h).f n).hom (((projection U₁).f n).hom c) =
      ((projection U₂).f n).hom c :=
  congrArg (fun f => (f.f n).hom c) (projection_mapId h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.resL, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:160-162, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- `C(X)/C(U ∩ V) → C(X)/C(U)`. -/
private def resL (U V : Set X) : complex (U ∩ V) ⟶ complex U :=
  map (ContinuousMap.id X) (U ∩ V) U (fun _ hx => inter_subset_left hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.resR, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:164-166, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- `C(X)/C(U ∩ V) → C(X)/C(V)`. -/
private def resR (U V : Set X) : complex (U ∩ V) ⟶ complex V :=
  map (ContinuousMap.id X) (U ∩ V) V (fun _ hx => inter_subset_right hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection_resL, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:168-169, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem projection_resL (U V : Set X) : projection (U ∩ V) ≫ resL U V = projection U :=
  projection_mapId _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.projection_resR, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:171-172, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem projection_resR (U V : Set X) : projection (U ∩ V) ≫ resR U V = projection V :=
  projection_mapId _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.resL_apply, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:174-176, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem resL_apply (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((resL U V).f n).hom (((projection (U ∩ V)).f n).hom c) = ((projection U).f n).hom c :=
  mapId_apply _ n c

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.resR_apply, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:178-180, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem resR_apply (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((resR U V).f n).hom (((projection (U ∩ V)).f n).hom c) = ((projection V).f n).hom c :=
  mapId_apply _ n c

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mv_square, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:182-187, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mv_square (U V : Set X) :
    resL U V ≫ toMvQuotL U V = resR U V ≫ toMvQuotR U V := by
  apply (cancel_epi (cokernel.π (inclusion (U ∩ V)))).mp
  change projection (U ∩ V) ≫ _ = projection (U ∩ V) ≫ _
  rw [← Category.assoc, ← Category.assoc, projection_resL, projection_resR,
    projection_toMvQuotL, projection_toMvQuotR]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvSeq, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:189-194, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- The relative Mayer–Vietoris short exact sequence
`0 → C(X)/C(U ∩ V) → C(X)/C(U) ⊞ C(X)/C(V) → C(X)/(C(U) + C(V)) → 0`. -/
private abbrev mvSeq (U V : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (biprod.lift (resL U V) (-resR U V))
    (biprod.desc (toMvQuotL U V) (toMvQuotR U V))
    (by rw [biprod.lift_desc, Preadditive.neg_comp, mv_square, add_neg_cancel])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvSeq_shortExact, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:196-220, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mvSeq_shortExact (U V : Set X) : (mvSeq U V).ShortExact := by
  refine mvShortExact (resL U V) (resR U V) (toMvQuotL U V) (toMvQuotR U V) (mv_square U V)
    ?_ ?_ ?_
  · intro n z h1 h2
    obtain ⟨c, rfl⟩ := projection_surjective (U ∩ V) n z
    rw [resL_apply, projection_eq_zero_iff] at h1
    rw [resR_apply, projection_eq_zero_iff] at h2
    rw [projection_eq_zero_iff, chainSupport_inter]
    exact ⟨h1, h2⟩
  · intro n s
    obtain ⟨c, rfl⟩ := mvQuot_π_surjective U V n s
    exact ⟨((projection U).f n).hom c, 0, by rw [toMvQuotL_apply, map_zero, add_zero]⟩
  · intro n x y hxy
    obtain ⟨c, rfl⟩ := projection_surjective U n x
    obtain ⟨d, rfl⟩ := projection_surjective V n y
    rw [toMvQuotL_apply, toMvQuotR_apply] at hxy
    have hcd : c - d ∈ SingularMayerVietoris.smallChainSubmodule U V n := by
      rw [← mvQuot_π_eq_zero_iff, map_sub, hxy, sub_self]
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hcd
    rw [← chainSupport_eq_supported] at hp hq
    have hcp : c - p = d + q := by
      rw [← sub_eq_zero, show c - p - (d + q) = (c - d) - (p + q) by abel, hpq, sub_self]
    refine ⟨((projection (U ∩ V)).f n).hom (c - p), ?_, ?_⟩
    · rw [resL_apply, map_sub, (projection_eq_zero_iff U n p).mpr hp, sub_zero]
    · rw [resR_apply, hcp, map_add, (projection_eq_zero_iff V n q).mpr hq, add_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.preimage_union_cover, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:225-229, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
omit [TopologicalSpace X] in
private theorem preimage_union_cover (U V : Set X) :
    (Subtype.val : ↥(U ∪ V) → X) ⁻¹' U ∪ (Subtype.val : ↥(U ∪ V) → X) ⁻¹' V = univ := by
  ext ⟨x, hx⟩
  simp only [mem_union, mem_preimage, mem_univ, iff_true]
  exact hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.small_map_le, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:231-246, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem small_map_le (U V : Set X) (n : ℕ) :
    SingularMayerVietoris.smallChainSubmodule
        ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U) ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' V) n ≤
      (SingularMayerVietoris.smallChainSubmodule U V n).comap
        (FirstHurewicz.inducedChain (SingularMayerVietoris.subtypeInclusion (U ∪ V)) n) := by
  rw [SingularMayerVietoris.smallChainSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, FirstHurewicz.inducedChain_simplex]
  apply SingularMayerVietoris.simplexChain_mem_small
  rcases hσ with h | h
  · left
    rintro _ ⟨p, rfl⟩
    exact h ⟨p, rfl⟩
  · right
    rintro _ ⟨p, rfl⟩
    exact h ⟨p, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.small_le_map, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:248-268, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem small_le_map (U V : Set X) (n : ℕ) :
    SingularMayerVietoris.smallChainSubmodule U V n ≤
      (SingularMayerVietoris.smallChainSubmodule
        ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U) ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' V) n).map
        (FirstHurewicz.inducedChain (SingularMayerVietoris.subtypeInclusion (U ∪ V)) n) := by
  rw [SingularMayerVietoris.smallChainSubmodule_eq_span U V, Submodule.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  have hW : Set.range σ ⊆ U ∪ V :=
    hσ.elim (fun h => h.trans subset_union_left) (fun h => h.trans subset_union_right)
  refine ⟨FirstHurewicz.simplexChain _ n
    (SingularMayerVietoris.restrictSimplex (U ∪ V) n σ hW), ?_, ?_⟩
  · apply SingularMayerVietoris.simplexChain_mem_small
    rcases hσ with h | h
    · left
      rintro _ ⟨p, rfl⟩
      exact h ⟨p, rfl⟩
    · right
      rintro _ ⟨p, rfl⟩
      exact h ⟨p, rfl⟩
  · rw [FirstHurewicz.inducedChain_simplex,
      SingularMayerVietoris.subtypeInclusion_comp_restrictSimplex]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallTransfer, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:270-277, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- Small chains of `U ∪ V` (for the cover by `U`, `V`) are small chains of `X`. -/
private def smallTransfer (U V : Set X) :
    SingularMayerVietoris.smallComplex
        ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U) ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' V) ⟶
      SingularMayerVietoris.smallComplex U V :=
  SingularMayerVietoris.liftToSmall U V
    (SingularMayerVietoris.smallInclusion _ _ ≫ inclusion (U ∪ V))
    (fun n c => small_map_le U V n c.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallTransfer_inclusion, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:279-282, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem smallTransfer_inclusion (U V : Set X) :
    smallTransfer U V ≫ SingularMayerVietoris.smallInclusion U V =
      SingularMayerVietoris.smallInclusion _ _ ≫ inclusion (U ∪ V) :=
  SingularMayerVietoris.liftToSmall_inclusion U V _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallTransfer_bijective, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:284-293, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem smallTransfer_bijective (U V : Set X) (n : ℕ) :
    Bijective ((smallTransfer U V).f n).hom := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply SingularMayerVietoris.subtypeInclusion_chain_injective (U ∪ V) n
    exact congrArg Subtype.val hxy
  · intro s
    obtain ⟨c, hc, hcs⟩ := small_le_map U V n s.2
    exact ⟨⟨c, hc⟩, Subtype.ext hcs⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallTransfer_isIso, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:295-298, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private local instance smallTransfer_isIso (U V : Set X) : IsIso (smallTransfer U V) := by
  have : ∀ n, IsIso ((smallTransfer U V).f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (smallTransfer_bijective U V n)
  exact HomologicalComplex.Hom.isIso_of_components _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallToUnion, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:300-303, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- Small chains of `X`, viewed as chains of `U ∪ V`. -/
private def smallToUnion (U V : Set X) :
    SingularMayerVietoris.smallComplex U V ⟶ chains ↥(U ∪ V) :=
  inv (smallTransfer U V) ≫ SingularMayerVietoris.smallInclusion _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallToUnion_inclusion, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:305-307, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem smallToUnion_inclusion (U V : Set X) :
    smallToUnion U V ≫ inclusion (U ∪ V) = SingularMayerVietoris.smallInclusion U V := by
  rw [smallToUnion, Category.assoc, ← smallTransfer_inclusion, IsIso.inv_hom_id_assoc]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.smallToUnion_quasiIso, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:309-316, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem smallToUnion_quasiIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    QuasiIso (smallToUnion U V) := by
  have := SingularMayerVietoris.smallInclusion_quasiIso
    ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U) ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (preimage_union_cover U V)
  unfold smallToUnion
  infer_instance

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvCompare, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:318-323, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
/-- `C(X)/(C(U) + C(V)) → C(X)/C(U ∪ V)`. -/
private def mvCompare (U V : Set X) : mvQuot U V ⟶ complex (U ∪ V) :=
  cokernel.desc (SingularMayerVietoris.smallInclusion U V) (projection (U ∪ V)) (by
    rw [← smallToUnion_inclusion, Category.assoc]
    change smallToUnion U V ≫ inclusion (U ∪ V) ≫ cokernel.π (inclusion (U ∪ V)) = 0
    rw [cokernel.condition, comp_zero])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvCompareSeq, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:325-335, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private def mvCompareSeq (U V : Set X) : mvQuotSeq U V ⟶ sequence (U ∪ V) where
  τ₁ := smallToUnion U V
  τ₂ := 𝟙 _
  τ₃ := mvCompare U V
  comm₁₂ := by
    change smallToUnion U V ≫ inclusion (U ∪ V) = SingularMayerVietoris.smallInclusion U V ≫ 𝟙 _
    rw [Category.comp_id, smallToUnion_inclusion]
  comm₂₃ := by
    change 𝟙 _ ≫ projection (U ∪ V) = cokernel.π _ ≫ mvCompare U V
    rw [Category.id_comp]
    exact (cokernel.π_desc _ _ _).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.mvCompare_quasiIso, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:337-341, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem mvCompare_quasiIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    QuasiIso (mvCompare U V) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (mvCompareSeq U V)
    (mvQuotSeq_shortExact U V) (sequence_shortExact (U ∪ V))
    (smallToUnion_quasiIso U V hU hV) (by change QuasiIso (𝟙 (chains X)); infer_instance)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toMvQuotL_mvCompare, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:348-358, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem toMvQuotL_mvCompare (U V : Set X) :
    toMvQuotL U V ≫ mvCompare U V =
      map (ContinuousMap.id X) U (U ∪ V) (fun _ hx => subset_union_left hx) := by
  apply (cancel_epi (cokernel.π (inclusion U))).mp
  change projection U ≫ _ = projection U ≫ _
  calc projection U ≫ toMvQuotL U V ≫ mvCompare U V
      = (projection U ≫ toMvQuotL U V) ≫ mvCompare U V := (Category.assoc _ _ _).symm
    _ = cokernel.π (SingularMayerVietoris.smallInclusion U V) ≫ mvCompare U V := by
      rw [projection_toMvQuotL]
    _ = projection (U ∪ V) := cokernel.π_desc _ _ _
    _ = _ := (projection_mapId _).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toMvQuotR_mvCompare, obligation o001, Submission/Obl/hs_newman/Cyclic/RelMV.lean:360-370, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
private theorem toMvQuotR_mvCompare (U V : Set X) :
    toMvQuotR U V ≫ mvCompare U V =
      map (ContinuousMap.id X) V (U ∪ V) (fun _ hx => subset_union_right hx) := by
  apply (cancel_epi (cokernel.π (inclusion V))).mp
  change projection V ≫ _ = projection V ≫ _
  calc projection V ≫ toMvQuotR U V ≫ mvCompare U V
      = (projection V ≫ toMvQuotR U V) ≫ mvCompare U V := (Category.assoc _ _ _).symm
    _ = cokernel.π (SingularMayerVietoris.smallInclusion U V) ≫ mvCompare U V := by
      rw [projection_toMvQuotR]
    _ = projection (U ∪ V) := cokernel.π_desc _ _ _
    _ = _ := (projection_mapId _).symm

end Newman.Cyclic.Relative
end

section
open CategoryTheory Set Function
namespace Newman.Cyclic.Relative
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.res, obligation o001, Submission/Obl/hs_newman/Cyclic/Restrict.lean:30-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, Restrict.lean.
/-- Restriction of relative homology along an inclusion of subspaces (`res`, to avoid the
existing `restrict` of continuous maps). -/
def res {U V : Set X} (h : U ⊆ V) (n : ℕ) : homology U n →ₗ[ℤ] homology V n :=
  homologyMap (ContinuousMap.id X) U V (show MapsTo (ContinuousMap.id X) U V from fun _ hx => h hx) n

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.toPoint, obligation o001, Submission/Obl/hs_newman/Cyclic/Restrict.lean:57-60, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, Restrict.lean.
/-- The restriction to a point of a compact-set class. -/
def toPoint {K : Set X} {x : X} (hx : x ∈ K) (n : ℕ) :
    homology Kᶜ n →ₗ[ℤ] homology ({x}ᶜ : Set X) n :=
  res (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) n

end Newman.Cyclic.Relative
end

section
open CategoryTheory CategoryTheory.Limits Set Function HomologicalComplex
open Mathoverflow1973.SingularMayerVietoris
namespace OpenPair
namespace RelativeChains
variable (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.complex, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:24-24, lib 73afa41051ce.
abbrev complex (U : Set X) := (pair U).chainComplex A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.projection, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:25-25, lib 73afa41051ce.
abbrev projection (U : Set X) := (pair U).chainComplexπ A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.restriction, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:26-27, lib 73afa41051ce.
abbrev restriction {U V : Set X} (h : U ⊆ V) :=
  SSetPair.chainComplexMap (pairMap (ContinuousMap.id X) U V h) A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.projection_surjective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:29-31, lib 73afa41051ce.
theorem projection_surjective (U : Set X) (n : ℕ) :
    Surjective ((projection A U).f n).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.projection_eq_zero_iff, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:33-40, lib 73afa41051ce.
theorem projection_eq_zero_iff (U : Set X) (n : ℕ) (c : (CompactChains.chains A X).X n) :
    ((projection A U).f n).hom c = 0 ↔ c ∈ CompactChains.support A U n := by
  have he := ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    ((pair U).shortExact_chainComplexShortComplex A) n).exact.moduleCat_range_eq_ker
  change LinearMap.range ((CompactChains.inclusion A U).f n).hom =
    LinearMap.ker ((projection A U).f n).hom at he
  erw [← LinearMap.mem_ker, ← he]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.projection_restriction, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:42-51, lib 73afa41051ce.
theorem projection_restriction {U V : Set X} (h : U ⊆ V) :
    projection A U ≫ restriction A h = projection A V := by
  have hn := (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app A).naturality
    (pairMap (ContinuousMap.id X) U V h)).symm
  change projection A U ≫ restriction A h =
    SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of X))) A ≫ projection A V at hn
  have hi : SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of X))) A = 𝟙 _ :=
    (TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj A).map_id _
  erw [hi, Category.id_comp] at hn
  exact hn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.restriction_projection, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:53-57, lib 73afa41051ce.
theorem restriction_projection {U V : Set X} (h : U ⊆ V) (n : ℕ)
    (c : (CompactChains.chains A X).X n) :
    ((restriction A h).f n).hom (((projection A U).f n).hom c) =
      ((projection A V).f n).hom c :=
  congrArg (fun f => (f.f n).hom c) (projection_restriction A h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.exists_boundary_carrier, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:59-88, lib 73afa41051ce.
/-- A relative class comes from any smaller subspace containing a fixed compact
carrier of the boundary of a representative. -/
theorem exists_boundary_carrier (U : Set X) (n : ℕ) (a : relativeHomology A U n) :
    ∃ T : Set X, IsCompact T ∧ T ⊆ U ∧
      ∀ (U' : Set X) (h : U' ⊆ U), T ⊆ U' →
        ∃ a' : relativeHomology A U' n, restrictHomology A h n a' = a := by
  obtain ⟨z, rfl⟩ := ModuleHomology.cycleClass_surjective (complex A U) n a
  obtain ⟨c, hc⟩ := projection_surjective A U n z.val
  have hb : ((CompactChains.chains A X).d n (n - 1)).hom c ∈
      CompactChains.support A U (n - 1) := by
    rw [← projection_eq_zero_iff]
    have h := congrArg (fun f => f.hom c) ((projection A U).comm n (n - 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    erw [← h, hc]
    exact ModuleHomology.cycle_condition (complex A U) n z
  obtain ⟨T, hT, hTU, hbT⟩ := CompactChains.exists_compact_support A U (n - 1) _ hb
  refine ⟨T, hT, hTU, fun U' h hTU' => ?_⟩
  have hcyc : ((complex A U').d n (n - 1)).hom (((projection A U').f n).hom c) = 0 := by
    have he := congrArg (fun f => f.hom c) ((projection A U').comm n (n - 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at he
    erw [he, projection_eq_zero_iff]
    exact CompactChains.support_mono A hTU' (n - 1) hbT
  refine ⟨ModuleHomology.cycleClass (complex A U') n
    (ModuleHomology.mkCycle (complex A U') n _ hcyc), ?_⟩
  change (HomologicalComplex.homologyMap (restriction A h) n).hom _ = _
  rw [ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  exact (restriction_projection A h n c).trans hc

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.RelativeChains.exists_chain_carrier, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/RelativeChains.lean:90-108, lib 73afa41051ce.
/-- Every absolute chain has a compact carrier. -/
theorem exists_chain_carrier (n : ℕ) (c : (CompactChains.chains A X).X n) :
    ∃ K : Set X, IsCompact K ∧ c ∈ CompactChains.support A K n := by
  classical
  apply CompactChains.induction A (CompactChains.singular X) n
    (p := fun c => ∃ K : Set X, IsCompact K ∧ c ∈ CompactChains.support A K n)
  · exact ⟨∅, isCompact_empty, Submodule.zero_mem _⟩
  · intro c d hc hd
    obtain ⟨K, hK, hc⟩ := hc
    obtain ⟨L, hL, hd⟩ := hd
    exact ⟨K ∪ L, hK.union hL, Submodule.add_mem _
      (CompactChains.support_mono A subset_union_left n hc)
      (CompactChains.support_mono A subset_union_right n hd)⟩
  · intro σ a
    have : CompactSpace ↑(Opposite.unop (SimplexCategory.toTop.{0}.op.obj
        (Opposite.op (SimplexCategory.mk n)))) :=
      CompactChains.simplex_compact n
    exact ⟨range σ.down.hom, isCompact_range σ.down.hom.continuous,
      CompactChains.generator_supported A n σ a⟩

end RelativeChains
end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace ProperCurveTopLocalVanishing

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.coefficientFunctor, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Coefficients.lean:21-23, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Coefficients.lean.
/-- Tensoring integral chains with the coefficient module. -/
abbrev coefficientFunctor (A : ModuleCat.{0} ℤ) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  tensorLeft A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.coefficientChains, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Coefficients.lean:25-27, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Coefficients.lean.
abbrev coefficientChains (A : ModuleCat.{0} ℤ) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (coefficientFunctor A).mapHomologicalComplex (.down ℕ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.absoluteCoefficientIso, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Coefficients.lean:29-34, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Coefficients.lean.
/-- The absolute coefficient-change isomorphism, including the unit identification. -/
def absoluteCoefficientIso (A : ModuleCat.{0} ℤ) :
    (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) ⋙
      coefficientChains A ≅ (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj A :=
  SSet.chainComplexFunctorObjCompMapIso (coefficientFunctor A) (ModuleCat.of ℤ ℤ) ≪≫
    (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso (ρ_ A)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.relativeCoefficientIso, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Coefficients.lean:36-45, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Coefficients.lean.
/-- Coefficient change commutes with the relative quotient. -/
def relativeCoefficientIso (A : ModuleCat.{0} ℤ) (P : SSetPair.{0}) :
    (coefficientChains A).obj (P.chainComplex (ModuleCat.of ℤ ℤ)) ≅ P.chainComplex A :=
  CokernelCofork.mapIsoOfIsColimit
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex
      (ModuleCat.of ℤ ℤ)) (coefficientChains A))
    (P.isColimitCokernelCoforkChainComplex A)
    (Arrow.isoMk ((absoluteCoefficientIso A).app P.left)
      ((absoluteCoefficientIso A).app P.right)
      ((absoluteCoefficientIso A).hom.naturality P.hom).symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.relativeCoefficientIso_projection, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Coefficients.lean:47-54, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Coefficients.lean.
theorem relativeCoefficientIso_projection (A : ModuleCat.{0} ℤ) (P : SSetPair.{0}) :
    (coefficientChains A).map (P.chainComplexπ (ModuleCat.of ℤ ℤ)) ≫
      (relativeCoefficientIso A P).hom =
        ((absoluteCoefficientIso A).app P.right).hom ≫ P.chainComplexπ A := by
  dsimp only [relativeCoefficientIso, CokernelCofork.mapIsoOfIsColimit_hom]
  exact CokernelCofork.π_mapOfIsColimit
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex
      (ModuleCat.of ℤ ℤ)) (coefficientChains A)) _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.relativeCoefficientIso_natural, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Coefficients.lean:56-76, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Coefficients.lean.
theorem relativeCoefficientIso_natural (A : ModuleCat.{0} ℤ)
    {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    (coefficientChains A).map (SSetPair.chainComplexMap f (ModuleCat.of ℤ ℤ)) ≫
      (relativeCoefficientIso A Q).hom =
        (relativeCoefficientIso A P).hom ≫ SSetPair.chainComplexMap f A := by
  have : Epi ((coefficientChains A).map (P.chainComplexπ (ModuleCat.of ℤ ℤ))) :=
    Cofork.IsColimit.epi (CokernelCofork.mapIsColimit _
      (P.isColimitCokernelCoforkChainComplex (ModuleCat.of ℤ ℤ)) (coefficientChains A))
  apply (cancel_epi ((coefficientChains A).map
    (P.chainComplexπ (ModuleCat.of ℤ ℤ)))).mp
  rw [← Category.assoc, ← Functor.map_comp]
  let r : P.right ⟶ Q.right := (SSetPair.forget.map f).right
  have hπ (B : ModuleCat.{0} ℤ) :
      P.chainComplexπ B ≫ SSetPair.chainComplexMap f B =
        SSet.chainComplexMap r B ≫ Q.chainComplexπ B :=
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app B).naturality f).symm
  have mapπ := (coefficientChains A).map_comp
    (SSet.chainComplexMap r (ModuleCat.of ℤ ℤ)) (Q.chainComplexπ (ModuleCat.of ℤ ℤ))
  rw [hπ, mapπ, Category.assoc, relativeCoefficientIso_projection,
    ← Category.assoc]
  erw [(absoluteCoefficientIso A).hom.naturality r]
  rw [Category.assoc, ← hπ, ← Category.assoc]
  exact (congrArg (fun k => k ≫ SSetPair.chainComplexMap f A)
    (relativeCoefficientIso_projection A P).symm).trans (Category.assoc _ _ _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.additive_map_quasiIso, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Coefficients.lean:78-86, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Coefficients.lean.
/-- Additive functors preserve quasi-isomorphisms of projective nonnegative complexes. -/
theorem additive_map_quasiIso (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive]
    {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    [∀ n, Projective (K.X n)] [∀ n, Projective (L.X n)]
    (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map f) := by
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp inferInstance
  rw [← he]
  exact (F.mapHomotopyEquiv e).quasiIso_hom

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.relative_quasiIso_change_coefficients, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Coefficients.lean:88-102, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Coefficients.lean.
/-- An integral relative homology equivalence is an equivalence for every coefficient module. -/
theorem relative_quasiIso_change_coefficients {P Q : SSetPair.{0}} (f : P ⟶ Q)
    [QuasiIso (SSetPair.chainComplexMap f (ModuleCat.of ℤ ℤ))]
    (A : ModuleCat.{0} ℤ) : QuasiIso (SSetPair.chainComplexMap f A) := by
  have (n : ℕ) : Projective ((P.chainComplex (ModuleCat.of ℤ ℤ)).X n) :=
    pairChain_projective P _ n
  have (n : ℕ) : Projective ((Q.chainComplex (ModuleCat.of ℤ ℤ)).X n) :=
    pairChain_projective Q _ n
  have := additive_map_quasiIso (coefficientFunctor A)
    (SSetPair.chainComplexMap f (ModuleCat.of ℤ ℤ))
  have h := relativeCoefficientIso_natural A f
  have : QuasiIso ((relativeCoefficientIso A P).hom ≫ SSetPair.chainComplexMap f A) := by
    rw [← h]
    infer_instance
  exact quasiIso_of_comp_left (relativeCoefficientIso A P).hom _

end ProperCurveTopLocalVanishing
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
namespace ProperCurveTopLocalVanishing
namespace Integral
open Newman.Cyclic.Relative
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.Integral.comparison, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Excision.lean:26-29, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Excision.lean.
/-- The existing integral relative complex is the singular-pair complex. -/
def comparison (U : Set X) : complex U ≅ (pair U).chainComplex (ModuleCat.of ℤ ℤ) :=
  (cokernelIsCokernel (inclusion U)).coconePointUniqueUpToIso
    ((pair U).isColimitCokernelCoforkChainComplex (ModuleCat.of ℤ ℤ))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.Integral.comparison_projection, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Excision.lean:31-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Excision.lean.
theorem comparison_projection (U : Set X) :
    projection U ≫ (comparison U).hom = (pair U).chainComplexπ (ModuleCat.of ℤ ℤ) := by
  exact (cokernelIsCokernel (inclusion U)).comp_coconePointUniqueUpToIso_hom
    ((pair U).isColimitCokernelCoforkChainComplex (ModuleCat.of ℤ ℤ))
    WalkingParallelPair.one

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.Integral.comparison_natural, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Excision.lean:37-47, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Excision.lean.
theorem comparison_natural (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    map f U V hf ≫ (comparison V).hom =
      (comparison U).hom ≫ SSetPair.chainComplexMap (pairMap f U V hf) (ModuleCat.of ℤ ℤ) := by
  have : Epi (projection U) := by
    change Epi (cokernel.π (inclusion U))
    infer_instance
  apply (cancel_epi (projection U)).mp
  rw [← Category.assoc, projection_map, Category.assoc, comparison_projection,
    ← Category.assoc, comparison_projection]
  exact (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app
    (ModuleCat.of ℤ ℤ)).naturality (pairMap f U V hf))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.Integral.pairMap_quasiIso, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Excision.lean:49-56, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Excision.lean.
theorem pairMap_quasiIso (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V)
    [QuasiIso (map f U V hf)] :
    QuasiIso (SSetPair.chainComplexMap (pairMap f U V hf) (ModuleCat.of ℤ ℤ)) := by
  have : QuasiIso ((comparison U).hom ≫
      SSetPair.chainComplexMap (pairMap f U V hf) (ModuleCat.of ℤ ℤ)) := by
    rw [← comparison_natural]
    infer_instance
  exact quasiIso_of_comp_left (comparison U).hom _

end Integral
end ProperCurveTopLocalVanishing
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
namespace ProperCurveTopLocalVanishing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.excision_quasiIso, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Excision.lean:62-72, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Excision.lean.
/-- Integral excision gives excision for any abelian coefficient group. -/
theorem excision_quasiIso (A : ModuleCat.{0} ℤ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ) :
    QuasiIso (SSetPair.chainComplexMap
      (pairMap (ContinuousMap.subtypeVal V) (Subtype.val ⁻¹' U) U (fun _ h => h)) A) := by
  have : QuasiIso (Newman.Cyclic.Relative.map (ContinuousMap.subtypeVal V)
      (Subtype.val ⁻¹' U) U (fun _ h => h)) :=
    Newman.Cyclic.Relative.excision_quasiIso U V hU hV hcover
  have := Integral.pairMap_quasiIso (ContinuousMap.subtypeVal V)
    (Subtype.val ⁻¹' U) U (fun _ h => h)
  exact relative_quasiIso_change_coefficients _ A

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.excision_bijective, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Excision.lean:74-79, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o265/x0490 commit ff66b54, Excision.lean.
theorem excision_bijective (A : ModuleCat.{0} ℤ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ) (n : ℕ) :
    Bijective (SSetPair.homologyMap
      (pairMap (ContinuousMap.subtypeVal V) (Subtype.val ⁻¹' U) U (fun _ h => h)) A n) := by
  have := excision_quasiIso A U V hU hV hcover
  exact ConcreteCategory.bijective_of_isIso _

end ProperCurveTopLocalVanishing
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
