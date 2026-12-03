-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/RelMV.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s root branch, commit b89cee2, RelMV.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Restrict
public import Submission.Seed.HSPort.hs_newman.Cyclic.Chains
public import Submission.Seed.HSPort.hs_newman.Cyclic.Excision
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyOfX.SmallChainBiprod

/-!
# Relative Mayer–Vietoris

For open `U V ⊆ X`, the relative Mayer–Vietoris sequence
`H_{n+1}(X, U ∪ V) → H_n(X, U ∩ V) → H_n(X, U) ⊕ H_n(X, V) → H_n(X, U ∪ V)`
is exact. With `U = Aᶜ`, `V = Bᶜ` this compares `H(X | A ∪ B)`, `H(X | A)`, `H(X | B)` and
`H(X | A ∩ B)`. We record the two halves used for compact-set orientation classes.

The proof uses the short exact sequence of chain complexes
`0 → C(X)/C(U ∩ V) → C(X)/C(U) ⊞ C(X)/C(V) → C(X)/(C(U) + C(V)) → 0`
(degreewise: chains supported in `U` and in `V` are supported in `U ∩ V`), and compares
`C(X)/(C(U) + C(V))` with `C(X)/C(U ∪ V)` by the five lemma, using that small chains of
`U ∪ V` for the open cover `{U, V}` compute its homology
(`SingularMayerVietoris.smallInclusion_quasiIso`).

(Root session x0003, for o008.)
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Mathoverflow1973 Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X : Type} [TopologicalSpace X]

/-! ### A module-level criterion for short exactness of `0 → I → A ⊞ B → S → 0` -/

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

/-! ### Chains modulo sums of chains in `U` and chains in `V` -/

/-- Chains of `X` modulo the small chains of the pair `U, V`. -/
private abbrev mvQuot (U V : Set X) : ChainComplex (ModuleCat ℤ) ℕ :=
  cokernel (SingularMayerVietoris.smallInclusion U V)

private def mvQuotSeq (U V : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (SingularMayerVietoris.smallInclusion U V) (cokernel.π _)
    (cokernel.condition _)

private theorem mvQuotSeq_shortExact (U V : Set X) : (mvQuotSeq U V).ShortExact where
  mono_f := by change Mono (SingularMayerVietoris.smallInclusion U V); infer_instance
  epi_g := by change Epi (cokernel.π (SingularMayerVietoris.smallInclusion U V)); infer_instance
  exact := ShortComplex.exact_cokernel _

private theorem mvQuot_π_surjective (U V : Set X) (n : ℕ) :
    Surjective ((cokernel.π (SingularMayerVietoris.smallInclusion U V)).f n).hom := by
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (mvQuotSeq_shortExact U V) n
  have := h.epi_g
  exact (ModuleCat.epi_iff_surjective _).mp this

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

private theorem chainSupport_eq_supported (U : Set X) (n : ℕ) :
    chainSupport U n = SingularMayerVietoris.supportedChainSubmodule U n :=
  SingularMayerVietoris.subtypeInclusion_chain_range U n

/-- `C(X)/C(U) → C(X)/(C(U) + C(V))`. -/
private def toMvQuotL (U V : Set X) : complex U ⟶ mvQuot U V :=
  cokernel.desc (inclusion U) (cokernel.π (SingularMayerVietoris.smallInclusion U V)) (by
    have h : inclusion U =
        SingularMayerVietoris.toSmallLeft U V ≫ SingularMayerVietoris.smallInclusion U V :=
      (SingularMayerVietoris.toSmallLeft_inclusion U V).symm
    rw [h, Category.assoc, cokernel.condition, comp_zero])

/-- `C(X)/C(V) → C(X)/(C(U) + C(V))`. -/
private def toMvQuotR (U V : Set X) : complex V ⟶ mvQuot U V :=
  cokernel.desc (inclusion V) (cokernel.π (SingularMayerVietoris.smallInclusion U V)) (by
    have h : inclusion V =
        SingularMayerVietoris.toSmallRight U V ≫ SingularMayerVietoris.smallInclusion U V :=
      (SingularMayerVietoris.toSmallRight_inclusion U V).symm
    rw [h, Category.assoc, cokernel.condition, comp_zero])

private theorem projection_toMvQuotL (U V : Set X) :
    projection U ≫ toMvQuotL U V = cokernel.π (SingularMayerVietoris.smallInclusion U V) :=
  cokernel.π_desc _ _ _

private theorem projection_toMvQuotR (U V : Set X) :
    projection V ≫ toMvQuotR U V = cokernel.π (SingularMayerVietoris.smallInclusion U V) :=
  cokernel.π_desc _ _ _

private theorem toMvQuotL_apply (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((toMvQuotL U V).f n).hom (((projection U).f n).hom c) =
      ((cokernel.π (SingularMayerVietoris.smallInclusion U V)).f n).hom c :=
  congrArg (fun f => (f.f n).hom c) (projection_toMvQuotL U V)

private theorem toMvQuotR_apply (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((toMvQuotR U V).f n).hom (((projection V).f n).hom c) =
      ((cokernel.π (SingularMayerVietoris.smallInclusion U V)).f n).hom c :=
  congrArg (fun f => (f.f n).hom c) (projection_toMvQuotR U V)

private theorem projection_mapId {U₁ U₂ : Set X} (h : MapsTo (ContinuousMap.id X) U₁ U₂) :
    projection U₁ ≫ map (ContinuousMap.id X) U₁ U₂ h = projection U₂ := by
  rw [projection_map, chainMap_id, Category.id_comp]

private theorem mapId_apply {U₁ U₂ : Set X} (h : MapsTo (ContinuousMap.id X) U₁ U₂) (n : ℕ)
    (c : (chains X).X n) :
    ((map (ContinuousMap.id X) U₁ U₂ h).f n).hom (((projection U₁).f n).hom c) =
      ((projection U₂).f n).hom c :=
  congrArg (fun f => (f.f n).hom c) (projection_mapId h)

/-- `C(X)/C(U ∩ V) → C(X)/C(U)`. -/
private def resL (U V : Set X) : complex (U ∩ V) ⟶ complex U :=
  map (ContinuousMap.id X) (U ∩ V) U (fun _ hx => inter_subset_left hx)

/-- `C(X)/C(U ∩ V) → C(X)/C(V)`. -/
private def resR (U V : Set X) : complex (U ∩ V) ⟶ complex V :=
  map (ContinuousMap.id X) (U ∩ V) V (fun _ hx => inter_subset_right hx)

private theorem projection_resL (U V : Set X) : projection (U ∩ V) ≫ resL U V = projection U :=
  projection_mapId _

private theorem projection_resR (U V : Set X) : projection (U ∩ V) ≫ resR U V = projection V :=
  projection_mapId _

private theorem resL_apply (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((resL U V).f n).hom (((projection (U ∩ V)).f n).hom c) = ((projection U).f n).hom c :=
  mapId_apply _ n c

private theorem resR_apply (U V : Set X) (n : ℕ) (c : (chains X).X n) :
    ((resR U V).f n).hom (((projection (U ∩ V)).f n).hom c) = ((projection V).f n).hom c :=
  mapId_apply _ n c

private theorem mv_square (U V : Set X) :
    resL U V ≫ toMvQuotL U V = resR U V ≫ toMvQuotR U V := by
  apply (cancel_epi (cokernel.π (inclusion (U ∩ V)))).mp
  change projection (U ∩ V) ≫ _ = projection (U ∩ V) ≫ _
  rw [← Category.assoc, ← Category.assoc, projection_resL, projection_resR,
    projection_toMvQuotL, projection_toMvQuotR]

/-- The relative Mayer–Vietoris short exact sequence
`0 → C(X)/C(U ∩ V) → C(X)/C(U) ⊞ C(X)/C(V) → C(X)/(C(U) + C(V)) → 0`. -/
private abbrev mvSeq (U V : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (biprod.lift (resL U V) (-resR U V))
    (biprod.desc (toMvQuotL U V) (toMvQuotR U V))
    (by rw [biprod.lift_desc, Preadditive.neg_comp, mv_square, add_neg_cancel])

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

/-! ### Comparison with the relative chains of `U ∪ V` -/

omit [TopologicalSpace X] in
private theorem preimage_union_cover (U V : Set X) :
    (Subtype.val : ↥(U ∪ V) → X) ⁻¹' U ∪ (Subtype.val : ↥(U ∪ V) → X) ⁻¹' V = univ := by
  ext ⟨x, hx⟩
  simp only [mem_union, mem_preimage, mem_univ, iff_true]
  exact hx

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

/-- Small chains of `U ∪ V` (for the cover by `U`, `V`) are small chains of `X`. -/
private def smallTransfer (U V : Set X) :
    SingularMayerVietoris.smallComplex
        ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U) ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' V) ⟶
      SingularMayerVietoris.smallComplex U V :=
  SingularMayerVietoris.liftToSmall U V
    (SingularMayerVietoris.smallInclusion _ _ ≫ inclusion (U ∪ V))
    (fun n c => small_map_le U V n c.2)

private theorem smallTransfer_inclusion (U V : Set X) :
    smallTransfer U V ≫ SingularMayerVietoris.smallInclusion U V =
      SingularMayerVietoris.smallInclusion _ _ ≫ inclusion (U ∪ V) :=
  SingularMayerVietoris.liftToSmall_inclusion U V _ _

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

private local instance smallTransfer_isIso (U V : Set X) : IsIso (smallTransfer U V) := by
  have : ∀ n, IsIso ((smallTransfer U V).f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (smallTransfer_bijective U V n)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Small chains of `X`, viewed as chains of `U ∪ V`. -/
private def smallToUnion (U V : Set X) :
    SingularMayerVietoris.smallComplex U V ⟶ chains ↥(U ∪ V) :=
  inv (smallTransfer U V) ≫ SingularMayerVietoris.smallInclusion _ _

private theorem smallToUnion_inclusion (U V : Set X) :
    smallToUnion U V ≫ inclusion (U ∪ V) = SingularMayerVietoris.smallInclusion U V := by
  rw [smallToUnion, Category.assoc, ← smallTransfer_inclusion, IsIso.inv_hom_id_assoc]

private theorem smallToUnion_quasiIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    QuasiIso (smallToUnion U V) := by
  have := SingularMayerVietoris.smallInclusion_quasiIso
    ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U) ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (preimage_union_cover U V)
  unfold smallToUnion
  infer_instance

/-- `C(X)/(C(U) + C(V)) → C(X)/C(U ∪ V)`. -/
private def mvCompare (U V : Set X) : mvQuot U V ⟶ complex (U ∪ V) :=
  cokernel.desc (SingularMayerVietoris.smallInclusion U V) (projection (U ∪ V)) (by
    rw [← smallToUnion_inclusion, Category.assoc]
    change smallToUnion U V ≫ inclusion (U ∪ V) ≫ cokernel.π (inclusion (U ∪ V)) = 0
    rw [cokernel.condition, comp_zero])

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

private theorem mvCompare_quasiIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    QuasiIso (mvCompare U V) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (mvCompareSeq U V)
    (mvQuotSeq_shortExact U V) (sequence_shortExact (U ∪ V))
    (smallToUnion_quasiIso U V hU hV) (by change QuasiIso (𝟙 (chains X)); infer_instance)

private theorem mvCompare_bijective (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    Bijective (HomologicalComplex.homologyMap (mvCompare U V) n).hom := by
  have := mvCompare_quasiIso U V hU hV
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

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

/-! ### Homology bookkeeping -/

private theorem homologyMap_apply_comp {K L M : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L)
    (g : L ⟶ M) (n : ℕ) (x : K.homology n) :
    (HomologicalComplex.homologyMap g n).hom ((HomologicalComplex.homologyMap f n).hom x) =
      (HomologicalComplex.homologyMap (f ≫ g) n).hom x := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

private theorem biprod_homology_ext {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (n : ℕ)
    (y : (K ⊞ L).homology n)
    (h1 : (HomologicalComplex.homologyMap (biprod.fst : K ⊞ L ⟶ K) n).hom y = 0)
    (h2 : (HomologicalComplex.homologyMap (biprod.snd : K ⊞ L ⟶ L) n).hom y = 0) : y = 0 := by
  rw [← SingularMayerVietoris.homology_biprod_total_mo1973_2365 K L n y, h1, h2, map_zero,
    map_zero, add_zero]

/-- **Mayer–Vietoris, injectivity half.** If `H_{n+1}(X, U ∪ V) = 0`, a class in
`H_n(X, U ∩ V)` vanishing in `H_n(X, U)` and in `H_n(X, V)` vanishes. -/
theorem mv_injective {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (hsub : Subsingleton (homology (U ∪ V) (n + 1))) (a : homology (U ∩ V) n)
    (haU : res inter_subset_left n a = 0) (haV : res inter_subset_right n a = 0) : a = 0 := by
  have hE := mvSeq_shortExact U V
  have hker : SingularMayerVietoris.homologyLinearMap (mvSeq U V).f n a = 0 := by
    apply biprod_homology_ext
    · change (HomologicalComplex.homologyMap
          (biprod.fst : complex U ⊞ complex V ⟶ complex U) n).hom
        ((HomologicalComplex.homologyMap (biprod.lift (resL U V) (-resR U V)) n).hom a) = 0
      rw [homologyMap_apply_comp, biprod.lift_fst]
      exact haU
    · change (HomologicalComplex.homologyMap
          (biprod.snd : complex U ⊞ complex V ⟶ complex V) n).hom
        ((HomologicalComplex.homologyMap (biprod.lift (resL U V) (-resR U V)) n).hom a) = 0
      rw [homologyMap_apply_comp, biprod.lift_snd, HomologicalComplex.homologyMap_neg]
      change -(res inter_subset_right n a) = 0
      rw [haV, neg_zero]
  obtain ⟨s, rfl⟩ : a ∈ LinearMap.range (SingularMayerVietoris.connectingMap hE n) := by
    rw [SingularMayerVietoris.exact_at_leftHomology hE n]
    exact LinearMap.mem_ker.mpr hker
  have hs : s = 0 := (mvCompare_bijective U V hU hV (n + 1)).injective (hsub.elim _ _)
  rw [hs, map_zero]

/-- **Mayer–Vietoris, gluing half.** Classes in `H_n(X, U)` and `H_n(X, V)` with the same
image in `H_n(X, U ∪ V)` come from one class in `H_n(X, U ∩ V)`. -/
theorem mv_glue {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (a : homology U n) (b : homology V n)
    (hab : res subset_union_left n a = res subset_union_right n b) :
    ∃ c : homology (U ∩ V) n, res inter_subset_left n c = a ∧ res inter_subset_right n c = b := by
  have hE := mvSeq_shortExact U V
  let y : (complex U ⊞ complex V).homology n :=
    (HomologicalComplex.homologyMap (biprod.inl : complex U ⟶ complex U ⊞ complex V) n).hom a -
      (HomologicalComplex.homologyMap (biprod.inr : complex V ⟶ complex U ⊞ complex V) n).hom b
  have hy : SingularMayerVietoris.homologyLinearMap (mvSeq U V).g n y = 0 := by
    apply (mvCompare_bijective U V hU hV n).injective
    rw [map_zero]
    change (HomologicalComplex.homologyMap (mvCompare U V) n).hom
      ((HomologicalComplex.homologyMap (biprod.desc (toMvQuotL U V) (toMvQuotR U V)) n).hom
        ((HomologicalComplex.homologyMap
            (biprod.inl : complex U ⟶ complex U ⊞ complex V) n).hom a -
          (HomologicalComplex.homologyMap
            (biprod.inr : complex V ⟶ complex U ⊞ complex V) n).hom b)) = 0
    rw [map_sub, map_sub,
      homologyMap_apply_comp (biprod.inl : complex U ⟶ complex U ⊞ complex V),
      homologyMap_apply_comp (biprod.inr : complex V ⟶ complex U ⊞ complex V),
      biprod.inl_desc, biprod.inr_desc, homologyMap_apply_comp, homologyMap_apply_comp,
      toMvQuotL_mvCompare, toMvQuotR_mvCompare]
    change res subset_union_left n a - res subset_union_right n b = 0
    rw [hab, sub_self]
  obtain ⟨c, hc⟩ :
      y ∈ LinearMap.range (SingularMayerVietoris.homologyLinearMap (mvSeq U V).f n) := by
    rw [SingularMayerVietoris.exact_at_middleHomology hE n]
    exact LinearMap.mem_ker.mpr hy
  change (HomologicalComplex.homologyMap (biprod.lift (resL U V) (-resR U V)) n).hom c = y at hc
  refine ⟨c, ?_, ?_⟩
  · have h := congrArg (HomologicalComplex.homologyMap
      (biprod.fst : complex U ⊞ complex V ⟶ complex U) n).hom hc
    rw [homologyMap_apply_comp, biprod.lift_fst, map_sub,
      SingularMayerVietoris.homology_fst_inl_mo1973_2361,
      SingularMayerVietoris.homology_fst_inr_mo1973_2363, sub_zero] at h
    exact h
  · have h := congrArg (HomologicalComplex.homologyMap
      (biprod.snd : complex U ⊞ complex V ⟶ complex V) n).hom hc
    rw [homologyMap_apply_comp, biprod.lift_snd, map_sub,
      SingularMayerVietoris.homology_snd_inl_mo1973_2362,
      SingularMayerVietoris.homology_snd_inr_mo1973_2364, zero_sub,
      HomologicalComplex.homologyMap_neg] at h
    have h' : -(res inter_subset_right n c) = -b := h
    exact neg_inj.mp h'

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
