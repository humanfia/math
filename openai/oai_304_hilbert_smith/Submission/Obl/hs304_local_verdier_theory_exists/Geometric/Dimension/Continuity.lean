-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/Continuity.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CoproductCohomology

/-!
# Continuity of cohomology along decreasing closed sets

For closed sets `Z 0 ⊇ Z 1 ⊇ ...` of a compact Hausdorff space, the sheaf of the
intersection is the cokernel of the Milnor map on `∐ L (Z k)` (checked on stalks).
With `copMap_bijective` this gives: every class on the intersection comes from a stage
(`continuity_surj`), and a class of the first stage vanishing on the intersection vanishes
at a finite stage (`continuity_inj`).
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}}

/-- The stalk functor at `x`, on real sheaves. -/
abbrev σ (x : X) : RealSheaf X ⥤ ModuleCat.{0} ℝ :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x

/-- Outside a closed set, the stalk of its sheaf vanishes. -/
theorem stalk_L_eq_zero {Z : Set X} (hZ : IsClosed Z) {x : X} (hx : x ∉ Z)
    (g : (σ x).obj (L Z)) : g = 0 := by
  obtain ⟨U, hxU, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq (L Z).obj g
  let V : Opens X := U ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
  have hVU : V ≤ U := inf_le_left
  have hf : (L Z).obj.map (homOfLE hVU).op f = 0 := by
    apply lc_injective
    ext w
    exact absurd w.1.2 w.2.2
  rw [← TopCat.Presheaf.germ_res_apply (L Z).obj (homOfLE hVU) x ⟨hxU, hx⟩ f]
  erw [hf]
  exact map_zero _

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}}

theorem σ_res_germ {Z Z' : Set X} (h : Z' ⊆ Z) {U : Opens X} {x : X} (hx : x ∈ U)
    (f : sec (L Z) U) :
    (σ x).map (res h) (TopCat.Presheaf.germ (L Z).obj U x hx f) =
      TopCat.Presheaf.germ (L Z').obj U x hx (secMap (res h) U f) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (res h).hom f

/-- At a point of the smaller set, restriction is bijective on stalks. -/
theorem σ_res_bijective {Z Z' : Set X} (h : Z' ⊆ Z) {x : X} (hx : x ∈ Z') :
    Function.Bijective ((σ x).map (res h)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot (f := ((σ x).map (res h)).hom), LinearMap.ker_eq_bot']
    intro g hg
    obtain ⟨U, hxU, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq (L Z).obj g
    rw [σ_res_germ] at hg
    have h0 : TopCat.Presheaf.germ (L Z').obj U x hxU (secMap (res h) U f) =
        TopCat.Presheaf.germ (L Z').obj U x hxU 0 := by rw [map_zero]; exact hg
    obtain ⟨W, hxW, iU, iU', hW⟩ := TopCat.Presheaf.germ_eq (L Z').obj x hxU hxU _ _ h0
    -- the value at `x` vanishes
    have hfx : lc f ⟨⟨x, h hx⟩, hxU⟩ = 0 := by
      have := congrArg (fun r => lc r ⟨⟨x, hx⟩, hxW⟩) hW
      exact this
    obtain ⟨O, hO, hxO, hOc⟩ := lc_ambient (lc f) ⟨⟨x, h hx⟩, hxU⟩
    let V : Opens X := U ⊓ ⟨O, hO⟩
    have hVU : V ≤ U := inf_le_left
    have hfV : (L Z).obj.map (homOfLE hVU).op f = 0 := by
      apply lc_injective
      ext w
      change lc f ⟨w.1, hVU w.2⟩ = 0
      rw [hOc ⟨w.1, hVU w.2⟩ w.2.2, hfx]
    rw [← TopCat.Presheaf.germ_res_apply (L Z).obj (homOfLE hVU) x ⟨hxU, hxO⟩ f]
    erw [hfV]
    exact map_zero _
  · intro g
    obtain ⟨U, hxU, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq (L Z').obj g
    obtain ⟨O, hO, hxO, hOc⟩ := lc_ambient (lc f) ⟨⟨x, hx⟩, hxU⟩
    let V : Opens X := U ⊓ ⟨O, hO⟩
    have hVU : V ≤ U := inf_le_left
    refine ⟨TopCat.Presheaf.germ (L Z).obj V x ⟨hxU, hxO⟩
      (ofLC (LocallyConstant.const _ (lc f ⟨⟨x, hx⟩, hxU⟩))), ?_⟩
    erw [σ_res_germ]
    rw [← TopCat.Presheaf.germ_res_apply (L Z').obj (homOfLE hVU) x ⟨hxU, hxO⟩ f]
    congr 1
    apply lc_injective
    ext w
    change lc f ⟨⟨x, hx⟩, hxU⟩ = lc f ⟨w.1, hVU w.2⟩
    exact (hOc ⟨w.1, hVU w.2⟩ w.2.2).symm

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open DirectSum


namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.MilnorAlg

variable {V : ℕ → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
  (t : ∀ k, V k →ₗ[ℝ] V (k + 1))

/-- The Milnor map `of k v ↦ of k v - of (k+1) (t v)`. -/
noncomputable def milnor : (⨁ k, V k) →ₗ[ℝ] (⨁ k, V k) :=
  DirectSum.toModule ℝ ℕ _ (fun k => DirectSum.lof ℝ ℕ V k - DirectSum.lof ℝ ℕ V (k + 1) ∘ₗ t k)

theorem milnor_of (k : ℕ) (v : V k) :
    milnor t (DirectSum.of V k v) = DirectSum.of V k v - DirectSum.of V (k + 1) (t k v) := by
  unfold milnor
  rw [← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof]
  simp [DirectSum.lof_eq_of]

/-- Components of the Milnor map. -/
theorem milnor_apply_zero (y : ⨁ k, V k) : milnor t y 0 = y 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of k v =>
    rw [milnor_of]
    rcases k with _ | k
    · simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
    · simp [DirectSum.of_eq_of_ne]
  | add y z hy hz => simp [hy, hz]

theorem milnor_apply_succ (y : ⨁ k, V k) (k : ℕ) :
    milnor t y (k + 1) = y (k + 1) - t k (y k) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of j v =>
    rw [milnor_of]
    by_cases hj : j = k
    · subst hj
      simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
    · by_cases hj' : j = k + 1
      · subst hj'
        simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
      · simp [DirectSum.of_eq_of_ne, Ne.symm hj, Ne.symm hj']
  | add y z hy hz => simp only [map_add, DirectSum.add_apply, hy, hz]; abel

theorem milnor_injective : Function.Injective (milnor t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h : ∀ k, y k = 0 := by
    intro k
    induction k with
    | zero => rw [← milnor_apply_zero t y, hy]; rfl
    | succ k ih =>
      have := milnor_apply_succ t y k
      rw [hy, ih, map_zero, sub_zero] at this
      exact this.symm.trans rfl
  ext k
  simp [h k]

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.MilnorAlg

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.MilnorAlg

variable {V : ℕ → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
  (t : ∀ k, V k →ₗ[ℝ] V (k + 1))
  {W : Type} [AddCommGroup W] [Module ℝ W] (p : ∀ k, V k →ₗ[ℝ] W)
  (s : ∀ j K, j ≤ K → (V j →ₗ[ℝ] V K))

theorem sum_milnor (hp : ∀ k v, p (k + 1) (t k v) = p k v) (y : ⨁ k, V k) :
    DirectSum.toModule ℝ ℕ W p (milnor t y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of k v =>
    rw [milnor_of, map_sub, ← DirectSum.lof_eq_of ℝ, ← DirectSum.lof_eq_of ℝ,
      DirectSum.toModule_lof, DirectSum.toModule_lof, hp, sub_self]
  | add y z hy hz => simp [hy, hz]

theorem push (hs₀ : ∀ j v, s j j le_rfl v = v)
    (hs : ∀ j K (h : j ≤ K) v, t K (s j K h v) = s j (K + 1) (h.trans K.le_succ) v)
    (j : ℕ) (v : V j) (K : ℕ) (hK : j ≤ K) :
    DirectSum.of V j v - DirectSum.of V K (s j K hK v) ∈ LinearMap.range (milnor t) := by
  induction K, hK using Nat.le_induction with
  | base => rw [hs₀, sub_self]; exact Submodule.zero_mem _
  | succ K hjK ih =>
    have e : DirectSum.of V j v - DirectSum.of V (K + 1) (s j (K + 1) (hjK.trans K.le_succ) v) =
        (DirectSum.of V j v - DirectSum.of V K (s j K hjK v)) + milnor t (DirectSum.of V K (s j K hjK v)) := by
      rw [milnor_of, hs]; abel
    rw [e]
    exact Submodule.add_mem _ ih ⟨_, rfl⟩

theorem exists_top (hs₀ : ∀ j v, s j j le_rfl v = v)
    (hs : ∀ j K (h : j ≤ K) v, t K (s j K h v) = s j (K + 1) (h.trans K.le_succ) v)
    (y : ⨁ k, V k) : ∃ (K : ℕ) (u : V K),
      y - DirectSum.of V K u ∈ LinearMap.range (milnor t) := by
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | of k v => exact ⟨k, v, by simp⟩
  | add y z hy hz =>
    obtain ⟨K₁, u₁, h₁⟩ := hy
    obtain ⟨K₂, u₂, h₂⟩ := hz
    refine ⟨max K₁ K₂, s K₁ _ (le_max_left _ _) u₁ + s K₂ _ (le_max_right _ _) u₂, ?_⟩
    have p₁ := push t s hs₀ hs K₁ u₁ (max K₁ K₂) (le_max_left _ _)
    have p₂ := push t s hs₀ hs K₂ u₂ (max K₁ K₂) (le_max_right _ _)
    have e : y + z - DirectSum.of V (max K₁ K₂)
        (s K₁ _ (le_max_left _ _) u₁ + s K₂ _ (le_max_right _ _) u₂) =
        (y - DirectSum.of V K₁ u₁) + (z - DirectSum.of V K₂ u₂) +
          (DirectSum.of V K₁ u₁ - DirectSum.of V (max K₁ K₂) (s K₁ _ (le_max_left _ _) u₁)) +
          (DirectSum.of V K₂ u₂ - DirectSum.of V (max K₁ K₂) (s K₂ _ (le_max_right _ _) u₂)) := by
      rw [map_add]; abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h₁ h₂) p₁) p₂

/-- The Milnor sequence is exact at the middle when the cone is a colimit at the level
of elements killed by `p`. -/
theorem exact_middle (hp : ∀ k v, p (k + 1) (t k v) = p k v) (hs₀ : ∀ j v, s j j le_rfl v = v)
    (hs : ∀ j K (h : j ≤ K) v, t K (s j K h v) = s j (K + 1) (h.trans K.le_succ) v)
    (hker : ∀ (k : ℕ) (u : V k), p k u = 0 → ∃ (K : ℕ) (h : k ≤ K), s k K h u = 0)
    (y : ⨁ k, V k) (hy : DirectSum.toModule ℝ ℕ W p y = 0) : y ∈ LinearMap.range (milnor t) := by
  obtain ⟨K, u, hKu⟩ := exists_top t s hs₀ hs y
  obtain ⟨z, hz⟩ := hKu
  have hpu : p K u = 0 := by
    have := congrArg (DirectSum.toModule ℝ ℕ W p) hz
    rw [sum_milnor t p hp, map_sub, hy, zero_sub, ← DirectSum.lof_eq_of ℝ,
      DirectSum.toModule_lof] at this
    exact neg_eq_zero.1 this.symm
  obtain ⟨K', hKK', hk⟩ := hker K u hpu
  have h2 := push t s hs₀ hs K u K' hKK'
  rw [hk, map_zero, sub_zero] at h2
  have : y = milnor t z + DirectSum.of V K u := by rw [hz]; abel
  rw [this]
  exact Submodule.add_mem _ ⟨z, rfl⟩ h2

/-- An element of the first summand in the image of the Milnor map dies at a finite stage. -/
theorem of_zero_mem_range (hs₀ : ∀ j v, s j j le_rfl v = v)
    (hs : ∀ j K (h : j ≤ K) v, t K (s j K h v) = s j (K + 1) (h.trans K.le_succ) v)
    (v : V 0) (hv : DirectSum.of V 0 v ∈ LinearMap.range (milnor t)) :
    ∃ K, s 0 K (Nat.zero_le K) v = 0 := by
  obtain ⟨z, hz⟩ := hv
  have hcomp : ∀ k, z k = s 0 k (Nat.zero_le k) v := by
    intro k
    induction k with
    | zero =>
      have := milnor_apply_zero t z
      rw [hz] at this
      rw [← this, hs₀]
      simp [DirectSum.of_eq_same]
    | succ k ih =>
      have := milnor_apply_succ t z k
      rw [hz, ih, hs] at this
      have h0 : (DirectSum.of V 0 v) (k + 1) = 0 := DirectSum.of_eq_of_ne _ _ _ (by omega)
      rw [h0] at this
      exact (sub_eq_zero.1 this.symm).symm ▸ rfl
  classical
  obtain ⟨K, hK⟩ := Infinite.exists_notMem_finset (DFinsupp.support z)
  refine ⟨K, ?_⟩
  rw [← hcomp K]
  exact DFinsupp.notMem_support_iff.1 hK

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.MilnorAlg

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.MilnorAlg

variable {V : ℕ → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
  (t : ∀ k, V k →ₗ[ℝ] V (k + 1))
  {W : Type} [AddCommGroup W] [Module ℝ W] (p : ∀ k, V k →ₗ[ℝ] W)
  (s : ∀ j K, j ≤ K → (V j →ₗ[ℝ] V K))

theorem sum_eq_top (hp : ∀ k v, p (k + 1) (t k v) = p k v) (hs₀ : ∀ j v, s j j le_rfl v = v)
    (hs : ∀ j K (h : j ≤ K) v, t K (s j K h v) = s j (K + 1) (h.trans K.le_succ) v)
    (y : ⨁ k, V k) : ∃ (K : ℕ) (u : V K), DirectSum.toModule ℝ ℕ W p y = p K u := by
  obtain ⟨K, u, z, hz⟩ := exists_top t s hs₀ hs y
  refine ⟨K, u, ?_⟩
  have := congrArg (DirectSum.toModule ℝ ℕ W p) hz
  rw [sum_milnor t p hp, map_sub, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof] at this
  exact (sub_eq_zero.1 this.symm)

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.MilnorAlg

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open DirectSum

variable {X : TopCat.{0}}

/-- A functor to modules preserving a coproduct gives a bijection from the direct sum. -/
theorem directSum_bijective_of_preserves (G : RealSheaf X ⥤ ModuleCat.{0} ℝ) (F : ℕ → RealSheaf X)
    [PreservesColimit (Discrete.functor F) G] :
    Function.Bijective (DirectSum.toModule ℝ ℕ (G.obj (∐ F))
      (fun k => (G.map (Limits.Sigma.ι F k)).hom)) := by
  let K := Discrete.functor F ⋙ G
  let c := G.mapCocone (colimit.cocone (Discrete.functor F))
  have hc : IsColimit c := isColimitOfPreserves G (colimit.isColimit _)
  let e : Discrete.functor (fun i => K.obj ⟨i⟩) ≅ K := Discrete.natIsoFunctor.symm
  have hc' := (IsColimit.precomposeHomEquiv e c).symm hc
  exact directSum_bijective_of_isColimit _ hc'

section Milnor

variable (Z : ℕ → Set X) (hZ : Antitone Z)

/-- The restriction from one stage to the next. -/
def stepRes (k : ℕ) : L (Z k) ⟶ L (Z (k + 1)) := res (hZ k.le_succ)

/-- The restriction from a stage to the intersection. -/
def limRes (k : ℕ) : L (Z k) ⟶ L (⋂ j, Z j) := res (Set.iInter_subset Z k)

/-- The Milnor map on the coproduct of the stages. -/
def milnorMap : (∐ fun k => L (Z k)) ⟶ (∐ fun k => L (Z k)) :=
  Limits.Sigma.desc (fun k => Limits.Sigma.ι (fun k => L (Z k)) k -
    stepRes Z hZ k ≫ Limits.Sigma.ι (fun k => L (Z k)) (k + 1))

/-- The sum of the restrictions to the intersection. -/
def limMap : (∐ fun k => L (Z k)) ⟶ L (⋂ j, Z j) :=
  Limits.Sigma.desc (limRes Z)

theorem milnor_zero : milnorMap Z hZ ≫ limMap Z = 0 := by
  ext k
  simp only [milnorMap, limMap, Limits.Sigma.ι_comp_desc_assoc, Preadditive.sub_comp, Category.assoc,
    Limits.Sigma.ι_comp_desc, comp_zero, stepRes, limRes, res_comp, sub_self]

/-- The Milnor short complex of a decreasing sequence. -/
def milnorSC : ShortComplex (RealSheaf X) :=
  ShortComplex.mk (milnorMap Z hZ) (limMap Z) (milnor_zero Z hZ)

variable {Z} (x : X)

/-- Stalk-level stage maps. -/
abbrev tσ (k : ℕ) : (σ x).obj (L (Z k)) →ₗ[ℝ] (σ x).obj (L (Z (k + 1))) :=
  ((σ x).map (stepRes Z hZ k)).hom

abbrev pσ (k : ℕ) : (σ x).obj (L (Z k)) →ₗ[ℝ] (σ x).obj (L (⋂ j, Z j)) :=
  ((σ x).map (limRes Z k)).hom

abbrev sσ (j K : ℕ) (h : j ≤ K) : (σ x).obj (L (Z j)) →ₗ[ℝ] (σ x).obj (L (Z K)) :=
  ((σ x).map (res (hZ h))).hom

/-- The comparison from the direct sum of stalks. -/
abbrev θσ : (⨁ k, (σ x).obj (L (Z k))) →ₗ[ℝ] (σ x).obj (∐ fun k => L (Z k)) :=
  DirectSum.toModule ℝ ℕ _ (fun k => ((σ x).map (Limits.Sigma.ι (fun k => L (Z k)) k)).hom)

theorem θσ_bijective : Function.Bijective (θσ (Z := Z) x) := by
  have : (σ x).IsLeftAdjoint := by infer_instance
  exact directSum_bijective_of_preserves (σ x) (fun k => L (Z k))

theorem θσ_of (k : ℕ) (v : (σ x).obj (L (Z k))) :
    θσ x (DirectSum.of _ k v) = (σ x).map (Limits.Sigma.ι (fun k => L (Z k)) k) v :=
  DirectSum.toModule_lof ℝ (M := fun k => ((σ x).obj (L (Z k)) : Type)) k v

theorem milnorσ_square (y : ⨁ k, (σ x).obj (L (Z k))) :
    (σ x).map (milnorMap Z hZ) (θσ x y) = θσ x (MilnorAlg.milnor (tσ hZ x) y) := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of k v =>
    rw [MilnorAlg.milnor_of, map_sub, θσ_of, θσ_of, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, milnorMap, Limits.Sigma.ι_comp_desc, Functor.map_sub,
      Functor.map_comp]
    rfl
  | add y z hy hz => simp only [map_add, hy, hz]

theorem limσ_square (y : ⨁ k, (σ x).obj (L (Z k))) :
    (σ x).map (limMap Z) (θσ x y) = DirectSum.toModule ℝ ℕ _ (pσ (Z := Z) x) y := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of k v =>
    rw [θσ_of, ← ConcreteCategory.comp_apply, ← Functor.map_comp, limMap,
      Limits.Sigma.ι_comp_desc, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof]
  | add y z hy hz => simp only [map_add, hy, hz]

theorem hpσ (k : ℕ) (v : (σ x).obj (L (Z k))) : pσ x (k + 1) (tσ hZ x k v) = pσ x k v := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, stepRes, limRes, res_comp]
  rfl

theorem hsσ₀ (j : ℕ) (v : (σ x).obj (L (Z j))) : sσ hZ x j j le_rfl v = v := by
  change ((σ x).map (res (subset_refl _))) v = v
  rw [res_id, CategoryTheory.Functor.map_id]
  rfl

theorem hsσ (j K : ℕ) (h : j ≤ K) (v : (σ x).obj (L (Z j))) :
    tσ hZ x K (sσ hZ x j K h v) = sσ hZ x j (K + 1) (h.trans K.le_succ) v := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, stepRes, res_comp]

theorem hkerσ (hZc : ∀ k, IsClosed (Z k)) (k : ℕ) (u : (σ x).obj (L (Z k)))
    (hu : pσ x k u = 0) : ∃ (K : ℕ) (h : k ≤ K), sσ hZ x k K h u = 0 := by
  by_cases hx : x ∈ ⋂ j, Z j
  · refine ⟨k, le_rfl, ?_⟩
    have : u = 0 := (σ_res_bijective (Set.iInter_subset Z k) hx).1 (by rw [map_zero]; exact hu)
    rw [this, map_zero]
  · obtain ⟨K₀, hK₀⟩ : ∃ K₀, x ∉ Z K₀ := by
      by_contra hcon
      push Not at hcon
      exact hx (Set.mem_iInter.2 hcon)
    refine ⟨max k K₀, le_max_left _ _, ?_⟩
    exact stalk_L_eq_zero (hZc _) (fun hm => hK₀ (hZ (le_max_right k K₀) hm)) _

theorem hsurjσ (hZc : ∀ k, IsClosed (Z k)) (w : (σ x).obj (L (⋂ j, Z j))) :
    ∃ (k : ℕ) (u : (σ x).obj (L (Z k))), pσ x k u = w := by
  by_cases hx : x ∈ ⋂ j, Z j
  · obtain ⟨u, hu⟩ := (σ_res_bijective (Set.iInter_subset Z 0) hx).2 w
    exact ⟨0, u, hu⟩
  · refine ⟨0, 0, ?_⟩
    rw [map_zero, stalk_L_eq_zero (isClosed_iInter hZc) hx w]

/-- The Milnor sequence of a decreasing sequence of closed sets is short exact. -/
theorem milnor_shortExact (hZc : ∀ k, IsClosed (Z k)) : (milnorSC Z hZ).ShortExact := by
  have hmono : Mono (milnorSC Z hZ).f := by
    apply moduleSheaf_mono_of_stalk_mono
    intro x
    rw [ModuleCat.mono_iff_injective]
    intro y₁ y₂ hy
    obtain ⟨z₁, rfl⟩ := (θσ_bijective (Z := Z) x).2 y₁
    obtain ⟨z₂, rfl⟩ := (θσ_bijective (Z := Z) x).2 y₂
    have hy' : (σ x).map (milnorMap Z hZ) (θσ x z₁) = (σ x).map (milnorMap Z hZ) (θσ x z₂) := hy
    rw [milnorσ_square, milnorσ_square] at hy'
    rw [MilnorAlg.milnor_injective _ ((θσ_bijective x).1 hy')]
  have hepi : Epi (milnorSC Z hZ).g := by
    rw [moduleSheaf_epi_iff_surjective_stalks]
    intro x w
    obtain ⟨k, u, rfl⟩ := hsurjσ x hZc w
    refine ⟨θσ x (DirectSum.of _ k u), ?_⟩
    change (σ x).map (limMap Z) (θσ x (DirectSum.of _ k u)) = _
    rw [limσ_square, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof]
  have hexact : (milnorSC Z hZ).Exact := by
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    obtain ⟨y', rfl⟩ := (θσ_bijective (Z := Z) x).2 y
    have hy' : (σ x).map (limMap Z) (θσ x y') = 0 := hy
    rw [limσ_square] at hy'
    obtain ⟨z, hz⟩ := MilnorAlg.exact_middle (tσ hZ x) (pσ x) (sσ hZ x) (hpσ hZ x) (hsσ₀ hZ x)
      (hsσ hZ x) (hkerσ hZ x hZc) y' hy'
    refine ⟨θσ x z, ?_⟩
    change (σ x).map (milnorMap Z hZ) (θσ x z) = _
    rw [milnorσ_square, hz]
  exact ⟨hexact⟩

end Milnor

local instance dimDerivedChoice₉ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance derivedPushShift₉ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]; infer_instance

local instance derivedPushTriangulated₉ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by
  dsimp [derivedPush]; infer_instance

theorem Hδ_comp {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact) (q q' : ℤ) (h : q + 1 = q')
    (x : (H q X).obj S.X₃) : (H q' X).map S.f (Hδ hS q q' h x) = 0 := by
  have hz := (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).homologySequenceδ_comp _
    (rΓTriangle_distinguished hS) q q' h
  exact ptStalk_comp_zero _ _ hz x

section Continuity

variable {Z : ℕ → Set X} (hZ : Antitone Z) (q : ℤ)

abbrev tH (k : ℕ) : (H q X).obj (L (Z k)) →ₗ[ℝ] (H q X).obj (L (Z (k + 1))) :=
  ((H q X).map (stepRes Z hZ k)).hom

abbrev pH (k : ℕ) : (H q X).obj (L (Z k)) →ₗ[ℝ] (H q X).obj (L (⋂ j, Z j)) :=
  ((H q X).map (limRes Z k)).hom

abbrev sH (j K : ℕ) (h : j ≤ K) : (H q X).obj (L (Z j)) →ₗ[ℝ] (H q X).obj (L (Z K)) :=
  ((H q X).map (res (hZ h))).hom

theorem milnorH_square (y : ⨁ k, (H q X).obj (L (Z k))) :
    (H q X).map (milnorMap Z hZ) (copMap q (fun k => L (Z k)) y) =
      copMap q (fun k => L (Z k)) (MilnorAlg.milnor (tH hZ q) y) := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of k v =>
    rw [MilnorAlg.milnor_of, map_sub, copMap_of, copMap_of, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, milnorMap, Limits.Sigma.ι_comp_desc, Functor.map_sub,
      Functor.map_comp]
    rfl
  | add y z hy hz => simp only [map_add, hy, hz]

theorem limH_square (y : ⨁ k, (H q X).obj (L (Z k))) :
    (H q X).map (limMap Z) (copMap q (fun k => L (Z k)) y) =
      DirectSum.toModule ℝ ℕ _ (pH (Z := Z) q) y := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of k v =>
    rw [copMap_of, ← ConcreteCategory.comp_apply, ← Functor.map_comp, limMap,
      Limits.Sigma.ι_comp_desc, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof]
  | add y z hy hz => simp only [map_add, hy, hz]

theorem hpH (k : ℕ) (v : (H q X).obj (L (Z k))) : pH q (k + 1) (tH hZ q k v) = pH q k v := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, stepRes, limRes, res_comp]
  rfl

theorem hsH₀ (j : ℕ) (v : (H q X).obj (L (Z j))) : sH hZ q j j le_rfl v = v := by
  change ((H q X).map (res (subset_refl _))) v = v
  rw [res_id, CategoryTheory.Functor.map_id]
  rfl

theorem hsH (j K : ℕ) (h : j ≤ K) (v : (H q X).obj (L (Z j))) :
    tH hZ q K (sH hZ q j K h v) = sH hZ q j (K + 1) (h.trans K.le_succ) v := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, stepRes, res_comp]

variable [CompactSpace X] [T2Space X]

include hZ in
/-- Continuity, surjective half: every class on the intersection comes from a stage. -/
theorem continuity_surj (hZc : ∀ k, IsClosed (Z k)) (w : (H q X).obj (L (⋂ j, Z j))) :
    ∃ (k : ℕ) (u : (H q X).obj (L (Z k))), (H q X).map (limRes Z k) u = w := by
  have hS := milnor_shortExact hZ hZc
  have hδ : Hδ hS q (q + 1) rfl w = 0 := by
    obtain ⟨a, ha⟩ := (copMap_bijective (q + 1) (fun k => L (Z k))).2 (Hδ hS q (q + 1) rfl w)
    have h1 := Hδ_comp hS q (q + 1) rfl w
    rw [← ha] at h1
    change (H (q + 1) X).map (milnorMap Z hZ) (copMap (q + 1) (fun k => L (Z k)) a) = 0 at h1
    rw [milnorH_square, ← map_zero (copMap (q + 1) (fun k => L (Z k)))] at h1
    have h2 := (copMap_bijective (q + 1) (fun k => L (Z k))).1 h1
    rw [← map_zero (MilnorAlg.milnor (tH hZ (q + 1)))] at h2
    have h3 := MilnorAlg.milnor_injective _ h2
    rw [← ha, h3, map_zero]
    rfl
  obtain ⟨y, hy⟩ := H_exact₃ hS q (q + 1) rfl w hδ
  obtain ⟨y', rfl⟩ := (copMap_bijective q (fun k => L (Z k))).2 y
  change (H q X).map (limMap Z) (copMap q (fun k => L (Z k)) y') = w at hy
  rw [limH_square] at hy
  obtain ⟨K, u, hKu⟩ := MilnorAlg.sum_eq_top (tH hZ q) (pH q) (sH hZ q) (hpH hZ q) (hsH₀ hZ q)
    (hsH hZ q) y'
  exact ⟨K, u, by rw [← hy, hKu]⟩

/-- Continuity, injective half: a class dying on the intersection dies at a stage. -/
theorem continuity_inj (hZc : ∀ k, IsClosed (Z k)) (v : (H q X).obj (L (Z 0)))
    (hv : (H q X).map (limRes Z 0) v = 0) :
    ∃ K, (H q X).map (res (hZ (Nat.zero_le K))) v = 0 := by
  have hS := milnor_shortExact hZ hZc
  have h1 : (H q X).map (limMap Z) (copMap q (fun k => L (Z k)) (DirectSum.of _ 0 v)) = 0 := by
    rw [limH_square, ← DirectSum.lof_eq_of ℝ, DirectSum.toModule_lof]
    exact hv
  obtain ⟨y, hy⟩ := H_exact₂ hS q _ h1
  obtain ⟨y', rfl⟩ := (copMap_bijective q (fun k => L (Z k))).2 y
  change (H q X).map (milnorMap Z hZ) (copMap q (fun k => L (Z k)) y') = _ at hy
  rw [milnorH_square] at hy
  have h2 := (copMap_bijective q (fun k => L (Z k))).1 hy
  exact MilnorAlg.of_zero_mem_range (tH hZ q) (sH hZ q) (hsH₀ hZ q) (hsH hZ q) v ⟨y', h2⟩

end Continuity

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
