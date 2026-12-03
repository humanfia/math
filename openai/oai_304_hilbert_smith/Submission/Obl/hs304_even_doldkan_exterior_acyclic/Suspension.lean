import Submission.Obl.hs304_even_doldkan_exterior_acyclic.SimplicialBasic

set_option linter.unusedVariables false

/-!
# A suspension for simplicial rational vector spaces

`coskQ` is the simplicial rational vector space `[n] ↦ ℚ^{[n]}`; it is contractible
(it has an extra degeneracy, prepending a zero coordinate).  The constant functions
give a monomorphism `ι : 𝟙_ ⟶ coskQ` from the monoidal unit (the constant simplicial
object `ℚ`), and `Jsusp` is its cokernel.  Tensoring the short exact sequence
`0 ⟶ 𝟙_ ⟶ coskQ ⟶ Jsusp ⟶ 0` with any `X` gives the suspension isomorphism
`H (X ⊗ Jsusp) (q + 1) ≅ H X q`, natural in `X`, and `H (X ⊗ Jsusp) 0 = 0`.
-/

namespace Submission.Obl.hs304_even_doldkan_exterior_acyclic

open CategoryTheory MonoidalCategory Limits Opposite ZeroObject

/-- The simplicial rational vector space `[n] ↦ V^{[n]}` (the `0`-coskeleton of `V`). -/
noncomputable def coskOf (V : Type) [AddCommGroup V] [Module ℚ V] : SMod where
  obj n := ModuleCat.of ℚ (Fin (n.unop.len + 1) → V)
  map {n m} θ := ModuleCat.ofHom (LinearMap.funLeft ℚ V θ.unop.toOrderHom)
  map_id n := rfl
  map_comp θ θ' := rfl

/-- The simplicial rational vector space `[n] ↦ ℚ^{[n]}`. -/
noncomputable abbrev coskQ : SMod := coskOf ℚ

lemma coskQ_map_apply {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (f : Fin (n.unop.len + 1) → ℚ)
    (i : Fin (m.unop.len + 1)) :
    (coskQ.map θ).hom f i = f (θ.unop.toOrderHom i) := rfl

/-- The constant functions. -/
noncomputable def constLin (k : ℕ) : ℚ →ₗ[ℚ] (Fin (k + 1) → ℚ) :=
  LinearMap.pi (fun _ => LinearMap.id)

@[simp] lemma constLin_apply (k : ℕ) (c : ℚ) (i : Fin (k + 1)) : constLin k c i = c := rfl

/-- The inclusion of the constants `𝟙_ ⟶ coskQ`. -/
noncomputable def ιcosk : 𝟙_ SMod ⟶ coskQ where
  app n := ModuleCat.ofHom (constLin n.unop.len)
  naturality n m θ := rfl

scoped instance : Mono ιcosk := by
  have : ∀ n, Mono (ιcosk.app n) := by
    intro n
    rw [ModuleCat.mono_iff_injective]
    intro a b h
    exact congrFun h 0
  exact NatTrans.mono_of_mono_app _

/-- The suspension object: the cokernel of the constants in `coskQ`. -/
noncomputable def Jsusp : SMod := cokernel ιcosk

/-- The projection `coskQ ⟶ Jsusp`. -/
noncomputable def πJ : coskQ ⟶ Jsusp := cokernel.π ιcosk

/-- The short complex `𝟙_ ⟶ coskQ ⟶ Jsusp`. -/
noncomputable def sesJ : ShortComplex SMod := ShortComplex.mk ιcosk πJ (cokernel.condition _)

lemma sesJ_shortExact : sesJ.ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (inferInstanceAs (Mono ιcosk)) (inferInstanceAs (Epi (cokernel.π ιcosk)))

/-! ### The contraction of `coskQ` -/

/-- Prepending a zero coordinate. -/
noncomputable def prependZero (V : Type) [AddCommGroup V] [Module ℚ V] (k : ℕ) :
    (Fin (k + 1) → V) →ₗ[ℚ] (Fin (k + 2) → V) where
  toFun f := Fin.cons 0 f
  map_add' f g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

section
variable (V : Type) [AddCommGroup V] [Module ℚ V]

@[simp] lemma prependZero_zero (k : ℕ) (f : Fin (k + 1) → V) : prependZero V k f 0 = 0 := rfl
@[simp] lemma prependZero_succ (k : ℕ) (f : Fin (k + 1) → V) (j : Fin (k + 1)) :
    prependZero V k f j.succ = f j := rfl

/-- `coskOf V` augmented to the zero object. -/
noncomputable def coskAug : SimplicialObject.Augmented (ModuleCat.{0} ℚ) :=
  SimplicialObject.augment (coskOf V) 0 0 (by intros; simp)

/-- The extra degeneracy of `coskOf V`, prepending a zero coordinate. -/
noncomputable def coskExtraDegeneracy :
    SimplicialObject.Augmented.ExtraDegeneracy (coskAug V) where
  s' := 0
  s n := ModuleCat.ofHom (prependZero V n)
  s'_comp_ε := (isZero_zero _).eq_of_tgt _ _
  s₀_comp_δ₁ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun i => ?_)
    change prependZero V 0 f ((SimplexCategory.δ (1 : Fin 2)).toOrderHom i) = 0
    fin_cases i
    rfl
  s_comp_δ₀ n := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun i => ?_)
    change prependZero V n f ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i) = f i
    simp [SimplexCategory.δ] <;> rfl
  s_comp_δ n i := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun j => ?_)
    change prependZero V (n + 1) f ((SimplexCategory.δ i.succ).toOrderHom j) =
      prependZero V n (fun k => f ((SimplexCategory.δ i).toOrderHom k)) j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [SimplexCategory.δ] <;> rfl
    · simp [SimplexCategory.δ, Fin.succ_succAbove_succ] <;> rfl
  s_comp_σ n i := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun j => ?_)
    change prependZero V n f ((SimplexCategory.σ i.succ).toOrderHom j) =
      prependZero V (n + 1) (fun k => f ((SimplexCategory.σ i).toOrderHom k)) j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [SimplexCategory.σ] <;> rfl
    · simp [SimplexCategory.σ, Fin.succ_predAbove_succ] <;> rfl

/-- `coskOf V` is contractible. -/
noncomputable def coskContraction :
    SimplicialObject.Homotopy (0 : coskOf V ⟶ coskOf V) (𝟙 (coskOf V)) := by
  have h := (coskExtraDegeneracy V).homotopy
  have hZ : IsZero ((SimplicialObject.const (ModuleCat.{0} ℚ)).obj (coskAug V).right) := by
    rw [Functor.isZero_iff]
    intro n
    exact isZero_zero _
  have h0 : (coskAug V).hom ≫ (coskExtraDegeneracy V).section_ = 0 := by
    rw [hZ.eq_of_tgt (coskAug V).hom 0, zero_comp]
  rw [h0] at h
  exact h

end

/-- `coskQ` is contractible. -/
noncomputable def coskQContraction : SimplicialObject.Homotopy (0 : coskQ ⟶ coskQ) (𝟙 coskQ) :=
  coskContraction ℚ

lemma acyclic_tensor_coskQ (X : SMod) : Acyclic (X ⊗ coskQ) :=
  acyclic_tensorLeft_of_homotopy X coskQContraction

/-! ### The suspension isomorphism -/

/-- The short exact sequence `X ⊗ 𝟙_ ⟶ X ⊗ coskQ ⟶ X ⊗ Jsusp`. -/
noncomputable abbrev sesSusp (X : SMod) : ShortComplex SMod :=
  ShortComplex.mk (X ◁ ιcosk) (X ◁ πJ) (by rw [← whiskerLeft_comp, show ιcosk ≫ πJ = 0 from cokernel.condition _, MonoidalPreadditive.whiskerLeft_zero])

lemma sesSusp_shortExact (X : SMod) : (sesSusp X).ShortExact :=
  shortExact_tensorLeft sesJ_shortExact X

lemma sesSusp_acyclic (X : SMod) : Acyclic (sesSusp X).X₂ := acyclic_tensor_coskQ X

/-- The suspension isomorphism `H (X ⊗ Jsusp) (q + 1) ≅ H X q`. -/
noncomputable def suspIso (X : SMod) (q : ℕ) : H (X ⊗ Jsusp) (q + 1) ≅ H X q :=
  connectingIso (sesSusp_shortExact X) (sesSusp_acyclic X) q ≪≫ Hiso (ρ_ X) q

/-- The morphism of short exact sequences induced by `e : X ⟶ Y`. -/
noncomputable def sesSuspMap {X Y : SMod} (e : X ⟶ Y) : sesSusp X ⟶ sesSusp Y where
  τ₁ := e ▷ _
  τ₂ := e ▷ _
  τ₃ := e ▷ _
  comm₁₂ := (whisker_exchange _ _).symm
  comm₂₃ := (whisker_exchange _ _).symm

lemma suspIso_hom (X : SMod) (q : ℕ) :
    (suspIso X q).hom = connecting (sesSusp_shortExact X) q ≫ Hmap (ρ_ X).hom q := rfl

lemma suspIso_naturality {X Y : SMod} (e : X ⟶ Y) (q : ℕ) :
    (suspIso X q).hom ≫ Hmap e q = Hmap (e ▷ Jsusp) (q + 1) ≫ (suspIso Y q).hom := by
  have h1 := connecting_naturality (sesSuspMap e) (sesSusp_shortExact X) (sesSusp_shortExact Y) q
  have h2 : (ρ_ X).hom ≫ e = (e ▷ 𝟙_ SMod) ≫ (ρ_ Y).hom := (rightUnitor_naturality e).symm
  rw [suspIso_hom, suspIso_hom, Category.assoc, ← Hmap_comp, h2, Hmap_comp]
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-! ### Vanishing in degree zero -/

lemma epi_ιcosk_zero : Epi (ιcosk.app (op (SimplexCategory.mk 0))) := by
  rw [ModuleCat.epi_iff_surjective]
  intro f
  refine ⟨f 0, ?_⟩
  funext i
  fin_cases i
  rfl

lemma isZero_Jsusp_zero : IsZero (Jsusp.obj (op (SimplexCategory.mk 0))) := by
  have := epi_ιcosk_zero
  exact (isZero_cokernel_of_epi (ιcosk.app (op (SimplexCategory.mk 0)))).of_iso
    (PreservesCokernel.iso ((evaluation _ _).obj (op (SimplexCategory.mk 0))) ιcosk)

lemma isZero_H_tensor_Jsusp_zero (X : SMod) : IsZero (H (X ⊗ Jsusp) 0) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  change IsZero (X.obj (op (SimplexCategory.mk 0)) ⊗ Jsusp.obj (op (SimplexCategory.mk 0)))
  exact (tensorLeft (X.obj (op (SimplexCategory.mk 0)))).map_isZero isZero_Jsusp_zero

/-! ### Iterated suspensions -/

/-- The iterated suspension `T a = 𝟙_ ⊗ Jsusp ⊗ ⋯ ⊗ Jsusp` (`a` factors `Jsusp`). -/
noncomputable def Tsusp : ℕ → SMod
  | 0 => 𝟙_ SMod
  | a + 1 => Tsusp a ⊗ Jsusp

@[simp] lemma Tsusp_zero : Tsusp 0 = 𝟙_ SMod := rfl
@[simp] lemma Tsusp_succ (a : ℕ) : Tsusp (a + 1) = Tsusp a ⊗ Jsusp := rfl

/-- The shift isomorphism `H (X ⊗ T a) (q + a) ≅ H X q`. -/
noncomputable def shiftIso (X : SMod) : (a q : ℕ) → (H (X ⊗ Tsusp a) (q + a) ≅ H X q)
  | 0, q => Hiso (ρ_ X) q
  | a + 1, q => Hiso (α_ X (Tsusp a) Jsusp).symm (q + a + 1) ≪≫
      suspIso (X ⊗ Tsusp a) (q + a) ≪≫ shiftIso X a q

lemma isZero_H_tensor_Tsusp_of_lt (X : SMod) : (a q : ℕ) → q < a → IsZero (H (X ⊗ Tsusp a) q)
  | 0, q, h => absurd h (Nat.not_lt_zero _)
  | a + 1, 0, _ => (isZero_H_tensor_Jsusp_zero (X ⊗ Tsusp a)).of_iso
      (Hiso (α_ X (Tsusp a) Jsusp).symm 0)
  | a + 1, q + 1, h => ((isZero_H_tensor_Tsusp_of_lt X a q (by omega)).of_iso
      (suspIso (X ⊗ Tsusp a) q)).of_iso (Hiso (α_ X (Tsusp a) Jsusp).symm (q + 1))

/-! ### Transfer of scalar endomorphisms through suspension -/

/-- If `e` acts on all homology of `W` as the scalar `c`, then so does `e ▷ Jsusp`
on the homology of `W ⊗ Jsusp`. -/
lemma Hmap_whiskerRight_Jsusp_of_scalar {W : SMod} (e : W ⟶ W) (c : ℚ)
    (h : ∀ q, Hmap e q = c • 𝟙 _) : ∀ q, Hmap (e ▷ Jsusp) q = c • 𝟙 _
  | 0 => (isZero_H_tensor_Jsusp_zero W).eq_of_src _ _
  | q + 1 => by
    have h1 := suspIso_naturality e q
    rw [h q] at h1
    rw [← cancel_mono (suspIso W q).hom, ← h1]
    simp

/-- Iterated version of `Hmap_whiskerRight_Jsusp_of_scalar`. -/
lemma Hmap_whiskerRight_Tsusp_of_scalar {W : SMod} (e : W ⟶ W) (c : ℚ)
    (h : ∀ q, Hmap e q = c • 𝟙 _) : ∀ a q, Hmap (e ▷ Tsusp a) q = c • 𝟙 _
  | 0, q => by
    have h1 : Hmap (e ▷ Tsusp 0) q = Hmap (ρ_ W).hom q ≫ Hmap e q ≫ Hmap (ρ_ W).inv q := by
      rw [← Hmap_comp, ← Hmap_comp]
      congr 1
      simp
    rw [h1, h q]
    simp [← Hmap_comp]
    rfl
  | a + 1, q => by
    have h1 : Hmap (e ▷ Tsusp (a + 1)) q = Hmap (α_ W (Tsusp a) Jsusp).inv q ≫
        Hmap ((e ▷ Tsusp a) ▷ Jsusp) q ≫ Hmap (α_ W (Tsusp a) Jsusp).hom q := by
      rw [← Hmap_comp, ← Hmap_comp]
      congr 1
      simp
    rw [h1, Hmap_whiskerRight_Jsusp_of_scalar _ c
      (Hmap_whiskerRight_Tsusp_of_scalar e c h a) q]
    simp [← Hmap_comp]
    rfl

end Submission.Obl.hs304_even_doldkan_exterior_acyclic
