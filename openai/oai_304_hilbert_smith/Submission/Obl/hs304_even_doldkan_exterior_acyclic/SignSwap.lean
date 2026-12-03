import Submission.Obl.hs304_even_doldkan_exterior_acyclic.Suspension

set_option linter.unusedVariables false

/-!
# The swap acts by `-1` on the double suspension

Let `I = coskQ`, `J = Jsusp`, `ℓ ∈ I` the constant vector `1`, and `D = coskOf (ℚ × ℚ)`.
There is an exact sequence of simplicial rational vector spaces
`0 ⟶ 𝟙_ ⟶ D ⟶ I ⊗ I ⟶ J ⊗ J ⟶ 0`, `c ↦ (c, -c)`, `(x, y) ↦ ℓ ⊗ x + y ⊗ ℓ`,
compatible with the involutions `-1`, swap of coordinates, and the braidings.
The middle terms are contractible, so after tensoring with any `Y` the two connecting
isomorphisms show that `Y ◁ β_{J,J}` acts on homology by `-1`.  As a consequence the
braiding of `T a = J^{⊗ a}` with itself acts on homology by `(-1)^a`.
-/

namespace Submission.Obl.hs304_even_doldkan_exterior_acyclic

open CategoryTheory MonoidalCategory Limits Opposite ZeroObject

/-- The doubled cone `[n] ↦ (ℚ × ℚ)^{[n]}`. -/
noncomputable abbrev coskD : SMod := coskOf (ℚ × ℚ)

/-- The vector `ℓ = (1, …, 1)`. -/
def ellVec (k : ℕ) : Fin (k + 1) → ℚ := fun _ => 1

/-- First coordinates. -/
noncomputable def fstLin (k : ℕ) : (Fin (k + 1) → ℚ × ℚ) →ₗ[ℚ] (Fin (k + 1) → ℚ) :=
  LinearMap.compLeft (LinearMap.fst ℚ ℚ ℚ) (Fin (k + 1))

/-- Second coordinates. -/
noncomputable def sndLin (k : ℕ) : (Fin (k + 1) → ℚ × ℚ) →ₗ[ℚ] (Fin (k + 1) → ℚ) :=
  LinearMap.compLeft (LinearMap.snd ℚ ℚ ℚ) (Fin (k + 1))

@[simp] lemma fstLin_apply (k : ℕ) (f : Fin (k + 1) → ℚ × ℚ) (i : Fin (k + 1)) :
    fstLin k f i = (f i).1 := rfl
@[simp] lemma sndLin_apply (k : ℕ) (f : Fin (k + 1) → ℚ × ℚ) (i : Fin (k + 1)) :
    sndLin k f i = (f i).2 := rfl

/-- `(x, y) ↦ ℓ ⊗ x + y ⊗ ℓ`. -/
noncomputable def uLin (k : ℕ) :
    (Fin (k + 1) → ℚ × ℚ) →ₗ[ℚ] TensorProduct ℚ (Fin (k + 1) → ℚ) (Fin (k + 1) → ℚ) :=
  TensorProduct.mk ℚ _ _ (ellVec k) ∘ₗ fstLin k +
    (TensorProduct.mk ℚ _ _).flip (ellVec k) ∘ₗ sndLin k

lemma uLin_apply (k : ℕ) (f : Fin (k + 1) → ℚ × ℚ) :
    uLin k f = ellVec k ⊗ₜ fstLin k f + sndLin k f ⊗ₜ ellVec k := rfl

/-- `c ↦ (c, -c)` (constant). -/
noncomputable def vLin (k : ℕ) : ℚ →ₗ[ℚ] (Fin (k + 1) → ℚ × ℚ) :=
  LinearMap.pi (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).prod (-LinearMap.id))

@[simp] lemma vLin_apply (k : ℕ) (c : ℚ) (i : Fin (k + 1)) : vLin k c i = (c, -c) := rfl

/-- Swap of the two coordinates. -/
noncomputable def swapLin (k : ℕ) : (Fin (k + 1) → ℚ × ℚ) →ₗ[ℚ] (Fin (k + 1) → ℚ × ℚ) :=
  LinearMap.compLeft (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap (Fin (k + 1))

@[simp] lemma swapLin_apply (k : ℕ) (f : Fin (k + 1) → ℚ × ℚ) (i : Fin (k + 1)) :
    swapLin k f i = ((f i).2, (f i).1) := rfl

/-- `vD : 𝟙_ ⟶ coskD`. -/
noncomputable def vD : 𝟙_ SMod ⟶ coskD where
  app n := ModuleCat.ofHom (vLin n.unop.len)
  naturality n m θ := rfl

/-- `swapD : coskD ⟶ coskD`. -/
noncomputable def swapD : coskD ⟶ coskD where
  app n := ModuleCat.ofHom (swapLin n.unop.len)
  naturality n m θ := rfl

/-- `uD : coskD ⟶ coskQ ⊗ coskQ`. -/
noncomputable def uD : coskD ⟶ coskQ ⊗ coskQ where
  app n := ModuleCat.ofHom (uLin n.unop.len)
  naturality n m θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    change uLin _ (fun i => f (θ.unop.toOrderHom i)) =
      TensorProduct.map (LinearMap.funLeft ℚ ℚ θ.unop.toOrderHom)
        (LinearMap.funLeft ℚ ℚ θ.unop.toOrderHom) (uLin _ f)
    simp only [uLin_apply, map_add, TensorProduct.map_tmul]
    rfl

/-- `wD = πJ ⊗ πJ`. -/
noncomputable def wD : coskQ ⊗ coskQ ⟶ Jsusp ⊗ Jsusp := πJ ⊗ₘ πJ

/-! ### Pointwise exactness -/

lemma sesJ_exact_app (n : SimplexCategoryᵒᵖ) :
    Function.Exact (ιcosk.app n).hom (πJ.app n).hom := by
  have h := sesJ_shortExact.map_of_exact ((evaluation _ _).obj n)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact

lemma πJ_surjective_app (n : SimplexCategoryᵒᵖ) : Function.Surjective (πJ.app n).hom := by
  have h := sesJ_shortExact.map_of_exact ((evaluation _ _).obj n)
  exact h.moduleCat_surjective_g

lemma ιcosk_app_one (k : ℕ) : constLin k 1 = ellVec k := rfl

lemma vLin_injective (k : ℕ) : Function.Injective (vLin k) := by
  intro a b h
  have := congrArg (fun f => (f 0).1) h
  simpa using this

lemma uLin_vLin (k : ℕ) (c : ℚ) : uLin k (vLin k c) = 0 := by
  have h1 : fstLin k (vLin k c) = c • ellVec k := by
    funext i; simp [ellVec]
  have h2 : sndLin k (vLin k c) = (-c) • ellVec k := by
    funext i; simp [ellVec]
  rw [uLin_apply, h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul', neg_smul,
    TensorProduct.neg_tmul, add_neg_cancel]

lemma exact_vLin_uLin (k : ℕ) : Function.Exact (vLin k) (uLin k) := by
  intro f
  constructor
  · intro h
    -- contract the first and the second tensor factor with the coordinate `0`
    have h1 : ∀ i, (f i).1 + (f 0).2 = 0 := by
      intro i
      have := congrArg (fun t => TensorProduct.lid ℚ (Fin (k + 1) → ℚ)
        (TensorProduct.map (LinearMap.proj 0) LinearMap.id t) i) h
      simpa [uLin_apply, ellVec] using this
    have h2 : ∀ i, (f 0).1 + (f i).2 = 0 := by
      intro i
      have := congrArg (fun t => TensorProduct.rid ℚ (Fin (k + 1) → ℚ)
        (TensorProduct.map LinearMap.id (LinearMap.proj 0) t) i) h
      simpa [uLin_apply, ellVec] using this
    refine ⟨(f 0).1, ?_⟩
    funext i
    have a1 := h1 i
    have a2 := h2 i
    have a3 := h2 0
    ext
    · simp only [vLin_apply]; linarith
    · simp only [vLin_apply]; linarith
  · rintro ⟨c, rfl⟩
    exact uLin_vLin k c

lemma ellVec_smul (k : ℕ) (c : ℚ) : c • ellVec k = fun _ => c := by
  funext i; simp [ellVec]

lemma sesJ_exact_app' (n : SimplexCategoryᵒᵖ) :
    Function.Exact (ιcosk.app n).hom (πJ.app n).hom := by
  have h := sesJ_shortExact.map_of_exact ((evaluation _ _).obj n)
  exact LinearMap.exact_iff.2 h.exact.moduleCat_range_eq_ker.symm

/-- The kernel of `π ⊗ π` is the image of `u`, for any cokernel `π` of the constants. -/
lemma ker_map_eq_range_uLin (k : ℕ) {Jk : Type} [AddCommGroup Jk] [Module ℚ Jk]
    (π : (Fin (k + 1) → ℚ) →ₗ[ℚ] Jk) (hexact : Function.Exact (constLin k) π)
    (hsurj : Function.Surjective π) :
    LinearMap.ker (TensorProduct.map π π) = LinearMap.range (uLin k) := by
  rw [TensorProduct.map_ker hexact hsurj hexact hsurj]
  apply le_antisymm
  · rw [sup_le_iff]
    constructor
    · rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul y c =>
        refine ⟨fun i => (0, c * y i), ?_⟩
        change ellVec _ ⊗ₜ (fun i => (0 : ℚ)) + (fun i => c * y i) ⊗ₜ ellVec _ = y ⊗ₜ constLin _ c
        have e1 : (fun i => (0 : ℚ)) = (0 : Fin (k + 1) → ℚ) := rfl
        have e2 : (fun i => c * y i) = c • y := rfl
        rw [e1, e2, TensorProduct.tmul_zero, zero_add, TensorProduct.smul_tmul, ellVec_smul]
        rfl
      | add a b ha hb => simpa using add_mem ha hb
    · rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c x =>
        refine ⟨fun i => (c * x i, 0), ?_⟩
        change ellVec _ ⊗ₜ (fun i => c * x i) + (fun i => (0 : ℚ)) ⊗ₜ ellVec _ =
          constLin _ c ⊗ₜ x
        have e1 : (fun i => (0 : ℚ)) = (0 : Fin (k + 1) → ℚ) := rfl
        have e2 : (fun i => c * x i) = c • x := rfl
        rw [e1, e2, TensorProduct.zero_tmul, add_zero, ← TensorProduct.smul_tmul, ellVec_smul]
        rfl
      | add a b ha hb => simpa using add_mem ha hb
  · rintro _ ⟨f, rfl⟩
    rw [uLin_apply]
    apply add_mem
    · exact Submodule.mem_sup_right ⟨(1 : ℚ) ⊗ₜ fstLin _ f, rfl⟩
    · exact Submodule.mem_sup_left ⟨sndLin _ f ⊗ₜ (1 : ℚ), rfl⟩

lemma ker_wD_eq_range_uD (n : SimplexCategoryᵒᵖ) :
    LinearMap.ker (wD.app n).hom = LinearMap.range (uD.app n).hom :=
  ker_map_eq_range_uLin n.unop.len (πJ.app n).hom (sesJ_exact_app' n) (πJ_surjective_app n)

lemma range_vD_eq_ker_uD (n : SimplexCategoryᵒᵖ) :
    LinearMap.range (vD.app n).hom = LinearMap.ker (uD.app n).hom :=
  (LinearMap.exact_iff.1 (exact_vLin_uLin n.unop.len)).symm

lemma wD_app_surjective (n : SimplexCategoryᵒᵖ) : Function.Surjective (wD.app n).hom :=
  TensorProduct.map_surjective (πJ_surjective_app n) (πJ_surjective_app n)

/-! ### The exact sequence in `SMod` -/

/-- A short complex in a functor category is exact if it is so pointwise. -/
lemma exact_of_evaluation {J A : Type*} [Category J] [Category A] [Abelian A]
    (S : ShortComplex (J ⥤ A))
    (h : ∀ j, (S.map ((evaluation J A).obj j)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro j
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h j)).of_iso
    (S.mapHomologyIso ((evaluation J A).obj j)).symm

lemma vD_uD : vD ≫ uD = 0 := by
  apply NatTrans.ext; funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  exact uLin_vLin _ c

lemma uD_wD : uD ≫ wD = 0 := by
  apply NatTrans.ext; funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  change (wD.app n).hom ((uD.app n).hom f) = 0
  have : (uD.app n).hom f ∈ LinearMap.ker (wD.app n).hom := by
    rw [ker_wD_eq_range_uD]; exact ⟨f, rfl⟩
  exact this

scoped instance : Mono vD := by
  have : ∀ n, Mono (vD.app n) := fun n => by
    rw [ModuleCat.mono_iff_injective]; exact vLin_injective _
  exact NatTrans.mono_of_mono_app _

scoped instance : Epi wD := by
  have : ∀ n, Epi (wD.app n) := fun n => by
    rw [ModuleCat.epi_iff_surjective]; exact wD_app_surjective n
  exact NatTrans.epi_of_epi_app _

lemma exact_vD_uD : (ShortComplex.mk vD uD vD_uD).Exact :=
  exact_of_evaluation _ fun n =>
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 (range_vD_eq_ker_uD n)

lemma exact_uD_wD : (ShortComplex.mk uD wD uD_wD).Exact :=
  exact_of_evaluation _ fun n =>
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 (ker_wD_eq_range_uD n).symm

/-- The kernel `K` of `wD`. -/
noncomputable abbrev KD : SMod := kernel wD
/-- Its inclusion. -/
noncomputable abbrev kD : KD ⟶ coskQ ⊗ coskQ := kernel.ι wD
/-- The corestriction of `uD` to `K`. -/
noncomputable abbrev pD : coskD ⟶ KD := kernel.lift wD uD uD_wD

lemma vD_pD : vD ≫ pD = 0 := by
  rw [← cancel_mono kD]
  simp [vD_uD]

/-- `0 ⟶ 𝟙_ ⟶ D ⟶ K ⟶ 0`. -/
noncomputable abbrev ses1 : ShortComplex SMod := ShortComplex.mk vD pD vD_pD

/-- `0 ⟶ K ⟶ I ⊗ I ⟶ J ⊗ J ⟶ 0`. -/
noncomputable abbrev ses2 : ShortComplex SMod := ShortComplex.mk kD wD (kernel.condition wD)

lemma ses1_shortExact : ses1.ShortExact := by
  have hepi : Epi pD := exact_uD_wD.epi_kernelLift
  refine ShortComplex.ShortExact.mk' ?_ inferInstance hepi
  let φ : ses1 ⟶ ShortComplex.mk vD uD vD_uD :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kD }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 exact_vD_uD

lemma ses2_shortExact : ses2.ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
    inferInstance inferInstance

/-! ### The involutions -/

lemma comm_uLin (k : ℕ) (f : Fin (k + 1) → ℚ × ℚ) :
    TensorProduct.comm ℚ _ _ (uLin k f) = uLin k (swapLin k f) := by
  rw [uLin_apply, uLin_apply, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
    add_comm (fstLin k f ⊗ₜ[ℚ] ellVec k)]
  rfl

lemma swapD_uD : swapD ≫ uD = uD ≫ (β_ coskQ coskQ).hom := by
  apply NatTrans.ext; funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  exact (comm_uLin _ f).symm

lemma neg_vD : (-𝟙 (𝟙_ SMod)) ≫ vD = vD ≫ swapD := by
  apply NatTrans.ext; funext n
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  funext i
  change vLin _ (-c) i = swapLin _ (vLin _ c) i
  simp

lemma braiding_wD : (β_ coskQ coskQ).hom ≫ wD = wD ≫ (β_ Jsusp Jsusp).hom :=
  (BraidedCategory.braiding_naturality πJ πJ).symm

/-- The involution of `K` induced by the braiding of `coskQ ⊗ coskQ`. -/
noncomputable def θK : KD ⟶ KD :=
  kernel.lift wD (kD ≫ (β_ coskQ coskQ).hom) (by
    rw [Category.assoc, braiding_wD, ← Category.assoc, kernel.condition, zero_comp])

@[reassoc (attr := simp)] lemma θK_kD : θK ≫ kD = kD ≫ (β_ coskQ coskQ).hom :=
  kernel.lift_ι _ _ _

lemma swapD_pD : swapD ≫ pD = pD ≫ θK := by
  rw [← cancel_mono kD]
  simp [swapD_uD]

/-- The involution of `ses1`. -/
noncomputable def Φ1 : ses1 ⟶ ses1 where
  τ₁ := -𝟙 _
  τ₂ := swapD
  τ₃ := θK
  comm₁₂ := neg_vD
  comm₂₃ := swapD_pD

/-- The involution of `ses2`. -/
noncomputable def Φ2 : ses2 ⟶ ses2 where
  τ₁ := θK
  τ₂ := (β_ coskQ coskQ).hom
  τ₃ := (β_ Jsusp Jsusp).hom
  comm₁₂ := θK_kD
  comm₂₃ := braiding_wD

/-! ### Tensoring with `Y` -/

/-- `Y ⊗ ses1`. -/
noncomputable abbrev sesY1 (Y : SMod) : ShortComplex SMod :=
  ShortComplex.mk (Y ◁ vD) (Y ◁ pD)
    (by rw [← whiskerLeft_comp, vD_pD, MonoidalPreadditive.whiskerLeft_zero])

/-- `Y ⊗ ses2`. -/
noncomputable abbrev sesY2 (Y : SMod) : ShortComplex SMod :=
  ShortComplex.mk (Y ◁ kD) (Y ◁ wD)
    (by rw [← whiskerLeft_comp, kernel.condition, MonoidalPreadditive.whiskerLeft_zero])

lemma sesY1_shortExact (Y : SMod) : (sesY1 Y).ShortExact :=
  shortExact_tensorLeft ses1_shortExact Y

lemma sesY2_shortExact (Y : SMod) : (sesY2 Y).ShortExact :=
  shortExact_tensorLeft ses2_shortExact Y

lemma sesY1_acyclic (Y : SMod) : Acyclic (sesY1 Y).X₂ :=
  acyclic_tensorLeft_of_homotopy Y (coskContraction (ℚ × ℚ))

/-- The contraction of `coskQ ⊗ coskQ`. -/
noncomputable def coskQ2Contraction :
    SimplicialObject.Homotopy (0 : coskQ ⊗ coskQ ⟶ coskQ ⊗ coskQ) (𝟙 _) := by
  have h := homotopyWhiskerRight coskQContraction coskQ
  rw [MonoidalPreadditive.zero_whiskerRight, id_whiskerRight] at h
  exact h

lemma sesY2_acyclic (Y : SMod) : Acyclic (sesY2 Y).X₂ :=
  acyclic_tensorLeft_of_homotopy Y coskQ2Contraction

/-- `Y ◁ Φ1`. -/
noncomputable def ΦY1 (Y : SMod) : sesY1 Y ⟶ sesY1 Y where
  τ₁ := Y ◁ (-𝟙 _)
  τ₂ := Y ◁ swapD
  τ₃ := Y ◁ θK
  comm₁₂ := by simp only [← whiskerLeft_comp]; rw [neg_vD]
  comm₂₃ := by simp only [← whiskerLeft_comp]; rw [swapD_pD]

/-- `Y ◁ Φ2`. -/
noncomputable def ΦY2 (Y : SMod) : sesY2 Y ⟶ sesY2 Y where
  τ₁ := Y ◁ θK
  τ₂ := Y ◁ (β_ coskQ coskQ).hom
  τ₃ := Y ◁ (β_ Jsusp Jsusp).hom
  comm₁₂ := by simp only [← whiskerLeft_comp]; rw [θK_kD]
  comm₂₃ := by simp only [← whiskerLeft_comp]; rw [braiding_wD]

/-! ### The swap of `Jsusp ⊗ Jsusp` acts by `-1` -/

lemma whiskerLeft_neg' (Y : SMod) {A B : SMod} (f : A ⟶ B) : Y ◁ (-f) = -(Y ◁ f) := by
  rw [eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel,
    MonoidalPreadditive.whiskerLeft_zero]

lemma Hmap_whiskerLeft_θK (Y : SMod) (q : ℕ) : Hmap (Y ◁ θK) (q + 1) = -𝟙 _ := by
  have h := connecting_naturality (ΦY1 Y) (sesY1_shortExact Y) (sesY1_shortExact Y) q
  have h1 : Hmap (ΦY1 Y).τ₁ q = -𝟙 _ := by
    change Hmap (Y ◁ (-𝟙 (𝟙_ SMod))) q = _
    rw [whiskerLeft_neg', whiskerLeft_id, Hmap_neg, Hmap_id]
  rw [h1] at h
  change _ = Hmap (Y ◁ θK) (q + 1) ≫ _ at h
  rw [← cancel_mono (connectingIso (sesY1_shortExact Y) (sesY1_acyclic Y) q).hom,
    connectingIso_hom, ← h]
  simp

/-- The braiding of `Jsusp` with itself acts on the homology of `Y ⊗ (Jsusp ⊗ Jsusp)` by `-1`. -/
lemma Hmap_whiskerLeft_braiding (Y : SMod) :
    ∀ q, Hmap (Y ◁ (β_ Jsusp Jsusp).hom) q = -𝟙 _
  | 0 => by
    have : IsZero (H (Y ⊗ (Jsusp ⊗ Jsusp)) 0) :=
      (isZero_H_tensor_Jsusp_zero (Y ⊗ Jsusp)).of_iso (Hiso (α_ Y Jsusp Jsusp).symm 0)
    exact this.eq_of_src _ _
  | 1 => by
    have : IsZero (H (Y ⊗ (Jsusp ⊗ Jsusp)) 1) :=
      ((isZero_H_tensor_Jsusp_zero Y).of_iso (suspIso (Y ⊗ Jsusp) 0)).of_iso
        (Hiso (α_ Y Jsusp Jsusp).symm 1)
    exact this.eq_of_src _ _
  | q + 2 => by
    have h := connecting_naturality (ΦY2 Y) (sesY2_shortExact Y) (sesY2_shortExact Y) (q + 1)
    have h1 : Hmap (ΦY2 Y).τ₁ (q + 1) = -𝟙 _ := Hmap_whiskerLeft_θK Y q
    rw [h1] at h
    change _ = Hmap (Y ◁ (β_ Jsusp Jsusp).hom) (q + 2) ≫ _ at h
    rw [← cancel_mono (connectingIso (sesY2_shortExact Y) (sesY2_acyclic Y) (q + 1)).hom,
      connectingIso_hom, ← h]
    simp

/-! ### Parity of the braiding of iterated suspensions -/

/-- Scalar transfer through `▷ (Jsusp ⊗ Jsusp)`. -/
lemma Hmap_whiskerRight_JJ_of_scalar {W : SMod} (e : W ⟶ W) (c : ℚ)
    (h : ∀ q, Hmap e q = c • 𝟙 _) (q : ℕ) :
    Hmap (e ▷ (Jsusp ⊗ Jsusp)) q = c • 𝟙 _ := by
  rw [whiskerRight_tensor, Hmap_comp, Hmap_comp,
    Hmap_whiskerRight_Jsusp_of_scalar _ c (Hmap_whiskerRight_Jsusp_of_scalar e c h) q]
  simp [← Hmap_comp]

/-- The braiding of `Tsusp a` with itself acts on homology by `(-1)^a`. -/
lemma Hmap_braiding_Tsusp : ∀ (a q : ℕ),
    Hmap (β_ (Tsusp a) (Tsusp a)).hom q = ((-1 : ℚ) ^ a) • 𝟙 _
  | 0, q => by
    have : (β_ (Tsusp 0) (Tsusp 0)).hom = 𝟙 _ := by
      change (β_ (𝟙_ SMod) (𝟙_ SMod)).hom = 𝟙 _
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    rw [this, Hmap_id, pow_zero, one_smul]
  | a + 1, q => by
    set X := Tsusp a
    have hswap := SymmetricCategory.tensorμ_braid_swap X Jsusp
    have h1 : Hmap ((β_ X X).hom ⊗ₘ (β_ Jsusp Jsusp).hom) q = ((-1 : ℚ) ^ (a + 1)) • 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_def, Hmap_comp,
        Hmap_whiskerRight_JJ_of_scalar _ _ (Hmap_braiding_Tsusp a) q,
        Hmap_whiskerLeft_braiding (X ⊗ X) q, pow_succ]
      simp
      rfl
    have h2 := congrArg (fun f => Hmap f q) hswap
    simp only [Hmap_comp, h1] at h2
    have hiso : IsIso (Hmap (tensorμ X X Jsusp Jsusp) q) := by
      have : IsIso (tensorμ X X Jsusp Jsusp) :=
        ⟨tensorδ X X Jsusp Jsusp, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
      exact Functor.map_isIso (altF ⋙ HomologicalComplex.homologyFunctor _ _ q) _
    change Hmap (β_ (X ⊗ Jsusp) (X ⊗ Jsusp)).hom q =
      ((-1 : ℚ) ^ (a + 1)) • 𝟙 (H ((X ⊗ Jsusp) ⊗ (X ⊗ Jsusp)) q)
    rw [← cancel_epi (Hmap (tensorμ X X Jsusp Jsusp) q), h2]
    simp

end Submission.Obl.hs304_even_doldkan_exterior_acyclic
