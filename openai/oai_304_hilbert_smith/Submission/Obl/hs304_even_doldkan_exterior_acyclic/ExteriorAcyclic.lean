import Submission.Obl.hs304_even_doldkan_exterior_acyclic.SignSwap

set_option linter.unusedVariables false

/-!
# Exterior powers of even iterated suspensions are acyclic

For a rational vector space `M`, the comultiplication `⋀^(p+1) M → M ⊗ ⋀^p M`
(the alternatization of `u ↦ u 0 ⊗ ιMulti (tail u)`) followed by the multiplication
`M ⊗ ⋀^p M → ⋀^(p+1) M` is `(p+1)!` times the identity.  For `p = 1` this gives the
antisymmetrization `⋀² M → M ⊗ M`, which is anti-invariant under the swap.

Applied degreewise to `T a = Jsusp^{⊗ a}` with `a` even, the swap of `T a ⊗ T a` acts
trivially on homology (`Hmap_braiding_Tsusp`), so `⋀² (T a)` is acyclic, and inductively
`⋀^p (T a)` is acyclic for all `p ≥ 2` (since `T a ⊗ -` shifts homology by `a`).
-/

namespace Submission.Obl.hs304_even_doldkan_exterior_acyclic

open CategoryTheory MonoidalCategory Limits Opposite
open TensorProduct

section LinAlg

variable {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- `m ↦ (v ↦ m ⊗ ιMulti v)`. -/
noncomputable def headTailL (p : ℕ) :
    M →ₗ[ℚ] MultilinearMap ℚ (fun _ : Fin p => M) (M ⊗[ℚ] ⋀[ℚ]^p M) where
  toFun m := (TensorProduct.mk ℚ M (⋀[ℚ]^p M) m).compMultilinearMap
    (exteriorPower.ιMulti ℚ p).toMultilinearMap
  map_add' a b := by ext v; simp
  map_smul' c a := by ext v; simp [smul_tmul']

/-- `u ↦ u 0 ⊗ ιMulti (tail u)`. -/
noncomputable def headTail (p : ℕ) :
    MultilinearMap ℚ (fun _ : Fin (p + 1) => M) (M ⊗[ℚ] ⋀[ℚ]^p M) :=
  (headTailL p).uncurryLeft

/-- The comultiplication `⋀^(p+1) M → M ⊗ ⋀^p M`. -/
noncomputable def comulExt (p : ℕ) : ⋀[ℚ]^(p + 1) M →ₗ[ℚ] M ⊗[ℚ] ⋀[ℚ]^p M :=
  exteriorPower.alternatingMapLinearEquiv (MultilinearMap.alternatization (headTail p))

lemma comulExt_ιMulti (p : ℕ) (u : Fin (p + 1) → M) :
    comulExt p (exteriorPower.ιMulti ℚ (p + 1) u) =
      ∑ σ : Equiv.Perm (Fin (p + 1)), Equiv.Perm.sign σ •
        ((u (σ 0)) ⊗ₜ exteriorPower.ιMulti ℚ p (fun i => u (σ i.succ))) := by
  rw [comulExt, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    MultilinearMap.alternatization_apply]
  rfl

/-- The multiplication `M ⊗ ⋀^p M → ⋀^(p+1) M`, `m ⊗ ιMulti v ↦ ιMulti (cons m v)`. -/
noncomputable def mulExt (p : ℕ) : M ⊗[ℚ] ⋀[ℚ]^p M →ₗ[ℚ] ⋀[ℚ]^(p + 1) M :=
  TensorProduct.lift ((exteriorPower.alternatingMapLinearEquiv (R := ℚ) (n := p) (M := M)
    (N := ⋀[ℚ]^(p + 1) M)).toLinearMap ∘ₗ (exteriorPower.ιMulti ℚ (p + 1)).curryLeft)

lemma mulExt_tmul_ιMulti (p : ℕ) (m : M) (v : Fin p → M) :
    mulExt p (m ⊗ₜ exteriorPower.ιMulti ℚ p v) =
      exteriorPower.ιMulti ℚ (p + 1) (Fin.cons m v) := by
  simp [mulExt, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

lemma mulExt_comulExt (p : ℕ) :
    mulExt p ∘ₗ comulExt p =
      (Nat.factorial (p + 1) : ℚ) • (LinearMap.id : ⋀[ℚ]^(p + 1) M →ₗ[ℚ] _) := by
  apply exteriorPower.linearMap_ext
  ext u
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
    comulExt_ιMulti, map_sum, LinearMap.smul_apply, LinearMap.id_apply]
  have key : ∀ σ : Equiv.Perm (Fin (p + 1)),
      mulExt p (Equiv.Perm.sign σ • (u (σ 0) ⊗ₜ exteriorPower.ιMulti ℚ p (fun i => u (σ i.succ))))
        = exteriorPower.ιMulti ℚ (p + 1) u := by
    intro σ
    rw [Units.smul_def, map_zsmul, mulExt_tmul_ιMulti]
    have hc : (Fin.cons (u (σ 0)) (fun i => u (σ i.succ)) : Fin (p + 1) → M) = u ∘ σ := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hc, AlternatingMap.map_perm, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
  rw [Finset.sum_congr rfl (fun σ _ => key σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ]

lemma comulExt_natural (p : ℕ) (f : M →ₗ[ℚ] N) :
    comulExt p ∘ₗ exteriorPower.map (p + 1) f =
      TensorProduct.map f (exteriorPower.map p f) ∘ₗ comulExt p := by
  apply exteriorPower.linearMap_ext
  ext u
  simp [comulExt_ιMulti, exteriorPower.map_apply_ιMulti, Finset.smul_sum, map_sum]
  rfl

omit [AddCommGroup N] [Module ℚ N] in
/-- Linear maps out of `M ⊗ ⋀^p M` agree if they agree on `m ⊗ ιMulti v`. -/
lemma tensor_exterior_ext {P : Type} [AddCommGroup P] [Module ℚ P] (p : ℕ)
    {F G : M ⊗[ℚ] ⋀[ℚ]^p M →ₗ[ℚ] P}
    (h : ∀ m v, F (m ⊗ₜ exteriorPower.ιMulti ℚ p v) = G (m ⊗ₜ exteriorPower.ιMulti ℚ p v)) :
    F = G := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  exact h m v

lemma mulExt_natural (p : ℕ) (f : M →ₗ[ℚ] N) :
    mulExt p ∘ₗ TensorProduct.map f (exteriorPower.map p f) =
      exteriorPower.map (p + 1) f ∘ₗ mulExt p := by
  refine tensor_exterior_ext p (fun m v => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
    exteriorPower.map_apply_ιMulti, mulExt_tmul_ιMulti]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The antisymmetrization `⋀² M → M ⊗ M`, `x ∧ y ↦ x ⊗ y - y ⊗ x`. -/
noncomputable def antisym2 : ⋀[ℚ]^2 M →ₗ[ℚ] M ⊗[ℚ] M :=
  LinearMap.lTensor M (exteriorPower.oneEquiv ℚ M).toLinearMap ∘ₗ comulExt 1

/-- The projection `M ⊗ M → ⋀² M`. -/
noncomputable def proj2 : M ⊗[ℚ] M →ₗ[ℚ] ⋀[ℚ]^2 M :=
  mulExt 1 ∘ₗ LinearMap.lTensor M (exteriorPower.oneEquiv ℚ M).symm.toLinearMap

lemma proj2_antisym2 : proj2 ∘ₗ antisym2 = (2 : ℚ) • (LinearMap.id : ⋀[ℚ]^2 M →ₗ[ℚ] _) := by
  have h := mulExt_comulExt (M := M) 1
  have e : LinearMap.lTensor M (exteriorPower.oneEquiv ℚ M).symm.toLinearMap ∘ₗ
      LinearMap.lTensor M (exteriorPower.oneEquiv ℚ M).toLinearMap = LinearMap.id := by
    rw [← LinearMap.lTensor_comp]
    simp
  rw [proj2, antisym2, LinearMap.comp_assoc, ← LinearMap.comp_assoc (comulExt 1), e,
    LinearMap.id_comp, h]
  norm_num

lemma antisym2_ιMulti (u : Fin 2 → M) :
    antisym2 (exteriorPower.ιMulti ℚ 2 u) = u 0 ⊗ₜ u 1 - u 1 ⊗ₜ u 0 := by
  have h := comulExt_ιMulti (M := M) 1 u
  rw [antisym2, LinearMap.comp_apply]
  change LinearMap.lTensor M (exteriorPower.oneEquiv ℚ M).toLinearMap
    (comulExt 1 (exteriorPower.ιMulti ℚ (1 + 1) u)) = _
  rw [h, map_sum, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by
    decide, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Equiv.Perm.sign_swap, exteriorPower.oneEquiv_ιMulti, sub_eq_add_neg]

lemma comm_antisym2 :
    (TensorProduct.comm ℚ M M).toLinearMap ∘ₗ antisym2 = -(antisym2 : ⋀[ℚ]^2 M →ₗ[ℚ] _) := by
  apply exteriorPower.linearMap_ext
  ext u
  simp [antisym2_ιMulti]

lemma antisym2_natural (f : M →ₗ[ℚ] N) :
    antisym2 ∘ₗ exteriorPower.map 2 f = TensorProduct.map f f ∘ₗ antisym2 := by
  apply exteriorPower.linearMap_ext
  ext u
  simp [antisym2_ιMulti, exteriorPower.map_apply_ιMulti]

lemma proj2_natural (f : M →ₗ[ℚ] N) :
    proj2 ∘ₗ TensorProduct.map f f = exteriorPower.map 2 f ∘ₗ proj2 := by
  apply TensorProduct.ext'
  intro x y
  simp only [proj2, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
    LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  have hx : (exteriorPower.oneEquiv ℚ N).symm (f y) =
      exteriorPower.map 1 f ((exteriorPower.oneEquiv ℚ M).symm y) := by
    apply (exteriorPower.oneEquiv ℚ N).injective
    rw [LinearEquiv.apply_symm_apply]
    have := LinearMap.congr_fun (exteriorPower.oneEquiv_naturality (R := ℚ) f)
      ((exteriorPower.oneEquiv ℚ M).symm y)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at this
    exact this.symm
  rw [hx]
  have := LinearMap.congr_fun (mulExt_natural (M := M) (N := N) 1 f)
    (x ⊗ₜ (exteriorPower.oneEquiv ℚ M).symm y)
  simpa using this

end LinAlg

/-! ### Exterior powers of simplicial rational vector spaces -/

section SMod

variable (X : SMod)

/-- `⋀^p` applied degreewise. -/
noncomputable abbrev extS (p : ℕ) : SMod := X ⋙ ModuleCat.exteriorPower.functor ℚ p

/-- The comultiplication `⋀^(p+1) X ⟶ X ⊗ ⋀^p X`. -/
noncomputable def comulS (p : ℕ) : extS X (p + 1) ⟶ X ⊗ extS X p where
  app n := ModuleCat.ofHom (comulExt p)
  naturality n m θ := ModuleCat.hom_ext (comulExt_natural p (X.map θ).hom)

/-- The multiplication `X ⊗ ⋀^p X ⟶ ⋀^(p+1) X`. -/
noncomputable def mulS (p : ℕ) : X ⊗ extS X p ⟶ extS X (p + 1) where
  app n := ModuleCat.ofHom (mulExt p)
  naturality n m θ := ModuleCat.hom_ext (mulExt_natural p (X.map θ).hom)

lemma comulS_mulS (p : ℕ) :
    comulS X p ≫ mulS X p = (Nat.factorial (p + 1)) • 𝟙 _ := by
  apply NatTrans.ext; funext n
  refine ModuleCat.hom_ext ?_
  change mulExt p ∘ₗ comulExt p = _
  rw [mulExt_comulExt, NatTrans.app_nsmul, ModuleCat.hom_nsmul, Nat.cast_smul_eq_nsmul]
  rfl

/-- The antisymmetrization `⋀² X ⟶ X ⊗ X`. -/
noncomputable def antisymS : extS X 2 ⟶ X ⊗ X where
  app n := ModuleCat.ofHom antisym2
  naturality n m θ := ModuleCat.hom_ext (antisym2_natural (X.map θ).hom)

/-- The projection `X ⊗ X ⟶ ⋀² X`. -/
noncomputable def projS : X ⊗ X ⟶ extS X 2 where
  app n := ModuleCat.ofHom proj2
  naturality n m θ := ModuleCat.hom_ext (proj2_natural (X.map θ).hom)

lemma antisymS_projS : antisymS X ≫ projS X = 2 • 𝟙 _ := by
  apply NatTrans.ext; funext n
  refine ModuleCat.hom_ext ?_
  change proj2 ∘ₗ antisym2 = _
  rw [proj2_antisym2, NatTrans.app_nsmul, ModuleCat.hom_nsmul,
    show ((2 : ℚ)) = ((2 : ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul]
  rfl

lemma antisymS_braiding : antisymS X ≫ (β_ X X).hom = -antisymS X := by
  apply NatTrans.ext; funext n
  refine ModuleCat.hom_ext ?_
  change (TensorProduct.comm ℚ _ _).toLinearMap ∘ₗ antisym2 = _
  rw [comm_antisym2]
  rfl

end SMod

/-! ### Acyclicity -/

lemma isZero_of_nsmul_id_eq_zero {V : ModuleCat.{0} ℚ} (k : ℕ) (hk : k ≠ 0)
    (h : k • 𝟙 V = 0) : IsZero V := by
  rw [IsZero.iff_id_eq_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at hx
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at hx
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact hx.resolve_left (by exact_mod_cast hk)

/-- A retract (up to a nonzero integer) of an acyclic object is acyclic. -/
lemma acyclic_of_retract_nsmul {X Y : SMod} (i : X ⟶ Y) (r : Y ⟶ X) (k : ℕ) (hk : k ≠ 0)
    (h : i ≫ r = k • 𝟙 X) (hY : Acyclic Y) : Acyclic X := by
  intro q
  apply isZero_of_nsmul_id_eq_zero k hk
  have := congrArg (fun f => Hmap f q) h
  simp only [Hmap_comp, Hmap_nsmul, Hmap_id] at this
  rw [← this, (hY q).eq_of_tgt (Hmap i q) 0, zero_comp]

lemma acyclic_tensor_Tsusp {Y : SMod} (hY : Acyclic Y) (a : ℕ) : Acyclic (Y ⊗ Tsusp a) := by
  intro q
  by_cases hq : q < a
  · exact isZero_H_tensor_Tsusp_of_lt Y a q hq
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + a := ⟨q - a, by omega⟩
    exact (hY q').of_iso (shiftIso Y a q')

lemma acyclic_Tsusp_tensor {Y : SMod} (hY : Acyclic Y) (a : ℕ) : Acyclic (Tsusp a ⊗ Y) :=
  acyclic_of_iso (β_ Y (Tsusp a)) (acyclic_tensor_Tsusp hY a)

/-- If the braiding of `X` acts trivially on homology, `⋀² X` is acyclic. -/
lemma acyclic_extS_two (X : SMod) (h : ∀ q, Hmap (β_ X X).hom q = 𝟙 _) :
    Acyclic (extS X 2) := by
  intro q
  apply isZero_of_nsmul_id_eq_zero 2 (by norm_num)
  have h1 : Hmap (antisymS X) q = 0 := by
    have e := congrArg (fun f => Hmap f q) (antisymS_braiding X)
    simp only [Hmap_comp, h q, Category.comp_id, Hmap_neg] at e
    have e2 : (2 : ℕ) • Hmap (antisymS X) q = 0 := by
      rw [two_nsmul]; nth_rewrite 1 [e]; simp
    have e3 := congrArg (fun f => ((2 : ℚ)⁻¹) • f) e2
    simp only [smul_zero] at e3
    rw [← e3, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    norm_num
  have := congrArg (fun f => Hmap f q) (antisymS_projS X)
  simp only [Hmap_comp, Hmap_nsmul, Hmap_id, h1, zero_comp] at this
  exact this.symm

/-- `⋀^p (T a)` is acyclic for `a` even and `p ≥ 2`. -/
theorem acyclic_extS_Tsusp (a : ℕ) (ha : Even a) : ∀ p, 2 ≤ p → Acyclic (extS (Tsusp a) p)
  | 0, h => absurd h (by norm_num)
  | 1, h => absurd h (by norm_num)
  | 2, _ => acyclic_extS_two _ (fun q => by rw [Hmap_braiding_Tsusp, ha.neg_one_pow, one_smul])
  | p + 3, _ => by
    have ih := acyclic_extS_Tsusp a ha (p + 2) (by omega)
    exact acyclic_of_retract_nsmul (comulS (Tsusp a) (p + 2)) (mulS (Tsusp a) (p + 2))
      (Nat.factorial (p + 3)) (Nat.factorial_ne_zero _) (comulS_mulS _ _)
      (acyclic_Tsusp_tensor ih a)

end Submission.Obl.hs304_even_doldkan_exterior_acyclic
