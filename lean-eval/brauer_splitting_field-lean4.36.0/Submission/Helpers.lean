import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RepresentationTheory.Induced

open scoped DirectSum MonoidAlgebra TensorProduct
open Polynomial Finsupp TensorProduct

namespace Submission.Helpers

section Descent

variable {K L G V V' : Type}
variable [Field K] [Field L] [Group G]
variable [AddCommGroup V] [Module L V]
variable [AddCommGroup V'] [Module L V']

/-- A representation descends along `phi` when it is equivariantly isomorphic to
the scalar extension of a representation over the source field. -/
def Descends (phi : K →+* L) (rho : Representation L G V) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W)
    (sigma : Representation K G W),
    letI : Algebra K L := phi.toAlgebra
    ∃ f : (L ⊗[K] W) ≃ₗ[L] V,
      ∀ (g : G) (x : L ⊗[K] W),
        f ((sigma g).baseChange L x) = rho g (f x)

/-- Descent is invariant under an equivariant linear equivalence of target representations. -/
theorem Descends.of_equiv (phi : K →+* L)
    (rho : Representation L G V) (rho' : Representation L G V')
    (e : V ≃ₗ[L] V')
    (he : ∀ (g : G) (v : V), e (rho g v) = rho' g (e v))
    (h : Descends phi rho) : Descends phi rho' := by
  rcases h with ⟨W, instAdd, instModule, sigma, f, hf⟩
  letI : AddCommGroup W := instAdd
  letI : Module K W := instModule
  letI : Algebra K L := phi.toAlgebra
  refine ⟨W, instAdd, instModule, sigma, f ≪≫ₗ e, ?_⟩
  intro g x
  change e (f ((sigma g).baseChange L x)) = rho' g (e (f x))
  rw [hf, he]

/-- The product of two representations descending along the same field embedding also descends. -/
theorem Descends.prod (phi : K →+* L)
    (rho : Representation L G V) (rho' : Representation L G V')
    (h : Descends phi rho) (h' : Descends phi rho') :
    Descends phi (rho.prod rho') := by
  rcases h with ⟨W, instAdd, instModule, sigma, f, hf⟩
  rcases h' with ⟨W', instAdd', instModule', sigma', f', hf'⟩
  letI : AddCommGroup W := instAdd
  letI : Module K W := instModule
  letI : AddCommGroup W' := instAdd'
  letI : Module K W' := instModule'
  letI : Algebra K L := phi.toAlgebra
  let p : (L ⊗[K] (W × W')) ≃ₗ[L] (L ⊗[K] W) × (L ⊗[K] W') :=
    TensorProduct.prodRight K L L W W'
  let e : (L ⊗[K] (W × W')) ≃ₗ[L] V × V' :=
    p ≪≫ₗ f.prodCongr f'
  refine ⟨W × W', inferInstance, inferInstance, sigma.prod sigma', e, ?_⟩
  intro g x
  have hprod :
      p (((sigma.prod sigma') g).baseChange L x) =
        ((sigma g).baseChange L (p x).1, (sigma' g).baseChange L (p x).2) := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul c w => simp [p]
    | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
  change
    (f (p (((sigma.prod sigma') g).baseChange L x)).1,
      f' (p (((sigma.prod sigma') g).baseChange L x)).2) =
    (rho g (f (p x).1), rho' g (f' (p x).2))
  rw [hprod]
  exact Prod.ext (hf g (p x).1) (hf' g (p x).2)

end Descent

section DirectSumDescent

variable {K L G ι : Type}
variable [Field K] [Field L] [Group G]
variable {V : ι → Type}
variable [(i : ι) → AddCommGroup (V i)] [(i : ι) → Module L (V i)]

/-- A direct sum of representations descending along the same embedding also descends. -/
theorem Descends.directSum (phi : K →+* L)
    (rho : (i : ι) → Representation L G (V i))
    (h : ∀ i, Descends phi (rho i)) :
    Descends phi (Representation.directSum rho) := by
  classical
  simp only [Descends] at h ⊢
  choose W instAdd instModule sigma f hf using h
  letI (i : ι) : AddCommGroup (W i) := instAdd i
  letI (i : ι) : Module K (W i) := instModule i
  letI : Algebra K L := phi.toAlgebra
  let p : (L ⊗[K] (⨁ i, W i)) ≃ₗ[L] (⨁ i, L ⊗[K] W i) :=
    TensorProduct.directSumRight K L L W
  let e : (L ⊗[K] (⨁ i, W i)) ≃ₗ[L] (⨁ i, V i) :=
    p ≪≫ₗ DirectSum.congrLinearEquiv f
  refine ⟨⨁ i, W i, inferInstance, inferInstance,
    Representation.directSum sigma, e, ?_⟩
  intro g x
  have hsum :
      p (((Representation.directSum sigma) g).baseChange L x) =
        DirectSum.lmap (fun i => (sigma i g).baseChange L) (p x) := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul c w =>
        apply DirectSum.ext
        intro i
        simp [p]
    | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
  change DirectSum.congrLinearEquiv f
      (p (((Representation.directSum sigma) g).baseChange L x)) =
    Representation.directSum rho g (DirectSum.congrLinearEquiv f (p x))
  rw [hsum]
  apply DirectSum.ext
  intro i
  change f i ((sigma i g).baseChange L ((p x) i)) =
    rho i g (f i ((p x) i))
  exact hf i g ((p x) i)

end DirectSumDescent

section CoinvariantsBaseChange

variable {K L G V : Type} [Field K] [Field L] [Algebra K L] [Group G]
variable [AddCommGroup V] [Module K V]

/-- Package scalar extension of every operator in a representation as a representation. -/
def baseChangeRepresentation (rho : Representation K G V) :
    Representation L G (L ⊗[K] V) :=
  (Module.End.baseChangeHom K L V).toMonoidHom.comp rho

@[simp]
theorem baseChangeRepresentation_apply (rho : Representation K G V) (g : G) :
    baseChangeRepresentation (L := L) rho g = (rho g).baseChange L := by
  rfl

noncomputable def coinvariantsBaseChangeTo (rho : Representation K G V) :
    L ⊗[K] Representation.Coinvariants rho →ₗ[L]
      Representation.Coinvariants (baseChangeRepresentation (L := L) rho) := by
  let rhoL := baseChangeRepresentation (L := L) rho
  letI : Module K (Representation.Coinvariants rhoL) :=
    Module.restrictScalars K L _
  letI : IsScalarTower K L (Representation.Coinvariants rhoL) :=
    IsScalarTower.restrictScalars K L _
  let q : Representation.Coinvariants rho →ₗ[K] Representation.Coinvariants rhoL :=
    Representation.Coinvariants.lift rho
      ((Representation.Coinvariants.mk rhoL).restrictScalars K ∘ₗ
        TensorProduct.mk K L V 1) fun g => by
          apply LinearMap.ext
          intro v
          change Representation.Coinvariants.mk rhoL (1 ⊗ₜ[K] rho g v) =
            Representation.Coinvariants.mk rhoL (1 ⊗ₜ[K] v)
          have h := Representation.Coinvariants.mk_self_apply (ρ := rhoL) g (1 ⊗ₜ[K] v)
          change Representation.Coinvariants.mk rhoL
              ((rho g).baseChange L (1 ⊗ₜ[K] v)) =
            Representation.Coinvariants.mk rhoL (1 ⊗ₜ[K] v) at h
          simpa only [LinearMap.baseChange_tmul] using h
  let F : L →ₗ[L] (Representation.Coinvariants rho →ₗ[K]
      Representation.Coinvariants rhoL) :=
    { toFun := fun c => c • q
      map_add' := fun c d => by
        apply LinearMap.ext
        intro x
        exact add_smul c d (q x)
      map_smul' := fun c d => by
        apply LinearMap.ext
        intro x
        exact mul_smul c d (q x) }
  exact TensorProduct.AlgebraTensorModule.lift F

@[simp]
theorem coinvariantsBaseChangeTo_tmul_mk (rho : Representation K G V)
    (c : L) (v : V) :
    coinvariantsBaseChangeTo (L := L) rho
        (c ⊗ₜ[K] Representation.Coinvariants.mk rho v) =
      Representation.Coinvariants.mk (baseChangeRepresentation (L := L) rho) (c ⊗ₜ[K] v) := by
  change c • Representation.Coinvariants.mk (baseChangeRepresentation (L := L) rho)
      (1 ⊗ₜ[K] v) =
    Representation.Coinvariants.mk (baseChangeRepresentation (L := L) rho) (c ⊗ₜ[K] v)
  calc
    _ = Representation.Coinvariants.mk (baseChangeRepresentation (L := L) rho)
        (c • (1 ⊗ₜ[K] v)) := (map_smul _ c (1 ⊗ₜ[K] v)).symm
    _ = _ := by
      congr 1
      rw [TensorProduct.smul_tmul']
      simp only [smul_eq_mul, mul_one]

noncomputable def coinvariantsBaseChangeFrom (rho : Representation K G V) :
    Representation.Coinvariants (baseChangeRepresentation (L := L) rho) →ₗ[L]
      L ⊗[K] Representation.Coinvariants rho :=
  Representation.Coinvariants.lift (baseChangeRepresentation (L := L) rho)
    ((Representation.Coinvariants.mk rho).baseChange L) fun g => by
      apply TensorProduct.AlgebraTensorModule.ext
      intro c v
      change (Representation.Coinvariants.mk rho).baseChange L
          ((rho g).baseChange L (c ⊗ₜ[K] v)) =
        (Representation.Coinvariants.mk rho).baseChange L (c ⊗ₜ[K] v)
      simp only [LinearMap.baseChange_tmul]
      rw [Representation.Coinvariants.mk_self_apply]

@[simp]
theorem coinvariantsBaseChangeFrom_mk_tmul (rho : Representation K G V)
    (c : L) (v : V) :
    coinvariantsBaseChangeFrom (L := L) rho
        (Representation.Coinvariants.mk (baseChangeRepresentation (L := L) rho) (c ⊗ₜ[K] v)) =
      c ⊗ₜ[K] Representation.Coinvariants.mk rho v := by
  rfl

noncomputable def coinvariantsBaseChangeEquiv (rho : Representation K G V) :
    L ⊗[K] Representation.Coinvariants rho ≃ₗ[L]
      Representation.Coinvariants (baseChangeRepresentation (L := L) rho) :=
  LinearEquiv.ofLinear (coinvariantsBaseChangeTo (L := L) rho)
    (coinvariantsBaseChangeFrom (L := L) rho)
    (by
      apply LinearMap.ext
      intro q
      induction q using Representation.Coinvariants.induction_on with
      | h x =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul c v => simp
          | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy)
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul c q =>
          induction q using Representation.Coinvariants.induction_on with
          | h v => simp
      | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy)

end CoinvariantsBaseChange

section IndBaseChange

variable {K L S H A : Type} [Field K] [Field L] [Algebra K L]
variable [Group S] [Group H] [AddCommGroup A] [Module K A]

noncomputable def coinvariantsEquiv
    {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {rho : Representation K S V} {tau : Representation K S W}
    (e : rho.Equiv tau) :
    Representation.Coinvariants rho ≃ₗ[K] Representation.Coinvariants tau :=
  LinearEquiv.ofLinear
    (Representation.Coinvariants.map rho tau e.toIntertwiningMap)
    (Representation.Coinvariants.map tau rho e.symm.toIntertwiningMap)
    (by ext; simp [Representation.Coinvariants.map_comp])
    (by ext; simp [Representation.Coinvariants.map_comp])

noncomputable def groupAlgebraBaseChangeEquiv :
    L ⊗[K] K[H] ≃ₗ[L] L[H] := by
  classical
  exact
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L)
        (MonoidAlgebra.coeffLinearEquiv K) ≪≫ₗ
      TensorProduct.finsuppScalarRight K L L H ≪≫ₗ
      (MonoidAlgebra.coeffLinearEquiv L).symm

noncomputable def indTensorBaseChangeEquiv :
    L ⊗[K] (K[H] ⊗[K] A) ≃ₗ[L]
      L[H] ⊗[L] (L ⊗[K] A) := by
  classical
  exact TensorProduct.AlgebraTensorModule.distribBaseChange K L K[H] A ≪≫ₗ
    TensorProduct.congr (groupAlgebraBaseChangeEquiv (K := K) (L := L) (H := H))
      (LinearEquiv.refl L (L ⊗[K] A))

@[simp] theorem indTensorBaseChangeEquiv_tmul_tmul
    (c : L) (p : K[H]) (a : A) :
    indTensorBaseChangeEquiv (K := K) (L := L) (H := H) (A := A)
        (c ⊗ₜ[K] (p ⊗ₜ[K] a)) =
      MonoidAlgebra.mapAlgHom H (Algebra.ofId K L) p ⊗ₜ[L] (c ⊗ₜ[K] a) := by
  classical
  simp only [indTensorBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  have hp :
      groupAlgebraBaseChangeEquiv (K := K) (L := L) (H := H) (c ⊗ₜ[K] p) =
        c • MonoidAlgebra.mapAlgHom H (Algebra.ofId K L) p := by
    apply MonoidAlgebra.coeff_injective
    ext h
    simp [groupAlgebraBaseChangeEquiv,
      TensorProduct.finsuppScalarRight_apply_tmul_apply,
      Algebra.smul_def, mul_comm]
  rw [hp, TensorProduct.smul_tmul]
  congr 1
  rw [TensorProduct.smul_tmul']
  simp only [smul_eq_mul, mul_one]

theorem mapAlgHom_leftRegular
    (h : H) (p : K[H]) :
    MonoidAlgebra.mapAlgHom H (Algebra.ofId K L)
        (Representation.leftRegular K H h p) =
      Representation.leftRegular L H h
        (MonoidAlgebra.mapAlgHom H (Algebra.ofId K L) p) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq
  | single x c => simp [Representation.ofMulAction_single]

theorem indTensorBaseChangeEquiv_intertwines
    (phi : S →* H) (rho : Representation K S A)
    (g : S) (x : L ⊗[K] (K[H] ⊗[K] A)) :
    let tauK : Representation K S (K[H] ⊗[K] A) :=
      Representation.tprod ((Representation.leftRegular K H).comp phi) rho
    let tauL : Representation L S (L[H] ⊗[L] (L ⊗[K] A)) :=
      Representation.tprod ((Representation.leftRegular L H).comp phi)
        (baseChangeRepresentation (K := K) (L := L) rho)
    indTensorBaseChangeEquiv (K := K) (L := L) (H := H) (A := A)
        ((@baseChangeRepresentation K L S (K[H] ⊗[K] A)
          inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
          tauK) g x) =
      tauL g (indTensorBaseChangeEquiv (K := K) (L := L) (H := H) (A := A) x) := by
  dsimp only
  classical
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul p a =>
          simp only [baseChangeRepresentation_apply, LinearMap.baseChange_tmul,
            Representation.tprod_apply, MonoidHom.coe_comp, Function.comp_apply,
            TensorProduct.map_tmul, indTensorBaseChangeEquiv_tmul_tmul]
          rw [mapAlgHom_leftRegular]
      | add x y hx hy =>
          simpa only [map_add, tmul_add] using congrArg₂ (· + ·) hx hy
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

noncomputable def indTensorBaseChangeRepresentationEquiv
    (phi : S →* H) (rho : Representation K S A) :
    let tauK : Representation K S (K[H] ⊗[K] A) :=
      Representation.tprod ((Representation.leftRegular K H).comp phi) rho
    let tauL : Representation L S (L[H] ⊗[L] (L ⊗[K] A)) :=
      Representation.tprod ((Representation.leftRegular L H).comp phi)
        (baseChangeRepresentation (K := K) (L := L) rho)
    (@baseChangeRepresentation K L S (K[H] ⊗[K] A)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      tauK).Equiv tauL := by
  dsimp only
  apply Representation.Equiv.mk
    (indTensorBaseChangeEquiv (K := K) (L := L) (H := H) (A := A))
  intro g
  apply LinearMap.ext
  intro x
  exact indTensorBaseChangeEquiv_intertwines phi rho g x

end IndBaseChange

section ScalarDescent

variable {K L G : Type}
variable [Field K] [Field L] [Group G]

/-- The one-dimensional representation associated to a multiplicative character. -/
def scalarRepresentation (chi : G →* K) : Representation K G K :=
  (Module.toModuleEnd K K).toMonoidHom.comp chi

@[simp]
theorem scalarRepresentation_apply (chi : G →* K) (g : G) (x : K) :
    scalarRepresentation chi g x = chi g * x := by
  rfl

/-- Lift a multiplicative character whose values lie in the range of a field embedding. -/
noncomputable def liftCharacter (phi : K →+* L) (chi : G →* L)
    (hchi : ∀ g, chi g ∈ phi.fieldRange) : G →* K :=
  phi.rangeRestrictFieldEquiv.symm.toMonoidHom.comp
    { toFun := fun g => ⟨chi g, hchi g⟩
      map_one' := Subtype.ext chi.map_one
      map_mul' := fun g g' => Subtype.ext (chi.map_mul g g') }

@[simp]
theorem map_liftCharacter (phi : K →+* L) (chi : G →* L)
    (hchi : ∀ g, chi g ∈ phi.fieldRange) (g : G) :
    phi (liftCharacter phi chi hchi g) = chi g := by
  exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply phi ⟨chi g, hchi g⟩

/-- A one-dimensional representation whose character lies in the embedded field descends. -/
theorem scalarRepresentation_descends (phi : K →+* L) (chi : G →* L)
    (hchi : ∀ g, chi g ∈ phi.fieldRange) :
    Descends phi (scalarRepresentation chi) := by
  let chiK := liftCharacter phi chi hchi
  letI : Algebra K L := phi.toAlgebra
  refine ⟨K, inferInstance, inferInstance, scalarRepresentation chiK,
    TensorProduct.AlgebraTensorModule.rid K L L, ?_⟩
  intro g x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c k =>
      simp only [LinearMap.baseChange_tmul, scalarRepresentation_apply,
        TensorProduct.AlgebraTensorModule.rid_tmul]
      simp only [Algebra.smul_def, map_mul]
      change phi (liftCharacter phi chi hchi g) * phi k * c = chi g * (phi k * c)
      rw [map_liftCharacter]
      ring
  | add x y hx hy => simp [hx, hy, mul_add]

variable {V : Type} [AddCommGroup V] [Module L V]

/-- The multiplicative character obtained by writing a one-dimensional representation in a
basis. -/
noncomputable def characterOfLinearEquiv (rho : Representation L G V)
    (e : L ≃ₗ[L] V) : G →* L where
  toFun g := e.symm (rho g (e 1))
  map_one' := by simp
  map_mul' g h := by
    change e.symm (rho (g * h) (e 1)) =
      e.symm (rho g (e 1)) * e.symm (rho h (e 1))
    rw [map_mul]
    change e.symm (rho g (rho h (e 1))) = _
    rw [show rho h (e 1) = e (e.symm (rho h (e 1))) from
      (e.apply_symm_apply (rho h (e 1))).symm]
    rw [show e.symm (rho g (e (e.symm (rho h (e 1))))) =
        e.symm (rho h (e 1)) * e.symm (rho g (e 1)) by
      rw [show e (e.symm (rho h (e 1))) = e.symm (rho h (e 1)) • e 1 by
        rw [← e.map_smul]
        simp]
      simp [smul_eq_mul]]
    simpa using mul_comm (e.symm (rho h (e 1))) (e.symm (rho g (e 1)))

theorem characterOfLinearEquiv_intertwines (rho : Representation L G V)
    (e : L ≃ₗ[L] V) (g : G) (x : L) :
    e (scalarRepresentation (characterOfLinearEquiv rho e) g x) = rho g (e x) := by
  apply e.symm.injective
  rw [e.symm_apply_apply]
  change characterOfLinearEquiv rho e g * x = e.symm (rho g (e x))
  rw [show e x = x • e 1 by rw [← e.map_smul]; simp]
  simp [characterOfLinearEquiv, smul_eq_mul, mul_comm]

/-- A one-dimensional representation descends when its scalar character lies in the field
range. -/
theorem oneDimensional_descends (phi : K →+* L) (rho : Representation L G V)
    (e : L ≃ₗ[L] V)
    (hchi : ∀ g, characterOfLinearEquiv rho e g ∈ phi.fieldRange) :
    Descends phi rho := by
  apply Descends.of_equiv phi (scalarRepresentation (characterOfLinearEquiv rho e)) rho e
    (characterOfLinearEquiv_intertwines rho e)
  exact scalarRepresentation_descends phi (characterOfLinearEquiv rho e) hchi

end ScalarDescent

section Cyclotomic

/-- A fixed complex embedding of the exponent cyclotomic field. -/
noncomputable def cyclotomicEmbedding (G : Type) [Group G] [Fintype G] :
    CyclotomicField (Monoid.exponent G) ℚ →+* ℂ :=
  (IsAlgClosed.lift :
    CyclotomicField (Monoid.exponent G) ℚ →ₐ[ℚ] ℂ).toRingHom

/-- Every complex root of unity of order dividing the group exponent lies in the chosen
cyclotomic field embedding. -/
theorem mem_fieldRange_cyclotomicEmbedding_of_pow_exponent_eq_one
    (G : Type) [Group G] [Fintype G] (z : ℂ)
    (hz : z ^ Monoid.exponent G = 1) :
    z ∈ (cyclotomicEmbedding G).fieldRange := by
  let n := Monoid.exponent G
  let p : ℚ[X] := X ^ n - 1
  letI : NeZero n := ⟨Monoid.exponent_ne_zero_of_finite⟩
  letI : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  letI : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  letI : Polynomial.IsSplittingField ℚ (CyclotomicField n ℚ) p := by
    dsimp [p]
    exact IsCyclotomicExtension.isSplittingField_X_pow_sub_one n ℚ _
  let i : CyclotomicField n ℚ →ₐ[ℚ] ℂ := (cyclotomicEmbedding G).toRatAlgHom
  have hzroot : z ∈ p.rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne]
    · simp only [p, map_sub, map_pow, aeval_X, map_one]
      rw [show z ^ n = 1 by simpa [n] using hz]
      simp
    · dsimp [p]
      simpa using Polynomial.X_pow_sub_C_ne_zero (NeZero.pos n) (1 : ℚ)
  have hzrange : z ∈ i.range := by
    rw [← Polynomial.IsSplittingField.adjoin_rootSet_eq_range
      (CyclotomicField n ℚ) p i]
    exact Algebra.subset_adjoin hzroot
  rw [RingHom.mem_fieldRange]
  exact hzrange

/-- Every one-dimensional complex representation of a finite group descends to the exponent
cyclotomic field. -/
theorem oneDimensional_descends_cyclotomic
    (G : Type) [Group G] [Fintype G]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (e : ℂ ≃ₗ[ℂ] V) :
    Descends (cyclotomicEmbedding G) rho := by
  apply oneDimensional_descends (cyclotomicEmbedding G) rho e
  intro g
  apply mem_fieldRange_cyclotomicEmbedding_of_pow_exponent_eq_one G
  rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]

/-- Character values of a complex representation of a finite group lie in the fixed exponent
cyclotomic field embedding. -/
theorem character_mem_fieldRange_cyclotomic
    (G : Type) [Group G] [Fintype G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) (g : G) :
    rho.character g ∈ (cyclotomicEmbedding G).fieldRange := by
  let n := Monoid.exponent G
  rw [Representation.character,
    Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply (cyclotomicEmbedding G).fieldRange.multiset_sum_mem
  intro mu hmu
  apply mem_fieldRange_cyclotomicEmbedding_of_pow_exponent_eq_one G
  have hrho : (rho g) ^ n = 1 := by
    simpa [n] using congrArg rho (Monoid.pow_exponent_eq_one g)
  have heigen : Module.End.HasEigenvalue (rho g) mu :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (rho g) mu).2
      (Polynomial.isRoot_of_mem_roots hmu)
  obtain ⟨v, hv⟩ := heigen.exists_hasEigenvector
  have hvpow : v = mu ^ n • v := by
    simpa [hrho] using hv.pow_apply n
  have hmupow : mu ^ n = 1 :=
    ((smul_left_injective ℂ hv.2) (by simpa using hvpow)).symm
  simpa [n] using hmupow

end Cyclotomic

section SemisimpleReduction

variable {L G V : Type} [Field L] [Group G]
variable [AddCommGroup V] [Module L V]
variable (rho : Representation L G V)

noncomputable def restrictScalarsSubmoduleEquiv
    (S : Submodule L[G] rho.asModule) :
    RestrictScalars L L[G] S ≃ₗ[L] S where
  __ := RestrictScalars.addEquiv L L[G] S
  map_smul' r x := by
    change (algebraMap L L[G] r) • (RestrictScalars.addEquiv L L[G] S x) =
      r • (RestrictScalars.addEquiv L L[G] S x)
    exact algebraMap_smul L[G] r _

noncomputable def semisimpleDecompositionEquiv {n : ℕ}
    (S : Fin n → Submodule L[G] rho.asModule)
    (e : rho.asModule ≃ₗ[L[G]] ⨁ i, S i) :
    (⨁ i, RestrictScalars L L[G] (S i)) ≃ₗ[L] V :=
  DirectSum.congrLinearEquiv (fun i => restrictScalarsSubmoduleEquiv rho (S i)) ≪≫ₗ
    e.symm.restrictScalars L ≪≫ₗ rho.asModuleEquiv

theorem semisimpleDecompositionEquiv_intertwines {n : ℕ}
    (S : Fin n → Submodule L[G] rho.asModule)
    (e : rho.asModule ≃ₗ[L[G]] ⨁ i, S i)
    (g : G) (x : ⨁ i, RestrictScalars L L[G] (S i)) :
    semisimpleDecompositionEquiv rho S e
        (Representation.directSum (fun i => Representation.ofModule (S i)) g x) =
      rho g (semisimpleDecompositionEquiv rho S e x) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
      simp only [Representation.directSum_apply, DirectSum.lmap_of,
        semisimpleDecompositionEquiv, LinearEquiv.trans_apply,
        DirectSum.coe_congrLinearEquiv, Representation.ofModule]
      change rho.asModuleEquiv
          (e.symm (DirectSum.of (fun i => S i) i
            ((MonoidAlgebra.single g (1 : L) : L[G]) •
              (RestrictScalars.addEquiv L L[G] (S i) x)))) =
        rho g (rho.asModuleEquiv
          (e.symm (DirectSum.of (fun i => S i) i
            (RestrictScalars.addEquiv L L[G] (S i) x))))
      rw [← rho.asAlgebraHom_single_one g, ← rho.asModuleEquiv_map_smul
        (MonoidAlgebra.single g (1 : L) : L[G])]
      apply congrArg rho.asModuleEquiv
      rw [← e.symm.map_smul]
      apply congrArg e.symm
      exact DirectSum.of_smul (M := fun i => S i) L[G] i
        (MonoidAlgebra.single g (1 : L) : L[G])
        (RestrictScalars.addEquiv L L[G] (S i) x)
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

variable {K : Type} [Field K] [Fintype G] [CharZero L]
variable [FiniteDimensional L V]

/-- Over a characteristic-zero field, descent of all irreducible representations implies descent
of every finite-dimensional representation. -/
theorem descends_of_irreducible_descends (phi : K →+* L)
    (hirr : ∀ (U : Type) [AddCommGroup U] [Module L U]
      [FiniteDimensional L U] (tau : Representation L G U),
      Representation.IsIrreducible tau → Descends phi tau) :
    Descends phi rho := by
  letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  letI : NeZero (Nat.card G : L) := NeZero.charZero
  letI : Module.Finite L[G] rho.asModule := Module.Finite.of_restrictScalars_finite L L[G] _
  obtain ⟨n, S, e, hsimple⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp L[G] rho.asModule
  let instAdd : (i : Fin n) → AddCommGroup (RestrictScalars L L[G] (S i)) :=
    fun _ => inferInstance
  let instModule : (i : Fin n) → Module L (RestrictScalars L L[G] (S i)) :=
    fun i => RestrictScalars.module L L[G] (S i)
  letI : (i : Fin n) → AddCommGroup (RestrictScalars L L[G] (S i)) := instAdd
  letI : (i : Fin n) → Module L (RestrictScalars L L[G] (S i)) := instModule
  let tau (i : Fin n) : Representation L G (RestrictScalars L L[G] (S i)) :=
    Representation.ofModule (k := L) (G := G) (S i)
  have hdesc : ∀ i, @Descends K L G (RestrictScalars L L[G] (S i))
      inferInstance inferInstance inferInstance (instAdd i) (instModule i) phi (tau i) := by
    intro i
    letI : Module.Finite L rho.asModule := inferInstance
    let inclusion : S i →ₗ[L] rho.asModule := (S i).subtype.restrictScalars L
    letI : Module.Finite L (S i) :=
      Module.Finite.of_injective inclusion (S i).injective_subtype
    let hfinite : @Module.Finite L (RestrictScalars L L[G] (S i))
        inferInstance (instAdd i).toAddCommMonoid (instModule i) :=
      @Module.Finite.equiv L (S i) (RestrictScalars L L[G] (S i))
        inferInstance inferInstance inferInstance (instAdd i).toAddCommMonoid
        (instModule i) inferInstance (restrictScalarsSubmoduleEquiv rho (S i)).symm
    exact @hirr (RestrictScalars L L[G] (S i)) (instAdd i)
      (instModule i) hfinite (tau i)
      ((Representation.isSimpleModule_iff_irreducible_ofModule
        (k := L) (G := G) (S i)).mp (hsimple i))
  let sumAdd : AddCommGroup (⨁ i, RestrictScalars L L[G] (S i)) :=
    DirectSum.instAddCommGroup (β := fun i => RestrictScalars L L[G] (S i))
  let sumModule : Module L (⨁ i, RestrictScalars L L[G] (S i)) :=
    @DirectSum.instModule L inferInstance (Fin n)
      (fun i => RestrictScalars L L[G] (S i))
      (fun i => (instAdd i).toAddCommMonoid) instModule
  letI : AddCommGroup (⨁ i, RestrictScalars L L[G] (S i)) := sumAdd
  letI : Module L (⨁ i, RestrictScalars L L[G] (S i)) := sumModule
  refine @Descends.of_equiv K L G (⨁ i, RestrictScalars L L[G] (S i)) V
    inferInstance inferInstance inferInstance sumAdd sumModule inferInstance inferInstance phi
    (Representation.directSum tau) rho (semisimpleDecompositionEquiv rho S e) ?_ ?_
  · intro g v
    exact semisimpleDecompositionEquiv_intertwines rho S e g v
  · exact @Descends.directSum K L G (Fin n) inferInstance inferInstance inferInstance
      (fun i => RestrictScalars L L[G] (S i)) instAdd instModule phi tau hdesc

end SemisimpleReduction

section AbelianDescent

/-- Every finite-dimensional complex representation of a finite abelian group descends to the
exponent cyclotomic field. -/
theorem descends_cyclotomic_of_commGroup
    (G : Type) [CommGroup G] [Fintype G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) :
    Descends (cyclotomicEmbedding G) rho := by
  apply descends_of_irreducible_descends rho (cyclotomicEmbedding G)
  intro U _ _ _ tau hirr
  letI : Representation.IsIrreducible tau := hirr
  have hdim : Module.finrank ℂ U = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative tau
  let e : ℂ ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq ℂ U (by simpa using hdim.symm)
  exact oneDimensional_descends_cyclotomic G U tau e

end AbelianDescent

end Submission.Helpers
