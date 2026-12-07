import ChallengeDeps

namespace Submission.SerreAction

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Endomorphisms assigned to the Serre generators, together with proofs that
they annihilate every defining relation of `e8`. -/
structure Certificate (V : Type) [AddCommGroup V] [Module ℂ V] where
  generator : CartanMatrix.Generators (Fin 8) → Module.End ℂ V
  relations : ∀ x ∈ CartanMatrix.Relations.toSet ℂ CartanMatrix.E₈,
    FreeLieAlgebra.lift ℂ generator x = 0

variable {V : Type} [AddCommGroup V] [Module ℂ V]

namespace Certificate

/-- Package three families of endomorphisms as images of the Serre
generators. -/
def generatorOf (h e f : Fin 8 → Module.End ℂ V) :
    CartanMatrix.Generators (Fin 8) → Module.End ℂ V
  | .H i => h i
  | .E i => e i
  | .F i => f i

@[simp] theorem generatorOf_H (h e f : Fin 8 → Module.End ℂ V) (i : Fin 8) :
    generatorOf h e f (.H i) = h i := rfl

@[simp] theorem generatorOf_E (h e f : Fin 8 → Module.End ℂ V) (i : Fin 8) :
    generatorOf h e f (.E i) = e i := rfl

@[simp] theorem generatorOf_F (h e f : Fin 8 → Module.End ℂ V) (i : Fin 8) :
    generatorOf h e f (.F i) = f i := rfl

theorem map_ad_pow {R L L' : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (g : L →ₗ⁅R⁆ L') (x y : L) (n : ℕ) :
    g ((LieAlgebra.ad R L x ^ n) y) =
      (LieAlgebra.ad R L' (g x) ^ n) (g y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, g.map_lie, ih]

/-- Build a certificate by checking the six families occurring in the
definition of the Serre ideal. -/
noncomputable def ofRelationFamilies
    (generator : CartanMatrix.Generators (Fin 8) → Module.End ℂ V)
    (hh : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.HH ℂ p) = 0)
    (ef : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.EF ℂ p) = 0)
    (he : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.HE ℂ CartanMatrix.E₈ p) = 0)
    (hf : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.HF ℂ CartanMatrix.E₈ p) = 0)
    (ade : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.adE ℂ CartanMatrix.E₈ p) = 0)
    (adf : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.adF ℂ CartanMatrix.E₈ p) = 0) :
    Certificate V where
  generator := generator
  relations := by
    intro x hx
    simp only [CartanMatrix.Relations.toSet, Set.mem_union] at hx
    rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx)
    · rcases hx with ⟨p, rfl⟩
      exact hh p
    · rcases hx with ⟨p, rfl⟩
      exact ef p
    · rcases hx with ⟨p, rfl⟩
      exact he p
    · rcases hx with ⟨p, rfl⟩
      exact hf p
    · rcases hx with ⟨p, rfl⟩
      exact ade p
    · rcases hx with ⟨p, rfl⟩
      exact adf p

/-- Build an `e8` action from the conventional Chevalley and Serre relations
on endomorphisms. -/
noncomputable def ofChevalleyRelations
    (h e f : Fin 8 → Module.End ℂ V)
    (hh : ∀ i j, ⁅h i, h j⁆ = 0)
    (ef_same : ∀ i, ⁅e i, f i⁆ = h i)
    (ef_ne : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0)
    (he : ∀ i j, ⁅h i, e j⁆ = CartanMatrix.E₈ i j • e j)
    (hf : ∀ i j, ⁅h i, f j⁆ = (-(CartanMatrix.E₈ i j)) • f j)
    (ade : ∀ i j,
      (LieAlgebra.ad ℂ (Module.End ℂ V) (e i) ^
        (-CartanMatrix.E₈ i j).toNat) ⁅e i, e j⁆ = 0)
    (adf : ∀ i j,
      (LieAlgebra.ad ℂ (Module.End ℂ V) (f i) ^
        (-CartanMatrix.E₈ i j).toNat) ⁅f i, f j⁆ = 0) :
    Certificate V :=
  ofRelationFamilies (generatorOf h e f)
    (fun ⟨i, j⟩ => by
      simpa [CartanMatrix.Relations.HH] using hh i j)
    (fun ⟨i, j⟩ => by
      by_cases hij : i = j
      · subst j
        simp [CartanMatrix.Relations.EF, ef_same]
      · simp [CartanMatrix.Relations.EF, hij, ef_ne i j hij])
    (fun ⟨i, j⟩ => by
      simpa [CartanMatrix.Relations.HE, sub_eq_zero] using he i j)
    (fun ⟨i, j⟩ => by
      have hrel : ⁅h i, f j⁆ + CartanMatrix.E₈ i j • f j = 0 := by
        rw [hf]
        simp
      simpa [CartanMatrix.Relations.HF, generatorOf] using hrel)
    (fun ⟨i, j⟩ => by
      simpa [CartanMatrix.Relations.adE, map_ad_pow] using ade i j)
    (fun ⟨i, j⟩ => by
      simpa [CartanMatrix.Relations.adF, map_ad_pow] using adf i j)

/-- The map from the free Lie algebra determined by the generator action. -/
noncomputable def freeHom (c : Certificate V) :
    FreeLieAlgebra ℂ (CartanMatrix.Generators (Fin 8)) →ₗ⁅ℂ⁆ Module.End ℂ V :=
  FreeLieAlgebra.lift ℂ c.generator

theorem relationsIdeal_le_ker (c : Certificate V) :
    CartanMatrix.Relations.toIdeal ℂ CartanMatrix.E₈ ≤ c.freeHom.ker := by
  rw [CartanMatrix.Relations.toIdeal, LieSubmodule.lieSpan_le]
  intro x hx
  change c.freeHom x = 0
  exact c.relations x hx

/-- The linear map on the Serre quotient underlying the certified
representation. -/
noncomputable def quotientLinearMap (c : Certificate V) :
    LieAlgebra.e₈ ℂ →ₗ[ℂ] Module.End ℂ V :=
  (CartanMatrix.Relations.toIdeal ℂ CartanMatrix.E₈).toSubmodule.liftQ
    c.freeHom.toLinearMap fun _ hx => c.relationsIdeal_le_ker hx

@[simp]
theorem quotientLinearMap_mk (c : Certificate V)
    (x : FreeLieAlgebra ℂ (CartanMatrix.Generators (Fin 8))) :
    c.quotientLinearMap (LieSubmodule.Quotient.mk x) = c.freeHom x :=
  Submodule.liftQ_apply _ _ _

/-- A certificate descends the free generator action through the Serre
quotient, producing a representation of `e8`. -/
noncomputable def toLieHom (c : Certificate V) :
    LieAlgebra.e₈ ℂ →ₗ⁅ℂ⁆ Module.End ℂ V where
  toLinearMap := c.quotientLinearMap
  map_lie' := by
    intro x y
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    change c.quotientLinearMap (LieSubmodule.Quotient.mk ⁅_, _⁆) = _
    simp only [quotientLinearMap_mk]
    exact c.freeHom.map_lie _ _

/-- Pull back the tautological endomorphism action along the certified
representation. -/
@[implicit_reducible]
noncomputable def lieRingModule (c : Certificate V) :
    LieRingModule (LieAlgebra.e₈ ℂ) V :=
  LieRingModule.compLieHom (L₁ := LieAlgebra.e₈ ℂ)
    (L₂ := Module.End ℂ V) V c.toLieHom

theorem lieModule (c : Certificate V) :
    @LieModule ℂ (LieAlgebra.e₈ ℂ) V _ _ _ _ _ c.lieRingModule :=
  LieModule.compLieHom (L₁ := LieAlgebra.e₈ ℂ)
    (L₂ := Module.End ℂ V) V c.toLieHom

@[simp]
theorem bracket_eq (c : Certificate V) (x : LieAlgebra.e₈ ℂ) (v : V) :
    letI := c.lieRingModule
    ⁅x, v⁆ = c.toLieHom x v :=
  rfl

/-- Endomorphisms that preserve a fixed submodule form a subalgebra. -/
def preservingSubalgebra (N : Submodule ℂ V) :
    Subalgebra ℂ (Module.End ℂ V) where
  carrier := {f | ∀ v ∈ N, f v ∈ N}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hf hg v hv := N.add_mem (hf v hv) (hg v hv)
  mul_mem' {f g} hf hg v hv := hf (g v) (hg v hv)
  algebraMap_mem' r v hv := by
    simpa using N.smul_mem r hv

/-- Restrict the certified Lie action to endomorphisms preserving an invariant
submodule. -/
noncomputable def invariantLieHom (c : Certificate V)
    (N : @LieSubmodule ℂ (LieAlgebra.e₈ ℂ) V _ _ _ _ c.lieRingModule) :
    LieAlgebra.e₈ ℂ →ₗ⁅ℂ⁆ preservingSubalgebra (N : Submodule ℂ V) := by
  letI := c.lieRingModule
  exact
    { toFun := fun x => ⟨c.toLieHom x, fun _ hv => N.lie_mem hv⟩
      map_add' := fun x y => Subtype.ext (c.toLieHom.map_add x y)
      map_smul' := fun r x => Subtype.ext (c.toLieHom.map_smul r x)
      map_lie' := fun {x y} => Subtype.ext (c.toLieHom.map_lie x y) }

/-- The enveloping-algebra action, with codomain restricted to endomorphisms
preserving an invariant submodule. -/
noncomputable def invariantEnvelopingHom (c : Certificate V)
    (N : @LieSubmodule ℂ (LieAlgebra.e₈ ℂ) V _ _ _ _ c.lieRingModule) :
    UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ) →ₐ[ℂ]
      preservingSubalgebra (N : Submodule ℂ V) :=
  UniversalEnvelopingAlgebra.lift ℂ (c.invariantLieHom N)

theorem invariantEnvelopingHom_val (c : Certificate V)
    (N : @LieSubmodule ℂ (LieAlgebra.e₈ ℂ) V _ _ _ _ c.lieRingModule) :
    (preservingSubalgebra (N : Submodule ℂ V)).val.comp
        (c.invariantEnvelopingHom N) =
      UniversalEnvelopingAlgebra.lift ℂ c.toLieHom := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x v
  simp [invariantEnvelopingHom, invariantLieHom]

theorem enveloping_preserves (c : Certificate V)
    (N : @LieSubmodule ℂ (LieAlgebra.e₈ ℂ) V _ _ _ _ c.lieRingModule)
    (u : UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) {v : V}
    (hv : v ∈ N) :
    UniversalEnvelopingAlgebra.lift ℂ c.toLieHom u v ∈ N := by
  have hu := DFunLike.congr_fun (c.invariantEnvelopingHom_val N) u
  rw [← hu]
  exact (c.invariantEnvelopingHom N u).property v hv

/-- Evaluation of the enveloping-algebra action at one vector. -/
noncomputable def orbitMap (c : Certificate V) (v : V) :
    UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ) →ₗ[ℂ] V where
  toFun u := UniversalEnvelopingAlgebra.lift ℂ c.toLieHom u v
  map_add' x y := by simp
  map_smul' r x := by simp

@[simp]
theorem orbitMap_apply (c : Certificate V)
    (u : UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (v : V) :
    c.orbitMap v u = UniversalEnvelopingAlgebra.lift ℂ c.toLieHom u v :=
  rfl

/-- A representation is irreducible if every nonzero vector is cyclic for the
enveloping-algebra action. -/
theorem isIrreducible_of_cyclic (c : Certificate V) [Nontrivial V]
    (cyclic : ∀ v : V, v ≠ 0 → Function.Surjective (c.orbitMap v)) :
    @LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V _ _ _ _ c.lieRingModule := by
  letI := c.lieRingModule
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  have hN' : (N : Submodule ℂ V) ≠ ⊥ := by
    intro h
    apply hN
    apply LieSubmodule.toSubmodule_injective
    simpa using h
  obtain ⟨n, hn, hn0⟩ := (N : Submodule ℂ V).ne_bot_iff.mp hN'
  apply top_unique
  intro v _
  obtain ⟨u, hu⟩ := cyclic n hn0 v
  rw [← hu]
  exact c.enveloping_preserves N u hn

/-- A highest-weight-style cyclicity criterion. It is enough that one vector
is cyclic and that every nonzero vector can be moved to it. -/
theorem isIrreducible_of_cyclic_reachable (c : Certificate V) [Nontrivial V]
    (v₀ : V) (cyclic : Function.Surjective (c.orbitMap v₀))
    (reachable : ∀ v : V, v ≠ 0 → ∃ u, c.orbitMap v u = v₀) :
    @LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V _ _ _ _ c.lieRingModule := by
  apply c.isIrreducible_of_cyclic
  intro v hv y
  obtain ⟨u, hu⟩ := reachable v hv
  obtain ⟨a, ha⟩ := cyclic y
  change UniversalEnvelopingAlgebra.lift ℂ c.toLieHom u v = v₀ at hu
  change UniversalEnvelopingAlgebra.lift ℂ c.toLieHom a v₀ = y at ha
  refine ⟨a * u, ?_⟩
  change UniversalEnvelopingAlgebra.lift ℂ c.toLieHom (a * u) v = y
  rw [map_mul, Module.End.mul_apply, hu, ha]

/-- Burnside-style criterion: if the enveloping algebra realizes every linear
endomorphism, then the certified representation is irreducible. -/
theorem isIrreducible_of_enveloping_surjective (c : Certificate V) [Nontrivial V]
    (hsurj : Function.Surjective
      (UniversalEnvelopingAlgebra.lift ℂ c.toLieHom)) :
    @LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V _ _ _ _ c.lieRingModule := by
  letI := c.lieRingModule
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  have hN' : (N : Submodule ℂ V) ≠ ⊥ := by
    intro h
    apply hN
    apply LieSubmodule.toSubmodule_injective
    simpa using h
  obtain ⟨n, hn, hn0⟩ := (N : Submodule ℂ V).ne_bot_iff.mp hN'
  apply top_unique
  intro v _
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hn0
  let f : Module.End ℂ V := φ.smulRight v
  obtain ⟨u, hu⟩ := hsurj f
  have huv := c.enveloping_preserves N u hn
  rw [hu] at huv
  simpa [f, hφ] using huv

end Certificate

end Submission.SerreAction
