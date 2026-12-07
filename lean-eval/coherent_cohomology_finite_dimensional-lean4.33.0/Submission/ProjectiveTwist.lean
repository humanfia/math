import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TopCat

namespace Submission.ProjectiveTwist

noncomputable section

open AlgebraicGeometry.ProjectiveSpectrum

set_option backward.isDefEq.respectTransparency.types false

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

local notation3 "at₀ " x =>
  HomogeneousLocalization.AtPrime 𝒜
    (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))

local notation3 "at " x =>
  Localization
    ((HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x) : Ideal A).primeCompl)

def IsFraction (d : ℤ) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f : ∀ x : U, at x.1) : Prop :=
  f = 0 ∨ ∃ (m n : ℕ) (r : 𝒜 m) (s : 𝒜 n),
    ∃ hs : ∀ x : U, s.1 ∈ x.1.asHomogeneousIdeal.toIdeal.primeCompl,
      (m : ℤ) - n = d ∧
      ∀ x : U, f x = Localization.mk r.1 ⟨s.1, hs x⟩

def isFractionPrelocal (d : ℤ) :
    PrelocalPredicate fun x : ProjectiveSpectrum.top 𝒜 => at x where
  pred f := IsFraction 𝒜 d f
  res := by
    rintro V U i f (rfl | ⟨m, n, r, s, hs, hmn, hf⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨m, n, r, s, fun x => hs (i x), hmn, fun x => hf (i x)⟩

def isLocallyFraction (d : ℤ) :
    LocalPredicate fun x : ProjectiveSpectrum.top 𝒜 => at x :=
  (isFractionPrelocal 𝒜 d).sheafify

namespace IsFraction

lemma zero (d : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    IsFraction 𝒜 d (0 : ∀ x : U, at x.1) :=
  Or.inl rfl

lemma neg (d : ℤ) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f : ∀ x : U, at x.1) (hf : IsFraction 𝒜 d f) :
    IsFraction 𝒜 d (-f) := by
  rcases hf with rfl | ⟨m, n, r, s, hs, hmn, hf⟩
  · exact Or.inl (by simp)
  · refine Or.inr ⟨m, n, ⟨-r.1, neg_mem r.2⟩, s, hs, hmn, ?_⟩
    intro x
    rw [Pi.neg_apply, hf x, Localization.neg_mk]

lemma add (d : ℤ) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f g : ∀ x : U, at x.1) (hf : IsFraction 𝒜 d f)
    (hg : IsFraction 𝒜 d g) : IsFraction 𝒜 d (f + g) := by
  rcases hf with rfl | ⟨m₁, n₁, r₁, s₁, hs₁, hmn₁, hf⟩
  · rw [show (0 : ∀ x : U, at x.1) + g = g by ext; simp]
    exact hg
  rcases hg with rfl | ⟨m₂, n₂, r₂, s₂, hs₂, hmn₂, hg⟩
  · rw [show f + (0 : ∀ x : U, at x.1) = f by ext; simp]
    exact Or.inr ⟨m₁, n₁, r₁, s₁, hs₁, hmn₁, hf⟩
  have hdeg : m₁ + n₂ = m₂ + n₁ := by omega
  let numerator : 𝒜 (m₁ + n₂) :=
    ⟨s₁.1 * r₂.1 + s₂.1 * r₁.1,
      add_mem
        (by
          rw [hdeg, add_comm]
          exact SetLike.mul_mem_graded s₁.2 r₂.2)
        (add_comm n₂ m₁ ▸ SetLike.mul_mem_graded s₂.2 r₁.2)⟩
  let denominator : 𝒜 (n₁ + n₂) :=
    ⟨s₁.1 * s₂.1, SetLike.mul_mem_graded s₁.2 s₂.2⟩
  refine Or.inr ⟨m₁ + n₂, n₁ + n₂, numerator, denominator, ?_, ?_, ?_⟩
  · intro x
    exact x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem (hs₁ x) (hs₂ x)
  · omega
  · intro x
    rw [Pi.add_apply, hf x, hg x, Localization.add_mk]
    rfl

lemma smul (d : ℤ) {U V : Opens (ProjectiveSpectrum.top 𝒜)}
    (a : ∀ x : U, at₀ x.1) (f : ∀ x : V, at x.1)
    (ha : ProjectiveSpectrum.StructureSheaf.IsFraction a)
    (hf : IsFraction 𝒜 d f) :
    IsFraction 𝒜 d
      (fun x : (U ⊓ V : Opens (ProjectiveSpectrum.top 𝒜)) =>
        (a ⟨x.1, x.2.1⟩).val * f ⟨x.1, x.2.2⟩) := by
  rcases hf with rfl | ⟨m, n, r, s, hs, hmn, hf⟩
  · exact Or.inl (funext fun _ => mul_zero _)
  rcases ha with ⟨j, q, t, ht, ha⟩
  let numerator : 𝒜 (j + m) :=
    ⟨q.1 * r.1, SetLike.mul_mem_graded q.2 r.2⟩
  let denominator : 𝒜 (j + n) :=
    ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩
  refine Or.inr ⟨j + m, j + n, numerator, denominator, ?_, ?_, ?_⟩
  · intro x
    exact x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
      (ht ⟨x.1, x.2.1⟩) (hs ⟨x.1, x.2.2⟩)
  · omega
  · intro x
    change (a ⟨x.1, x.2.1⟩).val * f ⟨x.1, x.2.2⟩ = _
    rw [ha ⟨x.1, x.2.1⟩, hf ⟨x.1, x.2.2⟩,
      HomogeneousLocalization.val_mk, Localization.mk_mul]
    rfl

lemma mul (d e : ℤ) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f g : ∀ x : U, at x.1) (hf : IsFraction 𝒜 d f)
    (hg : IsFraction 𝒜 e g) : IsFraction 𝒜 (d + e) (f * g) := by
  rcases hf with rfl | ⟨m₁, n₁, r₁, s₁, hs₁, hmn₁, hf⟩
  · exact Or.inl (by ext; simp)
  rcases hg with rfl | ⟨m₂, n₂, r₂, s₂, hs₂, hmn₂, hg⟩
  · exact Or.inl (by ext; simp)
  let numerator : 𝒜 (m₁ + m₂) :=
    ⟨r₁.1 * r₂.1, SetLike.mul_mem_graded r₁.2 r₂.2⟩
  let denominator : 𝒜 (n₁ + n₂) :=
    ⟨s₁.1 * s₂.1, SetLike.mul_mem_graded s₁.2 s₂.2⟩
  refine Or.inr ⟨m₁ + m₂, n₁ + n₂, numerator, denominator, ?_, ?_, ?_⟩
  · intro x
    exact x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem (hs₁ x) (hs₂ x)
  · omega
  · intro x
    rw [Pi.mul_apply, hf x, hg x, Localization.mk_mul]
    rfl

end IsFraction

lemma isLocallyFraction_zero (d : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    (isLocallyFraction 𝒜 d).pred (0 : ∀ x : U, at x.1) :=
  PrelocalPredicate.sheafifyOf (IsFraction.zero 𝒜 d U)

lemma isLocallyFraction_neg (d : ℤ) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f : ∀ x : U, at x.1) (hf : (isLocallyFraction 𝒜 d).pred f) :
    (isLocallyFraction 𝒜 d).pred (-f) :=
  (isFractionPrelocal 𝒜 d).sheafify_inductionOn' (fun x => -x)
    (fun hf => IsFraction.neg 𝒜 d _ hf) hf

lemma isLocallyFraction_add (d : ℤ) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f g : ∀ x : U, at x.1) (hf : (isLocallyFraction 𝒜 d).pred f)
    (hg : (isLocallyFraction 𝒜 d).pred g) :
    (isLocallyFraction 𝒜 d).pred (f + g) :=
  (isFractionPrelocal 𝒜 d).sheafify_inductionOn₂'
    (isFractionPrelocal 𝒜 d) (isFractionPrelocal 𝒜 d) (fun x y => x + y)
      (fun {U V} {a b} ha hb =>
        IsFraction.add 𝒜 d _ _
          ((isFractionPrelocal 𝒜 d).res (Opens.infLELeft U V) a ha)
          ((isFractionPrelocal 𝒜 d).res (Opens.infLERight U V) b hb)) hf hg

lemma isLocallyFraction_smul (d : ℤ) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (a : ∀ x : U, at₀ x.1) (f : ∀ x : U, at x.1)
    (ha : ProjectiveSpectrum.StructureSheaf.isLocallyFraction 𝒜 |>.pred a)
    (hf : (isLocallyFraction 𝒜 d).pred f) :
    (isLocallyFraction 𝒜 d).pred (fun x => (a x).val * f x) :=
  (ProjectiveSpectrum.StructureSheaf.isFractionPrelocal 𝒜).sheafify_inductionOn₂'
    (isFractionPrelocal 𝒜 d) (isFractionPrelocal 𝒜 d)
      (fun a f => a.val * f)
      (fun ha hf => IsFraction.smul 𝒜 d _ _ ha hf) ha hf

lemma isLocallyFraction_mul (d e : ℤ)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f g : ∀ x : U, at x.1) (hf : (isLocallyFraction 𝒜 d).pred f)
    (hg : (isLocallyFraction 𝒜 e).pred g) :
    (isLocallyFraction 𝒜 (d + e)).pred (f * g) :=
  (isFractionPrelocal 𝒜 d).sheafify_inductionOn₂'
    (isFractionPrelocal 𝒜 e) (isFractionPrelocal 𝒜 (d + e))
      (fun x y => x * y)
      (fun {U V} {a b} ha hb =>
        IsFraction.mul 𝒜 d e _ _
          ((isFractionPrelocal 𝒜 d).res (Opens.infLELeft U V) a ha)
          ((isFractionPrelocal 𝒜 e).res (Opens.infLERight U V) b hb)) hf hg

def sectionsAddSubgroup (d : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    AddSubgroup (∀ x : U.unop, at x.1) where
  carrier := {f | (isLocallyFraction 𝒜 d).pred f}
  zero_mem' := isLocallyFraction_zero 𝒜 d U.unop
  add_mem' := fun hf hg => isLocallyFraction_add 𝒜 d _ _ hf hg
  neg_mem' := fun hf => isLocallyFraction_neg 𝒜 d _ hf

abbrev Sections (d : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :=
  sectionsAddSubgroup 𝒜 d U

instance sectionsSMul (d : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    SMul (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U)
      (Sections 𝒜 d U) where
  smul a f := ⟨fun x => (a.1 x).val * f.1 x,
    isLocallyFraction_smul 𝒜 d a.1 f.1 a.2 f.2⟩

instance sectionsDistribMulAction (d : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    DistribMulAction
      (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U)
      (Sections 𝒜 d U) where
  one_smul f := by
    apply Subtype.ext
    change (fun x => ((1 : (Proj.structureSheaf 𝒜).obj.obj U).1 x).val * f.1 x) = f.1
    funext x
    simp
  mul_smul a b f := by
    apply Subtype.ext
    change (fun x => ((a * b).1 x).val * f.1 x) =
      fun x => (a.1 x).val * ((b.1 x).val * f.1 x)
    funext x
    change (a.1 x * b.1 x).val * f.1 x =
      (a.1 x).val * ((b.1 x).val * f.1 x)
    rw [HomogeneousLocalization.val_mul]
    exact mul_assoc _ _ _
  smul_zero a := by
    apply Subtype.ext
    change (fun x => (a.1 x).val * (0 : ∀ x : U.unop, at x.1) x) = 0
    funext x
    simp
  smul_add a f g := by
    apply Subtype.ext
    change (fun x => (a.1 x).val * (f.1 + g.1) x) =
      (fun x => (a.1 x).val * f.1 x) + fun x => (a.1 x).val * g.1 x
    funext x
    simp [mul_add]

instance sectionsModule (d : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    Module (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U)
      (Sections 𝒜 d U) :=
  Module.mk
    (fun a b f => by
      apply Subtype.ext
      change (fun x => ((a + b).1 x).val * f.1 x) =
        (fun x => (a.1 x).val * f.1 x) + fun x => (b.1 x).val * f.1 x
      funext x
      change (a.1 x + b.1 x).val * f.1 x =
        (a.1 x).val * f.1 x + (b.1 x).val * f.1 x
      rw [HomogeneousLocalization.val_add, add_mul])
    (fun f => by
      apply Subtype.ext
      change (fun x => ((0 : (Proj.structureSheaf 𝒜).obj.obj U).1 x).val * f.1 x) = 0
      funext x
      simp)

instance sectionsModuleOp (d : ℤ)
    (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    Module (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj (op U))
      (Sections 𝒜 d (op U)) :=
  sectionsModule 𝒜 d (op U)

@[simp]
lemma sections_smul_apply (d : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (a : ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U)
    (f : Sections 𝒜 d U) (x : U.unop) :
    (a • f).1 x = (a.1 x).val * f.1 x :=
  rfl

def sectionsMul (d e : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (f : Sections 𝒜 d U) (g : Sections 𝒜 e U) :
    Sections 𝒜 (d + e) U :=
  ⟨f.1 * g.1, isLocallyFraction_mul 𝒜 d e f.1 g.1 f.2 g.2⟩

@[simp]
lemma sectionsMul_apply (d e : ℤ)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (f : Sections 𝒜 d U) (g : Sections 𝒜 e U) (x : U.unop) :
    (sectionsMul 𝒜 d e U f g).1 x = f.1 x * g.1 x :=
  rfl

def castSections {d e : ℤ} (h : d = e)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    Sections 𝒜 d U → Sections 𝒜 e U := by
  subst e
  exact id

@[simp]
lemma castSections_apply {d e : ℤ} (h : d = e)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (f : Sections 𝒜 d U) (x : U.unop) :
    (castSections 𝒜 h U f).1 x = f.1 x := by
  subst e
  rfl

def basicOpenPower (q : A)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (x : U) (n : ℕ) : x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
  (⟨q, hU x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl) ^ n

def generatorValue (d : ℤ) (q : A)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q) (x : U) :
    at x.1 :=
  Localization.mk (basicOpenPower 𝒜 q hU x d.toNat).1
    (basicOpenPower 𝒜 q hU x (-d).toNat)

def generatorSection (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q) :
    Sections 𝒜 d (op U) := by
  let numerator : 𝒜 d.toNat :=
    ⟨q ^ d.toNat, by simpa using SetLike.pow_mem_graded d.toNat hq⟩
  let denominator : 𝒜 (-d).toNat :=
    ⟨q ^ (-d).toNat, by simpa using SetLike.pow_mem_graded (-d).toNat hq⟩
  refine ⟨fun x => generatorValue 𝒜 d q hU x,
    PrelocalPredicate.sheafifyOf (Or.inr
      ⟨d.toNat, (-d).toNat, numerator, denominator, ?_, ?_, ?_⟩)⟩
  · intro x
    exact (basicOpenPower 𝒜 q hU x (-d).toNat).2
  · exact Int.toNat_sub_toNat_neg d
  · intro x
    rfl

@[simp]
lemma generatorSection_apply (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q) (x : U) :
    (generatorSection 𝒜 d q hq hU).1 x = generatorValue 𝒜 d q hU x :=
  rfl

lemma generatorValue_mul_neg (d : ℤ) (q : A)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q) (x : U) :
    generatorValue 𝒜 d q hU x * generatorValue 𝒜 (-d) q hU x = 1 := by
  change Localization.mk (basicOpenPower 𝒜 q hU x d.toNat).1
      (basicOpenPower 𝒜 q hU x (-d).toNat) *
    Localization.mk (basicOpenPower 𝒜 q hU x (-d).toNat).1
      (basicOpenPower 𝒜 q hU x (- -d).toNat) = 1
  simpa only [neg_neg, Localization.mk_eq_mk'] using
    (IsLocalization.mk'_mul_mk'_eq_one
      (basicOpenPower 𝒜 q hU x d.toNat)
      (basicOpenPower 𝒜 q hU x (-d).toNat))

noncomputable def trivializeToZero (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q) :
    Sections 𝒜 d (op U) →ₗ[
      ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj (op U)]
      Sections 𝒜 0 (op U) where
  toFun f := castSections 𝒜 (add_neg_cancel d) (op U)
    (sectionsMul 𝒜 d (-d) (op U) f
      (generatorSection 𝒜 (-d) q hq hU))
  map_add' f g := by
    apply Subtype.ext
    funext x
    simp [add_mul]
  map_smul' a f := by
    apply Subtype.ext
    funext x
    have hleft : (a • f).1 x = (a.1 x).val * f.1 x := rfl
    rw [castSections_apply, sectionsMul_apply, generatorSection_apply, hleft]
    have hright :
        ((RingHom.id _ a) • castSections 𝒜 (add_neg_cancel d) (op U)
          (sectionsMul 𝒜 d (-d) (op U) f
            (generatorSection 𝒜 (-d) q hq hU))).1 x =
          (a.1 x).val * (f.1 x * generatorValue 𝒜 (-d) q hU x) := by
      rw [sections_smul_apply, RingHom.id_apply, castSections_apply,
        sectionsMul_apply, generatorSection_apply]
    rw [hright, mul_assoc]

@[simp]
lemma trivializeToZero_apply (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (f : Sections 𝒜 d (op U)) (x : U) :
    ((trivializeToZero 𝒜 d q hq hU).toFun f).1 x =
      f.1 x * generatorValue 𝒜 (-d) q hU x := by
  exact castSections_apply 𝒜 (add_neg_cancel d) (op U) _ x

noncomputable def trivializeFromZero (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q) :
    Sections 𝒜 0 (op U) →ₗ[
      ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj (op U)]
      Sections 𝒜 d (op U) where
  toFun f := castSections 𝒜 (zero_add d) (op U)
    (sectionsMul 𝒜 0 d (op U) f
      (generatorSection 𝒜 d q hq hU))
  map_add' f g := by
    apply Subtype.ext
    funext x
    simp [add_mul]
  map_smul' a f := by
    apply Subtype.ext
    funext x
    have hleft : (a • f).1 x = (a.1 x).val * f.1 x := rfl
    rw [castSections_apply, sectionsMul_apply, generatorSection_apply, hleft]
    have hright :
        ((RingHom.id _ a) • castSections 𝒜 (zero_add d) (op U)
          (sectionsMul 𝒜 0 d (op U) f
            (generatorSection 𝒜 d q hq hU))).1 x =
          (a.1 x).val * (f.1 x * generatorValue 𝒜 d q hU x) := by
      rw [sections_smul_apply, RingHom.id_apply, castSections_apply,
        sectionsMul_apply, generatorSection_apply]
    rw [hright, mul_assoc]

@[simp]
lemma trivializeFromZero_apply (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (f : Sections 𝒜 0 (op U)) (x : U) :
    ((trivializeFromZero 𝒜 d q hq hU).toFun f).1 x =
      f.1 x * generatorValue 𝒜 d q hU x := by
  exact castSections_apply 𝒜 (zero_add d) (op U) _ x

noncomputable def trivializeLinearEquiv (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q) :
    Sections 𝒜 d (op U) ≃ₗ[
      ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj (op U)]
      Sections 𝒜 0 (op U) where
  __ := trivializeToZero 𝒜 d q hq hU
  invFun := trivializeFromZero 𝒜 d q hq hU
  left_inv f := by
    apply Subtype.ext
    funext x
    change (((trivializeFromZero 𝒜 d q hq hU).toFun
      ((trivializeToZero 𝒜 d q hq hU).toFun f)).1 x) = f.1 x
    rw [trivializeFromZero_apply, trivializeToZero_apply]
    rw [mul_assoc]
    have h := generatorValue_mul_neg 𝒜 (-d) q hU x
    simp only [neg_neg] at h
    rw [h, mul_one]
  right_inv f := by
    apply Subtype.ext
    funext x
    change (((trivializeToZero 𝒜 d q hq hU).toFun
      ((trivializeFromZero 𝒜 d q hq hU).toFun f)).1 x) = f.1 x
    rw [trivializeToZero_apply, trivializeFromZero_apply]
    rw [mul_assoc]
    have h := generatorValue_mul_neg 𝒜 d q hU x
    rw [h, mul_one]

def restriction (d : ℤ) {U V : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ}
    (i : U ⟶ V) :
    ModuleCat.of _ (Sections 𝒜 d U) ⟶
      (ModuleCat.restrictScalars
        (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).map i).hom).obj
          (ModuleCat.of _ (Sections 𝒜 d V)) :=
  ModuleCat.ofHom
    (X := ModuleCat.of
      (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U)
      (Sections 𝒜 d U))
    (Y := (ModuleCat.restrictScalars
      (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).map i).hom).obj
        (ModuleCat.of
          (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj V)
          (Sections 𝒜 d V)))
    { toFun := fun f => ⟨fun x => f.1 (i.unop x),
        (isLocallyFraction 𝒜 d).res i.unop f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma trivializeLinearEquiv_restriction (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U V : Opens (ProjectiveSpectrum.top 𝒜)} (k : V ⟶ U)
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (hV : V ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (s : Sections 𝒜 d (op U)) :
    trivializeLinearEquiv 𝒜 d q hq hV (restriction 𝒜 d k.op s) =
      restriction 𝒜 0 k.op (trivializeLinearEquiv 𝒜 d q hq hU s) := by
  apply Subtype.ext
  funext x
  change ((trivializeToZero 𝒜 d q hq hV).toFun
      (restriction 𝒜 d k.op s)).1 x =
    (restriction 𝒜 0 k.op
      ((trivializeToZero 𝒜 d q hq hU).toFun s)).1 x
  rw [trivializeToZero_apply]
  change s.1 (k x) * generatorValue 𝒜 (-d) q hV x =
    ((trivializeToZero 𝒜 d q hq hU).toFun s).1 (k x)
  rw [trivializeToZero_apply]
  rfl

def presheaf (d : ℤ) :
    PresheafOfModules ((Proj.structureSheaf 𝒜).obj ⋙
      forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of _ (Sections 𝒜 d U)
  map f := restriction 𝒜 d f
  map_id _ := by
    ext x
    change x = x
    rfl
  map_comp _ _ := by
    ext x
    simp only [restriction]
    rfl

lemma structureFraction_val {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (a : ∀ x : U, at₀ x.1)
    (ha : ProjectiveSpectrum.StructureSheaf.IsFraction a) :
    IsFraction 𝒜 0 (fun x => (a x).val) := by
  rcases ha with ⟨m, r, s, hs, ha⟩
  exact Or.inr ⟨m, m, r, s, (fun x => hs x), by omega,
    fun x => by
      change (a x).val = _
      rw [ha x, HomogeneousLocalization.val_mk]⟩

noncomputable instance structureSectionsModule
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    Module (((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U)
      ((Proj.structureSheaf 𝒜).obj.obj U) := by
  change Module ((Proj.structureSheaf 𝒜).obj.obj U)
    ((Proj.structureSheaf 𝒜).obj.obj U)
  infer_instance

def structureToZero (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    ((Proj.structureSheaf 𝒜).obj.obj U) →ₗ[
      ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U]
      Sections 𝒜 0 U where
  toFun a := ⟨fun x => (a.1 x).val, fun x => by
    obtain ⟨V, hx, i, ha⟩ := a.2 x
    exact ⟨V, hx, i, structureFraction_val 𝒜 _ ha⟩⟩
  map_add' _ _ := by
    apply Subtype.ext
    funext x
    exact HomogeneousLocalization.val_add _ _
  map_smul' _ _ := by
    apply Subtype.ext
    funext x
    exact HomogeneousLocalization.val_mul _ _

lemma exists_zeroLift {U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ}
    (s : Sections 𝒜 0 U) (x : U.unop) :
    ∃ z : at₀ x.1, z.val = s.1 x := by
  obtain ⟨V, hx, i, hs⟩ := s.2 x
  let xV : V := ⟨x.1, hx⟩
  rcases hs with hs | ⟨m, n, r, t, ht, hmn, hs⟩
  · refine ⟨0, ?_⟩
    have h := congrFun hs xV
    simpa [xV] using h.symm
  · have hmn' : m = n := by omega
    subst n
    refine ⟨HomogeneousLocalization.mk ⟨m, r, t, ht xV⟩, ?_⟩
    rw [HomogeneousLocalization.val_mk]
    simpa [xV] using (hs xV).symm

noncomputable def zeroLift {U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ}
    (s : Sections 𝒜 0 U) (x : U.unop) : at₀ x.1 :=
  (exists_zeroLift 𝒜 s x).choose

lemma zeroLift_val {U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ}
    (s : Sections 𝒜 0 U) (x : U.unop) :
    (zeroLift 𝒜 s x).val = s.1 x :=
  (exists_zeroLift 𝒜 s x).choose_spec

lemma zeroLift_isLocallyFraction
    {U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ}
    (s : Sections 𝒜 0 U) :
    (ProjectiveSpectrum.StructureSheaf.isLocallyFraction 𝒜).pred
      (fun x => zeroLift 𝒜 s x) := by
  intro x
  obtain ⟨V, hx, i, hs⟩ := s.2 x
  let xV : V := ⟨x.1, hx⟩
  refine ⟨V, hx, i, ?_⟩
  rcases hs with hs | ⟨m, n, r, t, ht, hmn, hs⟩
  · refine ⟨0, ⟨0, zero_mem _⟩, ⟨1, SetLike.one_mem_graded _⟩,
      (fun y h => y.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)), ?_⟩
    intro y
    apply HomogeneousLocalization.val_injective
      y.1.asHomogeneousIdeal.toIdeal.primeCompl
    rw [HomogeneousLocalization.val_mk, Localization.mk_zero]
    change (zeroLift 𝒜 s (i y)).val = 0
    rw [zeroLift_val]
    exact congrFun hs y
  · have hmn' : m = n := by omega
    subst n
    refine ⟨m, r, t, (fun y => ht y), ?_⟩
    intro y
    apply HomogeneousLocalization.val_injective
      y.1.asHomogeneousIdeal.toIdeal.primeCompl
    rw [zeroLift_val, HomogeneousLocalization.val_mk]
    exact hs y

noncomputable def zeroToStructure
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    Sections 𝒜 0 U →ₗ[
      ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U]
      ((Proj.structureSheaf 𝒜).obj.obj U) where
  toFun s := ⟨fun x => zeroLift 𝒜 s x, zeroLift_isLocallyFraction 𝒜 s⟩
  map_add' s t := by
    apply Proj.ext
    funext x
    apply HomogeneousLocalization.val_injective
      x.1.asHomogeneousIdeal.toIdeal.primeCompl
    change (zeroLift 𝒜 (s + t) x).val =
      (zeroLift 𝒜 s x + zeroLift 𝒜 t x).val
    rw [HomogeneousLocalization.val_add, zeroLift_val, zeroLift_val, zeroLift_val]
    rfl
  map_smul' a s := by
    apply Proj.ext
    funext x
    apply HomogeneousLocalization.val_injective
      x.1.asHomogeneousIdeal.toIdeal.primeCompl
    change (zeroLift 𝒜 (a • s) x).val =
      (a.1 x * zeroLift 𝒜 s x).val
    rw [HomogeneousLocalization.val_mul, zeroLift_val, zeroLift_val]
    rfl

noncomputable def zeroSectionsLinearEquiv
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ) :
    Sections 𝒜 0 U ≃ₗ[
      ((Proj.structureSheaf 𝒜).obj ⋙ forget₂ CommRingCat RingCat).obj U]
      ((Proj.structureSheaf 𝒜).obj.obj U) where
  __ := zeroToStructure 𝒜 U
  invFun := structureToZero 𝒜 U
  left_inv s := by
    apply Subtype.ext
    funext x
    exact zeroLift_val 𝒜 s x
  right_inv a := by
    apply Proj.ext
    funext x
    apply HomogeneousLocalization.val_injective
      x.1.asHomogeneousIdeal.toIdeal.primeCompl
    change (zeroLift 𝒜 (structureToZero 𝒜 U a) x).val = (a.1 x).val
    rw [zeroLift_val]
    rfl

lemma eq_zeroSections_smul_generator (d : ℤ) (q : A) (hq : q ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hU : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (s : Sections 𝒜 d (op U)) :
    let a : ↥(((Proj.structureSheaf 𝒜).obj ⋙
        forget₂ CommRingCat RingCat).obj (op U)) :=
      zeroSectionsLinearEquiv 𝒜 (op U)
        (trivializeLinearEquiv 𝒜 d q hq hU s)
    s = a • generatorSection 𝒜 d q hq hU := by
  dsimp only
  apply Subtype.ext
  funext x
  rw [sections_smul_apply, generatorSection_apply]
  change s.1 x =
    (zeroLift 𝒜 (trivializeLinearEquiv 𝒜 d q hq hU s) x).val *
      generatorValue 𝒜 d q hU x
  rw [zeroLift_val]
  change s.1 x =
    ((trivializeToZero 𝒜 d q hq hU).toFun s).1 x *
      generatorValue 𝒜 d q hU x
  rw [trivializeToZero_apply, mul_assoc,
    mul_comm (generatorValue 𝒜 (-d) q hU x),
    generatorValue_mul_neg, mul_one]

lemma zeroSectionsLinearEquiv_trivialize_change (d : ℤ)
    (q r : A) (hq : q ∈ 𝒜 1) (hr : r ∈ 𝒜 1)
    {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (hUq : U ≤ ProjectiveSpectrum.basicOpen 𝒜 q)
    (hUr : U ≤ ProjectiveSpectrum.basicOpen 𝒜 r)
    (s : Sections 𝒜 d (op U)) :
    zeroSectionsLinearEquiv 𝒜 (op U)
        (trivializeLinearEquiv 𝒜 d r hr hUr s) =
      zeroSectionsLinearEquiv 𝒜 (op U)
          (trivializeLinearEquiv 𝒜 d q hq hUq s) *
        zeroSectionsLinearEquiv 𝒜 (op U)
          (trivializeLinearEquiv 𝒜 d r hr hUr
            (generatorSection 𝒜 d q hq hUq)) := by
  let a : ↥(((Proj.structureSheaf 𝒜).obj ⋙
      forget₂ CommRingCat RingCat).obj (op U)) :=
    zeroSectionsLinearEquiv 𝒜 (op U)
      (trivializeLinearEquiv 𝒜 d q hq hUq s)
  have hs : s = a • generatorSection 𝒜 d q hq hUq := by
    simpa [a] using eq_zeroSections_smul_generator 𝒜 d q hq hUq s
  calc
    zeroSectionsLinearEquiv 𝒜 (op U)
        (trivializeLinearEquiv 𝒜 d r hr hUr s) =
      zeroSectionsLinearEquiv 𝒜 (op U)
        (trivializeLinearEquiv 𝒜 d r hr hUr
          (a • generatorSection 𝒜 d q hq hUq)) := by rw [← hs]
    _ = a • zeroSectionsLinearEquiv 𝒜 (op U)
        (trivializeLinearEquiv 𝒜 d r hr hUr
          (generatorSection 𝒜 d q hq hUq)) := by
      rw [map_smul, map_smul]
    _ = zeroSectionsLinearEquiv 𝒜 (op U)
          (trivializeLinearEquiv 𝒜 d q hq hUq s) *
        zeroSectionsLinearEquiv 𝒜 (op U)
          (trivializeLinearEquiv 𝒜 d r hr hUr
            (generatorSection 𝒜 d q hq hUq)) := by
      change zeroSectionsLinearEquiv 𝒜 (op U)
          (trivializeLinearEquiv 𝒜 d q hq hUq s) *
        zeroSectionsLinearEquiv 𝒜 (op U)
          (trivializeLinearEquiv 𝒜 d r hr hUr
            (generatorSection 𝒜 d q hq hUq)) = _
      rfl

lemma zeroSectionsLinearEquiv_restriction
    {U V : Opens (ProjectiveSpectrum.top 𝒜)} (k : V ⟶ U)
    (s : Sections 𝒜 0 (op U)) :
    zeroSectionsLinearEquiv 𝒜 (op V) (restriction 𝒜 0 k.op s) =
      (Proj.structureSheaf 𝒜).obj.map k.op
        (zeroSectionsLinearEquiv 𝒜 (op U) s) := by
  apply Proj.ext
  funext x
  apply HomogeneousLocalization.val_injective
    x.1.asHomogeneousIdeal.toIdeal.primeCompl
  change (zeroLift 𝒜 (restriction 𝒜 0 k.op s) x).val =
    (zeroLift 𝒜 s (k x)).val
  rw [zeroLift_val, zeroLift_val]
  rfl

noncomputable def zeroPresheafIso :
    presheaf 𝒜 0 ≅ (SheafOfModules.unit
      ((sheafCompose (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒜))
        (forget₂ CommRingCat RingCat)).obj (Proj.structureSheaf 𝒜))).val :=
  PresheafOfModules.isoMk
    (fun U => LinearEquiv.toModuleIso (zeroSectionsLinearEquiv 𝒜 U))
    (fun {U V} i => by
      ext s
      apply Proj.ext
      funext x
      apply HomogeneousLocalization.val_injective
        x.1.asHomogeneousIdeal.toIdeal.primeCompl
      change (zeroLift 𝒜 ((presheaf 𝒜 0).map i s) x).val =
        (zeroLift 𝒜 s (i.unop x)).val
      rw [zeroLift_val, zeroLift_val]
      rfl)

lemma presheaf_isSheaf (d : ℤ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒜))
      (presheaf 𝒜 d).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp
    (forget AddCommGrpCat) (presheaf 𝒜 d).presheaf).mpr
  exact TopCat.Presheaf.isSheaf_of_iso
    (F := (isLocallyFraction 𝒜 d |> subsheafToTypes).presheaf)
    (G := (presheaf 𝒜 d).presheaf ⋙ forget AddCommGrpCat)
    (NatIso.ofComponents (fun U =>
      ({ toFun := fun f => (⟨f.1, f.2⟩ :
            ((presheaf 𝒜 d).presheaf ⋙ forget AddCommGrpCat).obj U)
         invFun := fun f => (⟨f.1, f.2⟩ :
            (isLocallyFraction 𝒜 d |> subsheafToTypes).presheaf.obj U)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (isLocallyFraction 𝒜 d |> subsheafToTypes).presheaf.obj U ≃
          ((presheaf 𝒜 d).presheaf ⋙ forget AddCommGrpCat).obj U).toIso)
      (by intros; rfl))
    (isLocallyFraction 𝒜 d |> subsheafToTypes).property

def sheaf (d : ℤ) : (Proj 𝒜).Modules where
  val := presheaf 𝒜 d
  isSheaf := presheaf_isSheaf 𝒜 d

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def trivializeOverIso (d : ℤ) (q : A) (hq : q ∈ 𝒜 1) :
    (sheaf 𝒜 d).over (Proj.basicOpen 𝒜 q) ≅
      (sheaf 𝒜 0).over (Proj.basicOpen 𝒜 q) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk
      (fun U => LinearEquiv.toModuleIso
        (trivializeLinearEquiv 𝒜 d q hq (leOfHom U.unop.hom)))
      (fun {U V} i => by
        ext f
        apply Subtype.ext
        funext x
        change ((trivializeToZero 𝒜 d q hq (leOfHom V.unop.hom)).toFun
              (((sheaf 𝒜 d).over (Proj.basicOpen 𝒜 q)).val.map i f)).1 x =
          (((sheaf 𝒜 0).over (Proj.basicOpen 𝒜 q)).val.map i
            ((trivializeToZero 𝒜 d q hq (leOfHom U.unop.hom)).toFun f)).1 x
        rw [trivializeToZero_apply]
        change f.1 (i.unop.left x) *
            generatorValue 𝒜 (-d) q (leOfHom V.unop.hom) x =
          ((trivializeToZero 𝒜 d q hq (leOfHom U.unop.hom)).toFun f).1
            (i.unop.left x)
        rw [trivializeToZero_apply]
        change f.1 (i.unop.left x) *
            generatorValue 𝒜 (-d) q (leOfHom V.unop.hom) x =
          f.1 (i.unop.left x) *
            generatorValue 𝒜 (-d) q (leOfHom U.unop.hom) (i.unop.left x)
        rfl)

noncomputable def zeroSheafIso :
    sheaf 𝒜 0 ≅ SheafOfModules.unit (Proj 𝒜).ringCatSheaf where
  hom := ⟨(zeroPresheafIso 𝒜).hom⟩
  inv := ⟨(zeroPresheafIso 𝒜).inv⟩
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    exact (zeroPresheafIso 𝒜).hom_inv_id
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    exact (zeroPresheafIso 𝒜).inv_hom_id

end

end Submission.ProjectiveTwist
