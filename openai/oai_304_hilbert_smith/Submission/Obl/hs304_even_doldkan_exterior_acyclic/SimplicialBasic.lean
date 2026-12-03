import Mathlib

set_option linter.unusedVariables false

/-!
# Basic homology of simplicial rational vector spaces

Notation and elementary lemmas for the homology of the alternating face map
complex of a simplicial object in `ModuleCat ℚ`: functoriality, invariance
under combinatorial simplicial homotopies, tensoring homotopies with a fixed
object, exactness of tensoring, and the connecting isomorphism of a short exact
sequence whose middle term is acyclic.
-/

namespace Submission.Obl.hs304_even_doldkan_exterior_acyclic

open CategoryTheory MonoidalCategory Limits Opposite
open scoped Simplicial

/-- Simplicial rational vector spaces. -/
abbrev SMod := SimplicialObject (ModuleCat.{0} ℚ)

/-- The alternating face map complex functor on simplicial rational vector spaces. -/
noncomputable abbrev altF : SMod ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)

/-- The homology (= homotopy groups) of a simplicial rational vector space. -/
noncomputable abbrev H (X : SMod) (q : ℕ) : ModuleCat.{0} ℚ := (altF.obj X).homology q

/-- The map induced on homology. -/
noncomputable abbrev Hmap {X Y : SMod} (f : X ⟶ Y) (q : ℕ) : H X q ⟶ H Y q :=
  HomologicalComplex.homologyMap (altF.map f) q

@[simp] lemma Hmap_id (X : SMod) (q : ℕ) : Hmap (𝟙 X) q = 𝟙 _ := by
  simp [Hmap]

lemma Hmap_comp {X Y Z : SMod} (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℕ) :
    Hmap (f ≫ g) q = Hmap f q ≫ Hmap g q := by
  simp [Hmap, HomologicalComplex.homologyMap_comp]

lemma Hmap_add {X Y : SMod} (f g : X ⟶ Y) (q : ℕ) :
    Hmap (f + g) q = Hmap f q + Hmap g q := by
  simp [Hmap, Functor.map_add, HomologicalComplex.homologyMap_add]

lemma Hmap_neg {X Y : SMod} (f : X ⟶ Y) (q : ℕ) :
    Hmap (-f) q = -Hmap f q := by
  simp [Hmap, Functor.map_neg, HomologicalComplex.homologyMap_neg]

@[simp] lemma Hmap_zero (X Y : SMod) (q : ℕ) : Hmap (0 : X ⟶ Y) q = 0 := by
  simp [Hmap]

lemma Hmap_nsmul {X Y : SMod} (f : X ⟶ Y) (k : ℕ) (q : ℕ) :
    Hmap (k • f) q = k • Hmap f q := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Hmap_add, ih, succ_nsmul]

/-- An isomorphism of simplicial objects induces an isomorphism on homology. -/
noncomputable def Hiso {X Y : SMod} (e : X ≅ Y) (q : ℕ) : H X q ≅ H Y q :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso (altF.mapIso e)

@[simp] lemma Hiso_hom {X Y : SMod} (e : X ≅ Y) (q : ℕ) : (Hiso e q).hom = Hmap e.hom q := rfl
@[simp] lemma Hiso_inv {X Y : SMod} (e : X ≅ Y) (q : ℕ) : (Hiso e q).inv = Hmap e.inv q := rfl

/-- Combinatorially homotopic maps induce the same map on homology. -/
lemma Hmap_eq_of_homotopy {X Y : SMod} {f g : X ⟶ Y}
    (h : SimplicialObject.Homotopy f g) (q : ℕ) : Hmap f q = Hmap g q :=
  (h.toChainHomotopy).homologyMap_eq q

/-- A simplicial rational vector space is acyclic when all its homology vanishes. -/
def Acyclic (X : SMod) : Prop := ∀ q, IsZero (H X q)

lemma acyclic_of_homotopy {X : SMod} (h : SimplicialObject.Homotopy (𝟙 X) 0) : Acyclic X := by
  intro q
  rw [IsZero.iff_id_eq_zero]
  simpa using Hmap_eq_of_homotopy h q

lemma acyclic_of_homotopy' {X : SMod} (h : SimplicialObject.Homotopy 0 (𝟙 X)) : Acyclic X := by
  intro q
  rw [IsZero.iff_id_eq_zero]
  simpa using (Hmap_eq_of_homotopy h q).symm

lemma acyclic_of_iso {X Y : SMod} (e : X ≅ Y) (h : Acyclic X) : Acyclic Y :=
  fun q => (h q).of_iso (Hiso e q).symm

/-- A short complex in a functor category is short exact if it is so pointwise. -/
lemma shortExact_of_evaluation {J A : Type*} [Category J] [Category A] [Abelian A]
    (S : ShortComplex (J ⥤ A))
    (h : ∀ j, (S.map ((evaluation J A).obj j)).ShortExact) : S.ShortExact := by
  have hf : ∀ j, Mono (S.f.app j) := fun j => (h j).mono_f
  have hg : ∀ j, Epi (S.g.app j) := fun j => (h j).epi_g
  have : Mono S.f := NatTrans.mono_of_mono_app _
  have : Epi S.g := NatTrans.epi_of_epi_app _
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro j
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h j).exact).of_iso
    (S.mapHomologyIso ((evaluation J A).obj j)).symm

/-- The alternating face map complex functor preserves short exact sequences. -/
lemma shortExact_altF {S : ShortComplex SMod} (hS : S.ShortExact) :
    (S.map altF).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact hS.map_of_exact ((evaluation _ _).obj (op ⦋n⦌))

/-- The pointwise monoidal structure on simplicial rational vector spaces is preadditive. -/
scoped instance : MonoidalPreadditive SMod where
  whiskerLeft_zero {B X Y} := NatTrans.ext (funext fun n =>
    MonoidalPreadditive.whiskerLeft_zero (C := ModuleCat.{0} ℚ) (X := B.obj n))
  zero_whiskerRight {B X Y} := NatTrans.ext (funext fun n =>
    MonoidalPreadditive.zero_whiskerRight (C := ModuleCat.{0} ℚ) (X := B.obj n))
  whiskerLeft_add {B X Y} f g := NatTrans.ext (funext fun n =>
    MonoidalPreadditive.whiskerLeft_add (C := ModuleCat.{0} ℚ) (X := B.obj n) (f.app n) (g.app n))
  add_whiskerRight {B X Y} f g := NatTrans.ext (funext fun n =>
    MonoidalPreadditive.add_whiskerRight (C := ModuleCat.{0} ℚ) (Z := Y.obj n) (f.app n) (g.app n))

/-- Tensoring on the left preserves short exact sequences of simplicial rational vector spaces. -/
lemma shortExact_tensorLeft {S : ShortComplex SMod} (hS : S.ShortExact) (B : SMod) :
    (S.map (tensorLeft B)).ShortExact := by
  apply shortExact_of_evaluation
  intro n
  exact (hS.map_of_exact ((evaluation _ _).obj n)).map_of_exact (tensorLeft (B.obj n))

/-- Tensoring on the right preserves short exact sequences of simplicial rational vector spaces. -/
lemma shortExact_tensorRight {S : ShortComplex SMod} (hS : S.ShortExact) (B : SMod) :
    (S.map (tensorRight B)).ShortExact := by
  apply shortExact_of_evaluation
  intro n
  exact (hS.map_of_exact ((evaluation _ _).obj n)).map_of_exact (tensorRight (B.obj n))

/-- The connecting morphism `H (X₃) (q+1) ⟶ H (X₁) q` of a short exact sequence. -/
noncomputable def connecting {S : ShortComplex SMod} (hS : S.ShortExact) (q : ℕ) :
    H S.X₃ (q + 1) ⟶ H S.X₁ q :=
  (shortExact_altF hS).δ (q + 1) q (by simp)

/-- The connecting isomorphism of a short exact sequence with acyclic middle term. -/
noncomputable def connectingIso {S : ShortComplex SMod} (hS : S.ShortExact)
    (h : Acyclic S.X₂) (q : ℕ) : H S.X₃ (q + 1) ≅ H S.X₁ q :=
  (shortExact_altF hS).δIso (q + 1) q (by simp) (h (q + 1)) (h q)

@[simp] lemma connectingIso_hom {S : ShortComplex SMod} (hS : S.ShortExact)
    (h : Acyclic S.X₂) (q : ℕ) : (connectingIso hS h q).hom = connecting hS q := rfl

/-- Naturality of the connecting morphism. -/
lemma connecting_naturality {S₁ S₂ : ShortComplex SMod} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (q : ℕ) :
    connecting hS₁ q ≫ Hmap φ.τ₁ q = Hmap φ.τ₃ (q + 1) ≫ connecting hS₂ q :=
  HomologicalComplex.HomologySequence.δ_naturality (altF.mapShortComplex.map φ)
    (shortExact_altF hS₁) (shortExact_altF hS₂) (q + 1) q (by simp)

/-! ### Tensoring combinatorial homotopies -/

/-- Tensoring a combinatorial simplicial homotopy on the right with an object. -/
noncomputable def homotopyWhiskerRight {X Y : SMod} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) (B : SMod) :
    SimplicialObject.Homotopy (f ▷ B) (g ▷ B) where
  h i := H.h i ⊗ₘ B.σ i
  h_zero_comp_δ_zero n := by
    change (H.h 0 ⊗ₘ B.σ 0) ≫ (Y.δ 0 ⊗ₘ B.δ 0) = g.app _ ▷ B.obj _
    rw [tensorHom_comp_tensorHom, H.h_zero_comp_δ_zero]
    have := B.δ_comp_σ_self (n := n) (i := 0)
    simp only [Fin.castSucc_zero] at this
    rw [this, tensorHom_id]
  h_last_comp_δ_last n := by
    change (H.h (Fin.last n) ⊗ₘ B.σ (Fin.last n)) ≫
      (Y.δ (Fin.last (n+1)) ⊗ₘ B.δ (Fin.last (n+1))) = f.app _ ▷ B.obj _
    rw [tensorHom_comp_tensorHom, H.h_last_comp_δ_last]
    have := B.δ_comp_σ_succ (n := n) (i := Fin.last n)
    simp only [Fin.succ_last] at this
    rw [this, tensorHom_id]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change (H.h j.succ ⊗ₘ B.σ j.succ) ≫ (Y.δ i.castSucc ⊗ₘ B.δ i.castSucc) =
      (X.δ i ⊗ₘ B.δ i) ≫ (H.h j ⊗ₘ B.σ j)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      H.h_succ_comp_δ_castSucc_of_lt i j hij, B.δ_comp_σ_of_le hij]
  h_succ_comp_δ_castSucc_succ j := by
    change (H.h j.succ ⊗ₘ B.σ j.succ) ≫ (Y.δ j.castSucc.succ ⊗ₘ B.δ j.castSucc.succ) =
      (H.h j.castSucc ⊗ₘ B.σ j.castSucc) ≫ (Y.δ j.castSucc.succ ⊗ₘ B.δ j.castSucc.succ)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, H.h_succ_comp_δ_castSucc_succ j]
    congr 1
    rw [B.δ_comp_σ_self' (by simp), B.δ_comp_σ_succ]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change (H.h j.castSucc ⊗ₘ B.σ j.castSucc) ≫ (Y.δ i.succ ⊗ₘ B.δ i.succ) =
      (X.δ i ⊗ₘ B.δ i) ≫ (H.h j ⊗ₘ B.σ j)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      H.h_castSucc_comp_δ_succ_of_lt i j hji, B.δ_comp_σ_of_gt hji]
  h_comp_σ_castSucc_of_le i j hij := by
    change (H.h j ⊗ₘ B.σ j) ≫ (Y.σ i.castSucc ⊗ₘ B.σ i.castSucc) =
      (X.σ i ⊗ₘ B.σ i) ≫ (H.h j.succ ⊗ₘ B.σ j.succ)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      H.h_comp_σ_castSucc_of_le i j hij, B.σ_comp_σ hij]
  h_comp_σ_succ_of_lt i j hji := by
    change (H.h j ⊗ₘ B.σ j) ≫ (Y.σ i.succ ⊗ₘ B.σ i.succ) =
      (X.σ i ⊗ₘ B.σ i) ≫ (H.h j.castSucc ⊗ₘ B.σ j.castSucc)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      H.h_comp_σ_succ_of_lt i j hji, ← B.σ_comp_σ hji]

/-- Tensoring a combinatorial simplicial homotopy on the left with an object. -/
noncomputable def homotopyWhiskerLeft (B : SMod) {X Y : SMod} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) :
    SimplicialObject.Homotopy (B ◁ f) (B ◁ g) where
  h i := B.σ i ⊗ₘ H.h i
  h_zero_comp_δ_zero n := by
    change (B.σ 0 ⊗ₘ H.h 0) ≫ (B.δ 0 ⊗ₘ Y.δ 0) = B.obj _ ◁ g.app _
    rw [tensorHom_comp_tensorHom, H.h_zero_comp_δ_zero]
    have := B.δ_comp_σ_self (n := n) (i := 0)
    simp only [Fin.castSucc_zero] at this
    rw [this, id_tensorHom]
  h_last_comp_δ_last n := by
    change (B.σ (Fin.last n) ⊗ₘ H.h (Fin.last n)) ≫
      (B.δ (Fin.last (n+1)) ⊗ₘ Y.δ (Fin.last (n+1))) = B.obj _ ◁ f.app _
    rw [tensorHom_comp_tensorHom, H.h_last_comp_δ_last]
    have := B.δ_comp_σ_succ (n := n) (i := Fin.last n)
    simp only [Fin.succ_last] at this
    rw [this, id_tensorHom]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change (B.σ j.succ ⊗ₘ H.h j.succ) ≫ (B.δ i.castSucc ⊗ₘ Y.δ i.castSucc) =
      (B.δ i ⊗ₘ X.δ i) ≫ (B.σ j ⊗ₘ H.h j)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      H.h_succ_comp_δ_castSucc_of_lt i j hij, B.δ_comp_σ_of_le hij]
  h_succ_comp_δ_castSucc_succ j := by
    change (B.σ j.succ ⊗ₘ H.h j.succ) ≫ (B.δ j.castSucc.succ ⊗ₘ Y.δ j.castSucc.succ) =
      (B.σ j.castSucc ⊗ₘ H.h j.castSucc) ≫ (B.δ j.castSucc.succ ⊗ₘ Y.δ j.castSucc.succ)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, H.h_succ_comp_δ_castSucc_succ j]
    congr 1
    rw [B.δ_comp_σ_self' (by simp), B.δ_comp_σ_succ]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change (B.σ j.castSucc ⊗ₘ H.h j.castSucc) ≫ (B.δ i.succ ⊗ₘ Y.δ i.succ) =
      (B.δ i ⊗ₘ X.δ i) ≫ (B.σ j ⊗ₘ H.h j)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      H.h_castSucc_comp_δ_succ_of_lt i j hji, B.δ_comp_σ_of_gt hji]
  h_comp_σ_castSucc_of_le i j hij := by
    change (B.σ j ⊗ₘ H.h j) ≫ (B.σ i.castSucc ⊗ₘ Y.σ i.castSucc) =
      (B.σ i ⊗ₘ X.σ i) ≫ (B.σ j.succ ⊗ₘ H.h j.succ)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      H.h_comp_σ_castSucc_of_le i j hij, B.σ_comp_σ hij]
  h_comp_σ_succ_of_lt i j hji := by
    change (B.σ j ⊗ₘ H.h j) ≫ (B.σ i.succ ⊗ₘ Y.σ i.succ) =
      (B.σ i ⊗ₘ X.σ i) ≫ (B.σ j.castSucc ⊗ₘ H.h j.castSucc)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      H.h_comp_σ_succ_of_lt i j hji, ← B.σ_comp_σ hji]

/-- If `X` is contractible (a homotopy from `0` to `𝟙 X`), then so is `B ⊗ X`. -/
lemma acyclic_tensorLeft_of_homotopy (B : SMod) {X : SMod}
    (h : SimplicialObject.Homotopy 0 (𝟙 X)) : Acyclic (B ⊗ X) := by
  apply acyclic_of_homotopy'
  simpa using homotopyWhiskerLeft B h

/-- If `X` is contractible (a homotopy from `0` to `𝟙 X`), then so is `X ⊗ B`. -/
lemma acyclic_tensorRight_of_homotopy {X : SMod}
    (h : SimplicialObject.Homotopy 0 (𝟙 X)) (B : SMod) : Acyclic (X ⊗ B) := by
  apply acyclic_of_homotopy'
  simpa using homotopyWhiskerRight h B

end Submission.Obl.hs304_even_doldkan_exterior_acyclic
