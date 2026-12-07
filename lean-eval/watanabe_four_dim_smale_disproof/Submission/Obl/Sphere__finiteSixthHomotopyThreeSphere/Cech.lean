import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Resolution

/-! # Finite generation descends along a simplicial Čech resolution -/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Cech

open CategoryTheory Limits Opposite SSet AlgebraicTopology
open scoped Simplicial

noncomputable section

variable {E B : SSet.{0}} (p : E ⟶ B)

/-- A base simplex together with an ordered family of lifts of that simplex. -/
structure Family (d : SimplexCategoryᵒᵖ) (m : ℕ) where
  base : B.obj d
  lifts : Fin m → E.obj d
  above : ∀ i, p.app d (lifts i) = base

theorem Family.ext {d m} {x y : Family p d m} (h : x.base = y.base)
    (h' : ∀ i, x.lifts i = y.lifts i) : x = y := by
  cases x
  cases y
  congr 1
  exact funext h'

/-- The fiber power with `m` ordered entries. Zero entries give the base. -/
abbrev level (m : ℕ) : SSet.{0} where
  obj d := Family p d m
  map {d e} θ := ↾fun x ↦ ⟨B.map θ x.base, fun i ↦ E.map θ (x.lifts i), fun i ↦
    (p.naturality_apply θ (x.lifts i)).trans (congrArg (B.map θ) (x.above i))⟩
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Family.ext p (Functor.map_id_apply ..) (fun i ↦ Functor.map_id_apply ..)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Family.ext p (Functor.map_comp_apply ..) (fun i ↦ Functor.map_comp_apply ..)

def emptyIso : level p 0 ≅ B where
  hom := { app _ := ↾fun x ↦ x.base, naturality _ _ _ := rfl }
  inv := { app _ := ↾fun x ↦ ⟨x, Fin.elim0, fun i ↦ i.elim0⟩
           naturality _ _ _ := by
             apply ConcreteCategory.hom_ext
             intro x
             exact Family.ext p rfl (fun i ↦ i.elim0) }
  hom_inv_id := by
    ext d x : 4
    exact Family.ext p rfl (fun i ↦ i.elim0)

def restrict {m l : ℕ} (u : Fin m → Fin l) : level p l ⟶ level p m where
  app _ := ↾fun x ↦ ⟨x.base, fun i ↦ x.lifts (u i), fun i ↦ x.above (u i)⟩
  naturality _ _ _ := rfl

abbrev face {m : ℕ} (i : Fin (m+1)) := restrict p i.succAbove

def nerve : SimplicialObject SSet.{0} where
  obj d := level p (d.unop.len+1)
  map θ := restrict p θ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private def boundary (m : ℕ) : (level p (m+1)).chainComplex R ⟶ (level p m).chainComplex R :=
  ∑ i : Fin (m+1), (-1 : ℤ)^i.val • SSet.chainComplexMap (face p i) R

private theorem boundary_boundary (m : ℕ) : boundary p (m+1) ≫ boundary p m = 0 := by
  cases m with
  | zero =>
    simp only [boundary, Nat.reduceAdd, Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul,
      Fin.val_one, pow_one, neg_one_zsmul, Preadditive.add_comp, Preadditive.neg_comp]
    rw [← sub_eq_add_neg, sub_eq_zero]
    change ((SSet.chainComplexFunctor _).obj R).map _ ≫ _ = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg
    ext d x : 4
    exact Family.ext p rfl (fun i ↦ i.elim0)
  | succ k =>
    exact AlternatingFaceMapComplex.d_squared (nerve p ⋙ (SSet.chainComplexFunctor _).obj R) k

private theorem boundary_f (m n : ℕ) :
    (boundary p m).f n = ∑ i : Fin (m+1), (-1 : ℤ)^i.val • (SSet.chainComplexMap (face p i) R).f n := by
  let ev := HomologicalComplex.Hom.fAddMonoidHom (C₁ := (level p (m+1)).chainComplex R)
    (C₂ := (level p m).chainComplex R) n
  change ev (∑ _, _) = _
  simp only [map_sum, map_zsmul]
  rfl

private theorem ι_boundary {m n : ℕ} (x : (level p (m+1)) _⦋n⦌) :
    (level p (m+1)).ιChainComplex x ≫ (boundary p m).f n =
      ∑ i : Fin (m+1), (-1 : ℤ)^i.val • (level p m).ιChainComplex ((face p i).app _ x) := by
  simp only [boundary_f, Preadditive.comp_sum, Preadditive.comp_zsmul, SSet.ι_chainComplexMap_f]

variable (hp : ∀ d, Function.Surjective (p.app d))

private def prepend {m : ℕ} {d : SimplexCategoryᵒᵖ} (x : Family p d m) : Family p d (m+1) :=
  ⟨x.base, Fin.cons ((hp d x.base).choose) x.lifts, Fin.forall_fin_succ.mpr
    ⟨(hp d x.base).choose_spec, x.above⟩⟩

private def extra (m n : ℕ) : ((level p m).chainComplex R).X n ⟶ ((level p (m+1)).chainComplex R).X n :=
  Sigma.desc fun x ↦ (level p (m+1)).ιChainComplex (prepend p hp x)

private theorem ι_extra {m n : ℕ} (x : (level p m) _⦋n⦌) :
    (level p m).ιChainComplex x ≫ extra p hp m n = (level p (m+1)).ιChainComplex (prepend p hp x) :=
  Sigma.ι_comp_desc _ x

private theorem face_zero_prepend {d m} (x : Family p d m) :
    (face p (0 : Fin (m+1))).app d (prepend p hp x) = x := by
  apply Family.ext p
  · rfl
  intro i
  simp [face, restrict, prepend]

private theorem face_succ_prepend {d m} (x : Family p d (m+1)) (i : Fin (m+1)) :
    (face p i.succ).app d (prepend p hp x) = prepend p hp ((face p i).app d x) := by
  apply Family.ext p
  · rfl
  intro j
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    simp [face, restrict, prepend, Fin.succ_succAbove_succ]

private theorem contraction (m n : ℕ) :
    extra p hp (m+1) n ≫ (boundary p (m+1)).f n +
      (boundary p m).f n ≫ extra p hp m n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro x
  simp only [Preadditive.comp_add, ← Category.assoc, ι_extra, ι_boundary, Preadditive.sum_comp,
    Preadditive.zsmul_comp, Category.comp_id]
  simp only [Fin.sum_univ_succ (n := m+1), Fin.val_zero, pow_zero, one_zsmul,
    face_zero_prepend p hp, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, face_succ_prepend p hp,
    Finset.sum_neg_distrib]
  abel

private theorem contraction_zero (n : ℕ) :
    extra p hp 0 n ≫ (boundary p 0).f n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro x
  simp only [← Category.assoc, ι_extra, ι_boundary, Nat.reduceAdd, Fin.sum_univ_one, Fin.val_zero,
    pow_zero, one_zsmul, face_zero_prepend p hp, Category.comp_id]

include hp

/-- For a degreewise surjection, finite generation of integral homology for every
nonempty fiber power implies finite generation of integral homology of the base. -/
theorem finite_homology (hfin : ∀ m j, Module.Finite ℤ ((level p (m+1)).homology R j : ModuleCat ℤ))
    (n : ℕ) : Module.Finite ℤ (B.homology R n : ModuleCat ℤ) := by
  have ex (m i : ℕ) (x : ((level p (m+1)).chainComplex R).X i)
      (hx : (boundary p m).f i x = 0) : ∃ y, (boundary p (m+1)).f i y = x := by
    refine ⟨extra p hp (m+1) i x, ?_⟩
    have h := CategoryTheory.congr_fun (contraction p hp m i) x
    change (boundary p (m+1)).f i (extra p hp (m+1) i x) + extra p hp m i ((boundary p m).f i x) = x at h
    simpa only [hx, map_zero, add_zero] using h
  have epi : Epi (boundary p 0) := HomologicalComplex.epi_of_epi_f _ fun i ↦
    epi_of_epi_fac (contraction_zero p hp i)
  have h := Resolution.finite_homology_of_resolution (fun k ↦ (level p (k+1)).chainComplex R)
    (fun k ↦ boundary p (k+1)) (fun k ↦ boundary_boundary p (k+1))
    (fun k ↦ ex (k+1)) hfin n 0 (boundary p 0) epi (boundary_boundary p 0) (ex 0)
  let e := (SSet.homologyFunctor R n).mapIso (emptyIso p)
  have : Module.Finite ℤ ((SSet.homologyFunctor R n).obj (level p 0)) := h
  exact Module.Finite.equiv e.toLinearEquiv

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Cech
