import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Resolution

/-! # Integral chains of a simplicial infinite cyclic covering -/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CyclicCover

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

noncomputable section

private abbrev R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The partial sums anchored at zero, in both directions on the integers. -/
private def integral {M : Type*} [AddCommGroup M] (f : ℤ → M) (i : ℤ) : M :=
  Int.inductionOn' (motive := fun _ ↦ M) i 0 0 (fun j _ v ↦ v + f j) (fun j _ v ↦ v - f (j-1))

private lemma integral_zero {M : Type*} [AddCommGroup M] (f : ℤ → M) : integral f 0 = 0 :=
  Int.inductionOn'_self

private lemma integral_step {M : Type*} [AddCommGroup M] (f : ℤ → M) (i : ℤ) :
    integral f (i+1) = integral f i + f i := by
  by_cases hi : 0 ≤ i
  · exact Int.inductionOn'_add_one hi
  · have h : integral f ((i+1)-1) = integral f (i+1) - f ((i+1)-1) :=
      Int.inductionOn'_sub_one (by omega : i+1 ≤ 0)
    simp only [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

variable {E B : SSet.{0}} (p : E ⟶ B) (t : E ⟶ E)
  (e : ∀ d, B.obj d × ℤ ≃ E.obj d)
  (hp : ∀ d b i, p.app d (e d (b,i)) = b)
  (ht : ∀ d b i, t.app d (e d (b,i)) = e d (b,i+1))

private abbrev diff := SSet.chainComplexMap t R - 𝟙 _
private abbrev proj := SSet.chainComplexMap p R

private abbrev basis {n : ℕ} (b : B _⦋n⦌) (i : ℤ) :=
  E.ιChainComplex (R := R) (e _ (b,i))

private def partialSum (n : ℕ) : (E.chainComplex R).X n ⟶ (E.chainComplex R).X n :=
  Sigma.desc fun x ↦ let a := (e _).symm x; integral (basis e a.1) a.2

private def liftBase (n : ℕ) : (B.chainComplex R).X n ⟶ (E.chainComplex R).X n :=
  Sigma.desc fun b ↦ basis e b 0

private lemma basis_sum {n : ℕ} (b : B _⦋n⦌) (i : ℤ) :
    basis e b i ≫ partialSum e n = integral (basis e b) i := by
  dsimp only [basis, partialSum, SSet.ιChainComplex]
  rw [Sigma.ι_comp_desc, Equiv.symm_apply_apply]

include ht in
private lemma basis_diff {n : ℕ} (b : B _⦋n⦌) (i : ℤ) :
    basis e b i ≫ (diff t).f n = basis e b (i+1) - basis e b i := by
  simp only [diff, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, Preadditive.comp_sub,
    Category.comp_id, basis, SSet.ι_chainComplexMap_f, ht]

include hp in
private lemma basis_proj {n : ℕ} (b : B _⦋n⦌) (i : ℤ) :
    basis e b i ≫ (proj p).f n = B.ιChainComplex b := by
  simp only [basis, proj, SSet.ι_chainComplexMap_f, hp]

private lemma basis_lift {n : ℕ} (b : B _⦋n⦌) :
    B.ιChainComplex b ≫ liftBase e n = basis e b 0 := Sigma.ι_comp_desc _ b

include ht in
private lemma integral_diff {n : ℕ} (b : B _⦋n⦌) (i : ℤ) :
    integral (basis e b) i ≫ (diff t).f n = basis e b i - basis e b 0 := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp [integral_zero]
  | succ j _ ih =>
    rw [integral_step, Preadditive.add_comp, ih, basis_diff t e ht]
    abel
  | pred j _ ih =>
    have h := integral_step (basis e b) (j-1)
    rw [sub_add_cancel] at h
    rw [← sub_eq_of_eq_add h, Preadditive.sub_comp, ih, basis_diff t e ht, sub_add_cancel]
    abel

include hp ht in
/-- In each degree a choice of height on each fiber identifies the difference of deck
translation and the identity with the kernel of the projection on chains. -/
theorem shortExact : ∃ h : diff t ≫ proj p = 0, (ShortComplex.mk (diff t) (proj p) h).ShortExact := by
  have comp : diff t ≫ proj p = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨⟨b,i⟩,rfl⟩ := (e _).surjective x
    change basis e b i ≫ (diff t).f n ≫ (proj p).f n = _ ≫ 0
    rw [← Category.assoc, basis_diff t e ht, Preadditive.sub_comp, basis_proj p e hp, basis_proj p e hp,
      sub_self, comp_zero]
  refine ⟨comp, HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun n ↦ ?_)⟩
  have left : (diff t).f n ≫ partialSum e n = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨⟨b,i⟩,rfl⟩ := (e _).surjective x
    change basis e b i ≫ _ = _
    rw [← Category.assoc, basis_diff t e ht, Preadditive.sub_comp, basis_sum, basis_sum, integral_step,
      add_sub_cancel_left, Category.comp_id]
  have right : liftBase e n ≫ (proj p).f n = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro b
    rw [← Category.assoc, basis_lift, basis_proj p e hp, Category.comp_id]
  have mid : partialSum e n ≫ (diff t).f n + (proj p).f n ≫ liftBase e n = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨⟨b,i⟩,rfl⟩ := (e _).surjective x
    change basis e b i ≫ _ = _
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, basis_sum, basis_proj p e hp,
      basis_lift, integral_diff t e ht, sub_add_cancel, Category.comp_id]
  exact ShortComplex.Splitting.shortExact
    { r := partialSum e n, s := liftBase e n, f_r := left, s_g := right, id := mid }

include hp ht in
/-- Finite generation of integral homology passes to the base of a cyclic covering
whose fibers in each simplicial degree are free translation orbits. -/
theorem finite_homology (h : ∀ n, Module.Finite ℤ (E.homology R n : ModuleCat ℤ)) (n : ℕ) :
    Module.Finite ℤ (B.homology R n : ModuleCat ℤ) := by
  obtain ⟨w,hw⟩ := shortExact p t e hp ht
  cases n with
  | zero =>
    have := hw.epi_g
    exact Resolution.finite_homology_zero_of_epi (proj p)
  | succ n => exact Resolution.finite_homology_succ_of_shortExact _ hw n

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CyclicCover
