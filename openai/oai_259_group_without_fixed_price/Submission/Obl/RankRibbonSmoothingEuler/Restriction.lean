import Submission.Obl.RankRibbonSmoothingEuler.FirstReturn
import Submission.Obl.RankRibbonSmoothingEuler.Assembly
import Submission.Obl.RankRibbonSubmapEuler.Relabel

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSmoothingEuler

open Equiv Submission.Lib.RibbonPermutation

variable {A B I : Type*}

/-- The spherical Euler identity is invariant under an equivariant relabelling. -/
theorem spherical_congr [Fintype A] [Fintype B] (c : A ≃ B)
    (σ ρ : Perm A) (σ' ρ' : Perm B)
    (hσ : ∀ x, σ' (c x) = c (σ x)) (hρ : ∀ x, ρ' (c x) = c (ρ x)) :
    Spherical σ ρ ↔ Spherical σ' ρ' := by
  constructor
  · exact Submission.Obl.RankRibbonSubmapEuler.spherical_congr σ ρ σ' ρ' c hσ hρ
  · have hs (z : B) : σ (c.symm z) = c.symm (σ' z) := by
      apply c.injective
      simpa only [c.apply_symm_apply] using (hσ (c.symm z)).symm
    have hr (z : B) : ρ (c.symm z) = c.symm (ρ' z) := by
      apply c.injective
      simpa only [c.apply_symm_apply] using (hρ (c.symm z)).symm
    exact Submission.Obl.RankRibbonSubmapEuler.spherical_congr σ' ρ' σ ρ c.symm hs hr

/-- Equivariance of one step gives equivariance of every positive iterate. -/
theorem pow_equivariant (c : A → B) (σ : Perm A) (σ' : Perm B)
    (hσ : ∀ x, σ' (c x) = c (σ x)) (m : ℕ) (x : A) :
    (σ' ^ m) (c x) = c ((σ ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih => simpa only [pow_succ', Perm.mul_apply, ih] using hσ ((σ ^ m) x)

/-- Exact return certificates are invariant under relabelling ambient positions. -/
theorem firstReturn_congr (c : A ≃ B) (σ : Perm A) (σ' : Perm B)
    (e : I ↪ A) (e' : I ↪ B) (θ : Perm I)
    (hσ : ∀ x, σ' (c x) = c (σ x)) (he : ∀ i, c (e i) = e' i)
    (h : ∀ i, ∃ m : ℕ, 0 < m ∧ (σ ^ m) (e i) = e (θ i) ∧
      ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j, e j = (σ ^ t) (e i)) :
    ∀ i, ∃ m : ℕ, 0 < m ∧ (σ' ^ m) (e' i) = e' (θ i) ∧
      ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j, e' j = (σ' ^ t) (e' i) := by
  intro i
  obtain ⟨m, hm, hpow, ha⟩ := h i
  refine ⟨m, hm, ?_, ?_⟩
  · rw [← he i, pow_equivariant c σ σ' hσ, hpow, he]
  · intro t ht htm ⟨j, hj⟩
    apply ha t ht htm
    refine ⟨j, c.injective ?_⟩
    rwa [he j, ← pow_equivariant c σ σ' hσ, he i]

/-- A surjective retained embedding has return time one everywhere. -/
theorem equivariant_of_firstReturn (σ : Perm A) (e : I ↪ A) (θ : Perm I)
    (hs : Function.Surjective e)
    (h : ∀ i, ∃ m : ℕ, 0 < m ∧ (σ ^ m) (e i) = e (θ i) ∧
      ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j, e j = (σ ^ t) (e i)) :
    ∀ i, σ (e i) = e (θ i) := by
  intro i
  obtain ⟨m, hm, he, ha⟩ := h i
  have hm1 : m = 1 := by
    by_contra hn
    exact ha 1 (by omega) (by omega) (hs ((σ ^ 1) (e i)))
  simpa only [hm1, pow_one] using he

/-- Simultaneous first return of spherical hypermap generators is spherical. -/
theorem spherical_firstReturn (D d : ℕ) (σ ρ : Perm (Fin D))
    (e : Fin d ↪ Fin D) (a b : Perm (Fin d)) (hs : Spherical σ ρ)
    (ha : ExactReturn σ e a) (hb : ExactReturn ρ e b) : Spherical a b := by
  classical
  induction D generalizing d with
  | zero =>
    have he : Function.Surjective e := fun x => Fin.elim0 x
    let c := Equiv.ofBijective e ⟨e.injective, he⟩
    exact (spherical_congr c a b σ ρ
      (equivariant_of_firstReturn σ e a he ha)
      (equivariant_of_firstReturn ρ e b he hb)).mpr hs
  | succ D ih =>
    by_cases he : Function.Surjective e
    · let c := Equiv.ofBijective e ⟨e.injective, he⟩
      exact (spherical_congr c a b σ ρ
        (equivariant_of_firstReturn σ e a he ha)
        (equivariant_of_firstReturn ρ e b he hb)).mpr hs
    · obtain ⟨z, hz⟩ : ∃ z, ∀ i, e i ≠ z := by
        simpa only [Function.Surjective, not_forall, not_exists] using he
      let c : Fin (D + 1) ≃ Option (Fin D) := finSuccEquiv' z
      have hex (i : Fin d) : ∃ x, c (e i) = some x := by
        apply Option.ne_none_iff_exists'.mp
        intro hn
        exact hz i ((finSuccEquiv'_eq_none.mp hn).symm)
      choose f hf using hex
      let e' : Fin d ↪ Fin D :=
        ⟨f, fun i j hij => e.injective (c.injective
          ((hf i).trans ((congrArg some hij).trans (hf j).symm)))⟩
      let σ' := c.permCongr σ
      let ρ' := c.permCongr ρ
      have hσ (x : Fin (D + 1)) : σ' (c x) = c (σ x) := by
        simp only [σ', Equiv.permCongr_apply, c.symm_apply_apply]
      have hρ (x : Fin (D + 1)) : ρ' (c x) = c (ρ x) := by
        simp only [ρ', Equiv.permCongr_apply, c.symm_apply_apply]
      have hs' : Spherical σ' ρ' := (spherical_congr c σ ρ σ' ρ' hσ hρ).mp hs
      have ha' := firstReturn_congr c σ σ' e (e'.trans Function.Embedding.some) a hσ hf ha
      have hb' := firstReturn_congr c ρ ρ' e (e'.trans Function.Embedding.some) b hρ hf hb
      exact ih d σ'.removeNone ρ'.removeNone e' a b (spherical_removeNone σ' ρ' hs')
        (firstReturn_removeNone σ' e' a ha') (firstReturn_removeNone ρ' e' b hb')

end Submission.Obl.RankRibbonSmoothingEuler
