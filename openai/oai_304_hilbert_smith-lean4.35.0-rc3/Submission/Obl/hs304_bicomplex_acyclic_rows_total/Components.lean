import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Order

open CategoryTheory CategoryTheory.Limits

namespace Submission.Obl.hs304_bicomplex_acyclic_rows_total

abbrev Bicomplex :=
  HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

variable (K : Bicomplex)

/-- The projection of a total degree onto a specified bidegree. -/
noncomputable def component (n s t : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ⟶ (K.X s).X t :=
  K.totalDesc (fun a b _ =>
    if ha : a = s then
      if hb : b = t then eqToHom (by cases ha; cases hb; rfl) else 0
    else 0)

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma ι_component_self (s t n : ℕ) (h : s + t = n) :
    K.ιTotal (ComplexShape.down ℕ) s t n h ≫ component K n s t = 𝟙 _ := by
  simp [component]

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma ι_component_ne (a b s t n : ℕ) (h : a + b = n)
    (hne : a ≠ s ∨ b ≠ t) :
    K.ιTotal (ComplexShape.down ℕ) a b n h ≫ component K n s t = 0 := by
  rcases hne with ha | hb
  · simp [component, ha]
  · by_cases ha : a = s
    · simp [component, ha, hb]
    · simp [component, ha]

abbrev Diagonal (n : ℕ) := {p : ℕ × ℕ // p.1 + p.2 = n}

local instance (n : ℕ) : Fintype (Diagonal n) :=
  Fintype.ofFinset (Finset.HasAntidiagonal.antidiagonal n) (by intro p; exact Finset.HasAntidiagonal.mem_antidiagonal)

/-- The finite decomposition of a total degree into its diagonal summands. -/
lemma component_total (n : ℕ) :
    ∑ p : Diagonal n, component K n p.1.1 p.1.2 ≫
      K.ιTotal (ComplexShape.down ℕ) p.1.1 p.1.2 n p.2 = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  rw [Preadditive.comp_sum, Category.comp_id]
  let p : Diagonal n := ⟨(a, b), hab⟩
  rw [Finset.sum_eq_single p]
  · simp [p]
  · intro q _ hq
    rw [← Category.assoc, ι_component_ne, zero_comp]
    by_contra h
    push Not at h
    apply hq
    apply Subtype.ext
    exact Prod.ext h.1.symm h.2.symm
  · simp

/-- Components detect elements of a total degree. -/
lemma component_ext {n : ℕ} {x y : (K.total (ComplexShape.down ℕ)).X n}
    (h : ∀ s t, s + t = n → component K n s t x = component K n s t y) : x = y := by
  have hx := congrArg (fun f : (K.total (ComplexShape.down ℕ)).X n ⟶
      (K.total (ComplexShape.down ℕ)).X n => f x) (component_total K n)
  have hy := congrArg (fun f : (K.total (ComplexShape.down ℕ)).X n ⟶
      (K.total (ComplexShape.down ℕ)).X n => f y) (component_total K n)
  change (∑ p : Diagonal n, component K n p.1.1 p.1.2 ≫
    K.ιTotal (ComplexShape.down ℕ) p.1.1 p.1.2 n p.2).hom x = x at hx
  change (∑ p : Diagonal n, component K n p.1.1 p.1.2 ≫
    K.ιTotal (ComplexShape.down ℕ) p.1.1 p.1.2 n p.2).hom y = y at hy
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hx hy
  rw [← hx, ← hy]
  apply Finset.sum_congr rfl
  intro p _
  rw [h p.1.1 p.1.2 p.2]

private lemma sign₁ (s t : ℕ) :
    ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (s, t) = 1 := rfl

private lemma sign₂ (s t : ℕ) :
    ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (s, t) =
      (ComplexShape.down ℕ).ε s := rfl

/-- A horizontal total differential is the horizontal differential on components. -/
lemma D₁_component (n s t : ℕ) (hst : s + t = n) :
    K.D₁ (ComplexShape.down ℕ) (n + 1) n ≫ component K n s t =
      component K (n + 1) (s + 1) t ≫ (K.d (s + 1) s).f t := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  change a + b = n + 1 at hab
  simp only [← Category.assoc, HomologicalComplex₂.ι_D₁]
  cases a with
  | zero =>
    rw [K.d₁_eq_zero (ComplexShape.down ℕ) 0 b n (by
      simp [ChainComplex.next_nat_zero])]
    rw [zero_comp, ι_component_ne K 0 b (s + 1) t (n + 1) hab (by omega), zero_comp]
  | succ a =>
    rw [K.d₁_eq (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel (a + 1) a from rfl)
      b n (by change a + b = n; change a + 1 + b = n + 1 at hab; omega)]
    simp only [sign₁, one_smul, Category.assoc]
    by_cases has : a = s
    · subst a
      have hbt : b = t := by change s + 1 + b = n + 1 at hab; omega
      subst b
      simp
    · rw [ι_component_ne K a b s t n (by omega) (Or.inl has), comp_zero]
      rw [ι_component_ne_assoc K (a + 1) b (s + 1) t (n + 1) hab
        (Or.inl (by omega)), zero_comp]

/-- A vertical total differential uses the component in the next row. -/
lemma D₂_component (n s t : ℕ) (hst : s + t = n) :
    K.D₂ (ComplexShape.down ℕ) (n + 1) n ≫ component K n s t =
      (ComplexShape.down ℕ).ε s •
        (component K (n + 1) s (t + 1) ≫ (K.X s).d (t + 1) t) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  change a + b = n + 1 at hab
  simp only [← Category.assoc, HomologicalComplex₂.ι_D₂, Linear.comp_units_smul]
  cases b with
  | zero =>
    rw [K.d₂_eq_zero (ComplexShape.down ℕ) a 0 n (by
      simp [ChainComplex.next_nat_zero])]
    rw [zero_comp, ι_component_ne K a 0 s (t + 1) (n + 1) hab (by omega),
      zero_comp, smul_zero]
  | succ b =>
    rw [K.d₂_eq (ComplexShape.down ℕ) a
      (show (ComplexShape.down ℕ).Rel (b + 1) b from rfl)
      n (by change a + b = n; change a + (b + 1) = n + 1 at hab; omega)]
    simp only [sign₂, Linear.units_smul_comp, Category.assoc]
    by_cases hbt : b = t
    · subst b
      have has : a = s := by change a + (t + 1) = n + 1 at hab; omega
      subst a
      simp
    · rw [ι_component_ne K a b s t n (by omega) (Or.inr hbt), comp_zero, smul_zero]
      rw [ι_component_ne_assoc K a (b + 1) s (t + 1) (n + 1) hab
        (Or.inr (by omega)), zero_comp, smul_zero]

/-- The total differential, read at one bidegree. -/
lemma d_component (n s t : ℕ) (hst : s + t = n) :
    (K.total (ComplexShape.down ℕ)).d (n + 1) n ≫ component K n s t =
      component K (n + 1) (s + 1) t ≫ (K.d (s + 1) s).f t +
        (ComplexShape.down ℕ).ε s •
          (component K (n + 1) s (t + 1) ≫ (K.X s).d (t + 1) t) := by
  rw [HomologicalComplex₂.total_d, Preadditive.add_comp,
    D₁_component K n s t hst, D₂_component K n s t hst]

lemma units_smul_apply {M N : ModuleCat.{0} ℚ} (u : ℤˣ) (f : M ⟶ N) (x : M) :
    (u • f) x = u • (f x) := rfl

/-- The preceding formula evaluated on an element. -/
lemma component_d_apply (n s t : ℕ) (hst : s + t = n)
    (x : (K.total (ComplexShape.down ℕ)).X (n + 1)) :
    component K n s t ((K.total (ComplexShape.down ℕ)).d (n + 1) n x) =
      (K.d (s + 1) s).f t (component K (n + 1) (s + 1) t x) +
        (ComplexShape.down ℕ).ε s •
          (K.X s).d (t + 1) t (component K (n + 1) s (t + 1) x) := by
  have h := congrArg (fun f => f.hom x) (d_component K n s t hst)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add,
    LinearMap.add_apply, units_smul_apply] using h

end Submission.Obl.hs304_bicomplex_acyclic_rows_total
