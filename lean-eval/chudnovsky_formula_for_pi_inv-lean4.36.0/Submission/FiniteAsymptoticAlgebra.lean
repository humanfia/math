import Submission.Degree41ScaledPolynomials
import Mathlib.Topology.Algebra.Polynomial

set_option warningAsError false

noncomputable section

open Asymptotics Filter
open scoped BigOperators Topology

namespace FiniteAsymptoticAlgebra

theorem polynomial_eval_isBigO_one (p : Polynomial ℂ) :
    (fun t : ℂ ↦ Polynomial.eval t p) =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) :=
  p.continuousAt.isBigO_one ℂ

theorem polynomial_eval_isBigO_pow {p : Polynomial ℂ} {n : Nat}
    (hp : Polynomial.X ^ n ∣ p) :
    (fun t : ℂ ↦ Polynomial.eval t p) =O[𝓝 0]
      (fun t : ℂ ↦ t ^ n) := by
  rcases hp with ⟨q, rfl⟩
  have hpow := isBigO_refl (fun t : ℂ ↦ t ^ n) (𝓝 0)
  have hq := polynomial_eval_isBigO_one q
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    mul_one] using hpow.mul hq

theorem pow_isBigO_pow {m n : Nat} (hmn : m ≤ n) :
    (fun t : ℂ ↦ t ^ n) =O[𝓝 0] (fun t : ℂ ↦ t ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hm := isBigO_refl (fun t : ℂ ↦ t ^ m) (𝓝 0)
  have hk : (fun t : ℂ ↦ t ^ k) =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) :=
    (tendsto_id.pow k).isBigO_one ℂ
  simpa only [pow_add, mul_one] using hm.mul hk

theorem finset_prod_isBigO_one
    {ι α : Type*} [DecidableEq ι] {l : Filter α}
    {s : Finset ι} {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, f i =O[l] (fun _x : α ↦ (1 : ℂ))) :
    (fun x ↦ ∏ i ∈ s, f i x) =O[l] (fun _x : α ↦ (1 : ℂ)) := by
  have h := IsBigO.finsetProd (s := s)
    (f := f) (g := fun _i _x ↦ (1 : ℂ)) hf
  simpa using h

theorem finset_prod_sub_prod_isBigO
    {ι α : Type*} [DecidableEq ι] {l : Filter α}
    {s : Finset ι} {f g : ι → α → ℂ} {h : α → ℂ}
    (hf : ∀ i ∈ s, f i =O[l] (fun _x : α ↦ (1 : ℂ)))
    (hg : ∀ i ∈ s, g i =O[l] (fun _x : α ↦ (1 : ℂ)))
    (hfg : ∀ i ∈ s, (fun x ↦ f i x - g i x) =O[l] h) :
    (fun x ↦ (∏ i ∈ s, f i x) - ∏ i ∈ s, g i x) =O[l] h := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using (isBigO_zero h l)
  | @insert a s ha ih =>
      have hfs : ∀ i ∈ s, f i =O[l] (fun _x : α ↦ (1 : ℂ)) :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hgs : ∀ i ∈ s, g i =O[l] (fun _x : α ↦ (1 : ℂ)) :=
        fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hds : ∀ i ∈ s, (fun x ↦ f i x - g i x) =O[l] h :=
        fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
      have hprodF := finset_prod_isBigO_one hfs
      have hdiffA := hfg a (Finset.mem_insert_self a s)
      have hterm1 :
          (fun x ↦ (f a x - g a x) * ∏ i ∈ s, f i x) =O[l] h := by
        simpa only [mul_one] using hdiffA.mul hprodF
      have hterm2 :
          (fun x ↦ g a x *
            ((∏ i ∈ s, f i x) - ∏ i ∈ s, g i x)) =O[l] h := by
        simpa only [one_mul] using
          (hg a (Finset.mem_insert_self a s)).mul (ih hfs hgs hds)
      have hadd := hterm1.add hterm2
      exact hadd.congr_left fun x ↦ by
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        ring

theorem esymm_sub_esymm_isBigO
    {ι α : Type*} [DecidableEq ι] {l : Filter α}
    {s : Finset ι} {f g : ι → α → ℂ} {h : α → ℂ} (k : Nat)
    (hf : ∀ i ∈ s, f i =O[l] (fun _x : α ↦ (1 : ℂ)))
    (hg : ∀ i ∈ s, g i =O[l] (fun _x : α ↦ (1 : ℂ)))
    (hfg : ∀ i ∈ s, (fun x ↦ f i x - g i x) =O[l] h) :
    (fun x ↦ (s.val.map (fun i ↦ f i x)).esymm k -
      (s.val.map (fun i ↦ g i x)).esymm k) =O[l] h := by
  simp_rw [Finset.esymm_map_val]
  have hsum :
      (∑ u ∈ s.powersetCard k,
        (fun x ↦ (∏ i ∈ u, f i x) - ∏ i ∈ u, g i x)) =O[l] h := by
    apply IsBigO.sum
    intro u hu
    have hus : u ⊆ s := (Finset.mem_powersetCard.mp hu).1
    exact finset_prod_sub_prod_isBigO
      (fun i hi ↦ hf i (hus hi))
      (fun i hi ↦ hg i (hus hi))
      (fun i hi ↦ hfg i (hus hi))
  exact hsum.congr_left fun x ↦ by
    simp only [Finset.sum_apply]
    rw [Finset.sum_sub_distrib]

theorem pow_sub_pow_isBigO
    {α : Type*} {l : Filter α} {f g h : α → ℂ} (k : Nat)
    (hf : f =O[l] (fun _x : α ↦ (1 : ℂ)))
    (hg : g =O[l] (fun _x : α ↦ (1 : ℂ)))
    (hfg : (fun x ↦ f x - g x) =O[l] h) :
    (fun x ↦ f x ^ k - g x ^ k) =O[l] h := by
  have hp := finset_prod_sub_prod_isBigO
    (s := Finset.range k) (f := fun _i ↦ f) (g := fun _i ↦ g)
    (fun _i _hi ↦ hf) (fun _i _hi ↦ hg) (fun _i _hi ↦ hfg)
  simpa using hp

theorem list_sum_isBigO
    {ι α : Type*} {l : Filter α} {xs : List ι}
    {f : ι → α → ℂ} {h : α → ℂ}
    (hf : ∀ i ∈ xs, f i =O[l] h) :
    (fun x ↦ (xs.map (fun i ↦ f i x)).sum) =O[l] h := by
  induction xs with
  | nil => simpa using (isBigO_zero h l)
  | cons i xs ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hf
      simpa using hf.1.add (ih hf.2)

theorem list_sum_sub_sum {ι : Type*} (xs : List ι) (f g : ι → ℂ) :
    (xs.map f).sum - (xs.map g).sum =
      (xs.map (fun i ↦ f i - g i)).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      ring

end FiniteAsymptoticAlgebra
