import Submission.Obl.Configuration__existsPoweredPairDirection.CubeFaces
import Submission.Obl.Configuration__existsPoweredPairDirection.Words

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Set Function Topology ContinuousMap
open scoped unitInterval

set_option linter.unusedSectionVars false
noncomputable section

variable {J M G : Type*} [Fintype J] [Fintype M]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

abbrev Tuple (J M G : Type*) [TopologicalSpace G] := M → C(Box J,G)

def orderedProduct {α H : Type*} [Fintype α] [Monoid H] (a : α → H) : H :=
  ((enumeration α).map a).prod

theorem orderedProduct_const {α H : Type*} [Fintype α] [Monoid H] (a : H) :
    orderedProduct (fun _ : α ↦ a) = a ^ Fintype.card α := by
  simpa [orderedProduct,enumeration] using List.prod_eq_pow_length
    ((enumeration α).map fun _ ↦ a) a (by simp)

theorem orderedProduct_single {α H : Type*} [Fintype α] [Monoid H] (a : α → H) (i : α)
    (h : ∀ j, j ≠ i → a j = 1) : orderedProduct a = a i := by
  classical
  have ht : i ∈ enumeration α := by simpa [enumeration,List.mem_ofFn] using (Fintype.equivFin α).symm.surjective i
  have hn : (enumeration α).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin α).symm.injective
  generalize hl : enumeration α = l at ht hn ⊢
  unfold orderedProduct
  rw [hl]
  clear hl
  induction l with
  | nil => simp at ht
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp ht with e|hi
    · subst x
      have h' : (xs.map a).prod = 1 := List.prod_eq_one (by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact h y (by rintro rfl; exact (List.nodup_cons.mp hn).1 hy))
      simp [h']
    · have ht' : x ≠ i := by rintro rfl; exact (List.nodup_cons.mp hn).1 hi
      rw [h x ht',one_mul]
      exact ih hi (List.nodup_cons.mp hn).2

theorem orderedProduct_apply {α X : Type*} [Fintype α] [TopologicalSpace X]
    (a : α → C(X,G)) (x : X) : orderedProduct a x = orderedProduct (fun i ↦ a i x) := by
  unfold orderedProduct
  induction enumeration α with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.prod_cons,ContinuousMap.mul_apply,ih]

def orderSetoid (M A : Type*) : Setoid (M → A) where
  r a b := ∃ e : Equiv.Perm M, b = a ∘ e
  iseqv := ⟨fun a ↦ ⟨Equiv.refl _,rfl⟩, by
    rintro a _ ⟨e,rfl⟩; exact ⟨e.symm,funext fun i ↦ by simp⟩, by
    rintro a _ _ ⟨e,rfl⟩ ⟨f,rfl⟩; exact ⟨f.trans e,rfl⟩⟩

def representative {A : Type*} (a : M → A) : M → A := (Quotient.mk (orderSetoid M A) a).out

theorem representative_perm {A : Type*} (a : M → A) (e : Equiv.Perm M) :
    representative (a ∘ e) = representative a :=
  congrArg Quotient.out <| (Quotient.sound (s := orderSetoid M A) (show ∃ e' : Equiv.Perm M, a ∘ e = a ∘ e' from ⟨e,rfl⟩)).symm

theorem representative_spec {A : Type*} (a : M → A) :
    ∃ e : Equiv.Perm M, representative a = a ∘ e :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orderSetoid M A) a)).symm

structure ProductRule (J M G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] where
  D : ℕ
  positive : 0 < D
  op : Tuple J M G → C(Box J,G)
  restrict_face : ∀ f a b, (∀ i, EqOn (a i) (b i) (cell f)) → EqOn (op a) (op b) (cell f)
  single : ∀ a i, (∀ j, j ≠ i → a j = 1) → op a = a i ^ D

def startingRule : ProductRule J M G where
  D := 1
  positive := zero_lt_one
  op := orderedProduct
  restrict_face f a b h x hx := by
    rw [orderedProduct_apply,orderedProduct_apply]
    exact congrArg orderedProduct (funext fun i ↦ h i hx)
  single a i h := (orderedProduct_single a i h).trans (pow_one _).symm

namespace ProductRule

variable [DecidableEq M]

def SymmetricOn (A : ProductRule J M G) (f : Face J) : Prop :=
  ∀ a (e : Equiv.Perm M), EqOn (A.op (a ∘ e)) (A.op a) (cell f)

def productOrbit (A : ProductRule J M G) (a : Tuple J M G) : C(Box J,G) :=
  orderedProduct fun e : Equiv.Perm M ↦ A.op (a ∘ e)

theorem productOrbit_local (A : ProductRule J M G) {e : Face J} {a b : Tuple J M G}
    (h : ∀ i, EqOn (a i) (b i) (cell e)) : EqOn (A.productOrbit a) (A.productOrbit b) (cell e) := by
  intro x hx
  unfold productOrbit
  rw [orderedProduct_apply,orderedProduct_apply]
  exact congrArg orderedProduct <| funext fun perm ↦ A.restrict_face e _ _ (fun i ↦ h (perm i)) hx

theorem productOrbit_single (A : ProductRule J M G) {a : Tuple J M G} (i : M) (hi : ∀ j, j ≠ i → a j = 1) :
    A.productOrbit a = a i ^ (A.D * Fintype.card (Equiv.Perm M)) := by
  have h (e : Equiv.Perm M) : A.op (a ∘ e) = a i ^ A.D := by
    rw [A.single (a ∘ e) (e.symm i) (fun j hj ↦ hi (e j) (fun he ↦ hj (e.eq_symm_apply.mpr he)))]
    simp
  simp only [productOrbit,h,orderedProduct_const,pow_mul]

def restricted (f : Face J) (a : Tuple J M G) : Tuple J M G := fun i ↦ (a i).comp (clamp f)

theorem restricted_eq {f e : Face J} (h : cell f ⊆ cell e) {a b : Tuple J M G}
    (he : ∀ i, EqOn (a i) (b i) (cell e)) : restricted f a = restricted f b :=
  funext fun i ↦ ContinuousMap.ext fun x ↦ he i (h (clamp_mem f x))

theorem productOrbit_clamp (A : ProductRule J M G) (f : Face J) (a : Tuple J M G) (x : Box J) :
    A.productOrbit (restricted f a) (clamp f x) = A.productOrbit a (clamp f x) :=
  A.productOrbit_local (e := f) (a := restricted f a) (b := a) (fun i _ hz ↦ congrArg (a i) (clamp_eq hz))
    (clamp_mem f x)

end ProductRule
end
end Submission.Obl.Configuration__existsPoweredPairDirection
