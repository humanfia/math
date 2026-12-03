import Submission.Obl.hs304_as_padic_orbit_injective.OrderedChains
import Submission.Obl.hs304_as_padic_orbit_injective.SmallStage

namespace Submission.Obl.hs304_as_padic_orbit_injective

noncomputable section

def tupleOfList {X : Type*} {n : ℕ} (v : List X) (h : v.length = n) : Fin n → X :=
  fun i => v.get (Fin.cast h.symm i)

theorem ofFn_tupleOfList {X : Type*} {n : ℕ} (v : List X) (h : v.length = n) :
    List.ofFn (tupleOfList v h) = v := by
  subst n
  change List.ofFn v.get = v
  exact List.ofFn_get v

@[simp] theorem tupleOfList_ofFn {X : Type*} {n : ℕ} (v : Fin n → X)
    (h : (List.ofFn v).length = n) : tupleOfList (List.ofFn v) h = v := by
  funext i
  change (List.ofFn v).get (Fin.cast h.symm i) = v i
  rw [List.get_ofFn]
  rfl

def cochainOnList {X : Type*} {n : ℕ} (c : (Fin n → X) → ℚ) (v : List X) : ℚ :=
  if h : v.length = n then c (tupleOfList v h) else 0

def pairCochain {X : Type*} {n : ℕ} (c : (Fin n → X) → ℚ) : OrderedChain X →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (cochainOnList c)

@[simp] theorem pairCochain_ofFn {X : Type*} {n : ℕ} (c : (Fin n → X) → ℚ)
    (v : Fin n → X) : pairCochain c (simplex (List.ofFn v)) = c v := by
  simp [pairCochain, simplex, cochainOnList]

theorem cochain_boundary_eval {X : Type*} {n : ℕ}
    (F : OrderedChain X →ₗ[ℚ] ℚ) (v : Fin (n + 1) → X) :
    coboundary (fun w : Fin n → X => F (simplex (List.ofFn w))) v =
      F (boundary (simplex (List.ofFn v))) := by
  rw [boundary_ofFn, map_sum]
  simp only [coboundary, map_smul, smul_eq_mul]

theorem pairCochain_boundary {X : Type*} {n : ℕ} (c : (Fin n → X) → ℚ)
    {t : OrderedChain X} (ht : ∀ v ∈ t.support, v.length = n + 1) :
    pairCochain (coboundary c) t = pairCochain c (boundary t) := by
  apply linearMap_eq_on_support (pairCochain (coboundary c)) ((pairCochain c).comp boundary)
  intro v hv
  have hlen := ht v hv
  rw [← ofFn_tupleOfList v hlen]
  simp only [pairCochain_ofFn, LinearMap.comp_apply, boundary_ofFn, map_sum, map_smul,
    pairCochain_ofFn, smul_eq_mul, coboundary]

theorem pairCochain_pushChain {X Y : Type*} {n : ℕ} (f : X → Y)
    (c : (Fin n → Y) → ℚ) {t : OrderedChain X}
    (ht : ∀ v ∈ t.support, v.length = n) :
    pairCochain c (pushChain f t) = pairCochain (fun v => c (f ∘ v)) t := by
  apply linearMap_eq_on_support ((pairCochain c).comp (pushChain f))
    (pairCochain (fun v => c (f ∘ v)))
  intro v hv
  have hlen := ht v hv
  rw [← ofFn_tupleOfList v hlen]
  simp only [LinearMap.comp_apply, pushChain_simplex, List.map_ofFn, pairCochain_ofFn]

theorem pairCochain_eq_zero_of_support {X : Type*} {n : ℕ}
    (c : (Fin n → X) → ℚ) {t : OrderedChain X}
    (ht : ∀ v ∈ t.support, ∃ h : v.length = n, c (tupleOfList v h) = 0) :
    pairCochain c t = 0 := by
  have heq := linearMap_eq_on_support (pairCochain c)
    (0 : OrderedChain X →ₗ[ℚ] ℚ) (c := t) (fun v hv => by
      obtain ⟨h, hh⟩ := ht v hv
      rw [← ofFn_tupleOfList v h, pairCochain_ofFn]
      exact hh)
  exact heq

theorem pairCochain_eq_on_support {X : Type*} {n : ℕ}
    (c e : (Fin n → X) → ℚ) {t : OrderedChain X}
    (ht : ∀ v ∈ t.support, ∃ h : v.length = n,
      c (tupleOfList v h) = e (tupleOfList v h)) :
    pairCochain c t = pairCochain e t := by
  apply linearMap_eq_on_support
  intro v hv
  obtain ⟨h, hh⟩ := ht v hv
  rw [← ofFn_tupleOfList v h, pairCochain_ofFn, pairCochain_ofFn]
  exact hh

end

end Submission.Obl.hs304_as_padic_orbit_injective
