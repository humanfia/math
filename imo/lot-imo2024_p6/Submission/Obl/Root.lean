import ChallengeDeps
import Submission.Helpers
open Imo2024P6
open scoped Cardinal

namespace Submission

/-!
## An abstract bound

If a function `ψ : ℚ → ℚ` satisfies the "trichotomy" relation
`ψ (p - q) = ψ p - ψ q` or `ψ (q - p) = ψ q - ψ p` for all `p q`, then the values
`ψ p + ψ (-p)` take at most two distinct values.  (Only the trivial value `0` and one
further value can occur.)
-/
private theorem range_add_neg_le_two (ψ : ℚ → ℚ)
    (hstar : ∀ p q : ℚ, ψ (p - q) = ψ p - ψ q ∨ ψ (q - p) = ψ q - ψ p) :
    #(Set.range (fun p : ℚ => ψ p + ψ (-p))) ≤ 2 := by
  classical
  have key : ∀ p q : ℚ, ψ p + ψ (-p) ≠ 0 → ψ q + ψ (-q) ≠ 0 →
      ψ p + ψ (-p) = ψ q + ψ (-q) := by
    intro p q hp hq
    by_contra hne
    -- `ψ (p + q) = ψ p + ψ q`
    have hc : ψ (p + q) = ψ p + ψ q := by
      have h1 := hstar (p + q) q
      have h2 := hstar (p + q) p
      rw [show (p + q) - q = p from by ring, show q - (p + q) = -p from by ring] at h1
      rw [show (p + q) - p = q from by ring, show p - (p + q) = -q from by ring] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · linarith
      · exfalso
        have : ψ q + ψ (-q) = 0 := by linarith
        exact hq this
      · exfalso
        have : ψ p + ψ (-p) = 0 := by linarith
        exact hp this
      · exfalso
        have : ψ p + ψ (-p) = ψ q + ψ (-q) := by linarith
        exact hne this
    -- `ψ (p + q) = ψ p - ψ (-q)` or `ψ (p + q) = ψ q - ψ (-p)`
    have hc2 : ψ (p + q) = ψ p - ψ (-q) ∨ ψ (p + q) = ψ q - ψ (-p) := by
      have h3 := hstar p (-q)
      have h4 := hstar (-p) q
      rw [show p - -q = p + q from by ring, show -q - p = -(p + q) from by ring] at h3
      rw [show -p - q = -(p + q) from by ring, show q - -p = p + q from by ring] at h4
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
      · left; linarith
      · exfalso
        have : ψ p + ψ (-p) = ψ q + ψ (-q) := by linarith
        exact hne this
      · exfalso
        have : ψ p + ψ (-p) = ψ q + ψ (-q) := by linarith
        exact hne this
      · right; linarith
    rcases hc2 with h | h
    · exfalso
      have : ψ q + ψ (-q) = 0 := by linarith
      exact hq this
    · exfalso
      have : ψ p + ψ (-p) = 0 := by linarith
      exact hp this
  -- inject the range into `Fin 2`: `0` maps to `0` and every nonzero value to `1`
  have hinj : Function.Injective
      (fun x : ↥(Set.range (fun p : ℚ => ψ p + ψ (-p))) =>
        if (x : ℚ) = 0 then (0 : Fin 2) else 1) := by
    intro x y hxy
    obtain ⟨px, hpx⟩ := x.property
    obtain ⟨py, hpy⟩ := y.property
    by_cases hx0 : (x : ℚ) = 0
    · by_cases hy0 : (y : ℚ) = 0
      · exact Subtype.ext (hx0.trans hy0.symm)
      · simp only [hx0, ite_true, hy0, ite_false] at hxy
        exact (Fin.zero_ne_one hxy).elim
    · by_cases hy0 : (y : ℚ) = 0
      · simp only [hx0, ite_false, hy0, ite_true] at hxy
        exact (Fin.zero_ne_one hxy.symm).elim
      · have hpx' : ψ px + ψ (-px) = (x : ℚ) := hpx
        have hpy' : ψ py + ψ (-py) = (y : ℚ) := hpy
        have hxne : ψ px + ψ (-px) ≠ 0 := fun h => hx0 (hpx'.symm.trans h)
        have hyne : ψ py + ψ (-py) ≠ 0 := fun h => hy0 (hpy'.symm.trans h)
        have hkey : ψ px + ψ (-px) = ψ py + ψ (-py) := key px py hxne hyne
        exact Subtype.ext (hpx'.symm.trans (hkey.trans hpy'))
  have hle : #(↥(Set.range (fun p : ℚ => ψ p + ψ (-p)))) ≤ #(Fin 2) :=
    Cardinal.mk_le_of_injective hinj
  rwa [Cardinal.mk_fin] at hle

/-!
## From aquaesulian to the trichotomy relation

For an aquaesulian `f`, we prove `f (p - q) = f p - f q` or `f (q - p) = f q - f p`.
The proof first shows that `f` is injective and that `f 0 = 0`.
-/
private theorem aquaesulian_star (f : ℚ → ℚ) (hf : Aquaesulian f) :
    ∀ p q : ℚ, f (p - q) = f p - f q ∨ f (q - p) = f q - f p := by
  have hf' : ∀ x y : ℚ, f (x + f y) = f x + y ∨ f (f x + y) = x + f y := hf
  have hinj : Function.Injective f := by
    intro u v huv
    have hu : f (u + f u) = u + f u := by
      rcases hf' u u with h | h
      · rw [h]; ring
      · rw [add_comm (f u) u] at h; exact h
    have hv : f (v + f v) = v + f v := by
      rcases hf' v v with h | h
      · rw [h]; ring
      · rw [add_comm (f v) v] at h; exact h
    rcases hf' u v with h | h
    · rw [← huv] at h
      rw [hu] at h
      linarith
    · rw [huv] at h
      rw [add_comm (f v) v] at h
      rw [hv] at h
      linarith
  have h0 : f 0 = 0 := by
    have h00 : f (f 0) = f 0 := by
      have h := hf' 0 0
      simpa using h
    exact hinj h00
  -- every `-f x` is a preimage of `-x`
  have hE : ∀ x : ℚ, f (-f x) = -x := by
    intro x
    rcases hf' x (-f x) with h | h
    · have h' : f (x + f (-f x)) = f 0 := by rw [h, h0]; ring
      have := hinj h'
      linarith
    · have h' : f 0 = x + f (-f x) := by simpa using h
      rw [h0] at h'
      linarith
  -- the key shifted relation
  have hT : ∀ x u : ℚ, f (x + u) = f x - f (-u) ∨ f (f x - f (-u)) = x + u := by
    intro x u
    have hEu : f (-f (-u)) = u := by
      have h := hE (-u)
      simpa using h
    have h := hf' x (-f (-u))
    rw [hEu] at h
    simpa [sub_eq_add_neg] using h
  intro p q
  have h := hT p (-q)
  rw [neg_neg] at h
  rcases h with h | h
  · left; simpa [sub_eq_add_neg] using h
  · right
    have h' : f (f p - f q) = p - q := by simpa [sub_eq_add_neg] using h
    have h2 : f (-f (q - p)) = p - q := by
      have hh := hE (q - p)
      rw [show -(q - p) = p - q from by ring] at hh
      exact hh
    have h3 : f p - f q = -f (q - p) := by
      apply hinj
      rw [h', h2]
    linarith

/-!
## The extremal example

`f x = 2 ⌊x⌋ - x` is aquaesulian, and `f x + f (-x)` equals `0` for integral `x` and
`-2` otherwise; hence exactly two values occur.
-/
private def ex (x : ℚ) : ℚ := 2 * (⌊x⌋ : ℚ) - x

private theorem ex_aquaesulian : Aquaesulian ex := by
  have hdef : ∀ x : ℚ, ex x = 2 * (⌊x⌋ : ℚ) - x := fun x => rfl
  intro x y
  have ha0 : 0 ≤ x - (⌊x⌋ : ℚ) := by linarith [Int.floor_le x]
  have ha1 : x - (⌊x⌋ : ℚ) < 1 := by linarith [Int.lt_floor_add_one x]
  have hb0 : 0 ≤ y - (⌊y⌋ : ℚ) := by linarith [Int.floor_le y]
  have hb1 : y - (⌊y⌋ : ℚ) < 1 := by linarith [Int.lt_floor_add_one y]
  have hfx : ex x = (⌊x⌋ : ℚ) - (x - (⌊x⌋ : ℚ)) := by
    rw [hdef]; ring
  have hfy : ex y = (⌊y⌋ : ℚ) - (y - (⌊y⌋ : ℚ)) := by
    rw [hdef]; ring
  rcases le_total (y - (⌊y⌋ : ℚ)) (x - (⌊x⌋ : ℚ)) with h | h
  · left
    have ht0 : 0 ≤ (x - (⌊x⌋ : ℚ)) - (y - (⌊y⌋ : ℚ)) := by linarith
    have ht1 : (x - (⌊x⌋ : ℚ)) - (y - (⌊y⌋ : ℚ)) < 1 := by linarith
    have harg : x + ex y = ((⌊x⌋ + ⌊y⌋ : ℤ) : ℚ) +
        ((x - (⌊x⌋ : ℚ)) - (y - (⌊y⌋ : ℚ))) := by
      rw [hfy]; push_cast; ring
    have hfloor : ⌊x + ex y⌋ = ⌊x⌋ + ⌊y⌋ := by
      rw [harg, Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    change 2 * ((⌊x + ex y⌋ : ℚ)) - (x + ex y) = ex x + y
    rw [hfloor, hfx, hfy]; push_cast; ring
  · right
    have ht0 : 0 ≤ (y - (⌊y⌋ : ℚ)) - (x - (⌊x⌋ : ℚ)) := by linarith
    have ht1 : (y - (⌊y⌋ : ℚ)) - (x - (⌊x⌋ : ℚ)) < 1 := by linarith
    have harg : ex x + y = ((⌊x⌋ + ⌊y⌋ : ℤ) : ℚ) +
        ((y - (⌊y⌋ : ℚ)) - (x - (⌊x⌋ : ℚ))) := by
      rw [hfx]; push_cast; ring
    have hfloor : ⌊ex x + y⌋ = ⌊x⌋ + ⌊y⌋ := by
      rw [harg, Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    change 2 * ((⌊ex x + y⌋ : ℚ)) - (ex x + y) = x + ex y
    rw [hfloor, hfx, hfy]; push_cast; ring

private theorem ex_two_le_card :
    (2 : Cardinal) ≤ #(Set.range (fun x : ℚ => ex x + ex (-x))) := by
  have h0mem : (0 : ℚ) ∈ Set.range (fun x : ℚ => ex x + ex (-x)) := by
    refine ⟨0, ?_⟩
    simp only [ex]
    norm_num
  have hm2mem : (-2 : ℚ) ∈ Set.range (fun x : ℚ => ex x + ex (-x)) := by
    refine ⟨1/2, ?_⟩
    unfold ex
    norm_num
  have hne : (0 : ℚ) ≠ -2 := by norm_num
  have hsub : ({0, -2} : Set ℚ) ⊆ Set.range (fun x : ℚ => ex x + ex (-x)) :=
    Set.pair_subset h0mem hm2mem
  have hpair : #(({0, -2} : Set ℚ)) = 2 := by
    rw [Cardinal.mk_insert (by simp [hne]), Cardinal.mk_singleton]
    norm_num
  rw [← hpair]
  exact Cardinal.mk_le_mk_of_subset hsub

theorem imo2024_p6 :
    (∀ f, Aquaesulian f → #(Set.range (fun x ↦ f x + f (-x))) ≤ solution) ∧
    ∀ c : ℕ,
      (∀ f, Aquaesulian f → #(Set.range (fun x ↦ f x + f (-x))) ≤ c) →
        solution ≤ c := by
  constructor
  · intro f hf
    exact range_add_neg_le_two f (aquaesulian_star f hf)
  · intro c hc
    have h2 : (2 : Cardinal) ≤ #(Set.range (fun x : ℚ => ex x + ex (-x))) := ex_two_le_card
    have hle : (2 : Cardinal) ≤ (c : Cardinal) := h2.trans (hc ex ex_aquaesulian)
    exact Nat.cast_le.mp hle

end Submission
