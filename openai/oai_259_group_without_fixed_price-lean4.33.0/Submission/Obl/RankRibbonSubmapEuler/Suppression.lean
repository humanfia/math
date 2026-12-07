import Submission.Obl.RankRibbonSubmapEuler.Relabel
import Submission.Obl.RankRibbonSubmapEuler.BypassOrbit

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSubmapEuler

open Equiv Submission.Lib.RibbonPermutation

/-- Suppress every omitted fixed dart. The retained rotation is specified by its
first positive return, so no choice of cyclic enumerations is required. -/
theorem spherical_firstReturn_of_fixed_compl {D T : Type*}
    [Fintype D] [Fintype T] (α ρ : Perm D) (α' ρ' : Perm T) (e : T ↪ D)
    (hs : Spherical α ρ)
    (hfix : ∀ x, x ∉ Set.range e → α x = x)
    (ha : ∀ i, e (α' i) = α (e i))
    (hr : ∀ i, ∃ n : ℕ, e (ρ' i) = (ρ ^ (n + 1)) (e i) ∧
      ∀ j < n, (ρ ^ (j + 1)) (e i) ∉ Set.range e) : Spherical α' ρ' := by
  classical
  by_cases he : Function.Surjective e
  · let f : T ≃ D := Equiv.ofBijective e ⟨e.injective, he⟩
    have hr' (i : T) : e (ρ' i) = ρ (e i) := by
      obtain ⟨n, hn, hav⟩ := hr i
      have hn0 : n = 0 := by
        by_contra h
        exact hav 0 (Nat.pos_of_ne_zero h) (he _)
      simpa only [hn0, Nat.zero_add, pow_one] using hn
    apply spherical_congr α ρ α' ρ' f.symm _ _ hs
    · intro x
      apply f.injective
      change e (α' (f.symm x)) = e (f.symm (α x))
      rw [ha]
      change α (f (f.symm x)) = f (f.symm (α x))
      simp only [apply_symm_apply]
    · intro x
      apply f.injective
      change e (ρ' (f.symm x)) = e (f.symm (ρ x))
      rw [hr']
      change ρ (f (f.symm x)) = f (f.symm (ρ x))
      simp only [apply_symm_apply]
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ Set.range e := by
      simpa only [Function.Surjective, Set.mem_range, not_forall] using he
    let U := {y : D // y ≠ x}
    let f : Option U ≃ D := optionSubtypeNe x
    let a : Perm (Option U) := f.symm.permCongr α
    let r : Perm (Option U) := f.symm.permCongr ρ
    have ha0 : a none = none := by
      change (optionSubtypeNe x).symm (α x) = none
      rw [hfix x hx]
      exact optionSubtypeNe_symm_self x
    have hs' : Spherical a r := spherical_congr α ρ a r f.symm
      (fun z => by simp [a]) (fun z => by simp [r]) hs
    have hsmall : Spherical a.removeNone r.removeNone :=
      spherical_removeNone_of_fixed a r ha0 hs'
    let e' : T ↪ U := ⟨fun i => ⟨e i, fun hi => hx ⟨i, hi⟩⟩,
      fun i j h => e.injective (congrArg Subtype.val h)⟩
    have hei (i : T) : f (some (e' i)) = e i := rfl
    have hei' (i : T) : f.symm (e i) = some (e' i) := by
      rw [← hei i, f.symm_apply_apply]
    have hsome (u : U) : some (a.removeNone u) = f.symm (α u.val) := by
      change a.removeNone.optionCongr (some u) = a (some u)
      rw [optionCongr_removeNone_of_fixed a ha0]
    have hafix (u : U) (hu : u ∉ Set.range e') : a.removeNone u = u := by
      have hu' : u.val ∉ Set.range e := by
        rintro ⟨i, hi⟩
        apply hu
        exact ⟨i, Subtype.ext hi⟩
      apply Option.some_injective
      calc
        some (a.removeNone u) = f.symm (α u.val) := hsome u
        _ = f.symm u.val := congrArg f.symm (hfix _ hu')
        _ = some u := by apply f.injective; simp only [apply_symm_apply]; rfl
    have hae (i : T) : e' (α' i) = a.removeNone (e' i) := by
      apply Option.some_injective
      calc
        some (e' (α' i)) = f.symm (e (α' i)) := (hei' _).symm
        _ = f.symm (α (e i)) := congrArg f.symm (ha i)
        _ = some (a.removeNone (e' i)) := (hsome (e' i)).symm
    have hre (i : T) : ∃ n : ℕ, e' (ρ' i) = (r.removeNone ^ (n + 1)) (e' i) ∧
        ∀ j < n, (r.removeNone ^ (j + 1)) (e' i) ∉ Set.range e' := by
      obtain ⟨n, hn, hav⟩ := hr i
      have hp (m : ℕ) : f ((r ^ m) (some (e' i))) = (ρ ^ m) (e i) := by
        rw [← hei' i]
        change f ((f.symm.permCongr ρ ^ m) (f.symm (e i))) = _
        rw [relabel_pow, f.apply_symm_apply]
      have hend : (r ^ (n + 1)) (some (e' i)) = some (e' (ρ' i)) := by
        apply f.injective
        rw [hp, hei, hn]
      have havoid : ∀ j < n, (r ^ (j + 1)) (some (e' i)) ∉ some '' Set.range e' := by
        intro j hj hz
        obtain ⟨u, ⟨t, rfl⟩, hu⟩ := hz
        apply hav j hj
        refine ⟨t, ?_⟩
        have hh := congrArg f hu
        simpa only [hei, hp] using hh
      obtain ⟨m, hm, hmav⟩ := compress_orbit_removeNone r (Set.range e')
        (e' i) (e' (ρ' i)) n hend havoid
      exact ⟨m, hm.symm, hmav⟩
    exact spherical_firstReturn_of_fixed_compl a.removeNone r.removeNone α' ρ' e'
      hsmall hafix hae hre
termination_by Fintype.card D
decreasing_by
  classical
  have hc := Fintype.card_congr f
  rw [Fintype.card_option] at hc
  dsimp [U] at hc ⊢
  omega

end Submission.Obl.RankRibbonSubmapEuler
