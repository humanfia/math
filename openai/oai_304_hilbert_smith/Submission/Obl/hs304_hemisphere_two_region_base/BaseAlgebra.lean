-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/BaseAlgebra.lean; only the namespace is renamed.
import Mathlib

set_option autoImplicit false

/-!
# The algebra of the two-region base

Pure group theory used to assemble the base comparison from the two regions.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

section

variable {Ga Gb G Ga' Gb' G' Gq Gp : Type*}
  [AddCommGroup Ga] [AddCommGroup Gb] [AddCommGroup G] [AddCommGroup Ga'] [AddCommGroup Gb']
  [AddCommGroup G'] [AddCommGroup Gq] [AddCommGroup Gp]

/-- If `g ∘ f = h` with `g` and `h` bijective, then `f` is bijective. -/
theorem bijective_of_comp_left (f : Ga →+ Ga') (g : Ga' →+ Gp) (h : Ga →+ Gp)
    (hgf : ∀ x, g (f x) = h x) (hg : Function.Bijective g) (hh : Function.Bijective h) :
    Function.Bijective f := by
  refine ⟨fun x y hxy => hh.1 (by rw [← hgf, ← hgf, hxy]), fun z => ?_⟩
  obtain ⟨x, hx⟩ := hh.2 (g z)
  exact ⟨x, hg.1 (by rw [hgf, hx])⟩

/-- Injectivity of a sum map from a quotient that sees the first part and kills the
second, and an augmentation that sees the second. -/
theorem sum_injective (ιa : Ga →+ G) (ιb : Gb →+ G) (π : G →+ Gq) (φ : Ga →+ Gq)
    (augW : G →+ Gp) (augb : Gb →+ Gp) (hφ : ∀ u, π (ιa u) = φ u)
    (hφi : Function.Injective φ) (hπb : ∀ v, π (ιb v) = 0)
    (haug : ∀ v, augW (ιb v) = augb v) (hb : Function.Injective augb) (u : Ga) (v : Gb)
    (h : ιa u + ιb v = 0) : u = 0 ∧ v = 0 := by
  have hu : u = 0 := by
    apply hφi
    have h' := congrArg π h
    rw [map_add, hπb, add_zero, map_zero, hφ] at h'
    rw [h', map_zero]
  subst hu
  rw [map_zero, zero_add] at h
  refine ⟨rfl, hb ?_⟩
  rw [← haug, h, map_zero, map_zero]

/-- The base comparison is bijective: both sides are spanned by the two regions, the
continuous side injectively, and the two region comparisons are bijective. -/
theorem comparison_bijective (ιa : Ga →+ G) (ιb : Gb →+ G) (ιa' : Ga' →+ G') (ιb' : Gb' →+ G')
    (c : G →+ G') (ca : Ga →+ Ga') (cb : Gb →+ Gb')
    (hs : ∀ x, ∃ u v, x = ιa u + ιb v) (hs' : ∀ x, ∃ u v, x = ιa' u + ιb' v)
    (hi' : ∀ u v, ιa' u + ιb' v = 0 → u = 0 ∧ v = 0)
    (hca : Function.Bijective ca) (hcb : Function.Bijective cb)
    (hcomma : ∀ u, c (ιa u) = ιa' (ca u)) (hcommb : ∀ v, c (ιb v) = ιb' (cb v)) :
    Function.Bijective c := by
  refine ⟨?_, fun y => ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    obtain ⟨u, v, rfl⟩ := hs x
    have h0 : ιa' (ca u) + ιb' (cb v) = 0 := by
      rw [← hcomma, ← hcommb, ← map_add]; exact hx
    obtain ⟨hu, hv⟩ := hi' _ _ h0
    have hu' : u = 0 := hca.1 (by rw [hu, map_zero])
    have hv' : v = 0 := hcb.1 (by rw [hv, map_zero])
    rw [hu', hv', map_zero, map_zero, add_zero]
    exact AddSubgroup.zero_mem _
  · obtain ⟨u', v', rfl⟩ := hs' y
    obtain ⟨u, rfl⟩ := hca.2 u'
    obtain ⟨v, rfl⟩ := hcb.2 v'
    exact ⟨ιa u + ιb v, by rw [map_add, hcomma, hcommb]⟩

/-- A bijective map has exponent bound one. -/
theorem exponentBound_one_of_bijective (f : G →+ G') (hf : Function.Bijective f) :
    (∀ x, f x = 0 → 1 • x = 0) ∧ ∀ y, ∃ x, f x = 1 • y := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rw [one_nsmul]
    exact hf.1 (hx.trans (map_zero f).symm)
  · obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by rw [one_nsmul]; exact hx⟩

/-- A bijective comparison restricts to a bijection of augmentation kernels. -/
theorem restrict_ker_bijective (c : G →+ G') (a : G' →+ Gp) (hc : Function.Bijective c) :
    Function.Bijective (fun x : (a.comp c).ker => (⟨c x.val, x.property⟩ : a.ker)) := by
  refine ⟨fun x y hxy => Subtype.ext (hc.1 (congrArg Subtype.val hxy)), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hc.2 y.val
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  change a (c x) = 0
  rw [hx]
  exact y.property

end

end Submission.Obl.hs304_hemisphere_two_region_base
