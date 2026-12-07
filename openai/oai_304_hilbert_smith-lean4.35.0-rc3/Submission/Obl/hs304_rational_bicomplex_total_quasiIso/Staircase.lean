import Submission.Obl.hs304_rational_bicomplex_total_quasiIso.Correction

namespace Submission.Obl.hs304_rational_bicomplex_total_quasiIso

open CategoryTheory
open Submission.Lib.HS304BicomplexChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [CommRing R]
variable {K L : Bicomplex (R := R)}

/-- Descend the finite column support of a relative total cycle. -/
lemma lift_relative_total_of_bound (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p))
    (n m : ℕ) (x : Cycle (total K) n) (y : (total L).X (n + 1))
    (hxy : ((totalMap f).f n).hom x.val = ((total L).d (n + 1) n).hom y)
    (hx : x.val ∈ columnBound K n m) (hy : y ∈ columnBound L (n + 1) m) :
    ∃ a : (total K).X (n + 1), ∃ b : (total L).X (n + 1 + 1),
      ((total K).d (n + 1) n).hom a = x.val ∧
      ((totalMap f).f (n + 1)).hom a +
        ((total L).d (n + 1 + 1) (n + 1)).hom b = y := by
  induction m generalizing x y with
  | zero =>
      rw [columnBound_zero] at hx hy
      have hx0 : x.val = 0 := hx
      have hy0 : y = 0 := hy
      exact ⟨0, 0, by simp [hx0], by simp [hy0]⟩
  | succ m ih =>
      obtain ⟨a, b, hxa, hyb⟩ := correct_column f hf n m x y hxy hx hy
      let x' : Cycle (total K) n := x - boundaryCycle (total K) n a
      let y' : (total L).X (n + 1) :=
        y - ((totalMap f).f (n + 1)).hom a -
          ((total L).d (n + 1 + 1) (n + 1)).hom b
      have hcomm : ((total L).d (n + 1) n).hom
          (((totalMap f).f (n + 1)).hom a) =
          ((totalMap f).f n).hom (((total K).d (n + 1) n).hom a) :=
        congrArg (fun g => g.hom a) ((totalMap f).comm (n + 1) n)
      have hdd : ((total L).d (n + 1) n).hom
          (((total L).d (n + 1 + 1) (n + 1)).hom b) = 0 :=
        congrArg (fun g => g.hom b) ((total L).d_comp_d (n + 1 + 1) (n + 1) n)
      have hrel : ((totalMap f).f n).hom x'.val =
          ((total L).d (n + 1) n).hom y' := by
        change ((totalMap f).f n).hom
          (x.val - ((total K).d (n + 1) n).hom a) =
          ((total L).d (n + 1) n).hom
            (y - ((totalMap f).f (n + 1)).hom a -
              ((total L).d (n + 1 + 1) (n + 1)).hom b)
        rw [map_sub, map_sub, map_sub, hxy, hcomm, hdd, sub_zero]
      obtain ⟨a', b', ha', hb'⟩ := ih x' y' hrel hxa hyb
      refine ⟨a' + a, b' + b, ?_, ?_⟩
      · change ((total K).d (n + 1) n).hom a' =
          x.val - ((total K).d (n + 1) n).hom a at ha'
        rw [map_add, ha']
        abel
      · change ((totalMap f).f (n + 1)).hom a' +
          ((total L).d (n + 1 + 1) (n + 1)).hom b' =
          y - ((totalMap f).f (n + 1)).hom a -
            ((total L).d (n + 1 + 1) (n + 1)).hom b at hb'
        rw [map_add, map_add]
        calc
          _ = (((totalMap f).f (n + 1)).hom a' +
              ((total L).d (n + 1 + 1) (n + 1)).hom b') +
              ((totalMap f).f (n + 1)).hom a +
              ((total L).d (n + 1 + 1) (n + 1)).hom b := by abel
          _ = y := by rw [hb']; abel

/-- A relative total cycle is a boundary because each diagonal is finite. -/
lemma lift_relative_total (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p))
    (n : ℕ) (x : Cycle (total K) n) (y : (total L).X (n + 1))
    (hxy : ((totalMap f).f n).hom x.val = ((total L).d (n + 1) n).hom y) :
    ∃ a : (total K).X (n + 1), ∃ b : (total L).X (n + 1 + 1),
      ((total K).d (n + 1) n).hom a = x.val ∧
      ((totalMap f).f (n + 1)).hom a +
        ((total L).d (n + 1 + 1) (n + 1)).hom b = y := by
  apply lift_relative_total_of_bound f hf n (n + 1 + 1) x y hxy
  · apply columnBound_mono K n (show n + 1 ≤ n + 1 + 1 by omega)
    rw [columnBound_top]
    trivial
  · rw [columnBound_top]
    trivial

end Submission.Obl.hs304_rational_bicomplex_total_quasiIso
