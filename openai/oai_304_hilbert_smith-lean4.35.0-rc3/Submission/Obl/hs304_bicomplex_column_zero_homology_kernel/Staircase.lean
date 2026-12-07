import Submission.Obl.hs304_bicomplex_column_one_obstruction.Staircase

namespace Submission.Obl.hs304_bicomplex_column_zero_homology_kernel

open CategoryTheory
open Submission.Obl.hs304_bicomplex_column_one_obstruction

noncomputable section

variable {R : Type} [Ring R]

/-- Positive-column vanishing suffices to correct a staircase: each correction
uses exactness in the column immediately to its right. -/
theorem staircase_cycle_of_positive (K : Bicomplex R)
    (hE : ∀ s t : ℕ, 0 < s →
      Subsingleton ((verticalHomologyRow K t).homology s))
    (p q : ℕ) (b : (K.X p).X q) (hb : Staircase K p q b) :
    ∃ a : Cycles.Cycle (K.X p) q,
      ((K.d p (p - 1)).f q).hom a.1 = ((K.d p (p - 1)).f q).hom b := by
  induction q generalizing p with
  | zero =>
      exact ⟨Cycles.mk _ _ b (by simp), rfl⟩
  | succ q ih =>
      obtain ⟨c, hc, hbc⟩ := hb
      obtain ⟨a, ha⟩ := ih (p + 1) c hc
      have ha' : horizontal K p q a.1 = horizontal K p q c := by simpa using ha
      have hx : ∃ y : (K.X ((p + 1) - 1)).X (q + 1),
          ((K.X ((p + 1) - 1)).d (q + 1) q).hom y =
            ((K.d (p + 1) ((p + 1) - 1)).f q).hom a.1 := by
        simpa using
          (show ∃ y : (K.X p).X (q + 1), vertical K p q y = horizontal K p q a.1 from
            ⟨b, hbc.trans ha'.symm⟩)
      obtain ⟨u, v, hv⟩ := e2_decomposition K (p + 1) q (hE _ _ (by omega)) a hx
      have hcomm : vertical K p q (horizontal K p (q + 1) v) =
          horizontal K p q (vertical K (p + 1) q v) :=
        congrArg (fun f => f.hom v) (K.d_comm (p + 1) p (q + 1) q)
      have hdd : horizontal K p q (horizontal K (p + 1) q u.1) = 0 :=
        congrArg (fun f => f.hom u.1) (K.d_f_comp_d_f (p + 2) (p + 1) p q)
      have hcycle : ((K.X p).d (q + 1) ((q + 1) - 1)).hom
          (b - horizontal K p (q + 1) v) = 0 := by
        change vertical K p q (b - horizontal K p (q + 1) v) = 0
        rw [map_sub, hcomm, hv, map_sub, hdd, sub_zero, ha', hbc, sub_self]
      refine ⟨Cycles.mk _ _ (b - horizontal K p (q + 1) v) hcycle, ?_⟩
      change ((K.d p (p - 1)).f (q + 1)).hom
        (b - horizontal K p (q + 1) v) = _
      have hdd' : ((K.d p (p - 1)).f (q + 1)).hom
          (horizontal K p (q + 1) v) = 0 :=
        congrArg (fun f => f.hom v) (K.d_f_comp_d_f (p + 1) p (p - 1) (q + 1))
      simp only [map_sub, hdd', sub_zero]

end

end Submission.Obl.hs304_bicomplex_column_zero_homology_kernel
