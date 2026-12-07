/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/Cohomology/InhomogClassAPI.lean`.
-/

import Submission.Tower.Cohomology.InhomogeneousCochains
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Quotient.Defs

set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Submission.Tower.InhomogeneousClassAPI

open InhomogeneousCochains

variable (p : ℕ) [Fact p.Prime]
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Cocycles (n : ℕ) : Submodule (ZMod p) (Cochain p G n) :=
  LinearMap.ker (d p G n)

def Coboundaries : (n : ℕ) → Submodule (ZMod p) (Cochain p G n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (d p G n)

theorem coboundaries_le_cocycles (n : ℕ) :
    Coboundaries p G n ≤ Cocycles p G n := by
  cases n with
  | zero =>
      simpa [Coboundaries, Cocycles] using
        (bot_le : (⊥ : Submodule (ZMod p) (Cochain p G 0)) ≤
          Cocycles p G 0)
  | succ k =>
      simpa [Coboundaries, Cocycles] using
        (LinearMap.range_le_ker_iff.mpr
          (InhomogeneousCochains.d_comp_d p G k))

def coboundariesInCocycles (n : ℕ) :
    Submodule (ZMod p) (Cocycles p G n) :=
  (Coboundaries p G n).comap (Cocycles p G n).subtype

def Cohomology (n : ℕ) : Type :=
  Cocycles p G n ⧸ coboundariesInCocycles p G n

namespace Cohomology

noncomputable instance (n : ℕ) : AddCommGroup (Cohomology p G n) :=
  inferInstanceAs
    (AddCommGroup (Cocycles p G n ⧸ coboundariesInCocycles p G n))

noncomputable instance (n : ℕ) : Module (ZMod p) (Cohomology p G n) :=
  inferInstanceAs
    (Module (ZMod p) (Cocycles p G n ⧸ coboundariesInCocycles p G n))

end Cohomology

def classMap (n : ℕ) :
    Cocycles p G n →ₗ[ZMod p] Cohomology p G n :=
  (coboundariesInCocycles p G n).mkQ

theorem classMap_eq_zero_iff (n : ℕ) (c : Cocycles p G n) :
    classMap p G n c = 0 ↔
      (c : Cochain p G n) ∈ Coboundaries p G n := by
  change
    (Submodule.Quotient.mk c :
        Cocycles p G n ⧸ coboundariesInCocycles p G n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

def IsCocycle2 (f : C(G × G, ZMod p)) : Prop :=
  ∀ g h k : G,
    f (h, k) - f (g * h, k) + f (g, h * k) - f (g, h) = 0

def ofProd (f : C(G × G, ZMod p)) : Cochain p G 2 :=
  f.comp ⟨fun g => (g 0, g 1),
    (continuous_apply 0).prodMk (continuous_apply 1)⟩

theorem ofProd_apply (f : C(G × G, ZMod p)) (g : Fin 2 → G) :
    ofProd p G f g = f (g 0, g 1) := rfl

theorem d_two_ofProd_apply (f : C(G × G, ZMod p)) (g : Fin 3 → G) :
    d p G 2 (ofProd p G f) g =
      f (g 1, g 2) - f (g 0 * g 1, g 2) +
        f (g 0, g 1 * g 2) - f (g 0, g 1) := by
  rw [d_apply, dAux.toFun, Fin.sum_univ_three]
  rw [ofProd_apply, ofProd_apply, ofProd_apply, ofProd_apply]
  have h00 : Fin.contractNth 0 (· * ·) g 0 = g 0 * g 1 := by
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    simp [Fin.castSucc_zero', Fin.succ_zero_eq_one']
  have h01 : Fin.contractNth 0 (· * ·) g 1 = g 2 := by
    rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
    simp [Fin.succ_one_eq_two']
  have h10 : Fin.contractNth 1 (· * ·) g 0 = g 0 := by
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
    simp [Fin.castSucc_zero']
  have h11 : Fin.contractNth 1 (· * ·) g 1 = g 1 * g 2 := by
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    simp [Fin.succ_one_eq_two']
  have h20 : Fin.contractNth 2 (· * ·) g 0 = g 0 := by
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
    simp [Fin.castSucc_zero']
  have h21 : Fin.contractNth 2 (· * ·) g 1 = g 1 := by
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
    simp
  rw [h00, h01, h10, h11, h20, h21]
  simp [sub_eq_add_neg, Fin.succ_zero_eq_one', Fin.succ_one_eq_two',
    pow_succ' (-1 : ZMod p) 2, neg_sq]
  ac_rfl

def ofIsCocycle2 (f : C(G × G, ZMod p)) (hf : IsCocycle2 p G f) :
    Cocycles p G 2 :=
  ⟨ofProd p G f, by
    rw [Cocycles, LinearMap.mem_ker]
    ext g
    change d p G 2 (ofProd p G f) g = (0 : ZMod p)
    rw [d_two_ofProd_apply p G f g]
    exact hf (g 0) (g 1) (g 2)⟩

def IsCocycle1 (f : C(G, ZMod p)) : Prop :=
  ∀ g h : G, f (g * h) = f g + f h

def ofSingle (f : C(G, ZMod p)) : Cochain p G 1 :=
  f.comp ⟨fun g => g 0, continuous_apply 0⟩

theorem ofSingle_apply (f : C(G, ZMod p)) (g : Fin 1 → G) :
    ofSingle p G f g = f (g 0) := rfl

theorem d_one_ofSingle_apply (f : C(G, ZMod p)) (g : Fin 2 → G) :
    d p G 1 (ofSingle p G f) g =
      f (g 1) - f (g 0 * g 1) + f (g 0) := by
  rw [d_apply, dAux.toFun, Fin.sum_univ_two]
  have hfirst : ofSingle p G f (fun i => g i.succ) = f (g 1) := by
    rw [ofSingle_apply]
    rfl
  have hzero' : Fin.contractNth 0 (· * ·) g 0 = g 0 * g 1 := by
    rw [Fin.contractNth_apply_of_eq]
    · rfl
    · rfl
  have hzero : ofSingle p G f (Fin.contractNth 0 (· * ·) g) =
      f (g 0 * g 1) := by rw [ofSingle_apply, hzero']
  have hone' : Fin.contractNth 1 (· * ·) g 0 = g 0 := by
    rw [Fin.contractNth_apply_of_lt]
    · rfl
    · decide
  have hone : ofSingle p G f (Fin.contractNth 1 (· * ·) g) = f (g 0) := by
    rw [ofSingle_apply, hone']
  rw [hfirst, hzero, hone]
  simp [sub_eq_add_neg, add_assoc]

def ofIsCocycle1 (f : C(G, ZMod p)) (hf : IsCocycle1 p G f) :
    Cocycles p G 1 :=
  ⟨ofSingle p G f, by
    rw [Cocycles, LinearMap.mem_ker]
    ext g
    change d p G 1 (ofSingle p G f) g = (0 : ZMod p)
    rw [d_one_ofSingle_apply p G f g, hf (g 0) (g 1)]
    abel⟩

def IsCoboundary2 (f : C(G × G, ZMod p)) : Prop :=
  ∃ b : C(G, ZMod p),
    ∀ g h : G, f (g, h) = b h - b (g * h) + b g

theorem ofProd_mem_coboundaries_of_isCoboundary2
    (f : C(G × G, ZMod p)) (hf : IsCoboundary2 p G f) :
    ofProd p G f ∈ Coboundaries p G 2 := by
  rcases hf with ⟨b, hb⟩
  simpa [Coboundaries] using
    (show ofProd p G f ∈ LinearMap.range (d p G 1) from by
      refine ⟨ofSingle p G b, ?_⟩
      ext g
      rw [d_one_ofSingle_apply p G b g]
      change b (g 1) - b (g 0 * g 1) + b (g 0) = f (g 0, g 1)
      simpa using (hb (g 0) (g 1)).symm)

end Submission.Tower.InhomogeneousClassAPI
