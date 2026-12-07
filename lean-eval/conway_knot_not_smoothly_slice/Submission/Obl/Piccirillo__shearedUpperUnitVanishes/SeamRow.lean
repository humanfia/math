-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SeamRow.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SeamMatrix
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColoredRows

import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PlainAssembly

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SeamRow

open ColorBundle DiskReplay DiskReplay.DiskValue SeamMatrix
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite ColorBundle.Wiring.finiteLift

variable {G : PackedDiskMatching.Layout} (F : Charts (LedgerSeamChart.wiring G))
variable {ma mb : Fin G.before → Fin G.before} {ra rb : Fin 4 → Fin 4}
variable {φ : Color G.after} (src : Fits (F ma ra).mate φ) (dst : Fits (F mb rb).mate φ)

def terms {n : ℕ} (xs : List Term) (j a b : ℕ) (ψ : Color n) : ℂ :=
  (xs.map (fun k => if k.src = j then (k.coeff : ℂ) * value ψ a b k.dots else 0)).sum

theorem cast_labels {n m : ℕ} (h : n = m) (v : ℕ) : castColor h (labels n v) = labels m v := by
  subst m
  rfl

theorem values (xs : List Term) (j a b r s : ℕ)
    (y : Color (F mb rb).count) (x : Color (F ma ra).count) :
    entry (kernel F src dst (terms xs j a b) (fun ψ => value ψ r s 0)) y x =
      (xs.map fun k => if k.src = j then (k.coeff : ℂ) *
        entry (kernel F src dst (fun ψ => value ψ a b k.dots) (fun ψ => value ψ r s 0)) y x else 0).sum := by
  induction xs with
  | nil =>
    rw [show kernel F src dst (terms [] j a b) (fun ψ => value ψ r s 0) = 0 by
      ext v u; simp [kernel,terms]]
    exact entry_zero y x
  | cons k xs ih =>
    by_cases h : k.src = j
    · have sum : kernel F src dst (terms (k::xs) j a b) (fun ψ => value ψ r s 0) =
          (k.coeff : ℂ) • kernel F src dst (fun ψ => value ψ a b k.dots) (fun ψ => value ψ r s 0) +
            kernel F src dst (terms xs j a b) (fun ψ => value ψ r s 0) := by
        ext v u
        simp only [kernel,terms,List.map_cons,List.sum_cons,ite_eq_left h,Matrix.add_apply,Matrix.smul_apply,
          smul_eq_mul]
        split <;> ring
      rw [sum,entry_add,entry_smul,ih]
      simp only [List.map_cons,List.sum_cons,ite_eq_left h]
    · have reduced : @terms G.before (k::xs) j a b = terms xs j a b := by
        funext ψ
        simp only [terms,List.map_cons,List.sum_cons,ite_eq_right h,zero_add]
      rw [reduced,ih,List.map_cons,List.sum_cons,ite_eq_right h,zero_add]

variable {X X' : ColorBundle (Fin G.before)} {Y Y' : ColorBundle (Fin 4)}
variable {S : Stage} (w : Widths G S.layout)

abbrev side (S : Stage) (m : ℕ) (b : Bool) := Joint.fromKey S.crossing S.layout S.books ⟨m,b⟩

/-- A sparse predecessor row sewn to the selected local crossing coefficient.
The source and target may be arbitrary live sites or the oriented output. -/
theorem tensor (f : X.Hom X') (g : Y.Hom Y') (z : F.Pair X' Y' φ) (a : F.Pair X Y φ)
    (source : Child) (b : ℕ) (low high : Bool) (y : ℕ) (xs : List Term)
    (A : StageSelectors.Describes (F.cell X Y a.val) (side S (S.before.vertex source.parent).matching source.bit))
    (Z : StageSelectors.Describes (F.cell X' Y' z.val) (side S b high))
    (hf : ∀ ψ (hz : X'.valid z.val.1 ψ) (ha : X.valid a.val.1 ψ), f ψ ⟨_,hz⟩ ⟨_,ha⟩ =
      terms xs source.parent (S.before.vertex source.parent).matching b ψ)
    (hg : ∀ ψ (hz : Y'.valid z.val.2 ψ) (ha : Y.valid a.val.2 ψ), g ψ ⟨_,hz⟩ ⟨_,ha⟩ =
      if low = source.bit then value ψ (S.crossing.resolve low) (S.crossing.resolve high) 0 else 0) :
    F.assembly.tensor f g φ
      ((F.groupJoined X' Y' φ).symm ⟨z,labels _ y⟩)
      ((F.groupJoined X Y φ).symm ⟨a,labels _ source.label⟩) =
      (xs.map fun k => Expansion.fourierContribution S (castColor w.outer.symm φ)
        k b low high y 1 source).sum := by
  rw [show F.assembly.tensor f g = Join.map (F.glue X Y) (F.glue X' Y') f g from rfl,F.glued_entry,
    block_at F f g z a _ _ hf hg]
  change entry (kernel F a.property z.property _ _) _ _ = _
  by_cases eb : low = source.bit
  · subst low
    simp only [eq_self,ite_true]
    erw [values]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases eq : k.src = source.parent
    · have h := kernel_numeric F A Z w a.property z.property (S.before.vertex source.parent).matching b
        (S.crossing.resolve source.bit) (S.crossing.resolve high) k.dots (labels _ y) (labels _ source.label)
      simp only [cast_labels] at h
      simp only [Expansion.fourierContribution,Coverage.query,eq,and_self,ite_true,Int.cast_one,one_mul]
      exact congrArg (fun v : ℂ => (k.coeff : ℂ) * v) h.symm
    · simp only [Expansion.fourierContribution,eq,false_and,ite_false]
  · simp only [ite_eq_right eb]
    rw [show kernel F a.property z.property (terms xs source.parent (S.before.vertex source.parent).matching b)
        (fun _ => 0) = 0 by ext v u; simp [kernel]]
    erw [entry_zero]
    simp [Expansion.fourierContribution,eb]

theorem tensor_zero (f : X.Hom X') (g : Y.Hom Y') (z : F.Pair X' Y' φ) (a : F.Pair X Y φ)
    (y : Color (F.cell X' Y' z.val).count) (x : Color (F.cell X Y a.val).count)
    (p : LeftValue (Fin G.before))
    (hf : ∀ ψ (hz : X'.valid z.val.1 ψ) (ha : X.valid a.val.1 ψ), f ψ ⟨_,hz⟩ ⟨_,ha⟩ = p ψ)
    (hg : ∀ ψ (hz : Y'.valid z.val.2 ψ) (ha : Y.valid a.val.2 ψ), g ψ ⟨_,hz⟩ ⟨_,ha⟩ = 0) :
    F.assembly.tensor f g φ ((F.groupJoined X' Y' φ).symm ⟨z,y⟩) ((F.groupJoined X Y φ).symm ⟨a,x⟩) = 0 := by
  rw [show F.assembly.tensor f g = Join.map (F.glue X Y) (F.glue X' Y') f g from rfl,F.glued_entry,
    block_at F f g z a p (fun _ => 0) hf hg]
  change entry (kernel F a.property z.property p (fun _ => 0)) y x = 0
  rw [show kernel F a.property z.property p (fun _ => 0) = 0 by ext v u; simp [kernel]]
  exact entry_zero _ _

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SeamRow
