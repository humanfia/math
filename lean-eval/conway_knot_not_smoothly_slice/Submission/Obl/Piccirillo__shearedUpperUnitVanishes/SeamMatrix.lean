-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SeamMatrix.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSelectors

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SeamMatrix

open ColorBundle DiskReplay.DiskValue Matrix
open scoped Classical Kronecker
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite ColorBundle.Wiring.finiteLift

variable {B C E : Type} {W : Wiring B C E} {X X' : ColorBundle B} {Y Y' : ColorBundle C}
variable (F : Charts W)
abbrev LeftValue (B : Type) := (B → Bool) → ℂ

/-- Both factors read the same lift in one direct summand before the Fourier conversion. -/
def kernel {φ : E → Bool} {m m' : B → B} {n n' : C → C}
    (src : Fits (F m n).mate φ) (dst : Fits (F m' n').mate φ)
    (f : LeftValue B) (g : LeftValue C) :
    Matrix (Fin (F m' n').count → Bool) (Fin (F m n).count → Bool) ℂ :=
  fun v u =>
    let z := F.extension m' n' dst v
    let a := F.extension m n src u
    if z = a then f (W.left a) * g (W.right a) else 0

private theorem joint_at (f : X.Hom X') (g : Y.Hom Y') {φ : E → Bool}
    (z : Joint W X' Y' φ) (a : Joint W X Y φ) (p : LeftValue B) (q : LeftValue C)
    (hf : ∀ ψ (hz : X'.valid z.2.1.val ψ) (ha : X.valid a.2.1.val ψ), f ψ ⟨_,hz⟩ ⟨_,ha⟩ = p ψ)
    (hg : ∀ ψ (hz : Y'.valid z.2.2.val ψ) (ha : Y.valid a.2.2.val ψ), g ψ ⟨_,hz⟩ ⟨_,ha⟩ = q ψ) :
    jointMap W f g φ z a = if z.1 = a.1 then p (W.left a.1) * q (W.right a.1) else 0 := by
  obtain ⟨θ,z,w⟩ := z
  obtain ⟨η,a,b⟩ := a
  by_cases h : θ = η
  · subst η
    simp only [jointMap,Matrix.blockDiagonal'_apply_eq,Matrix.kronecker_apply,ite_true]
    exact congrArg₂ (· * ·) (hf _ z.property a.property) (hg _ w.property b.property)
  · exact (Matrix.blockDiagonal'_apply_ne _ _ _ h).trans (ite_eq_right h).symm

theorem block_at (f : X.Hom X') (g : Y.Hom Y') {φ : E → Bool}
    (z : F.Pair X' Y' φ) (a : F.Pair X Y φ) (p : LeftValue B) (q : LeftValue C)
    (hf : ∀ ψ (hz : X'.valid z.val.1 ψ) (ha : X.valid a.val.1 ψ), f ψ ⟨_,hz⟩ ⟨_,ha⟩ = p ψ)
    (hg : ∀ ψ (hz : Y'.valid z.val.2 ψ) (ha : Y.valid a.val.2 ψ), g ψ ⟨_,hz⟩ ⟨_,ha⟩ = q ψ) :
    F.coloredBlock f g z a = kernel F a.property z.property p q := by
  ext v u
  exact joint_at f g _ _ p q hf hg

def castColor {n m : ℕ} (h : n = m) (a : Color n) : Color m := a ∘ finCongr h.symm

theorem castColor_rfl {n : ℕ} (a : Color n) : castColor rfl a = a := rfl

theorem read_cast {n m : ℕ} (h : n = m) (S : DiskReplay.Joint.Side)
    (φ : Color n) (u : Color S.count) (i : ℕ) : S.readColors (castColor h φ) u i = S.readColors φ u i := by
  subst m
  rfl

theorem value_cast {n m : ℕ} (h : n = m) (f : Color n) (g : Color m)
    (eq : ∀ i, g (finCongr h i) = f i) (a b d : ℕ) : value g a b d = value f a b d := by
  subst m
  rw [show g = f from funext eq]

variable {G : PackedDiskMatching.Layout} {l : DiskReplay.Layout}
variable (F : Charts (LedgerSeamChart.wiring G))
variable {ma mb : Fin G.before → Fin G.before} {ra rb : Fin 4 → Fin 4}
variable {A Z : DiskReplay.Joint.Side} (A' : StageSelectors.Describes (F ma ra) A)
  (Z' : StageSelectors.Describes (F mb rb) Z)

structure Widths (G : PackedDiskMatching.Layout) (l : DiskReplay.Layout) : Prop where
  old : l.oldSize = G.before
  outer : l.outerPorts.length = G.after
  size : l.size = PackedDiskMatching.Size G

theorem condition (w : Widths G l) {φ : Color G.after}
    (src : Fits (F ma ra).mate φ) (dst : Fits (F mb rb).mate φ)
    (v : Color (F mb rb).count) (u : Color (F ma ra).count) :
    (List.range l.size).all (fun i => A.readColors (castColor w.outer.symm φ) (castColor A'.count u) i ==
      Z.readColors (castColor w.outer.symm φ) (castColor Z'.count v) i) = true ↔
      F.extension mb rb dst v = F.extension ma ra src u := by
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq,read_cast]
  constructor
  · intro hh
    apply Subtype.ext
    funext i
    rw [StageSelectors.extension_slot Z' dst v i,StageSelectors.extension_slot A' src u i]
    exact (hh i.val (w.size.symm ▸ i.isLt)).symm
  · intro he j hj
    let i : Fin (PackedDiskMatching.Size G) := ⟨j,w.size ▸ hj⟩
    exact (StageSelectors.extension_slot A' src u i).symm.trans
      ((congrArg (fun x : (LedgerSeamChart.wiring G).Lift φ => x.val i) he.symm).trans
        (StageSelectors.extension_slot Z' dst v i))

theorem block_numeric (w : Widths G l) {φ : Color G.after}
    (src : Fits (F ma ra).mate φ) (dst : Fits (F mb rb).mate φ)
    (a b r s dots : ℕ) (v : Color (F mb rb).count) (u : Color (F ma ra).count) :
    DiskReplay.Joint.coloredBlock l a b r s dots A Z (castColor w.outer.symm φ)
      (castColor Z'.count v) (castColor A'.count u) =
    kernel F src dst (fun ψ => value ψ a b dots) (fun ψ => value ψ r s 0) v u := by
  unfold DiskReplay.Joint.coloredBlock kernel
  dsimp only
  simp only [condition F A' Z' w src dst v u]
  split
  · congr 1
    · symm
      apply value_cast w.old
      intro i
      exact (StageSelectors.extension_slot A' src u (DiskWiring.old G (finCongr w.old i))).trans
        (read_cast w.outer.symm A φ (castColor A'.count u) i.val).symm
    · have h4 : l.size-l.oldSize = 4 := by rw [w.size,w.old]; exact Nat.add_sub_cancel_left _ _
      symm
      apply value_cast h4
      intro i
      change (F.extension ma ra src u).val (DiskWiring.corner G (finCongr h4 i)) = _
      rw [StageSelectors.extension_slot A' src u,read_cast]
      change _ = A.readColors φ _ (l.oldSize + i.val)
      exact congrArg (A.readColors φ (castColor A'.count u)) (congrArg (fun n => n + i.val) w.old.symm)
  · rfl

/-- A single ordinary-basis coefficient after converting the free circles. -/
def entry {n m : ℕ} (M : Matrix (Color m) (Color n) ℂ) (y : Color m) (x : Color n) : ℂ :=
  (DiskReplay.Joint.basis m * M * DiskReplay.Joint.dual n) y x

theorem entry_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (M : Matrix (Color m') (Color n') ℂ) (y : Color m) (x : Color n) :
    entry M (castColor hm y) (castColor hn x) =
      entry (fun v u => M (castColor hm v) (castColor hn u)) y x := by
  subst m'; subst n'
  rfl

theorem entry_add {n m : ℕ} (M N : Matrix (Color m) (Color n) ℂ) (y : Color m) (x : Color n) :
    entry (M + N) y x = entry M y x + entry N y x := by simp [entry,Matrix.mul_add,Matrix.add_mul]

theorem entry_smul {n m : ℕ} (z : ℂ) (M : Matrix (Color m) (Color n) ℂ) (y : Color m) (x : Color n) :
    entry (z • M) y x = z * entry M y x := by simp [entry,Matrix.mul_smul,Matrix.smul_mul]

theorem entry_zero {n m : ℕ} (y : Color m) (x : Color n) :
    entry (0 : Matrix (Color m) (Color n) ℂ) y x = 0 := by simp [entry]

theorem kernel_numeric (w : Widths G l) {φ : Color G.after}
    (src : Fits (F ma ra).mate φ) (dst : Fits (F mb rb).mate φ)
    (a b r s dots : ℕ) (y : Color (F mb rb).count) (x : Color (F ma ra).count) :
    entry (DiskReplay.Joint.coloredBlock l a b r s dots A Z (castColor w.outer.symm φ))
      (castColor Z'.count y) (castColor A'.count x) =
    entry (kernel F src dst (fun ψ => value ψ a b dots) (fun ψ => value ψ r s 0)) y x := by
  rw [entry_cast]
  congr 1
  funext v u
  exact block_numeric F A' Z' w src dst a b r s dots v u

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SeamMatrix
