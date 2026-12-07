-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/TangleEdit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorMaps

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open scoped Classical
noncomputable section

attribute [local instance] finiteGen Wiring.finiteLift
attribute [local instance] fiberFinite

local infixr:75 " ≫ₘ " => comp

variable {B C E : Type}

/-- The local differential and the map to the marked oriented smoothing,
written in each external color. -/
structure Marked (X O : ColorBundle B) where
  D : X.Hom X
  U : X.Hom O

/-- An ordinary rational change of generators preserving both the matching
and the quantum shift. Such a map preserves filtration in every closure. -/
def Plain {X Y : ColorBundle B} (f : X.Hom Y) : Prop :=
  ∃ v : Matrix Y.Gen X.Gen ℚ,
    (∀ y x, v y x ≠ 0 → Y.mate y = X.mate x ∧ Y.q y = X.q x) ∧
    ∀ c (y : Y.Fiber c) (x : X.Fiber c), f c y x = (v y.val x.val : ℂ)

theorem plain_ident (X : ColorBundle B) : Plain (ident X) := by
  refine ⟨1, ?_, ?_⟩
  · intro y x hn
    obtain rfl : y = x := by simpa [Matrix.one_apply] using hn
    exact ⟨rfl,rfl⟩
  · intro c y x
    by_cases h : y = x
    · subst x; simp [ident]
    · have hv : y.val ≠ x.val := fun e => h (Subtype.ext e)
      simp [ident,h,hv]

theorem plain_parity (X : ColorBundle B) : Plain (parity X) := by
  let v : X.Gen → ℚ := fun i => if X.h i % 2 = 0 then 1 else -1
  refine ⟨Matrix.diagonal v, ?_, ?_⟩
  · intro y x hn
    by_contra h
    exact hn (Matrix.diagonal_apply_ne' _ (by rintro rfl; simp at h))
  · intro c y x
    by_cases h : y = x
    · subst x
      simp only [parity,Matrix.diagonal_apply_eq,paritySign,v]
      split <;> norm_num
    · have hv := fun e => h (Subtype.ext e)
      simp [parity, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ hv]

/-- The coordinate and grading laws for the concrete color gluing operation. -/
structure Assembly (G : Wiring B C E) where
  sew : ∀ (X : ColorBundle B) (Y : ColorBundle C), Join G X Y
  parity_sew : ∀ X Y, parity (sew X Y).obj =
    Join.map (sew X Y) (sew X Y) (parity X) (parity Y)
  plain_sew : ∀ {X X' Y Y'} {f : X.Hom X'} {g : Y.Hom Y'}, Plain f → Plain g →
    Plain (Join.map (sew X Y) (sew X' Y') f g)

namespace Assembly
variable {G : Wiring B C E} (J : Assembly G)
  {X X' X'' O : ColorBundle B} {Y Y' Y'' P : ColorBundle C}

abbrev obj (X : ColorBundle B) (Y : ColorBundle C) := (J.sew X Y).obj

def tensor (f : X.Hom X') (g : Y.Hom Y') : (J.obj X Y).Hom (J.obj X' Y') :=
  Join.map (J.sew X Y) (J.sew X' Y') f g

theorem compose (f' : X'.Hom X'') (f : X.Hom X') (g' : Y'.Hom Y'') (g : Y.Hom Y') :
    J.tensor f' g' ≫ₘ J.tensor f g = J.tensor (f' ≫ₘ f) (g' ≫ₘ g) :=
  (Join.map_comp _ _ _ _ _ _ _).symm

@[simp] theorem id_tensor_id (X : ColorBundle B) (Y : ColorBundle C) :
    J.tensor (ident X) (ident Y) = ident (J.obj X Y) := Join.map_ident _

@[simp] theorem tensor_zero (f : X.Hom X') :
    J.tensor f (0 : Y.Hom Y') = 0 := Join.zero_right _ _ _

@[simp] theorem zero_tensor (g : Y.Hom Y') :
    J.tensor (0 : X.Hom X') g = 0 := Join.zero_left _ _ _

theorem tensor_add_left (f k : X.Hom X') (g : Y.Hom Y') :
    J.tensor (f+k) g = J.tensor f g + J.tensor k g := Join.add_left _ _ _ _ _
theorem tensor_add_right (f : X.Hom X') (g k : Y.Hom Y') :
    J.tensor f (g+k) = J.tensor f g + J.tensor f k := Join.add_right _ _ _ _ _
theorem tensor_sub_left (f k : X.Hom X') (g : Y.Hom Y') :
    J.tensor (f-k) g = J.tensor f g - J.tensor k g := Join.sub_left _ _ _ _ _
theorem tensor_sub_right (f : X.Hom X') (g k : Y.Hom Y') :
    J.tensor f (g-k) = J.tensor f g - J.tensor f k := Join.sub_right _ _ _ _ _

theorem parity_tensor (X : ColorBundle B) (Y : ColorBundle C) :
    parity (J.obj X Y) = J.tensor (parity X) (parity Y) := J.parity_sew _ _

/-- Gluing adds the two tensor differentials. A fixed output map reads all
newly closed oriented circles in the unit label. -/
def paste (A : Marked X O) (B' : Marked Y P) {R : ColorBundle E}
    (read : (J.obj O P).Hom R) : Marked (J.obj X Y) R where
  D := J.tensor A.D (ident Y) + J.tensor (parity X) B'.D
  U := read ≫ₘ J.tensor A.U B'.U

end Assembly

/-- The data of an invertible local block cancellation.  The partial inverse
H, its reverse V, and the surviving coordinate maps are rational and graded.
The corrected inclusion L can have nontrivial colored coefficients. -/
structure Edit {X K O : ColorBundle B} (A : Marked X O) (Z : Marked K O) where
  e : K.Hom X
  r : X.Hom K
  H : X.Hom X
  V : X.Hom X
  L : K.Hom X
  e_plain : Plain e
  r_plain : Plain r
  H_plain : Plain H
  V_plain : Plain V
  re : r ≫ₘ e = ident K
  decomp : (e ≫ₘ r) + (H ≫ₘ V) + (V ≫ₘ H) = ident X
  rH : r ≫ₘ H = 0
  He : H ≫ₘ e = 0
  HH : H ≫ₘ H = 0
  HDH : H ≫ₘ A.D ≫ₘ H = H
  HGh : H ≫ₘ parity X ≫ₘ H = 0
  HGe : H ≫ₘ parity X ≫ₘ e = 0
  rGL : r ≫ₘ parity X ≫ₘ L = parity K
  inclusion : L = e - (H ≫ₘ A.D ≫ₘ e)
  differential : Z.D = r ≫ₘ A.D ≫ₘ L
  evaluation : Z.U = A.U ≫ₘ L

namespace Edit
variable {X K O : ColorBundle B} {A : Marked X O} {Z : Marked K O} (p : Edit A Z)

theorem rL : p.r ≫ₘ p.L = ident K := by
  rw [p.inclusion, comp_sub, ← comp_assoc p.r p.H, p.rH, zero_comp, sub_zero, p.re]

/-- A cancellation remains valid after adjoining an arbitrary right tangle. -/
def onLeft {G : Wiring B C E} (J : Assembly G) {Y P : ColorBundle C} (W : Marked Y P)
    {R : ColorBundle E} (out : (J.obj O P).Hom R) :
    Edit (J.paste A W out) (J.paste Z W out) where
  e := J.tensor p.e (ident Y)
  r := J.tensor p.r (ident Y)
  H := J.tensor p.H (ident Y)
  V := J.tensor p.V (ident Y)
  L := J.tensor p.L (ident Y)
  e_plain := J.plain_sew p.e_plain (plain_ident _)
  r_plain := J.plain_sew p.r_plain (plain_ident _)
  H_plain := J.plain_sew p.H_plain (plain_ident _)
  V_plain := J.plain_sew p.V_plain (plain_ident _)
  re := by simp only [J.compose, ident_comp, p.re, J.id_tensor_id]
  decomp := by
    simp only [J.compose, ident_comp, ← J.tensor_add_left, p.decomp, J.id_tensor_id]
  rH := by simp [J.compose, p.rH]
  He := by simp [J.compose, p.He]
  HH := by simp [J.compose, p.HH]
  HDH := by simp [Assembly.paste, add_comp, comp_add, J.compose, p.HDH, p.HGh]
  HGh := by simp [J.parity_tensor, J.compose, p.HGh]
  HGe := by simp [J.parity_tensor, J.compose, p.HGe]
  rGL := by simp [J.parity_tensor, J.compose, p.rGL]
  inclusion := by simp [Assembly.paste, add_comp, comp_add, J.compose, p.HGe, p.inclusion,
    J.tensor_sub_left]
  differential := by simp [Assembly.paste, add_comp, comp_add, J.compose, p.rGL, p.differential]
  evaluation := by simp [Assembly.paste, comp_assoc, J.compose, p.evaluation]

/-- On the right factor the inverse pivot and its reverse acquire the Koszul
sign of the left factor. Both signs square to the identity. -/
def onRight {D : Type} {G : Wiring D B E} (J : Assembly G) {Y P : ColorBundle D}
    (W : Marked Y P) {R : ColorBundle E} (out : (J.obj P O).Hom R) :
    Edit (J.paste W A out) (J.paste W Z out) where
  e := J.tensor (ident Y) p.e
  r := J.tensor (ident Y) p.r
  H := J.tensor (parity Y) p.H
  V := J.tensor (parity Y) p.V
  L := J.tensor (ident Y) p.L
  e_plain := J.plain_sew (plain_ident _) p.e_plain
  r_plain := J.plain_sew (plain_ident _) p.r_plain
  H_plain := J.plain_sew (plain_parity _) p.H_plain
  V_plain := J.plain_sew (plain_parity _) p.V_plain
  re := by simp [J.compose,p.re]
  decomp := by simp only [J.compose, ident_comp, parity_sq, ← J.tensor_add_right, p.decomp,
    J.id_tensor_id]
  rH := by simp [J.compose,p.rH]
  He := by simp [J.compose,p.He]
  HH := by simp [J.compose,p.HH]
  HDH := by simp [Assembly.paste,add_comp,comp_add,J.compose,p.HH,p.HDH,parity_sq]
  HGh := by simp [J.parity_tensor,J.compose,p.HGh]
  HGe := by simp [J.parity_tensor,J.compose,p.HGe]
  rGL := by simp [J.parity_tensor,J.compose,p.rGL]
  inclusion := by simp [Assembly.paste,add_comp,comp_add,J.compose,p.He,parity_sq,p.inclusion,
    J.tensor_sub_right]
  differential := by simp [Assembly.paste,add_comp,comp_add,J.compose,p.rL,p.differential]
  evaluation := by simp [Assembly.paste,comp_assoc,J.compose,p.evaluation]

end Edit
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
