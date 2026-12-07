-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Gaussian.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PairCoordinates

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open scoped Classical
noncomputable section
attribute [local instance] finiteGen fiberFinite

local infixr:75 " ≫ₘ " => comp

namespace PairSites
variable {B : Type} {X K O T : ColorBundle B} (s : PairSites X K)

abbrev embedOp : K.Hom X := coordinates s.E
abbrev readOp : X.Hom K := coordinates s.R
abbrev inverseOp : X.Hom X := coordinates s.backward
abbrev pivotOp : X.Hom X := coordinates s.forward

private theorem embed_matrix (φ : B → Bool) : s.embedOp φ =
    (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ).submatrix id s.kept := by
  ext z k
  by_cases h : z = s.kept k
  · subst z
    change (((1 : Matrix X.Gen X.Gen ℚ) (s.old k.val) (s.old k.val) : ℚ) : ℂ) =
      (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ) (s.kept k) (s.kept k)
    simp
  · have e : z.val ≠ s.old k.val := fun t => h (Subtype.ext t)
    simp [embedOp,coordinates,E,Submission.Lib.LeeCancellation.coord,h,e]

private theorem read_matrix (φ : B → Bool) : s.readOp φ =
    (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ).submatrix s.kept id := by
  ext k z
  have he := congrFun (congrFun (s.embed_matrix φ) z) k
  change s.embedOp φ z k = (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ) (s.kept k) z
  rw [← Matrix.transpose_one (n := X.Fiber φ)]
  exact he

theorem kept_col (N : X.Hom T) {φ : B → Bool} (z : T.Fiber φ) (k : K.Fiber φ) :
    (N ≫ₘ s.embedOp) φ z k = N φ z (s.kept k) := by
  change (N φ * s.embedOp φ) z k = _
  rw [s.embed_matrix]
  change (N φ * (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ)) z (s.kept k) = _
  rw [Matrix.mul_one]

theorem kept_row (N : T.Hom X) {φ : B → Bool} (k : K.Fiber φ) (a : T.Fiber φ) :
    (s.readOp ≫ₘ N) φ k a = N φ (s.kept k) a := by
  change (s.readOp φ * N φ) k a = _
  rw [s.read_matrix]
  change ((1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ) * N φ) (s.kept k) a = _
  rw [Matrix.one_mul]

def loF {φ : B → Bool} (h : X.valid s.low φ) : X.Fiber φ := ⟨s.low,h⟩
def hiF {φ : B → Bool} (h : X.valid s.low φ) : X.Fiber φ := ⟨s.high,s.valid_high h⟩

private theorem inverse_matrix (φ : B → Bool) : s.inverseOp φ =
    if h : X.valid s.low φ then
      Matrix.single (s.loF h) (s.hiF h) (s.weight : ℂ)⁻¹
    else 0 := by
  split
  next h =>
    ext z a
    by_cases e : s.loF h = z ∧ s.hiF h = a
    · obtain ⟨rfl,rfl⟩ := e
      rw [Matrix.single_apply_same]
      change ((Matrix.single s.low s.high (s.weight⁻¹) s.low s.high : ℚ) : ℂ) = _
      rw [Matrix.single_apply_same,Rat.cast_inv]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ e]
      have hn : ¬(s.low = z.val ∧ s.high = a.val) :=
        fun ⟨u,v⟩ => e ⟨Subtype.ext u,Subtype.ext v⟩
      change ((Matrix.single s.low s.high (s.weight⁻¹) z.val a.val : ℚ) : ℂ) = 0
      rw [Matrix.single_apply_of_ne _ _ _ _ _ hn,Rat.cast_zero]
  next h =>
    ext z a
    have hn : s.low ≠ z.val := fun e => h (e ▸ z.property)
    simp [inverseOp,coordinates,backward,hn, Matrix.zero_apply]

/-- The pivot value is constant on every color fiber in which the two
generators occur. -/
abbrev IsPivot (A : Marked X O) := ∀ φ (h : X.valid s.low φ),
    A.D φ (s.hiF h) (s.loF h) = (s.weight : ℂ)

private theorem triangular (A : Marked X O) (h : s.IsPivot A) :
    s.inverseOp ≫ₘ A.D ≫ₘ s.inverseOp = s.inverseOp := by
  funext φ
  change s.inverseOp φ * (A.D φ * s.inverseOp φ) = s.inverseOp φ
  rw [s.inverse_matrix]
  split
  next hv =>
    have hn : (s.weight : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr s.weight_ne
    rw [← Matrix.mul_assoc,Matrix.single_mul_mul_single,h φ hv,inv_mul_cancel₀ hn,one_mul]
  next => simp

/-- The corrected inclusion in this single summand cancellation. -/
def inclusionOp (A : Marked X O) : K.Hom X := s.embedOp - (s.inverseOp ≫ₘ A.D ≫ₘ s.embedOp)

private theorem single_middle {I J P : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix J I ℂ) (D : Matrix I P ℂ) (l u : I) (v : ℂ) (z : J) (a : P) :
    (N * Matrix.single l u v * D) z a = N z l * v * D u a := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single u (fun j hj => by
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj,zero_mul]),Matrix.mul_single_apply_same]

/-- The Schur update on any outgoing matrix, including the marked row. -/
def schurEntry (A : Marked X O) (N : X.Hom T) {φ : B → Bool}
    (z : T.Fiber φ) (k : K.Fiber φ) : ℂ :=
  N φ z (s.kept k) - if h : X.valid s.low φ then
    N φ z (s.loF h) * (s.weight : ℂ)⁻¹ * A.D φ (s.hiF h) (s.kept k)
    else 0

theorem corrected_entry (A : Marked X O) (N : X.Hom T)
    {φ : B → Bool} (z : T.Fiber φ) (k : K.Fiber φ) :
    (N ≫ₘ s.inclusionOp A) φ z k = s.schurEntry A N z k := by
  rw [inclusionOp,comp_sub,← comp_assoc,← comp_assoc]
  simp only [Pi.sub_apply,Matrix.sub_apply,s.kept_col,schurEntry]
  congr 1
  change ((N φ * s.inverseOp φ) * A.D φ) z (s.kept k) = _
  rw [s.inverse_matrix]
  split
  · exact single_middle _ _ _ _ _ _ _
  · simp

private theorem reOp : s.readOp ≫ₘ s.embedOp = ident K := by
  rw [embedOp,readOp,coordinates_mul _ _ s.e_keeps,s.re,coordinates_one]

private theorem read_inverse : s.readOp ≫ₘ s.inverseOp = 0 := by
  rw [readOp,inverseOp,coordinates_mul _ _ s.h_keeps,s.rH,coordinates_zero]

private theorem inverse_embed : s.inverseOp ≫ₘ s.embedOp = 0 := by
  rw [inverseOp,embedOp,coordinates_mul _ _ s.e_keeps,s.He,coordinates_zero]

private theorem inverse_parity : s.inverseOp ≫ₘ parity X ≫ₘ s.inverseOp = 0 := by
  rw [← coordinates_parity,← comp_assoc,inverseOp, coordinates_mul _ _ (keeps_parity X),
    coordinates_mul _ _ s.h_keeps,s.h_parity_h,coordinates_zero]

private theorem parity_embed : parity X ≫ₘ s.embedOp = s.embedOp ≫ₘ parity K := by
  rw [← coordinates_parity,← coordinates_parity,embedOp,coordinates_mul _ _ s.e_keeps,
    coordinates_mul _ _ (keeps_parity K),s.parity_e]

private theorem read_parity : s.readOp ≫ₘ parity X = parity K ≫ₘ s.readOp := by
  rw [← coordinates_parity,← coordinates_parity,readOp,coordinates_mul _ _ (keeps_parity X),
    coordinates_mul _ _ s.r_keeps,s.r_parity]

/-- A verified single-pivot Schur update of the differential and orientation
row gives a cancellation valid under every subsequent attachment. -/
def edit_of_schur (A : Marked X O) (Z : Marked K O) (hp : s.IsPivot A)
    (hd : ∀ φ (z k : K.Fiber φ), Z.D φ z k = s.schurEntry A A.D (s.kept z) k)
    (hu : ∀ φ (o : O.Fiber φ) (k : K.Fiber φ), Z.U φ o k = s.schurEntry A A.U o k) :
    Edit A Z where
  e := s.embedOp
  r := s.readOp
  H := s.inverseOp
  V := s.pivotOp
  L := s.inclusionOp A
  e_plain := plain_coordinates _ s.e_keeps
  r_plain := plain_coordinates _ s.r_keeps
  H_plain := plain_coordinates _ s.h_keeps
  V_plain := plain_coordinates _ s.v_keeps
  re := s.reOp
  decomp := by
    simp only [embedOp,readOp,inverseOp,pivotOp,coordinates_mul _ _ s.r_keeps,
      coordinates_mul _ _ s.h_keeps,coordinates_mul _ _ s.v_keeps,← coordinates_add,
      s.decomposition,coordinates_one]
  rH := s.read_inverse
  He := s.inverse_embed
  HH := by rw [inverseOp,coordinates_mul _ _ s.h_keeps,s.HH,coordinates_zero]
  HDH := s.triangular A hp
  HGh := s.inverse_parity
  HGe := by rw [s.parity_embed,← comp_assoc,s.inverse_embed,zero_comp]
  rGL := by
    rw [← comp_assoc,s.read_parity,comp_assoc,inclusionOp,comp_sub,s.reOp,← comp_assoc,
      s.read_inverse,zero_comp,sub_zero,comp_ident]
  inclusion := rfl
  differential := by
    funext φ z k
    rw [s.kept_row,s.corrected_entry,hd]
  evaluation := by
    funext φ o k
    rw [s.corrected_entry,hu]

end PairSites
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
