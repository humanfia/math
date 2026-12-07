-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/PatternMark.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PatternCharacters

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Matrix ColorBundle
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite ColorBundle.Wiring.finiteLift

namespace ColorBundle

/-- The constant boundary coloring contains every generator, so it determines
the full coefficient matrix of a plain map. -/
theorem coordinates_unique {B : Type} {X Y : ColorBundle B} (f : X.Hom Y) (h : Plain f)
    {v : Matrix Y.Gen X.Gen ℚ} (hv : ∀ φ (i : Y.Fiber φ) (j : X.Fiber φ), f φ i j = (v i.val j.val : ℂ)) :
    h.choose = v := by
  ext i j
  let z : Y.Fiber (fun _ => false) := ⟨i,fun _ => rfl⟩
  let a : X.Fiber (fun _ => false) := ⟨j,fun _ => rfl⟩
  exact Rat.cast_injective (α := ℂ) ((h.choose_spec.2 _ z a).symm.trans (hv _ z a))

theorem Charts.coordinates_join {B C E : Type} {G : Wiring B C E} (F : Charts G)
    {X X' : ColorBundle B} {Y Y' : ColorBundle C}
    (v : Matrix X'.Gen X.Gen ℚ) (w : Matrix Y'.Gen Y.Gen ℚ)
    (hv : Keeps X X' v) (hw : Keeps Y Y' w) :
    F.assembly.tensor (coordinates (X := X) (Y := X') v) (coordinates (X := Y) (Y := Y') w) =
      coordinates (X := F.joined X Y) (Y := F.joined X' Y') (F.jointCoefficients v w) := by
  funext φ z a
  refine (F.plain_entry (plain_coordinates v hv) (plain_coordinates w hw) z a).trans ?_
  rw [coordinates_unique _ (plain_coordinates v hv) (v := v) (fun _ _ _ => rfl),
    coordinates_unique _ (plain_coordinates w hw) (v := w) (fun _ _ _ => rfl)]
  rfl

end ColorBundle

namespace Pattern
attribute [local instance] finiteState finiteInside

variable {B C E : Type}

def unitGen (P : Pattern B) (s : P.State) : P.bundle.Gen := ⟨s,fun _ => false⟩

def orientation (P : Pattern B) (s : P.State) : ColorBundle B where
  Gen := Unit
  finiteGen := inferInstance
  mate _ := P.mate s
  h _ := 0
  q _ := P.bundle.q (P.unitGen s)

def marker (P : Pattern B) (s : P.State) : Matrix (P.orientation s).Gen P.bundle.Gen ℚ :=
  fun _ a => if a = P.unitGen s then 1 else 0

theorem marker_keeps (P : Pattern B) (s : P.State) : Keeps P.bundle (P.orientation s) (P.marker s) := by
  intro _ a h
  obtain rfl : a = P.unitGen s := by simpa [marker] using h
  exact ⟨rfl,rfl⟩

def unitMap (P : Pattern B) (s : P.State) : P.bundle.Hom (P.orientation s) := coordinates (P.marker s)

variable {G : Wiring B C E} (F : Charts G) (P : Pattern B) (Q : Pattern C)
  (s : P.State) (t : Q.State)

def seamUnit : (F.joined (P.orientation s) (Q.orientation t)).Gen :=
  ⟨((),()),fun _ => false⟩

def seamUnitAt {φ : E → Bool} (o : ((sew F P Q).orientation (s,t)).Fiber φ) :
    (F.joined (P.orientation s) (Q.orientation t)).Fiber φ := ⟨seamUnit F P Q s t,o.property⟩

/-- Read the unit entry on every newly closed oriented circle. -/
def output : (F.joined (P.orientation s) (Q.orientation t)).Hom ((sew F P Q).orientation (s,t)) :=
  fun φ => (1 : Matrix ((F.joined (P.orientation s) (Q.orientation t)).Fiber φ)
    ((F.joined (P.orientation s) (Q.orientation t)).Fiber φ) ℂ).submatrix (seamUnitAt F P Q s t) id

theorem output_row {Y : ColorBundle E} (N : Y.Hom (F.joined (P.orientation s) (Q.orientation t)))
    {φ : E → Bool} (o : ((sew F P Q).orientation (s,t)).Fiber φ) (a : Y.Fiber φ) :
    comp (output F P Q s t) N φ o a = N φ (seamUnitAt F P Q s t o) a := by
  change ((1 : Matrix ((F.joined (P.orientation s) (Q.orientation t)).Fiber φ)
    ((F.joined (P.orientation s) (Q.orientation t)).Fiber φ) ℂ) * N φ) _ _ = _
  rw [Matrix.one_mul]

private theorem all_unit_split (a : (sew F P Q).bundle.Gen) :
    a = (sew F P Q).unitGen (s,t) ↔
      ((index F P Q a).1.1 = P.unitGen s ∧ (index F P Q a).1.2 = Q.unitGen t ∧
        (seamUnit F P Q s t).2 ≍ (index F P Q a).2) := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,HEq.rfl⟩
  · rintro ⟨hl,hr,hx⟩
    apply (index F P Q).injective
    apply Sigma.ext
    · exact Prod.ext hl hr
    · exact hx.symm

/-- Reading the oriented generators of the two pieces and then all seam
units reads exactly the all-unit generator of the full resolution. -/
theorem unit_sew {φ : E → Bool} (o : ((sew F P Q).orientation (s,t)).Fiber φ)
    (a : (sew F P Q).bundle.Fiber φ) :
    comp (output F P Q s t)
      (F.assembly.tensor (P.unitMap s) (Q.unitMap t)) φ o ((renumber F P Q).fiber φ a) =
        (sew F P Q).unitMap (s,t) φ o a := by
  refine (output_row F P Q s t (F.assembly.tensor (P.unitMap s) (Q.unitMap t)) o
    ((renumber F P Q).fiber φ a)).trans ?_
  unfold unitMap
  rw [F.coordinates_join _ _ (P.marker_keeps s) (Q.marker_keeps t)]
  change ((F.jointCoefficients (P.marker s) (Q.marker t) (seamUnit F P Q s t) (index F P Q a.val) : ℚ) : ℂ) =
    ((if a.val = (sew F P Q).unitGen (s,t) then 1 else 0 : ℚ) : ℂ)
  rw [all_unit_split F P Q s t a.val]
  simp only [Charts.jointCoefficients,marker]
  split_ifs <;> simp_all

end Pattern
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
