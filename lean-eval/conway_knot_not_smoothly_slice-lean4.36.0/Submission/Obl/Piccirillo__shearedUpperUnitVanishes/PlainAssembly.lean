-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/PlainAssembly.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointEntries

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Fourier
open scoped Classical
noncomputable section
attribute [local instance] finiteGen fiberFinite Wiring.finiteLift

namespace Charts
variable {B C E : Type} {G : Wiring B C E} (F : Charts G)
  {X X' : ColorBundle B} {Y Y' : ColorBundle C}

private theorem equal_shapes_kernel {m m' : B → B} {n n' : C → C}
    (hm : m' = m) (hn : n' = n) {φ : E → Bool} (hy : Fits (F m' n').mate φ)
    (hx : Fits (F m n).mate φ) (y : Fin (F m' n').count → Bool) (x : Fin (F m n).count → Bool)
    (w : ℂ) :
    (basis (Fin (F m' n').count) *
      (Matrix.of fun c d => if extension F m' n' hy c = extension F m n hx d then w else 0) *
      dual (Fin (F m n).count)) y x = if y ≍ x then w else 0 := by
  subst m' n'
  let T := Fin (F m n).count
  have hmat : (Matrix.of fun c d => if extension F m n hx c = extension F m n hx d then w else 0) =
      w • (1 : Matrix (Labels T) (Labels T) ℂ) := by
    ext i j
    by_cases he : i = j <;> simp [Matrix.of_apply,he,(extension_injective F m n hx).eq_iff]
  rw [hmat, Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_one]
  have hh : basis (Fin (F m n).count) * dual (Fin (F m n).count) = 1 := by
    convert! basis_dual (Fin (F m n).count) using 4
  rw [hh]
  by_cases he : y = x <;> simp [he]

def jointCoefficients (v : Matrix X'.Gen X.Gen ℚ) (w : Matrix Y'.Gen Y.Gen ℚ)
    (z : (joined F X' Y').Gen) (a : (joined F X Y).Gen) : ℚ :=
  if z.2 ≍ a.2 then v z.1.1 a.1.1 * w z.1.2 a.1.2 else 0

theorem plain_entry {f : X.Hom X'} {g : Y.Hom Y'} (hf : Plain f) (hg : Plain g)
    {φ : E → Bool} (z : (joined F X' Y').Fiber φ) (a : (joined F X Y).Fiber φ) :
    Join.map (glue F X Y) (glue F X' Y') f g φ z a =
      (jointCoefficients F hf.choose hg.choose z.val a.val : ℂ) := by
  obtain ⟨⟨p,y⟩,hz⟩ := z
  obtain ⟨⟨q,x⟩,ha⟩ := a
  refine (glued_entry F f g (⟨p,hz⟩ : Pair F X' Y' φ) (⟨q,ha⟩ : Pair F X Y φ) y x).trans ?_
  rw [coloredBlock_plain F hf hg]
  by_cases h : hf.choose p.1 q.1 * hg.choose p.2 q.2 = 0
  · simp only [h, Rat.cast_zero, ite_self]
    change (basis (Loop F X' Y' p) * (0 : Matrix (Labels (Loop F X' Y' p)) (Labels (Loop F X Y q)) ℂ) * dual (Loop F X Y q)) y x = _
    simp [jointCoefficients,h]
  · obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    have em := (hf.choose_spec.1 _ _ h₁).1
    have en := (hg.choose_spec.1 _ _ h₂).1
    simp only [jointCoefficients, apply_ite (fun t : ℚ => (t : ℂ)), Rat.cast_zero]
    convert! equal_shapes_kernel F em en hz ha y x ((hf.choose p.1 q.1 * hg.choose p.2 q.2 : ℚ) : ℂ) using 6

private theorem degree_heq {a b : ℕ} (e : a = b) {x : Fin a → Bool} {y : Fin b → Bool}
    (h : x ≍ y) : loopDegree x = loopDegree y := by
  subst b
  cases eq_of_heq h
  rfl

theorem plain_join {f : X.Hom X'} {g : Y.Hom Y'} (hf : Plain f) (hg : Plain g) :
    Plain (Join.map (glue F X Y) (glue F X' Y') f g) := by
  refine ⟨jointCoefficients F hf.choose hg.choose,?_,fun _ z a => plain_entry F hf hg z a⟩
  rintro ⟨p,y⟩ ⟨q,x⟩ hv
  have hl : y ≍ x := by
    by_contra h
    exact hv (ite_eq_right h)
  change (if y ≍ x then hf.choose p.1 q.1 * hg.choose p.2 q.2 else 0) ≠ 0 at hv
  rw [ite_eq_left hl] at hv
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hv
  obtain ⟨em,eqm⟩ := hf.choose_spec.1 _ _ a
  obtain ⟨en,eqn⟩ := hg.choose_spec.1 _ _ b
  have ec : (F (X'.mate p.1) (Y'.mate p.2)).count = (F (X.mate q.1) (Y.mate q.2)).count := by
    rw [em,en]
  constructor
  · change (F _ _).mate = (F _ _).mate
    rw [em,en]
  · change X'.q p.1 + Y'.q p.2 + loopDegree y = X.q q.1 + Y.q q.2 + loopDegree x
    rw [eqm,eqn]
    exact congrArg (_ + ·) (degree_heq ec hl)

private theorem parity_coeff (X : ColorBundle B) (z a : X.Gen) :
    ((plain_parity X).choose z a : ℂ) = if z = a then paritySign (X.h z) else 0 := by
  let t (i : X.Gen) : X.Fiber (fun _ => false) := ⟨i,fun _ => rfl⟩
  rw [← (plain_parity X).choose_spec.2 (fun _ => false) (t z) (t a)]
  by_cases h : z = a
  · subst a
    simp only [parity,Matrix.diagonal_apply_eq,ite_true]
    rfl
  · have he : t z ≠ t a := fun e => h (congrArg Subtype.val e)
    simp [parity,Matrix.diagonal_apply_ne _ he,h]

private theorem parity_at (X : ColorBundle B) {φ : B → Bool} (z a : X.Fiber φ) :
    parity X φ z a = if z.val = a.val then paritySign (X.h z.val) else 0 := by
  by_cases h : z.val = a.val
  · have he : z = a := Subtype.ext h
    subst a
    simp [parity]
  · have he : z ≠ a := fun e => h (congrArg Subtype.val e)
    simp [parity, Matrix.diagonal_apply_ne _ he,h]

theorem parity_join (X : ColorBundle B) (Y : ColorBundle C) :
    parity (joined F X Y) = Join.map (glue F X Y) (glue F X Y) (parity X) (parity Y) := by
  funext φ z a
  rw [plain_entry F (plain_parity X) (plain_parity Y), parity_at]
  rcases z with ⟨⟨⟨i,j⟩,y⟩,hz⟩
  rcases a with ⟨⟨⟨k,l⟩,x⟩,ha⟩
  simp only [jointCoefficients, joined]
  rw [apply_ite (fun t : ℚ => (t : ℂ)), Rat.cast_mul, parity_coeff X i k, parity_coeff Y j l,
    Rat.cast_zero, paritySign_mul]
  simp only [Sigma.mk.inj_iff,Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The color charts, with their internal Lee transforms, give the gluing
operation used by the marked cancellation calculus. -/
def assembly : Assembly G where
  sew := glue F
  parity_sew := parity_join F
  plain_sew := plain_join F

end Charts
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
