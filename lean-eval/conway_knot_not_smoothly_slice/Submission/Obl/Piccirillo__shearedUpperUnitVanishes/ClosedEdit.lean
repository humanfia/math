-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ClosedEdit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.TangleEdit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.FilteredProblem

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix Submission.Lib.LeeCancellation
open scoped Classical
noncomputable section

attribute [local instance] finiteGen fiberFinite

def complexMatrix {I J : Type*} (M : Matrix J I ℚ) : Matrix J I ℂ :=
  M.map (algebraMap ℚ ℂ)

private theorem complexMatrix_injective {I J : Type*} :
    Function.Injective (@complexMatrix I J) := by
  intro A B h
  ext i j
  exact (algebraMap ℚ ℂ).injective (congrFun (congrFun h i) j)

@[simp] private theorem complexMatrix_mul {I J K : Type*} [Fintype J]
    (A : Matrix K J ℚ) (B : Matrix J I ℚ) :
    complexMatrix (A*B) = complexMatrix A * complexMatrix B := Matrix.map_mul

@[simp] private theorem complexMatrix_add {I J : Type*} (A B : Matrix J I ℚ) :
    complexMatrix (A+B) = complexMatrix A + complexMatrix B := by ext; simp [complexMatrix]

@[simp] private theorem complexMatrix_sub {I J : Type*} (A B : Matrix J I ℚ) :
    complexMatrix (A-B) = complexMatrix A - complexMatrix B := by ext; simp [complexMatrix]

@[simp] private theorem complexMatrix_zero {I J : Type*} :
    complexMatrix (0 : Matrix J I ℚ) = 0 := by ext; simp [complexMatrix]

@[simp] private theorem complexMatrix_one {I : Type*} [DecidableEq I] :
    complexMatrix (1 : Matrix I I ℚ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexMatrix,Matrix.one_apply,h]

variable {B : Type} {X Y O K : ColorBundle B} {f : X.Hom Y}

/-- Rational coordinates of a shape-preserving map in a color fiber. -/
def Plain.rational (h : Plain f) (φ : B → Bool) : Matrix (Y.Fiber φ) (X.Fiber φ) ℚ :=
  h.choose.submatrix Subtype.val Subtype.val

@[simp] theorem Plain.complex_rational (h : Plain f) (φ : B → Bool) :
    complexMatrix (h.rational φ) = f φ := by
  ext i j
  exact (h.choose_spec.2 φ i j).symm

theorem Plain.respects (h : Plain f) (φ : B → Bool) :
    Respects (fun y : Y.Fiber φ => Y.q y.val) (fun x : X.Fiber φ => X.q x.val) (h.rational φ) :=
  fun y x hn => (h.choose_spec.1 y.val x.val hn).2.ge

/-- A rational complex represented by this evaluated tangle. In a closed
diagram there is a unique boundary assignment. -/
structure Realization (A : Marked X O) (φ : B → Bool) (o : O.Fiber φ) where
  problem : FilteredProblem (X.Fiber φ)
  grade : problem.q = fun x => X.q x.val
  differential : complexMatrix problem.D = A.D φ
  evaluation : complexMatrix problem.U = (A.U φ).submatrix (fun _ : Unit => o) id

namespace Edit

variable {A : Marked X O} {Z : Marked K O} (p : Edit A Z)
  {φ : B → Bool} {o : O.Fiber φ} (R : Realization A φ o)

def rationalMatching : Matching (A := K.Fiber φ) R.problem.D where
  embed := p.e_plain.rational φ
  read := p.r_plain.rational φ
  homotopy := p.H_plain.rational φ
  reverse := p.V_plain.rational φ
  read_embed := by
    apply complexMatrix_injective
    simpa [comp,ident] using congrFun p.re φ
  decomposition := by
    apply complexMatrix_injective
    simpa [comp,ident] using congrFun p.decomp φ
  read_homotopy := by
    apply complexMatrix_injective
    simpa [comp] using congrFun p.rH φ
  homotopy_embed := by
    apply complexMatrix_injective
    simpa [comp] using congrFun p.He φ
  homotopy_sq := by
    apply complexMatrix_injective
    simpa [comp] using congrFun p.HH φ
  pivot := by
    apply complexMatrix_injective
    simpa [comp,Matrix.mul_assoc,R.differential] using congrFun p.HDH φ

def cancellation : FilteredProblem.Cancellation R.problem (K.Fiber φ) where
  degree x := K.q x.val
  matching := p.rationalMatching R
  embed_filtered := by rw [R.grade]; exact p.e_plain.respects φ
  read_filtered := by rw [R.grade]; exact p.r_plain.respects φ
  hom_filtered := by rw [R.grade]; exact p.H_plain.respects φ

private theorem cast_incl : complexMatrix (p.rationalMatching R).incl = p.L φ := by
  rw [Matching.incl_eq]
  change complexMatrix (p.e_plain.rational φ - p.H_plain.rational φ * R.problem.D *
    p.e_plain.rational φ) = p.L φ
  simpa [comp,R.differential,Matrix.mul_assoc] using (congrFun p.inclusion φ).symm

/-- The reduced rational complex realizes the new local table and its mark. -/
def realize : Realization Z φ o where
  problem := (p.cancellation R).reduce
  grade := rfl
  differential := by
    let M := p.rationalMatching R
    have h : M.reduced = M.read * R.problem.D * M.incl := by
      rw [Matching.incl_eq, Matrix.mul_sub]
      simp only [Matching.reduced, Matrix.mul_assoc]
    change complexMatrix M.reduced = Z.D φ
    rw [h,complexMatrix_mul,complexMatrix_mul,R.differential,p.cast_incl]
    change complexMatrix (p.r_plain.rational φ) * A.D φ * p.L φ = Z.D φ
    simpa [comp, Matrix.mul_assoc] using (congrFun p.differential φ).symm
  evaluation := by
    change complexMatrix (R.problem.U * (p.rationalMatching R).incl) = _
    rw [complexMatrix_mul,R.evaluation,p.cast_incl,p.evaluation]
    change (A.U φ).submatrix (fun _ : Unit => o) id * p.L φ =
      (A.U φ * p.L φ).submatrix (fun _ : Unit => o) id
    exact Matrix.submatrix_mul_equiv (A.U φ) (p.L φ) _ (Equiv.refl _) id

theorem solved_of_realize (h : (p.realize R).problem.Solved) : R.problem.Solved :=
  (p.cancellation R).solved_of_reduce h

end Edit

/-- A finite sequence of certified local cancellations. The target of the
oriented mark is fixed throughout a sequence. -/
inductive Reduces {O : ColorBundle B} :
    {X Y : ColorBundle B} → Marked X O → Marked Y O → Prop where
  | refl {X : ColorBundle B} (A : Marked X O) : Reduces A A
  | single {X Y : ColorBundle B} {A : Marked X O} {Z : Marked Y O} : Edit A Z → Reduces A Z
  | trans {X Y K : ColorBundle B} {A : Marked X O} {M : Marked Y O} {Z : Marked K O} :
      Reduces A M → Reduces M Z → Reduces A Z

namespace Reduces
variable {A : Marked X O} {Z : Marked K O}

theorem onLeft {C E : Type} {G : Wiring B C E} (J : Assembly G) {Y P : ColorBundle C}
    (W : Marked Y P) {R : ColorBundle E} (out : (J.obj O P).Hom R) (h : Reduces A Z) :
    Reduces (J.paste A W out) (J.paste Z W out) := by
  induction h with
  | refl => exact .refl _
  | single p => exact .single (p.onLeft J W out)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem onRight {C E : Type} {G : Wiring C B E} (J : Assembly G) {Y P : ColorBundle C}
    (W : Marked Y P) {R : ColorBundle E} (out : (J.obj P O).Hom R) (h : Reduces A Z) :
    Reduces (J.paste W A out) (J.paste W Z out) := by
  induction h with
  | refl => exact .refl _
  | single p => exact .single (p.onRight J W out)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem trace {φ : B → Bool} {o : O.Fiber φ} (h : Reduces A Z) (R : Realization A φ o) :
    ∃ T : Realization Z φ o, T.problem.Q = R.problem.Q ∧ (T.problem.Solved → R.problem.Solved) := by
  induction h with
  | refl => exact ⟨R,rfl,id⟩
  | single p => exact ⟨p.realize R,rfl,p.solved_of_realize R⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨M,hm,pm⟩ := ih₁ R
    obtain ⟨T,ht,pt⟩ := ih₂ M
    exact ⟨T,ht.trans hm,pm ∘ pt⟩

end Reduces
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
