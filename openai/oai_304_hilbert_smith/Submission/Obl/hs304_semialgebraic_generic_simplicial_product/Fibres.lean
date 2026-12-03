import Submission.Lib.HS304SimplicialLocalProducts
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_sphere_duality.PolynomialSets
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SphereWittInputs

noncomputable section

variable {d N : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
  (f : C(↥K.space, (TestSpace.sphere d).top))

/-- A literal fibre, viewed in the ambient source coordinates. -/
def ambientFibre (b : (TestSpace.sphere d).top) : Set (Fin N → ℝ) :=
  {x | ∃ y : ↥K.space, y.val = x ∧ f y = b}

/-- Fixing the target coordinates in the graph gives precisely the ambient fibre. -/
theorem ambientFibre_eq_graph_section (b : (TestSpace.sphere d).top) :
    ambientFibre K f b =
      (fun x => Sum.elim x (fun i => b.val i)) ⁻¹' sphereGraph K f := by
  ext x
  constructor
  · rintro ⟨y, rfl, hy⟩
    exact ⟨y, fun _ => rfl, fun i => by simp [hy]⟩
  · rintro ⟨y, hsource, htarget⟩
    refine ⟨y, (funext hsource).symm, ?_⟩
    apply Subtype.ext
    ext i
    exact (htarget i).symm

/-- Taking a literal fibre needs only polynomial substitution, with no projection
or quantifier-elimination theorem. -/
theorem polynomialSet_ambientFibre
    (hf : PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f))
    (b : (TestSpace.sphere d).top) : PolynomialSet (Fin N) (ambientFibre K f b) := by
  rw [ambientFibre_eq_graph_section]
  let q : Fin N ⊕ Fin (d + 1) → MvPolynomial (Fin N) ℝ :=
    Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (b.val i))
  have h :=
    hs304_semialgebraic_sphere_duality.PolynomialSets.preimage q hf
  convert h using 1
  congr 1
  funext x i
  cases i <;> simp [q]

/-- The subtype fibre and its ambient-coordinate copy have identical topology. -/
def ambientFibreHomeomorph (b : (TestSpace.sphere d).top) :
    {x : ↥K.space // f x = b} ≃ₜ ambientFibre K f b where
  toFun x := ⟨x.val.val, x.val, rfl, x.property⟩
  invFun x :=
    ⟨⟨x.val, by
      obtain ⟨y, hy, _⟩ := x.property
      exact hy ▸ y.property⟩, by
      obtain ⟨y, hy, hf⟩ := x.property
      convert hf using 1
      exact congrArg f (Subtype.ext hy.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The ambient fibre is the image of the closed subtype fibre. -/
theorem ambientFibre_eq_image (b : (TestSpace.sphere d).top) :
    ambientFibre K f b = Subtype.val '' {x : ↥K.space | f x = b} := by
  ext x
  constructor
  · rintro ⟨y, hy, hf⟩
    exact ⟨y, hf, hy⟩
  · rintro ⟨y, hf, hy⟩
    exact ⟨y, hy, hf⟩

/-- Finiteness of the source complex makes each literal fibre compact. -/
theorem isCompact_ambientFibre (hK : K.faces.Finite) (b : (TestSpace.sphere d).top) :
    IsCompact (ambientFibre K f b) := by
  haveI : T2Space (TestSpace.sphere d).top :=
    Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 (TestSpace.sphere d)
  haveI : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N K hK)
  rw [ambientFibre_eq_image]
  exact (isClosed_eq f.continuous continuous_const).isCompact.image continuous_subtype_val

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
