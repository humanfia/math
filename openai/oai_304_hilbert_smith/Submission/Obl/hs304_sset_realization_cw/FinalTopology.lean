import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

noncomputable section

open CategoryTheory Limits Opposite Convexity
open scoped Simplicial

namespace Submission.Obl.hs304_sset_realization_cw

/-- The canonical simplex map, expressed using the adjunction unit. -/
def topologySimplexMap (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌) :
    C(StdSimplex ℝ (Fin (n + 1)), |X|) :=
  (TopCat.toSSetObjEquiv (SSet.toTop.obj X) (op ⦋n⦌))
    ((sSetTopAdj.unit.app X).app (op ⦋n⦌) x)

lemma topologySimplexMap_eq (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌) :
    (topologySimplexMap X n x : _ → _) =
      SSet.toTop.map (SSet.yonedaEquiv.symm x) ∘ (SimplexCategory.toTopHomeo ⦋n⦌).symm := by
  ext p
  change (ConcreteCategory.hom (((sSetTopAdj.unit.app X).app (op ⦋n⦌) x).down))
    (ULift.up p) = _
  rw [sSetTopAdj_unit_app_app_down]
  rfl

lemma topologySimplexMap_map (X : SSet.{0}) {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (x : X _⦋m⦌) (p : StdSimplex ℝ (Fin (n + 1))) :
    topologySimplexMap X n (X.map f.op x) p =
      topologySimplexMap X m x (StdSimplex.map f p) := by
  have h := (sSetTopAdj.unit.app X).naturality_apply f.op x
  change (sSetTopAdj.unit.app X).app (op ⦋n⦌) (X.map f.op x) =
    (TopCat.toSSet.obj |X|).map f.op ((sSetTopAdj.unit.app X).app (op ⦋m⦌) x) at h
  change (TopCat.toSSetObjEquiv (SSet.toTop.obj X) (op ⦋n⦌)
    ((sSetTopAdj.unit.app X).app (op ⦋n⦌) (X.map f.op x))) p = _
  rw [h]
  exact TopCat.toSSetObjEquiv_naturality_apply f _ p

lemma isClosed_iff_all_topologySimplexMaps (X : SSet.{0}) (S : Set |X|) :
    IsClosed S ↔ ∀ n (x : X _⦋n⦌), IsClosed (topologySimplexMap X n x ⁻¹' S) := by
  constructor
  · intro h n x
    exact h.preimage (topologySimplexMap X n x).continuous
  · intro h
    let c := SSet.toTop.mapCocone (Presheaf.coconeOfRepresentable X)
    have hc : IsColimit c := isColimitOfPreserves SSet.toTop (Presheaf.colimitOfRepresentable X)
    apply (TopCat.isClosed_iff_of_isColimit c hc S).mpr
    intro j
    let n := j.unop.obj.unop.len
    have h' := h n j.unop.val
    apply (SimplexCategory.toTopHomeo ⦋n⦌).symm.isClosed_preimage.mp
    rw [topologySimplexMap_eq] at h'
    exact h'

/-- Nondegenerate simplex maps alone detect the topology of the actual realization. -/
lemma isClosed_iff_nondegenerate_topologySimplexMaps (X : SSet.{0}) (S : Set |X|) :
    IsClosed S ↔ ∀ n (x : X.nonDegenerate n),
      IsClosed (topologySimplexMap X n x.1 ⁻¹' S) := by
  constructor
  · intro h n x
    exact h.preimage (topologySimplexMap X n x.1).continuous
  · intro h
    apply (isClosed_iff_all_topologySimplexMaps X S).mpr
    intro n x
    obtain ⟨m, f, _, y, hy⟩ := X.exists_nonDegenerate x
    have heq : topologySimplexMap X n x ⁻¹' S =
        StdSimplex.map f ⁻¹' (topologySimplexMap X m y.1 ⁻¹' S) := by
      ext p
      change topologySimplexMap X n x p ∈ S ↔
        topologySimplexMap X m y.1 (StdSimplex.map f p) ∈ S
      rw [hy, topologySimplexMap_map]
    rw [heq]
    exact (h m y).preimage (StdSimplex.continuous_map ℝ f)

end Submission.Obl.hs304_sset_realization_cw
