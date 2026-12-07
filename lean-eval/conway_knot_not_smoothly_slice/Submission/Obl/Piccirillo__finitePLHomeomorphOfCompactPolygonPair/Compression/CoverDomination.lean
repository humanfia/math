-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CoverDomination.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SurfaceCocycles

/-! Splitting of double covers passes along a homotopy domination. This
allows the full and the clipped neighborhoods to use their common spine. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology

namespace CoverDomination
variable {N M E : Type*} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace E]
    (r : C(N,M)) (p : E → M)

abbrev total := {z : N × E // r z.1 = p z.2}
abbrev first : total r p → N := fun z => z.val.1

def fiber_equiv (a : N) : (first r p ⁻¹' {a}) ≃ (p ⁻¹' {r a}) where
  toFun z := ⟨z.val.val.2,z.val.property.symm.trans (congrArg r (show z.val.val.1 = a from z.property))⟩
  invFun e := ⟨⟨(a,e.val),(show p e.val = r a from e.property).symm⟩,rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (show a = z.val.val.1 from Eq.symm z.property) rfl))
  right_inv _ := rfl

theorem pullback_cover (cov : IsCoveringMap p) : IsCoveringMap (first r p) := by
  intro a
  obtain ⟨disc,U,raU,opU,_,e,read⟩ := cov (r a)
  let I := p ⁻¹' {r a}
  let V := r ⁻¹' U
  let P := first r p ⁻¹' V
  let point (z : P) : p ⁻¹' U := ⟨z.val.val.2,by change p z.val.val.2 ∈ U; rw [← z.val.property]; exact z.property⟩
  let f (z : P) : V × I := (⟨z.val.val.1,z.property⟩,(e (point z)).2)
  let pair (u : V × I) : U × I := (⟨r u.1.val,u.1.property⟩,u.2)
  have invread (u : U × I) : p (e.symm u).val = u.1.val :=
    (read (e.symm u)).symm.trans (congrArg (fun v : U × I => v.1.val) (e.apply_symm_apply u))
  let g (u : V × I) : P := ⟨⟨(u.1.val,(e.symm (pair u)).val),(invread (pair u)).symm⟩,u.1.property⟩
  have identical (z : P) : pair (f z) = e (point z) :=
    Prod.ext (Subtype.ext (z.val.property.trans (read (point z)).symm)) rfl
  have left (z : P) : g (f z) = z := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (e.symm (pair (f z))).val = z.val.val.2
    rw [identical,e.symm_apply_apply]
  have right (u : V × I) : f (g u) = u := by
    refine Prod.ext rfl ?_
    change (e (point (g u))).2 = u.2
    have eq : point (g u) = e.symm (pair u) := rfl
    rw [eq,e.apply_symm_apply]
  have cp : Continuous point := ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  have cf : Continuous f := (((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp (e.continuous.comp cp))
  have cq : Continuous pair := (((r.continuous.comp continuous_subtype_val).comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have cg : Continuous g := (((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp (e.symm.continuous.comp cq))).subtype_mk _).subtype_mk _
  have trivialized : IsEvenlyCovered (first r p) a I :=
    ⟨disc,V,raU,opU.preimage r.continuous,(opU.preimage r.continuous).preimage
      (continuous_fst.comp continuous_subtype_val),⟨⟨f,g,left,right⟩,cf,cg⟩,fun _ => rfl⟩
  exact trivialized.to_isEvenlyCovered_preimage

end CoverDomination

/-- A double cover of a homotopy retract lifts to a double cover of the
dominating space. A section there returns to the retract by homotopy
lifting, including when the retraction is only specified up to homotopy. -/
theorem doubleCoversSplit_of_domination {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (split : DoubleCoversSplit N) (r : C(N,M)) (i : C(M,N))
    (hom : (r.comp i).Homotopic (.id M)) : DoubleCoversSplit M := by
  intro E _ p cov two
  obtain ⟨s,cs,sec⟩ := split _ (CoverDomination.first r p) (CoverDomination.pullback_cover r p cov)
    (fun x => (Nat.card_congr (CoverDomination.fiber_equiv r p x)).trans (two _))
  let k : C(M,E) := ⟨fun m => (s (i m)).val.2,continuous_snd.comp (continuous_subtype_val.comp (cs.comp i.continuous))⟩
  obtain ⟨H⟩ := hom
  have start (x : M) : H.toContinuousMap (0,x) = p (k x) :=
    (H.apply_zero x).trans ((congrArg r (sec (i x)).symm).trans (s (i x)).property)
  let G := cov.liftHomotopy H.toContinuousMap k start
  refine ⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id),fun x => ?_⟩
  exact (congrFun (cov.liftHomotopy_lifts H.toContinuousMap k start) (1,x)).trans (H.apply_one x)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
