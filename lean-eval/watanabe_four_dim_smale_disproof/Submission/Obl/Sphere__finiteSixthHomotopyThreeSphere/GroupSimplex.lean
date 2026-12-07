module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Faces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexCoordinates
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubicalFaces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubicalBoundary
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Representatives
public import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SubcomplexHurewicz

/-! # Differences between singular simplices in a topological group -/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
open CategoryTheory Opposite SSet
open scoped Simplicial
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open HigherHurewicz.SimplexGeometry SecondHurewicz.SimplyConnected
open Mathoverflow1973 FirstHurewicz
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section
variable {N : Type} [DecidableEq N] [Nonempty N]

private def cubeMul (a b : GenLoop N G 1) : GenLoop N G 1 :=
  ⟨a.val * b.val, fun t ht ↦ (congrArg₂ (· * ·) (a.property t ht) (b.property t ht)).trans (one_mul _)⟩

private def pointMul : HomotopyGroup N G 1 → HomotopyGroup N G 1 → HomotopyGroup N G 1 :=
  Quotient.map₂ cubeMul fun _ _ ⟨H⟩ _ _ ⟨K⟩ ↦ ⟨{
    toFun z := H z * K z
    continuous_toFun := H.continuous.mul K.continuous
    map_zero_left := fun u ↦ congrArg₂ (· * ·) (H.apply_zero u) (K.apply_zero u)
    map_one_left := fun u ↦ congrArg₂ (· * ·) (H.apply_one u) (K.apply_one u)
    prop' := fun t _ hu ↦ congrArg₂ (· * ·) (H.eq_fst t hu) (K.eq_fst t hu) }⟩

private theorem pointMul_interchange (a b c d : HomotopyGroup N G 1) :
    pointMul (a*b) (c*d) = pointMul a c * pointMul b d := by
  induction a, b using Quotient.inductionOn₂ with | _ a b
  induction c, d using Quotient.inductionOn₂ with | _ c d
  let i := Classical.arbitrary N
  refine (congrArg₂ pointMul (HomotopyGroup.mul_spec (i := i) (p := a) (q := b))
    (HomotopyGroup.mul_spec (i := i) (p := c) (q := d))).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i) (p := cubeMul a c) (q := cubeMul b d)).symm
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro u
  change (GenLoop.transAt i b a u) * (GenLoop.transAt i d c u) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

private theorem pointMul_eq (a b : HomotopyGroup N G 1) : pointMul a b = a*b := by
  have h₁ (c : HomotopyGroup N G 1) : pointMul c 1 = c := by
    induction c using Quotient.inductionOn with | _ c
    exact congrArg Quotient.mk'' (GenLoop.ext (cubeMul c GenLoop.const) c (fun u ↦ mul_one _))
  have h₂ (c : HomotopyGroup N G 1) : pointMul 1 c = c := by
    induction c using Quotient.inductionOn with | _ c
    exact congrArg Quotient.mk'' (GenLoop.ext (cubeMul GenLoop.const c) c (fun u ↦ one_mul _))
  simpa only [mul_one, one_mul, h₁, h₂] using pointMul_interchange a 1 1 b

end

/-- A power homotopy on topological simplices gives torsion for the cubical homotopy group. -/
public theorem isMulTorsion_pi_of_simplex_power (n : ℕ)
    (powers : ∀ f : C(Convexity.StdSimplex ℝ (Fin (n+2)), G),
      (∀ t, (∃ i, t.weights i = 0) → f t = 1) →
      ∃ d : ℕ, 0 < d ∧ (f ^ d).HomotopicRel 1 {t | ∃ i, t.weights i = 0}) :
    IsMulTorsion (HomotopyGroup.Pi (n+1) G 1) := by
  intro a
  obtain ⟨τ,hτ⟩ := basedSimplexClass_surjective n (1 : G) (Additive.ofMul a)
  let f := τ.val.comp (toSimplex (n+1))
  obtain ⟨d,hd,⟨H⟩⟩ := powers f (fun p hp ↦ τ.property _ hp)
  let u := basedSimplexLoop τ
  let q := (ofSimplex (n+1)).comp (simplexQuotient (n+1))
  let v (k : ℕ) : GenLoop (Fin (n+1)) G 1 :=
    ⟨u.val ^ k, fun t ht ↦ (congrArg (fun g ↦ g^k) (u.property t ht)).trans (one_pow _)⟩
  have hv (k : ℕ) : (Quotient.mk'' (v k) : HomotopyGroup.Pi (n+1) G 1) = a ^ k := by
    induction k with
    | zero => exact (congrArg Quotient.mk'' (GenLoop.ext (v 0) GenLoop.const (fun t ↦ pow_zero (u t)))).trans (pow_zero a).symm
    | succ k ih =>
      have e : v (k+1) = cubeMul (v k) u := GenLoop.ext _ _ fun t ↦ pow_succ (u t) k
      exact (congrArg Quotient.mk'' e).trans ((pointMul_eq (Quotient.mk'' (v k)) (Quotient.mk'' u)).trans
        ((congrArg₂ ((· * ·) : HomotopyGroup.Pi (n+1) G 1 → _ → _) ih (congrArg Additive.toMul hτ)).trans (pow_succ a k).symm))
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨d,hd,(hv d).symm.trans (Quotient.sound ?_)⟩
  have hq (t) : f (q t) = u t := congrArg τ.val (toSimplex_ofSimplex _ _)
  refine ⟨{
    toFun z := H (z.1, q z.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))
    map_zero_left := fun t ↦ (H.apply_zero _).trans (congrArg (fun g ↦ g^d) (hq t))
    map_one_left := fun t ↦ H.apply_one _
    prop' := ?_ }⟩
  intro t z hz
  have hb := simplexQuotient_boundary z hz
  have hqz : ∃ i, (q z).weights i = 0 := by
    obtain ⟨i,hi⟩ := hb
    exact ⟨i, (Finsupp.equivFunOnFinite_symm_apply_apply _ _).trans hi⟩
  exact (H.eq_fst t hqz).trans (congrArg (fun g ↦ g^d) (hq z))

private abbrev geom {m : ℕ} (s : (sing (X := G)) _⦋m⦌) := (simplexIndexEquiv G m).symm s

omit [Group G] [IsTopologicalGroup G] in
private theorem geom_face {m : ℕ} (s : (sing (X := G)) _⦋m+1⦌) (i : Fin (m+2)) :
    geom (sing.δ i s) = (geom s).comp (simplexFace m i) := by
  apply (simplexIndexEquiv G m).injective
  change simplexIndexEquiv G m ((simplexIndexEquiv G m).symm _) = simplexIndex G m _
  rw [Equiv.apply_symm_apply, ← simplexIndex_face]
  exact congrArg (sing.δ i) ((simplexIndexEquiv G (m+1)).apply_symm_apply s).symm

private def differenceSimplex {k : ℕ} (s t : (sing (X := G)) _⦋k+1⦌)
    (h : ∀ i, sing.δ i s = sing.δ i t) : BasedSimplex (k+1) (1 : G) :=
  ⟨geom s / geom t, by
    intro p hp
    obtain ⟨i, y, hy⟩ := simplexBoundary_exists_face k ⟨p, hp⟩
    have he : simplexFace k i y = p := congrArg Subtype.val hy
    have hd := congrArg (fun z ↦ geom z y) (h i)
    rw [geom_face, geom_face] at hd
    change geom s p / geom t p = 1
    rw [← he]
    exact div_eq_one.mpr hd⟩

private abbrev diffClass {k : ℕ} (s t : (sing (X := G)) _⦋k+1⦌) (h : ∀ i, sing.δ i s = sing.δ i t) :=
  basedSimplexClass (differenceSimplex s t h)

private lemma diffClass_comp {k : ℕ} (s t r : (sing (X := G)) _⦋k+1⦌)
    (h : ∀ i, sing.δ i s = sing.δ i t) (h' : ∀ i, sing.δ i t = sing.δ i r) :
    diffClass s r (fun i ↦ (h i).trans (h' i)) = diffClass s t h + diffClass t r h' := by
  let a := basedSimplexLoop (differenceSimplex s t h)
  let b := basedSimplexLoop (differenceSimplex t r h')
  have eq : basedSimplexLoop (differenceSimplex s r (fun i ↦ (h i).trans (h' i))) = cubeMul a b := by
    apply GenLoop.ext
    intro u
    exact (div_mul_div_cancel _ _ _).symm
  apply congrArg Additive.ofMul
  exact (congrArg Quotient.mk'' eq).trans (pointMul_eq (Quotient.mk'' a) (Quotient.mk'' b))

private theorem diffClass_boundary {n : ℕ} (s t : (sing (X := G)) _⦋n+3⦌)
    (h : ∀ i j, sing.δ j (sing.δ i s) = sing.δ j (sing.δ i t)) :
    ∑ i : Fin (n+4), (-1 : ℤ)^i.val • diffClass (sing.δ i s) (sing.δ i t) (h i) = 0 := by
  have hface (i : Fin (n+4)) :
      (geom s / geom t).comp (simplexFace (n+2) i) = (differenceSimplex _ _ (h i)).val := by
    change _ = geom (sing.δ i s) / geom (sing.δ i t)
    rw [geom_face, geom_face]
    rfl
  let cell := BasedSimplexBoundary.ofFaces (geom s / geom t) (fun i ↦ by
    rw [hface]
    exact (differenceSimplex _ _ (h i)).property)
  have hc (i : Fin (n+4)) : basedSimplexBoundaryFace cell i = differenceSimplex _ _ (h i) :=
    Subtype.ext (hface i)
  simpa only [hc] using basedSimplexBoundary_signed_relation (n := n) cell

/-- For a quotient identifying singular (n+2)-simplices with equal boundaries,
a section in that degree defines a homotopy-valued cochain. Its coboundary
depends only on the projected (n+3)-simplex. -/
public theorem exists_group_difference_cochain (n : ℕ) {B : SSet.{0}} (p : sing (X := G) ⟶ B)
    (hsurj : Function.Surjective (p.app (op ⦋n+2⦌)))
    (faces : ∀ s t : (sing (X := G)) _⦋n+2⦌, p.app _ s = p.app _ t ↔ ∀ i, sing.δ i s = sing.δ i t) :
    ∃ u : (sing (X := G)) _⦋n+2⦌ → Additive (HomotopyGroup.Pi (n+2) G 1),
      (∀ s t : (sing (X := G)) _⦋n+3⦌, p.app _ s = p.app _ t →
        ∑ i : Fin (n+4), (-1 : ℤ)^i.val • u (sing.δ i s) =
        ∑ i : Fin (n+4), (-1 : ℤ)^i.val • u (sing.δ i t)) ∧
      ∀ a, ∃ s t, p.app _ s = p.app _ t ∧ (∀ i, sing.δ i s = sing.δ i t) ∧ u s - u t = a := by
  let sec (z : B _⦋n+2⦌) := (hsurj z).choose
  have hsec (s : (sing (X := G)) _⦋n+2⦌) : ∀ i, sing.δ i s = sing.δ i (sec (p.app _ s)) :=
    (faces ..).mp (hsurj _).choose_spec.symm
  let u (s : (sing (X := G)) _⦋n+2⦌) := diffClass s (sec (p.app _ s)) (hsec s)
  have hu (s t : (sing (X := G)) _⦋n+2⦌) (h : p.app _ s = p.app _ t) :
      u s - u t = diffClass s t ((faces _ _).mp h) := by
    apply sub_eq_iff_eq_add.mpr
    have e := diffClass_comp s t (sec (p.app _ t)) ((faces _ _).mp h) (hsec t)
    refine Eq.trans ?_ e
    exact congrArg basedSimplexClass (Subtype.ext (congrArg (fun v ↦ geom s / geom (sec v)) h))
  refine ⟨u, ?_, ?_⟩
  · intro s t h
    have hfaces (i : Fin (n+4)) : p.app _ (sing.δ i s) = p.app _ (sing.δ i t) := by
      exact (p.naturality_apply (SimplexCategory.δ i).op s).trans
        ((congrArg (B.δ i) h).trans (p.naturality_apply (SimplexCategory.δ i).op t).symm)
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simp_rw [← smul_sub, hu _ _ (hfaces _)]
    exact diffClass_boundary s t (fun i ↦ (faces _ _).mp (hfaces i))
  · intro a
    obtain ⟨τ,hτ⟩ := basedSimplexClass_surjective (n+1) (1 : G) a
    let s := simplexIndex G (n+2) τ.val
    let t := simplexIndex G (n+2) (ContinuousMap.const _ 1)
    have hst (i : Fin (n+3)) : sing.δ i s = sing.δ i t := by
      simp only [s, t, simplexIndex_face, basedSimplex_face, ContinuousMap.const_comp]
    have hp := (faces _ _).mpr hst
    refine ⟨s,t,hp,hst,(hu _ _ hp).trans ?_⟩
    refine Eq.trans (congrArg basedSimplexClass (a₂ := τ) (Subtype.ext ?_)) hτ
    change geom s / geom t = _
    change (simplexIndexEquiv G _).symm ((simplexIndexEquiv G _) _) /
      (simplexIndexEquiv G _).symm ((simplexIndexEquiv G _) _) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    ext y
    exact div_one _


end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
