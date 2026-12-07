import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BoundedModel
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtalePencil
import Submission.Lib.GeometricDivisors
import Submission.Lib.EtaleGroupPower
import Submission.Lib.ToricIdentityModel
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory CartesianMonoidalCategory IsLocalRing
open Submission.Lib.SplitToricReduction Submission.Lib.PointedAlbanese Submission.Lib.ToricIdentityModel
open Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem torus_character_power (k L : Type) [Field k] [AddCommGroup L] (n : ℕ) :
    (SplitTorus.map k (n • AddMonoidHom.id L)).hom.hom =
      (𝟙 (splitTorus k L).X : _ ⟶ _) ^ n := by
  induction n with
  | zero => simpa only [zero_nsmul, pow_zero] using SplitTorus.map_zero (L := L) (M := L) k
  | succ n ih => rw [succ_nsmul, SplitTorus.map_add, ih, SplitTorus.map_id, pow_succ]; rfl
/-- The affine coordinate inclusion for positive multiplication on a split torus
is integral: the n-th power of each scalar monomial belongs to its image. -/
theorem torus_power_integral (k L : Type) [Field k] [AddCommGroup L] (n : ℕ) (hn : 0 < n) :
    IsIntegralHom ((𝟙 (splitTorus k L).X : _ ⟶ _) ^ n).left := by
  rw [← torus_character_power]
  let A := AddMonoidAlgebra k L
  let h := AddMonoidAlgebra.mapDomainBialgHom k (n • AddMonoidHom.id L)
  let f := h.toAlgHom.toRingHom
  change IsIntegralHom (Spec.map (CommRingCat.ofHom f))
  apply IsIntegralHom.SpecMap_iff.mpr
  let : Algebra A A := f.toAlgebra
  intro x
  change _root_.IsIntegral A x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact isIntegral_zero
  | add x y hx hy => exact hx.add hy
  | single l r =>
    apply IsIntegral.of_pow hn
    have he : algebraMap A A (AddMonoidAlgebra.single l (r ^ n)) = AddMonoidAlgebra.single l r ^ n := by
      change h (AddMonoidAlgebra.single l (r ^ n)) = _
      simp [h]
    exact he ▸ isIntegral_algebraMap
private theorem conjugate_power {S : Scheme.{u}} {G H : Grp (Over S)} (e : G ≅ H) (n : ℕ) :
    ((𝟙 G.X : _ ⟶ _) ^ n).left = e.hom.hom.hom.left ≫ ((𝟙 H.X : _ ⟶ _) ^ n).left ≫ e.inv.hom.hom.left := by
  have := e.inv.hom.isMonHom_hom
  change _ = (e.hom.hom.hom ≫ ((𝟙 H.X : H.X ⟶ _) ^ n) ≫ e.inv.hom.hom).left
  rw [pow_comp, Category.id_comp, comp_pow]
  have eq : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congrArg ((Grp.forget _).map) e.hom_inv_id
  rw [eq]
/-- Quasi-finiteness over a trait can be checked separately on the generic
and special fibers by expressing each point fiber as an image after base change. -/
theorem locallyQuasiFinite_of_trait_fibers {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Over (Spec (.of R))} (f : X ⟶ Y) [LocallyOfFiniteType f.left] [QuasiCompact f.left]
    (hg : LocallyQuasiFinite ((Over.pullback (genericPointMap R K)).map f).left)
    (hs : LocallyQuasiFinite ((Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).map f).left) :
    LocallyQuasiFinite f.left := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro x
  have aux {T : Scheme.{u}} (i : T ⟶ Spec (.of R)) (h : LocallyQuasiFinite ((Over.pullback i).map f).left)
      (hx : Y.hom x ∈ Set.range i) : (f.left ⁻¹' {x}).Finite := by
    obtain ⟨t,ht⟩ := hx
    obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y.hom) (g := i) x t ht.symm
    have sq := base_change_square i f
    have : QuasiCompact ((Over.pullback i).map f).left := MorphismProperty.of_isPullback sq.flip
      (inferInstance : QuasiCompact f.left)
    have eq := Scheme.image_preimage_eq_of_isPullback sq {z}
    rw [Set.image_singleton] at eq
    have hfin : (f.left ⁻¹' {pullback.fst Y.hom i z}).Finite :=
      eq ▸ (((Over.pullback i).map f).left.finite_preimage_singleton z).image _
    exact hz ▸ hfin
  rcases generic_or_special R K (Y.hom x) with h | h
  · exact aux _ hg h
  · exact aux _ hs ⟨closedPoint (ResidueField R), (PrimeSpectrum.comap_residue R _).trans h.symm⟩
/-- A positive uniform exponent for the quotient of generic points by integral
points on a toric identity presentation gives the full Néron model. -/
theorem model_of_toric_section_bound {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (A : AbelianScheme (Spec (.of ℚ))) (I : Presentation R K A) (n : ℕ) (hn : 0 < n)
    (h : ∀ x : Over.mk (genericPointMap R K) ⟶ I.group.X, ∃ b : 𝟙_ (Over (Spec (.of R))) ⟶ I.group.X,
      toUnit (Over.mk (genericPointMap R K)) ≫ b = x ^ n) : Nonempty (Model R K A) := by
  let i := genericPointMap R K
  let c := Spec.map (CommRingCat.ofHom (residue R))
  let F := Over.pullback i
  let E := Over.pullback c
  let G := I.group
  let := I.addGroup
  let m := (𝟙 G.X : G.X ⟶ G.X)^n
  have : Smooth G.X.hom := I.smooth
  have : IsSeparated G.X.hom := I.separated
  have : QuasiCompact G.X.hom := I.qc
  have : IsCommMonObj G.X := I.commutative
  have : QuasiCompact (m.left ≫ G.X.hom) := by rw [m.w]; exact I.qc
  have : LocallyOfFiniteType (m.left ≫ G.X.hom) := by rw [m.w]; infer_instance
  have := QuasiCompact.of_comp m.left G.X.hom
  have := locallyOfFiniteType_of_comp m.left G.X.hom
  let D := Lib.GeometricDivisors.baseChange (Spec.algebraMap ℚ K) A
  have := D.smooth
  have := D.proper
  have := D.connected
  have := Lib.AbelianHomExtension.integral_smooth_connected_group K D.group.X
  let e : F.mapGrp.obj G ≅ D.group := I.mark
  let b := (Grp.forget _).mapIso e
  have : IsIntegral ((Grp.forget _).obj D.group).left := inferInstanceAs (IsIntegral D.group.X.left)
  have hg : IsIntegral (F.obj G.X).left := IsIntegral.of_isIso b.inv.left
  have hpro : IsProper (F.obj G.X).hom := b.hom.w ▸ inferInstanceAs (IsProper (b.hom.left ≫ D.group.X.hom))
  have : Smooth (F.obj G.X).hom := inferInstanceAs (Smooth (pullback.snd G.X.hom i))
  have hgeneric : F.map m = (𝟙 (F.obj G.X)) ^ n :=
    (map_pow F.homMonoidHom _ n).trans (congrArg (· ^ n) (F.map_id _))
  have : Etale (F.map m).left := hgeneric ▸ Lib.EtaleGroupPower.etale_power_of_invertible _
    n (Nat.cast_ne_zero.mpr hn.ne')
  have := EtalePencil.locallyQuasiFinite_of_etale (F.map m).left
  have : IsProper ((F.map m).left ≫ (F.obj G.X).hom) := by rw [(F.map m).w]; exact hpro
  have := IsProper.of_comp (F.map m).left (F.obj G.X).hom
  have hfin := IsFinite.of_isProper_of_locallyQuasiFinite (F.map m).left
  have hspec : E.map m = (𝟙 (E.obj G.X)) ^ n :=
    (map_pow E.homMonoidHom _ n).trans (congrArg (· ^ n) (E.map_id _))
  have : IsIntegralHom (E.map m).left := by
    let v : E.mapGrp.obj G ≅ splitTorus (ResidueField R) I.lattice := I.special.symm
    have : IsIso v.hom.hom.hom.left := inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map v.hom))
    have : IsIso v.inv.hom.hom.left := inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map v.inv))
    have := torus_power_integral (ResidueField R) I.lattice n hn
    rw [hspec]
    change IsIntegralHom ((𝟙 (E.mapGrp.obj G).X : _ ⟶ _) ^ n).left
    rw [conjugate_power v n]
    infer_instance
  have := MorphismProperty.of_isPullback (base_change_square c m).flip
    (inferInstance : LocallyOfFiniteType m.left)
  have hs : IsFinite (E.map m).left :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨inferInstance, inferInstance⟩
  have hq := locallyQuasiFinite_of_trait_fibers (K := K) m
    (inferInstanceAs (LocallyQuasiFinite (F.map m).left)) (inferInstanceAs (LocallyQuasiFinite (E.map m).left))
  exact model_of_bounded_sections A G I.mark n h
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
