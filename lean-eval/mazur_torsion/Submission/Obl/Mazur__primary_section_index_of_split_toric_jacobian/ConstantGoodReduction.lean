import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.ConstantRatio
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantIsogenyModel
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.SinglePrimeIsogeny
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny (etale_isogeny)
open AlgebraicGeometry CategoryTheory MonObj Limits ConstantDescent
open Submission.Lib.PointedAlbanese Submission.Lib.HeckeChartTrace
open scoped CategoryTheory.Obj
noncomputable section
variable {X Y : Over (Spec (.of ℚ))} [GrpObj X] [GrpObj Y] {f : X ⟶ Y}
set_option backward.isDefEq.respectTransparency false in
/-- An étale local model of the marked isogeny makes rational fibers unramified
at every prime of every Galois number field above the given rational prime. -/
theorem FiniteFlatModel.unramifiedLifts (q : ℕ) [hq : Fact q.Prime]
    (N : FiniteFlatModel f (primeLocalRing q)) (he : Etale N.isogeny.hom.hom.left) :
    HasUnramifiedLiftsAt f.left q := by
  let R := primeLocalRing q
  let m : Ideal ℤ := Ideal.span {(q : ℤ)}
  have : m.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hq.out)
  have : IsLocalization.AtPrime R m := isLocalization_primeLocalRing q m rfl
  let b := (test R ℚ).hom
  have := primeLocalRing_dvr q
  have : IsOpenImmersion b := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R ℚ
  let J := Grp.forget (Over (Spec (.of ℚ))) ⋙ Over.forget _
  let s : ((generic ℚ).obj N.source.X).left ≅ X.left := J.mapIso N.sourceIso
  let t : ((generic ℚ).obj N.target.X).left ≅ Y.left := J.mapIso N.targetIso
  let u := N.isogeny.hom.hom
  let i := s.inv ≫ pullback.fst N.source.X.hom b
  let j := t.inv ≫ pullback.fst N.target.X.hom b
  have eq : (((generic ℚ).map u).left) ≫ t.hom = s.hom ≫ f.left := congrArg Over.Hom.left N.comm
  have e : s.inv ≫ ((generic ℚ).map u).left = f.left ≫ t.inv := by
    apply (cancel_mono t.hom).mp
    rw [Category.assoc, eq, s.inv_hom_id_assoc, Category.assoc, t.inv_hom_id, Category.comp_id]
  have hi : i ≫ u.left = f.left ≫ j := by
    change (s.inv ≫ pullback.fst _ _) ≫ u.left = f.left ≫ t.inv ≫ pullback.fst _ _
    have h := pullback.lift_fst (pullback.fst N.source.X.hom b ≫ u.left) (pullback.snd N.source.X.hom b)
      (by rw [Category.assoc, u.w, pullback.condition])
    change ((generic ℚ).map u).left ≫ pullback.fst _ _ = _ at h
    exact (Category.assoc s.inv _ _).trans ((congrArg (s.inv ≫ ·) h.symm).trans
      ((Category.assoc s.inv _ _).symm.trans ((congrArg (· ≫ pullback.fst N.target.X.hom b) e).trans
      (Category.assoc _ _ _))))
  have : IsProper N.target.X.hom := N.proper
  have : AlgebraicGeometry.IsFinite u.left := N.finite
  exact unramifiedLiftsAt_of_model q hq.out m.primeCompl R (fun z ↦ z.prop)
    f.left u.left N.target.X.hom i j hi
variable (A B : AbelianScheme (Spec (.of ℚ))) (h : A.group ⟶ B.group)
  [AlgebraicGeometry.IsFinite h.hom.hom.left] [Surjective h.hom.hom.left]
local notation "Ω" => AlgebraicClosure ℚ
/-- Good reduction gives unramified lifts for a constant prime layer at every good
prime. At two the étale model of that layer is the extra local input. -/
theorem constant_unramified_of_good {p ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hg : GoodAway A p)
    (hpow : ∀ z : (geometricMap h.hom.hom Ω).ker, z^ℓ = 1)
    (hfix : ∀ (g : Gal(Ω/ℚ)) z, onKernel h.hom.hom g z = z)
    (h₂ : ℓ = 2 → ∃ N : FiniteFlatModel h.hom.hom (primeLocalRing ℓ), Etale N.isogeny.hom.hom.left) :
    ∀ q : ℕ, q.Prime → q ≠ p → HasUnramifiedLiftsAt h.hom.hom.left q := by
  intro q hq hqp
  have : Fact q.Prime := ⟨hq⟩
  have := primeLocalRing_dvr q
  have := etale_isogeny A B h
  obtain ⟨J,⟨e⟩⟩ := hg q hqp
  obtain ⟨N⟩ := finiteFlatModel_of_good_source A B h J e
  by_cases eq : q = ℓ
  · subst q
    rcases hℓ.out.eq_two_or_odd with h | h
    · obtain ⟨M,hM⟩ := h₂ h
      exact M.unramifiedLifts _ hM
    · exact N.unramifiedLifts _ (N.etale_of_odd_constant ℓ hℓ.out (by have := hℓ.out.two_le; omega)
        (maximalIdeal_primeLocalRing ℓ) hpow hfix)
  · have hn : (ℓ : IsLocalRing.ResidueField (primeLocalRing q)) ≠ 0 := by
      rw [← map_natCast (primeResidueEquiv q) ℓ, ne_eq, EmbeddingLike.map_eq_zero_iff]
      exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun d ↦ eq ((Nat.prime_dvd_prime_iff_eq hq hℓ.out).mp d))
    exact N.unramifiedLifts _ (N.etale_of_residue_ne_zero ℓ hn hpow)
/-- The rational cokernel-to-kernel ratio for a cyclic constant isogeny is bounded
by its local ratio at the one bad prime. -/
theorem constant_ratio_at_bad_prime {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hg : GoodAway A p)
    (hpow : ∀ z : (geometricMap h.hom.hom Ω).ker, z^ℓ = 1)
    [IsCyclic (geometricMap h.hom.hom Ω).ker]
    (hfix : ∀ (g : Gal(Ω/ℚ)) z, onKernel h.hom.hom g z = z)
    (h₂ : ℓ = 2 → ∃ N : FiniteFlatModel h.hom.hom (primeLocalRing ℓ), Etale N.isogeny.hom.hom.left)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (F : Type) [Field F] [CharZero F] [Algebra V F] [IsFractionRing V F] (hπ : Irreducible (p : V))
    [(geometricMap h.hom.hom F).range.FiniteIndex] :
    (rationalMap h.hom.hom).range.FiniteIndex ∧
      ((rationalMap h.hom.hom).range.index : ℚ) / Nat.card (rationalMap h.hom.hom).ker ≤
      ((geometricMap h.hom.hom F).range.index : ℚ) / Nat.card (geometricMap h.hom.hom F).ker := by
  have := A.commutative
  have := B.commutative
  obtain ⟨x,hx⟩ := exists_zpow_surjective (geometricMap h.hom.hom Ω).ker
  obtain ⟨t,ht⟩ := exists_of_fixed x.val fun g ↦ congrArg Subtype.val (hfix g x)
  apply constant_layer_ratio (𝟙 _) h p V F hπ (constant_unramified_of_good A B h hg hpow hfix h₂) t
  intro z hz
  obtain ⟨k,hk⟩ := hx ⟨z,hz⟩
  exact ⟨k, (congrArg (fun y ↦ y^k) ht).trans (congrArg Subtype.val hk)⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
