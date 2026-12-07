import Submission.Brauer
import Submission.BrauerLift

namespace Submission

noncomputable def modularEigenvalues {G : Type*} [Group G]
    (V : FDRep BrauerField G) (g : TwoRegularElements G) : Multiset BrauerField :=
  (LinearMap.charpoly (FDRep.ρ V (g : G))).roots

theorem modularEigenvalue_isRootOfUnity {G : Type*} [Group G]
    (V : FDRep BrauerField G) (g : TwoRegularElements G)
    (ζ : BrauerField) (hζ : ζ ∈ modularEigenvalues V g) :
    ∃ u : rootsOfUnity (orderOf (g : G)) BrauerField,
      ((u : BrauerFieldˣ) : BrauerField) = ζ := by
  let n := orderOf (g : G)
  have hn : n ≠ 0 := (Odd.pos g.property).ne'
  let f : Module.End BrauerField V := FDRep.ρ V (g : G)
  have hroot : f.charpoly.IsRoot ζ := by
    rw [← Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero]
    simpa [modularEigenvalues, f] using hζ
  have heigen : f.HasEigenvalue ζ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hroot
  have hpowMap : f ^ n = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hpow : ζ ^ n = 1 := by
    rcases heigen.exists_hasEigenvector with ⟨v, hv⟩
    have hvpow : (f ^ n) v = ζ ^ n • v := hv.pow_apply n
    have hv_eq : v = ζ ^ n • v := by
      simpa [hpowMap] using hvpow
    have hsmul : (1 - ζ ^ n) • v = 0 := by
      rw [sub_smul, one_smul, ← hv_eq, sub_self]
    rcases smul_eq_zero.mp hsmul with hzero | hzero
    · exact (sub_eq_zero.mp hzero).symm
    · exact (hv.2 hzero).elim
  have hne : ζ ≠ 0 := by
    intro hzero
    rw [hzero] at hpow
    simp [hn] at hpow
  let u : BrauerFieldˣ := Units.mk0 ζ hne
  refine ⟨⟨u, ?_⟩, rfl⟩
  change u ^ n = 1
  ext
  simpa [u] using hpow

noncomputable def brauerEigenvalues {G : Type*} [Group G]
    (V : FDRep BrauerField G) (g : TwoRegularElements G) :
    Multiset (rootsOfUnity (orderOf (g : G)) BrauerField) :=
  (modularEigenvalues V g).attach.map fun ζ =>
    Classical.choose (modularEigenvalue_isRootOfUnity V g ζ.1 ζ.2)

noncomputable def twoRegularOrder {G : Type*} [Group G]
    (g : TwoRegularElements G) : OddOrder :=
  ⟨orderOf (g : G), g.property⟩

noncomputable def brauerLiftValue (n : OddOrder) (ζ : BrauerField) : ℂ := by
  classical
  exact if hzero : ζ = 0 then 0
    else
      let u : BrauerFieldˣ := Units.mk0 ζ hzero
      if hroot : u ∈ rootsOfUnity n.1 BrauerField then
        ((brauerLiftOdd n ⟨u, hroot⟩ : ℂˣ) : ℂ)
      else 0

@[simp]
theorem brauerLiftValue_of_root (n : OddOrder)
    (u : rootsOfUnity n.1 BrauerField) :
    brauerLiftValue n ((u : BrauerFieldˣ) : BrauerField) =
      ((brauerLiftOdd n u : ℂˣ) : ℂ) := by
  classical
  simp [brauerLiftValue]

noncomputable def brauerCharacter {G : Type*} [Group G]
    (V : FDRep BrauerField G) (g : TwoRegularElements G) : ℂ :=
  ((modularEigenvalues V g).map (brauerLiftValue (twoRegularOrder g))).sum

theorem brauerCharacter_conj {G : Type*} [Group G]
    (V : FDRep BrauerField G) (a : G) (g : TwoRegularElements G) :
    brauerCharacter V
      ⟨a * (g : G) * a⁻¹, (isTwoRegular_conj_iff a g).2 g.property⟩ =
      brauerCharacter V g := by
  let gc : TwoRegularElements G :=
    ⟨a * (g : G) * a⁻¹, (isTwoRegular_conj_iff a g).2 g.property⟩
  have hord : orderOf (gc : G) = orderOf (g : G) :=
    ((SemiconjBy.conj_mk a (g : G)).orderOf_eq a).symm
  have hidx : twoRegularOrder gc = twoRegularOrder g := Subtype.ext hord
  have hmods : modularEigenvalues V gc = modularEigenvalues V g := by
    let e : V ≃ₗ[BrauerField] V :=
      LinearMap.GeneralLinearGroup.toLinearEquiv
        (Representation.asGroupHom (FDRep.ρ V) a)
    have hrho : FDRep.ρ V (gc : G) = e.conj (FDRep.ρ V (g : G)) := by
      ext v
      change FDRep.ρ V (a * (g : G) * a⁻¹) v =
        FDRep.ρ V a (FDRep.ρ V (g : G) (FDRep.ρ V a⁻¹ v))
      simp
    rw [modularEigenvalues, modularEigenvalues, hrho, e.charpoly_conj]
  change brauerCharacter V gc = brauerCharacter V g
  simp only [brauerCharacter, hidx, hmods]

noncomputable def brauerDirectSum {G : Type*} [Group G]
    (V W : FDRep BrauerField G) : FDRep BrauerField G :=
  FDRep.of (Representation.prod (FDRep.ρ V) (FDRep.ρ W))

theorem brauerCharacter_directSum {G : Type*} [Group G]
    (V W : FDRep BrauerField G) (g : TwoRegularElements G) :
    brauerCharacter (brauerDirectSum V W) g =
      brauerCharacter V g + brauerCharacter W g := by
  have hmods : modularEigenvalues (brauerDirectSum V W) g =
      modularEigenvalues V g + modularEigenvalues W g := by
    rw [modularEigenvalues, modularEigenvalues, modularEigenvalues]
    change ((FDRep.ρ V (g : G)).prodMap (FDRep.ρ W (g : G))).charpoly.roots = _
    rw [LinearMap.charpoly_prodMap, Polynomial.roots_mul]
    exact mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
      (LinearMap.charpoly_monic _).ne_zero
  rw [brauerCharacter, brauerCharacter, brauerCharacter, hmods,
    Multiset.map_add, Multiset.sum_add]

theorem brauerCharacter_iso {G : Type*} [Group G]
    {V W : FDRep BrauerField G} (i : V ≅ W) :
    brauerCharacter V = brauerCharacter W := by
  funext g
  have hmods : modularEigenvalues V g = modularEigenvalues W g := by
    rw [modularEigenvalues, modularEigenvalues, FDRep.Iso.conj_ρ i (g : G),
      (FDRep.isoToLinearEquiv i).charpoly_conj]
  rw [brauerCharacter, brauerCharacter, hmods]

private theorem charpoly_eq_restrict_mul_quotient
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (W : Submodule K V) [Module.Free K W]
    [Module.Finite K W] [Module.Free K (V ⧸ W)]
    (f : Module.End K V) (hf : W ≤ W.comap f) :
    f.charpoly = (f.restrict hf).charpoly * (W.mapQ W f hf).charpoly := by
  let m := Module.Free.ChooseBasisIndex K W
  let bW : Module.Basis m K W := Module.Free.chooseBasis K W
  let n := Module.Free.ChooseBasisIndex K (V ⧸ W)
  let bQ : Module.Basis n K (V ⧸ W) := Module.Free.chooseBasis K (V ⧸ W)
  let b := Module.Basis.sumQuot bW bQ
  let A : Matrix m m K := LinearMap.toMatrix bW bW (f.restrict hf)
  let B : Matrix m n K := Matrix.of fun i j ↦
    (b.repr (f (b (Sum.inr j)))) (Sum.inl i)
  let D : Matrix n n K := LinearMap.toMatrix bQ bQ (W.mapQ W f hf)
  have hmatrix : LinearMap.toMatrix b b f = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
        cases v with
        | inl j =>
            simp only [b, Module.Basis.sumQuot_inl,
              Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
            apply Module.Basis.sumQuot_repr_inl_of_mem
        | inr j =>
            simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr i =>
        cases v with
        | inl j =>
            suffices W.mkQ (f (bW j)) = 0 by
              simp [LinearMap.toMatrix_apply, b, this]
            rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
            exact hf (Submodule.coe_mem (bW j))
        | inr j =>
            simp only [LinearMap.toMatrix_apply, Module.Basis.sumQuot_repr_inr,
              Matrix.fromBlocks_apply₂₂, b, D]
            rw [← Module.Basis.sumQuot_inr bW bQ j, W.mapQ_apply]
            simp
  rw [← LinearMap.charpoly_toMatrix f b, hmatrix,
    Matrix.charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix,
    LinearMap.charpoly_toMatrix]

noncomputable def brauerSubrepresentation {G : Type*} [Group G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V)) :
    FDRep BrauerField G :=
  FDRep.of W.toRepresentation

noncomputable def brauerQuotientRepresentation {G : Type*} [Group G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V)) :
    FDRep BrauerField G := by
  let quotientRepresentation : Representation BrauerField G
      (V ⧸ W.toSubmodule) :=
    { toFun := fun g ↦ W.toSubmodule.mapQ W.toSubmodule (FDRep.ρ V g) (by
        intro v hv
        exact W.apply_mem_toSubmodule g hv)
      map_one' := by
        ext x
        simp [Submodule.mapQ_apply]
      map_mul' := by
        intro g h
        ext x
        simp [Submodule.mapQ_apply] }
  exact FDRep.of quotientRepresentation

theorem brauerCharacter_subrepresentation_add_quotient
    {G : Type*} [Group G] (V : FDRep BrauerField G)
    (W : Subrepresentation (FDRep.ρ V)) (g : TwoRegularElements G) :
    brauerCharacter V g = brauerCharacter (brauerSubrepresentation V W) g +
      brauerCharacter (brauerQuotientRepresentation V W) g := by
  have hstable : W.toSubmodule ≤
      W.toSubmodule.comap (FDRep.ρ V (g : G)) := by
    intro v hv
    exact W.apply_mem_toSubmodule (g : G) hv
  have hmods : modularEigenvalues V g =
      modularEigenvalues (brauerSubrepresentation V W) g +
        modularEigenvalues (brauerQuotientRepresentation V W) g := by
    rw [modularEigenvalues, modularEigenvalues, modularEigenvalues]
    change (FDRep.ρ V (g : G)).charpoly.roots =
      ((FDRep.ρ V (g : G)).restrict hstable).charpoly.roots +
        (W.toSubmodule.mapQ W.toSubmodule (FDRep.ρ V (g : G))
          hstable).charpoly.roots
    rw [charpoly_eq_restrict_mul_quotient W.toSubmodule
      (FDRep.ρ V (g : G)) hstable, Polynomial.roots_mul]
    exact mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
      (LinearMap.charpoly_monic _).ne_zero
  rw [brauerCharacter, brauerCharacter, brauerCharacter, hmods,
    Multiset.map_add, Multiset.sum_add]

end Submission
