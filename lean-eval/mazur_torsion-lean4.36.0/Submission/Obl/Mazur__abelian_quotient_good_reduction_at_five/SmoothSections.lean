import Submission.Lib.FiniteProjectiveLineFiber.AffineClosedFiber
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.SaturatedSections
import Mathlib.LinearAlgebra.TensorProduct.Pi
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits TensorProduct
open Submission.Lib.FiniteProjectiveLineFiber
universe u
variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}
/-- Sections over an arbitrary open of a flat scheme are torsion-free over
the base domain. This is tested on smaller affine opens. -/
theorem torsionFree_open_sections (w : X ⟶ Spec (.of R)) [Flat w] (U : X.Opens) :
    let := openScalars w U
    Module.IsTorsionFree R Γ(X, U) := by
  let (V : X.Opens) := openScalars w V
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r a ha
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  apply X.IsSheaf.section_ext
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  refine ⟨V, hVU, hxV, ?_⟩
  have hVa : IsAffineOpen V := hV
  have : IsOpenImmersion hVa.fromSpec := hVa.isOpenImmersion_fromSpec
  have hf : Flat (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, V)))) :=
    (fromSpec_over_base w hVa) ▸ Flat.comp hVa.fromSpec w
  have : Module.Flat R Γ(X, V) := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf)
  let f := restrictOver w hVU
  have h : r • f a = 0 := by rw [← map_smul, ha, map_zero]
  exact (smul_eq_zero.mp h).resolve_left hr |>.trans (map_zero _).symm
/-- Restrictions into the product of the section rings of a cover have
torsion-free cokernel. On overlaps one cancels the nonzero scalar, then the
resulting compatible sections glue. -/
theorem torsionFree_cover_cokernel (w : X ⟶ Spec (.of R)) [Flat w] {ι : Type u}
    (U : ι → X.Opens) (hU : iSup U = ⊤) :
    letI (V : X.Opens) := openScalars w V
    let f := AlgHom.pi (fun i ↦ restrictOver w (le_top : U i ≤ ⊤))
    Module.IsTorsionFree R ((∀ i, Γ(X, U i)) ⧸ LinearMap.range f.toLinearMap) := by
  let (V : X.Opens) := openScalars w V
  let f := AlgHom.pi (fun i ↦ restrictOver w (le_top : U i ≤ ⊤))
  let N := LinearMap.range f.toLinearMap
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r y hy
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨b, rfl⟩ := N.mkQ_surjective y
  have hmem : r • b ∈ N := N.ker_mkQ ▸ (show r • b ∈ LinearMap.ker N.mkQ by
    rw [LinearMap.mem_ker, map_smul, hy])
  obtain ⟨a, ha : f a = r • b⟩ := hmem
  have hc : TopCat.Presheaf.IsCompatible X.presheaf U b := by
    intro i j
    have := torsionFree_open_sections w (U i ⊓ U j)
    apply smul_right_injective (M := Γ(X, U i ⊓ U j)) hr
    let f₁ := restrictOver w (inf_le_left : U i ⊓ U j ≤ U i)
    let f₂ := restrictOver w (inf_le_right : U i ⊓ U j ≤ U j)
    change r • f₁ (b i) = r • f₂ (b j)
    rw [← map_smul, ← map_smul, ← show f a i = r • b i from congrFun ha i,
      ← show f a j = r • b j from congrFun ha j]
    change ((X.presheaf.map (homOfLE le_top).op) ≫ X.presheaf.map (homOfLE inf_le_left).op) a =
      ((X.presheaf.map (homOfLE le_top).op) ≫ X.presheaf.map (homOfLE inf_le_right).op) a
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hU.ge b hc
  exact (Submodule.Quotient.mk_eq_zero N).mpr ⟨t, funext ht⟩
omit [IsDomain R] in
/-- Tensoring a finite product of algebras preserves reducedness whenever
it preserves reducedness of each factor. -/
theorem isReduced_tensor_pi {ι : Type u} [Fintype ι] (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] (L : Type u) [CommRing L] [Algebra R L]
    [∀ i, _root_.IsReduced (B i ⊗[R] L)] : _root_.IsReduced ((∀ i, B i) ⊗[R] L) := by
  classical
  let φ := AlgHom.pi (fun i ↦ Algebra.TensorProduct.map (Pi.evalAlgHom R B i) (AlgHom.id R L))
  apply isReduced_of_injective φ
  let e := TensorProduct.piRight R R L B
  have he (z : (∀ i, B i) ⊗[R] L) (i : ι) :
      e (TensorProduct.comm R _ L z) i = TensorProduct.comm R (B i) L (φ z i) := by
    induction z using TensorProduct.inductionOn with
    | tmul b l => rfl
    | add a b ha hb =>
      rw [map_add, map_add, Pi.add_apply, ha, hb, map_add, Pi.add_apply, map_add]
  intro x y h
  apply (TensorProduct.comm R _ L).injective
  apply e.injective
  funext i
  rw [he, he, h]
/-- Tensoring global functions of a quasi-compact smooth scheme over a DVR
with any field over the DVR yields a reduced algebra. -/
theorem isReduced_tensor_smooth_sections [IsDiscreteValuationRing R] [CompactSpace X]
    (w : X ⟶ Spec (.of R)) [Smooth w] (L : Type u) [Field L] [Algebra R L] :
    letI := openScalars w ⊤
    _root_.IsReduced (Γ(X, ⊤) ⊗[R] L) := by
  classical
  let (V : X.Opens) := openScalars w V
  let 𝒰 := X.affineCover.finiteSubcover
  let U (i : 𝒰.I₀) := (𝒰.f i).opensRange
  have hU : iSup U = ⊤ := 𝒰.iSup_opensRange
  have (i : 𝒰.I₀) : _root_.IsReduced (Γ(X, U i) ⊗[R] L) := by
    have hu : IsAffineOpen (U i) := isAffineOpen_opensRange (𝒰.f i)
    let g := Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U i)))
    let t := Spec.map (CommRingCat.ofHom (algebraMap R L))
    have : Smooth g := by
      dsimp only [g]
      rw [← fromSpec_over_base w hu]
      infer_instance
    have := Submission.Lib.AbelianHomExtension.reduced_smooth_over_domain L (pullback.snd g t)
    have hs := isReduced_of_isOpenImmersion (pullbackSpecIso R Γ(X, U i) L).inv
    exact (affine_isReduced_iff _).mp hs
  let f := AlgHom.pi (fun i ↦ restrictOver w (le_top : U i ≤ ⊤))
  have hf : Function.Injective f := by
    intro a b h
    exact X.sheaf.eq_of_locally_eq' U ⊤ (fun _ ↦ homOfLE le_top) hU.ge a b (congrFun h)
  have := torsionFree_cover_cokernel w U hU
  have := isReduced_tensor_pi (R := R) (fun i : 𝒰.I₀ ↦ Γ(X, U i)) L
  exact isReduced_of_injective _ (tensor_injective_of_flat_cokernel f hf L)
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
