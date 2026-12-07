import Submission.LatticeInterface
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Canonical Minkowski lattices for the arithmetic input

For a totally imaginary number field, this file reindexes Mathlib's mixed
embedding by `Fin f`, scales the integer lattice by a positive denominator,
and verifies fullness, separation, first-coordinate injectivity, and transport
of a finite set of algebraic unit translations.  The final theorem reduces
the challenge to a finite set of field elements with denominator and
all-embedding unit-norm properties.
-/

open scoped Classical

namespace Submission.Minkowski

open NumberField

theorem one_le_norm_mixedEmbedding_integer
    (K : Type*) [Field K] [NumberField K] (x : 𝓞 K) (hx : x ≠ 0) :
    1 ≤ ‖NumberField.mixedEmbedding K (x : K)‖ := by
  by_contra hnot
  have hlt : ‖NumberField.mixedEmbedding K (x : K)‖ < 1 :=
    lt_of_not_ge hnot
  have hall (w : NumberField.InfinitePlace K) : w (x : K) < 1 := by
    apply lt_of_le_of_lt _ hlt
    rw [← NumberField.mixedEmbedding.normAtPlace_apply]
    rw [NumberField.mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup'
      (fun z : NumberField.InfinitePlace K =>
        NumberField.mixedEmbedding.normAtPlace z
          (NumberField.mixedEmbedding K (x : K)))
      (Finset.mem_univ w)
  let w : NumberField.InfinitePlace K := Classical.choice inferInstance
  have hone : 1 ≤ w (x : K) :=
    NumberField.InfinitePlace.one_le_of_lt_one hx (fun z _hz => hall z)
  exact (not_lt_of_ge hone) (hall w)

noncomputable def scaleCLE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℕ) (hD : 0 < D) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 (D : ℝ) (by exact_mod_cast (Nat.ne_of_gt hD)))

noncomputable def scaledIntegerLattice
    (K : Type*) [Field K] [NumberField K] (D : ℕ) (hD : 0 < D) :
    Submodule ℤ (NumberField.mixedEmbedding.mixedSpace K) :=
  ZLattice.comap ℝ (NumberField.mixedEmbedding.integerLattice K)
    (scaleCLE D hD).toLinearMap

noncomputable instance scaledIntegerLattice_discrete
    (K : Type*) [Field K] [NumberField K] (D : ℕ) (hD : 0 < D) :
    DiscreteTopology (scaledIntegerLattice K D hD) := by
  unfold scaledIntegerLattice
  infer_instance

noncomputable instance scaledIntegerLattice_isZLattice
    (K : Type*) [Field K] [NumberField K] (D : ℕ) (hD : 0 < D) :
    IsZLattice ℝ (scaledIntegerLattice K D hD) := by
  unfold scaledIntegerLattice
  infer_instance

theorem scaledIntegerLattice_nonzero_norm
    (K : Type*) [Field K] [NumberField K] (D : ℕ) (hD : 0 < D)
    (z : scaledIntegerLattice K D hD) (hz : z ≠ 0) :
    ((D : ℝ)⁻¹) ≤ ‖(z : NumberField.mixedEmbedding.mixedSpace K)‖ := by
  have hzmem := z.property
  change (scaleCLE D hD)
      (z : NumberField.mixedEmbedding.mixedSpace K) ∈
        NumberField.mixedEmbedding.integerLattice K at hzmem
  change (scaleCLE D hD)
      (z : NumberField.mixedEmbedding.mixedSpace K) ∈
        LinearMap.range
          (((NumberField.mixedEmbedding K).comp
            (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap) at hzmem
  obtain ⟨x, hx⟩ := hzmem
  have hxne : x ≠ 0 := by
    intro hx0
    subst x
    simp only [map_zero] at hx
    apply hz
    apply Subtype.ext
    apply (scaleCLE D hD).injective
    simpa using hx.symm
  have hone := one_le_norm_mixedEmbedding_integer K x hxne
  have hx' : NumberField.mixedEmbedding K (x : K) =
      (scaleCLE D hD) (z : NumberField.mixedEmbedding.mixedSpace K) := by
    simpa using hx
  have hscale :
      ‖NumberField.mixedEmbedding K (x : K)‖ =
        (D : ℝ) * ‖(z : NumberField.mixedEmbedding.mixedSpace K)‖ := by
    rw [hx']
    simp [scaleCLE, norm_smul]
  rw [hscale] at hone
  exact (inv_le_iff_one_le_mul₀' (by exact_mod_cast hD)).mpr hone

noncomputable def mixedToComplexPi
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex}) :
    NumberField.mixedEmbedding.mixedSpace K ≃L[ℝ] (Fin f → ℂ) :=
  (ContinuousLinearEquiv.uniqueProd ℝ
      ({w : NumberField.InfinitePlace K // w.IsComplex} → ℂ)
      ({w : NumberField.InfinitePlace K // w.IsReal} → ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ
      (fun _ : {w : NumberField.InfinitePlace K // w.IsComplex} => ℂ) e).symm

@[simp] theorem mixedToComplexPi_apply
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (x : NumberField.mixedEmbedding.mixedSpace K) (i : Fin f) :
    mixedToComplexPi K e x i = x.2 (e i) := by
  rfl

theorem norm_mixedToComplexPi
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (x : NumberField.mixedEmbedding.mixedSpace K) :
    ‖mixedToComplexPi K e x‖ = ‖x‖ := by
  change ‖fun i => x.2 (e i)‖ = ‖x‖
  change ‖x.2 ∘ e‖ = ‖x‖
  rw [e.surjective.pi_norm_comp x.2]
  have hxreal : x.1 = 0 := Subsingleton.elim _ _
  rw [Prod.norm_def, hxreal, norm_zero, max_eq_right (norm_nonneg _)]

noncomputable def complexPiIntegerLattice
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D) : Submodule ℤ (Fin f → ℂ) :=
  ZLattice.comap ℝ (scaledIntegerLattice K D hD)
    (mixedToComplexPi K e).symm.toLinearMap

noncomputable instance complexPiIntegerLattice_discrete
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D) :
    DiscreteTopology (complexPiIntegerLattice K e D hD) := by
  unfold complexPiIntegerLattice
  infer_instance

noncomputable instance complexPiIntegerLattice_isZLattice
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D) :
    IsZLattice ℝ (complexPiIntegerLattice K e D hD) := by
  unfold complexPiIntegerLattice
  infer_instance

theorem complexPiIntegerLattice_nonzero_norm
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D)
    (z : complexPiIntegerLattice K e D hD) (hz : z ≠ 0) :
    ((D : ℝ)⁻¹) ≤ ‖(z : Fin f → ℂ)‖ := by
  let zm : scaledIntegerLattice K D hD :=
    ⟨(mixedToComplexPi K e).symm (z : Fin f → ℂ), z.property⟩
  have hzm : zm ≠ 0 := by
    intro hzero
    apply hz
    apply Subtype.ext
    have := congr_arg
      (fun x : scaledIntegerLattice K D hD => mixedToComplexPi K e
        (x : NumberField.mixedEmbedding.mixedSpace K)) hzero
    simpa [zm] using this
  have hsep := scaledIntegerLattice_nonzero_norm K D hD zm hzm
  have hnorm := norm_mixedToComplexPi K e
    ((mixedToComplexPi K e).symm (z : Fin f → ℂ))
  simpa [zm] using hsep.trans_eq hnorm.symm

theorem complexPiIntegerLattice_firstCoordinate_injective
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ} (hf : 0 < f)
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D)
    (z : complexPiIntegerLattice K e D hD)
    (hzcoord : (z : Fin f → ℂ) ⟨0, hf⟩ = 0) : z = 0 := by
  have hzmem := z.property
  change (scaleCLE D hD)
      ((mixedToComplexPi K e).symm (z : Fin f → ℂ)) ∈
        NumberField.mixedEmbedding.integerLattice K at hzmem
  change (scaleCLE D hD)
      ((mixedToComplexPi K e).symm (z : Fin f → ℂ)) ∈
        LinearMap.range
          (((NumberField.mixedEmbedding K).comp
            (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap) at hzmem
  obtain ⟨x, hx⟩ := hzmem
  have hback :
      ((mixedToComplexPi K e).symm (z : Fin f → ℂ)).2 (e ⟨0, hf⟩) =
        (z : Fin f → ℂ) ⟨0, hf⟩ := by
    have h := congr_fun ((mixedToComplexPi K e).apply_symm_apply
      (z : Fin f → ℂ)) ⟨0, hf⟩
    rw [mixedToComplexPi_apply] at h
    exact h
  have hxcoord := congr_arg
    (fun y : NumberField.mixedEmbedding.mixedSpace K => y.2 (e ⟨0, hf⟩)) hx
  have hxembedzero : (e ⟨0, hf⟩ : NumberField.InfinitePlace K).embedding
      (x : K) = 0 := by
    calc
      (e ⟨0, hf⟩ : NumberField.InfinitePlace K).embedding (x : K) =
          ((scaleCLE D hD)
            ((mixedToComplexPi K e).symm (z : Fin f → ℂ))).2
              (e ⟨0, hf⟩) := by simpa using hxcoord
      _ = (D : ℂ) *
          ((mixedToComplexPi K e).symm (z : Fin f → ℂ)).2
            (e ⟨0, hf⟩) := by simp [scaleCLE]
      _ = 0 := by rw [hback, hzcoord, mul_zero]
  have hxzero : x = 0 := by
    apply Subtype.ext
    apply (e ⟨0, hf⟩ : NumberField.InfinitePlace K).embedding.injective
    exact hxembedzero.trans (map_zero _).symm
  have hscalezero :
      (scaleCLE D hD)
        ((mixedToComplexPi K e).symm (z : Fin f → ℂ)) = 0 := by
    rw [← hx, hxzero, map_zero]
  apply Subtype.ext
  apply (mixedToComplexPi K e).symm.injective
  apply (scaleCLE D hD).injective
  simpa using hscalezero

noncomputable def complexPiEmbedding
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex}) :
    K → Fin f → ℂ :=
  fun x => mixedToComplexPi K e (NumberField.mixedEmbedding K x)

@[simp] theorem complexPiEmbedding_apply
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (x : K) (i : Fin f) :
    complexPiEmbedding K e x i =
      (e i : NumberField.InfinitePlace K).embedding x := by
  simp [complexPiEmbedding, mixedToComplexPi_apply,
    NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex]

theorem complexPiEmbedding_injective
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex}) :
    Function.Injective (complexPiEmbedding K e) := by
  intro x y hxy
  apply NumberField.mixedEmbedding_injective
  apply (mixedToComplexPi K e).injective
  exact hxy

theorem complexPiEmbedding_mem_lattice
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D) (x : K)
    (hx : ∃ a : 𝓞 K, (D : K) * x = (a : K)) :
    complexPiEmbedding K e x ∈ complexPiIntegerLattice K e D hD := by
  change (scaleCLE D hD)
      ((mixedToComplexPi K e).symm (complexPiEmbedding K e x)) ∈
        NumberField.mixedEmbedding.integerLattice K
  rw [show (mixedToComplexPi K e).symm (complexPiEmbedding K e x) =
      NumberField.mixedEmbedding K x by
        simp [complexPiEmbedding]]
  change (scaleCLE D hD) (NumberField.mixedEmbedding K x) ∈
    LinearMap.range
      (((NumberField.mixedEmbedding K).comp
        (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap)
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  change NumberField.mixedEmbedding K (a : K) =
    (scaleCLE D hD) (NumberField.mixedEmbedding K x)
  rw [← ha]
  ext w
  · exact isEmptyElim w
  · simp [scaleCLE, NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex,
      map_mul, map_natCast]

private noncomputable def fieldToLatticeEmbedding
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D) (U : Finset K)
    (hden : ∀ x ∈ U, ∃ a : 𝓞 K, (D : K) * x = (a : K)) :
    U ↪ complexPiIntegerLattice K e D hD where
  toFun x := ⟨complexPiEmbedding K e x,
    complexPiEmbedding_mem_lattice K e D hD x (hden x x.property)⟩
  inj' _x _y h := Subtype.ext <| complexPiEmbedding_injective K e <|
    congr_arg Subtype.val h

noncomputable def latticeUnitFinset
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D) (U : Finset K)
    (hden : ∀ x ∈ U, ∃ a : 𝓞 K, (D : K) * x = (a : K)) :
    Finset (complexPiIntegerLattice K e D hD) :=
  (Finset.univ : Finset U).map
    (fieldToLatticeEmbedding K e D hD U hden)

theorem card_latticeUnitFinset
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D) (U : Finset K)
    (hden : ∀ x ∈ U, ∃ a : 𝓞 K, (D : K) * x = (a : K)) :
    (latticeUnitFinset K e D hD U hden).card = U.card := by
  simp [latticeUnitFinset]

theorem latticeUnitFinset_coordinate_norm
    (K : Type*) [Field K] [NumberField K]
    [IsEmpty {w : NumberField.InfinitePlace K // w.IsReal}]
    {f : ℕ}
    (e : Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex})
    (D : ℕ) (hD : 0 < D) (U : Finset K)
    (hden : ∀ x ∈ U, ∃ a : 𝓞 K, (D : K) * x = (a : K))
    (hunit : ∀ x ∈ U, ∀ φ : K →+* ℂ, ‖φ x‖ = 1) :
    ∀ u ∈ latticeUnitFinset K e D hD U hden,
      ∀ i, ‖(u : Fin f → ℂ) i‖ = 1 := by
  intro u hu i
  simp only [latticeUnitFinset, Finset.mem_map, Finset.mem_univ, true_and] at hu
  obtain ⟨x, rfl⟩ := hu
  exact hunit x x.property (e i : NumberField.InfinitePlace K).embedding

structure ComplexUnitDatum (f D : ℕ) where
  K : Type
  [field_K : Field K]
  [numberField_K : NumberField K]
  [noRealPlaces : IsEmpty
    {w : NumberField.InfinitePlace K // w.IsReal}]
  complexPlaceEquiv :
    Fin f ≃ {w : NumberField.InfinitePlace K // w.IsComplex}
  U : Finset K
  denominator_integral :
    ∀ x ∈ U, ∃ a : 𝓞 K, (D : K) * x = (a : K)
  embedding_norm_one :
    ∀ x ∈ U, ∀ φ : K →+* ℂ, ‖φ x‖ = 1

attribute [instance] ComplexUnitDatum.field_K
  ComplexUnitDatum.numberField_K ComplexUnitDatum.noRealPlaces

theorem erdos_unit_distance_of_complex_unit_data
    {γ : ℝ} (hγ : 0 < γ) {D : ℕ} (hD : 0 < D)
    (hdata : ∀ N : ℕ,
      ∃ (d : ℕ) (A : ComplexUnitDatum (d + 1) D),
        (N : ℝ) ≤ Real.exp (γ * (d + 1) / 2) ∧
        2 ≤ Real.exp (γ * (d + 1) / 4) ∧
        Real.exp (γ * (d + 1)) ≤ A.U.card) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  apply Submission.LatticeInterface.erdos_unit_distance_of_lattice_data
    (D := (D : ℝ)) hγ (by exact_mod_cast (Nat.succ_le_iff.mpr hD))
  intro N
  obtain ⟨d, A, hN, habsorb, hcard⟩ := hdata N
  let L := complexPiIntegerLattice A.K A.complexPlaceEquiv D hD
  let U := latticeUnitFinset A.K A.complexPlaceEquiv D hD A.U
    A.denominator_integral
  let hdisc : DiscreteTopology L := inferInstance
  refine ⟨d, L, hdisc, ?_, U, hN, habsorb, ?_, ?_, ?_, ?_⟩
  · let _ : DiscreteTopology L := hdisc
    infer_instance
  · rw [card_latticeUnitFinset]
    exact hcard
  · exact latticeUnitFinset_coordinate_norm A.K A.complexPlaceEquiv D hD A.U
      A.denominator_integral A.embedding_norm_one
  · intro z hz
    exact complexPiIntegerLattice_nonzero_norm A.K A.complexPlaceEquiv D hD z hz
  · intro z hz
    exact complexPiIntegerLattice_firstCoordinate_injective A.K (Nat.succ_pos d)
      A.complexPlaceEquiv D hD z hz

end Submission.Minkowski
