-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ExteriorPower.lean, DifferentialGeometry/Geometry/Metric/ExteriorPowerSmooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Dual
import Submission.DG.Tensor.Alternating.Coordinates.Basis
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/ExteriorPower.lean ======
section


noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private instance alternatingFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def musicalInverse (k : ℕ) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ⋀[ℝ]^k E := by
  let _ : CompleteSpace (⋀[ℝ]^k E) := FiniteDimensional.complete ℝ _
  exact (InnerProductSpace.toDual ℝ (⋀[ℝ]^k E)).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (alternatingMapLinearEquiv.toLinearMap.comp
        (ContinuousAlternatingMap.toAlternatingMapLinear (R := ℝ))))

private theorem musicalInverse_injective (k : ℕ) :
    Function.Injective (musicalInverse (E := E) k) := by
  let _ : CompleteSpace (⋀[ℝ]^k E) := FiniteDimensional.complete ℝ _
  exact (InnerProductSpace.toDual ℝ (⋀[ℝ]^k E)).symm.injective.comp
    (LinearMap.toContinuousLinearMap.injective.comp
      (alternatingMapLinearEquiv.injective.comp
        ContinuousAlternatingMap.toAlternatingMap_injective))

def musicalEquiv (k : ℕ) : (⋀[ℝ]^k E) ≃L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  (LinearEquiv.ofInjectiveOfFinrankEq (musicalInverse k) (musicalInverse_injective k)
    (by rw [ContinuousAlternatingMap.finrank_continuousAlternatingMap,
      exteriorPower.finrank_eq])).symm.toContinuousLinearEquiv

theorem inner_musicalEquiv_symm_ιMulti (k : ℕ)
    (a : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E) :
    ⟪(musicalEquiv k).symm a, ιMulti ℝ k v⟫ = a v := by
  let _ : CompleteSpace (⋀[ℝ]^k E) := FiniteDimensional.complete ℝ _
  change ⟪(InnerProductSpace.toDual ℝ (⋀[ℝ]^k E)).symm
    (LinearMap.toContinuousLinearMap (alternatingMapLinearEquiv a.toAlternatingMap)),
      ιMulti ℝ k v⟫ = a v
  rw [InnerProductSpace.toDual_symm_apply]
  exact alternatingMapLinearEquiv_apply_ιMulti a.toAlternatingMap v

theorem musicalEquiv_apply (k : ℕ) (u : ⋀[ℝ]^k E) (v : Fin k → E) :
    musicalEquiv k u v = ⟪u, ιMulti ℝ k v⟫ := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    (inner_musicalEquiv_symm_ιMulti k (musicalEquiv k u) v).symm

theorem musicalEquiv_ιMulti_apply (k : ℕ) (u v : Fin k → E) :
    musicalEquiv k (ιMulti ℝ k u) v =
      Matrix.det (Matrix.of fun i j => ⟪u j, v i⟫) := by
  rw [musicalEquiv_apply, inner_ιMulti_ιMulti]

theorem alternatingMapLinearEquiv_musicalEquiv (k : ℕ) (u v : ⋀[ℝ]^k E) :
    alternatingMapLinearEquiv (musicalEquiv k u).toAlternatingMap v = ⟪u, v⟫ := by
  have h : alternatingMapLinearEquiv (musicalEquiv k u).toAlternatingMap =
      innerₗ (⋀[ℝ]^k E) u := by
    apply linearMap_ext
    apply AlternatingMap.ext
    intro w
    exact (alternatingMapLinearEquiv_apply_ιMulti _ w).trans (musicalEquiv_apply k u w)
  exact LinearMap.congr_fun h v

omit [FiniteDimensional ℝ E] in
private theorem sum_mul_prod_inner {ι : Type*} [Fintype ι]
    (k : ℕ) (e : OrthonormalBasis ι ℝ E)
    (a : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E) :
    (∑ j : Fin k → ι, a (fun i => e (j i)) *
      ∏ i, ⟪v i, e (j i)⟫) = a v := by
  classical
  have h := a.toContinuousMultilinearMap.map_sum
    (fun i j => ⟪v i, e j⟫ • e j)
  have he : (fun i => ∑ j, ⟪v i, e j⟫ • e j) = v := by
    funext i
    simpa only [real_inner_comm] using e.sum_repr' (v i)
  rw [he] at h
  simpa only [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm,
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using h.symm

private theorem sum_mul_musicalEquiv_ιMulti {ι : Type*} [Fintype ι]
    (k : ℕ) (e : OrthonormalBasis ι ℝ E)
    (a : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E) :
    (∑ j : Fin k → ι, a (fun i => e (j i)) *
      musicalEquiv k (ιMulti ℝ k v) (fun i => e (j i))) =
        (k.factorial : ℝ) * a v := by
  classical
  have hdet (j : Fin k → ι) :
      musicalEquiv k (ιMulti ℝ k v) (fun i => e (j i)) =
        Matrix.det (Matrix.of fun i l => ⟪v i, e (j l)⟫) := by
    rw [musicalEquiv_ιMulti_apply, ← Matrix.det_transpose]
    rfl
  simp only [hdet, Matrix.det_apply, Matrix.of_apply,
    Finset.mul_sum, Units.smul_def, zsmul_eq_mul]
  rw [Finset.sum_comm]
  have hterm (σ : Equiv.Perm (Fin k)) :
      (∑ j : Fin k → ι, a (fun i => e (j i)) *
        ((σ.sign : ℝ) * ∏ i, ⟪v (σ i), e (j i)⟫)) = a v := by
    calc
      _ = (σ.sign : ℝ) *
          ∑ j : Fin k → ι, a (fun i => e (j i)) *
            ∏ i, ⟪v (σ i), e (j i)⟫ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (σ.sign : ℝ) * a (v ∘ σ) :=
        congrArg ((σ.sign : ℝ) * ·) (sum_mul_prod_inner k e a (v ∘ σ))
      _ = a v := by
        change (σ.sign : ℝ) * a.toAlternatingMap (v ∘ σ) = a.toAlternatingMap v
        rw [a.toAlternatingMap.map_perm v σ]
        simp only [Units.smul_def, zsmul_eq_mul, ← mul_assoc]
        norm_cast
        rw [Int.units_mul_self]
        simp
  calc
    _ = ∑ _σ : Equiv.Perm (Fin k), a v :=
      Finset.sum_congr rfl (fun σ _ => hterm σ)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]

theorem sum_mul_eq_factorial_mul_inner {ι : Type*} [Fintype ι]
    (k : ℕ) (e : OrthonormalBasis ι ℝ E)
    (a b : E [⋀^Fin k]→L[ℝ] ℝ) :
    (∑ j : Fin k → ι, a (fun i => e (j i)) * b (fun i => e (j i))) =
      (k.factorial : ℝ) * ⟪(musicalEquiv k).symm a, (musicalEquiv k).symm b⟫ := by
  classical
  let L : (⋀[ℝ]^k E) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ j : Fin k → ι,
        a (fun i => e (j i)) * musicalEquiv k w (fun i => e (j i))
      map_add' := fun w z => by
        simp only [map_add, ContinuousAlternatingMap.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  let R : (⋀[ℝ]^k E) →ₗ[ℝ] ℝ :=
    (k.factorial : ℝ) • innerₗ (⋀[ℝ]^k E) ((musicalEquiv k).symm a)
  have h : L = R := by
    apply linearMap_ext
    apply AlternatingMap.ext
    intro v
    change (∑ j : Fin k → ι, a (fun i => e (j i)) *
      musicalEquiv k (ιMulti ℝ k v) (fun i => e (j i))) =
        (k.factorial : ℝ) * ⟪(musicalEquiv k).symm a, ιMulti ℝ k v⟫
    rw [inner_musicalEquiv_symm_ιMulti]
    exact sum_mul_musicalEquiv_ιMulti k e a v
  have heval := LinearMap.congr_fun h ((musicalEquiv k).symm b)
  simpa only [L, R, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
    ContinuousLinearEquiv.apply_symm_apply] using heval

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem inner_map_linearIsometry (k : ℕ) (f : E →ₗᵢ[ℝ] F)
    (u v : ⋀[ℝ]^k E) :
    ⟪exteriorPower.map k f.toLinearMap u,
      exteriorPower.map k f.toLinearMap v⟫ = ⟪u, v⟫ := by
  let m : (⋀[ℝ]^k E) →ₗ[ℝ] (⋀[ℝ]^k F) := exteriorPower.map k f.toLinearMap
  have h_for (u : Fin k → E) :
      (innerₗ (⋀[ℝ]^k F) (m (ιMulti ℝ k u))).comp m =
        innerₗ (⋀[ℝ]^k E) (ιMulti ℝ k u) := by
    apply linearMap_ext
    apply AlternatingMap.ext
    intro v
    change ⟪m (ιMulti ℝ k u), m (ιMulti ℝ k v)⟫ =
      ⟪ιMulti ℝ k u, ιMulti ℝ k v⟫
    rw [map_apply_ιMulti, map_apply_ιMulti, inner_ιMulti_ιMulti,
      inner_ιMulti_ιMulti]
    apply congrArg Matrix.det
    funext i j
    change ⟪f (u j), f (v i)⟫ = ⟪u j, v i⟫
    exact f.inner_map_map _ _
  let B : (⋀[ℝ]^k E) →ₗ[ℝ] (⋀[ℝ]^k E →ₗ[ℝ] ℝ) :=
    { toFun := fun x => (innerₗ (⋀[ℝ]^k F) (m x)).comp m
      map_add' := by intros; ext y; simp
      map_smul' := by intros; ext y; simp [smul_eq_mul] }
  let C : (⋀[ℝ]^k E) →ₗ[ℝ] (⋀[ℝ]^k E →ₗ[ℝ] ℝ) :=
    { toFun := fun x => innerₗ (⋀[ℝ]^k E) x
      map_add' := by intros; ext y; simp
      map_smul' := by intros; ext y; simp [smul_eq_mul] }
  have hBC : B = C := by
    apply linearMap_ext
    apply AlternatingMap.ext
    intro u
    change (innerₗ (⋀[ℝ]^k F) (m (ιMulti ℝ k u))).comp m =
      innerₗ (⋀[ℝ]^k E) (ιMulti ℝ k u)
    exact h_for u
  exact LinearMap.congr_fun (LinearMap.congr_fun hBC u) v

theorem musicalEquiv_map_apply (k : ℕ) (f : E →ₗᵢ[ℝ] F)
    (u : ⋀[ℝ]^k E) (v : Fin k → E) :
    musicalEquiv k (E := F) (exteriorPower.map k f.toLinearMap u)
        (fun i => f (v i)) = musicalEquiv k (E := E) u v := by
  rw [musicalEquiv_apply, musicalEquiv_apply]
  have hm : exteriorPower.map k f.toLinearMap (ιMulti ℝ k v) =
      ιMulti ℝ k (fun i => f (v i)) := by
    rw [map_apply_ιMulti]
    rfl
  rw [← hm]
  exact inner_map_linearIsometry k f u (ιMulti ℝ k v)

theorem musicalEquiv_map (k : ℕ) (f : E ≃ₗᵢ[ℝ] F) (u : ⋀[ℝ]^k E) :
    musicalEquiv k (map k f.toLinearEquiv.toLinearMap u) =
      (musicalEquiv k u).compContinuousLinearMap
        f.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h := musicalEquiv_map_apply k f.toLinearIsometry u (fun i => f.symm (v i))
  change musicalEquiv k (map k f.toLinearIsometry.toLinearMap u) v =
    musicalEquiv k u (fun i => f.symm (v i))
  simpa only [LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply] using h

theorem map_musicalEquiv_symm (k : ℕ) (f : E ≃ₗᵢ[ℝ] F)
    (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    map k f.toLinearEquiv.toLinearMap ((musicalEquiv k).symm a) =
      (musicalEquiv k).symm (a.compContinuousLinearMap
        f.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  apply (musicalEquiv k).injective
  rw [musicalEquiv_map, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end exteriorPower
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ExteriorPower.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ExteriorPowerSmooth.lean ======
section


noncomputable section

open scoped BigOperators RealInnerProductSpace ContDiff

namespace exteriorPower

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem contDiff_ιMulti (k : ℕ) (n : ℕ∞ω) :
    ContDiff ℝ n (ιMulti ℝ k (M := E)) := by
  let b := stdOrthonormalBasis ℝ (⋀[ℝ]^k E)
  have h (v : Fin k → E) :
      (∑ i, musicalEquiv k (b i) v • b i) = ιMulti ℝ k v := by
    simpa only [musicalEquiv_apply] using b.sum_repr' (ιMulti ℝ k v)
  have hs : ContDiff ℝ n (fun v : Fin k → E => ∑ i, musicalEquiv k (b i) v • b i) :=
    ContDiff.sum fun i _ =>
      (musicalEquiv k (b i)).toContinuousMultilinearMap.contDiff.smul contDiff_const
  convert hs using 1
  exact (funext h).symm

def mapContinuousLinearMap (k : ℕ) (f : E →L[ℝ] F) : (⋀[ℝ]^k E) →L[ℝ] ⋀[ℝ]^k F :=
  (map k f.toLinearMap).toContinuousLinearMap

@[simp]
theorem mapContinuousLinearMap_apply (k : ℕ) (f : E →L[ℝ] F) (u : ⋀[ℝ]^k E) :
    mapContinuousLinearMap k f u = map k f.toLinearMap u := rfl

theorem mapContinuousLinearMap_ιMulti (k : ℕ) (f : E →L[ℝ] F) (v : Fin k → E) :
    mapContinuousLinearMap k f (ιMulti ℝ k v) = ιMulti ℝ k (fun i => f (v i)) :=
  map_apply_ιMulti f.toLinearMap v

@[simp]
theorem mapContinuousLinearMap_id (k : ℕ) :
    mapContinuousLinearMap k (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ (⋀[ℝ]^k E) := by
  apply ContinuousLinearMap.ext
  intro u
  change map k (LinearMap.id : E →ₗ[ℝ] E) u = u
  rw [map_id]
  rfl

theorem mapContinuousLinearMap_comp {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (k : ℕ) (f : E →L[ℝ] F) (g : F →L[ℝ] G) :
    mapContinuousLinearMap k (g.comp f) =
      (mapContinuousLinearMap k g).comp (mapContinuousLinearMap k f) := by
  apply ContinuousLinearMap.ext
  intro u
  change map k (g.toLinearMap.comp f.toLinearMap) u =
    map k g.toLinearMap (map k f.toLinearMap u)
  rw [map_comp]
  rfl

theorem mapContinuousLinearMap_smul (k : ℕ) (c : ℝ) (f : E →L[ℝ] F) :
    mapContinuousLinearMap k (c • f) = c ^ k • mapContinuousLinearMap k f := by
  apply ContinuousLinearMap.coe_injective
  change map k (c • f).toLinearMap = c ^ k • map k f.toLinearMap
  apply linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, map_apply_ιMulti]
  change ιMulti ℝ k (fun i => c • f (v i)) = c ^ k • ιMulti ℝ k (fun i => f (v i))
  rw [(ιMulti ℝ k).map_smul_univ]
  simp

theorem contDiff_mapContinuousLinearMap (k : ℕ) (n : ℕ∞ω) :
    ContDiff ℝ n (mapContinuousLinearMap (E := E) (F := F) k) := by
  rw [contDiff_clm_apply_iff]
  intro u
  have hu : u ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := E))) := by
    rw [ιMulti_span]
    trivial
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, rfl⟩ := hu
    simp_rw [mapContinuousLinearMap_ιMulti]
    exact (contDiff_ιMulti k n).comp
      (contDiff_pi.mpr fun i => contDiff_id.clm_apply contDiff_const)
  | zero =>
    simp only [map_zero]
    exact contDiff_const
  | add u v _ _ hu hv =>
    simp only [map_add]
    exact hu.add hv
  | smul c u _ hu =>
    simp only [map_smul]
    exact (contDiff_const (c := c)).smul hu

theorem contDiff_mapContinuousLinearMap_apply (k : ℕ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : (E →L[ℝ] F) × (⋀[ℝ]^k E) =>
      mapContinuousLinearMap k p.1 p.2) :=
  ((contDiff_mapContinuousLinearMap k n).comp contDiff_fst).clm_apply contDiff_snd

def mapContinuousLinearEquiv (k : ℕ) (φ : E ≃L[ℝ] F) : (⋀[ℝ]^k E) ≃L[ℝ] ⋀[ℝ]^k F :=
  ContinuousLinearEquiv.equivOfInverse (mapContinuousLinearMap k φ.toContinuousLinearMap)
    (mapContinuousLinearMap k φ.symm.toContinuousLinearMap)
    (by
      intro u
      change map k φ.symm.toLinearEquiv.toLinearMap (map k φ.toLinearEquiv.toLinearMap u) = u
      rw [← LinearMap.comp_apply, ← map_comp]
      have h : φ.symm.toLinearEquiv.toLinearMap.comp φ.toLinearEquiv.toLinearMap = LinearMap.id := by
        ext v
        exact φ.symm_apply_apply v
      rw [h, map_id]
      rfl)
    (by
      intro u
      change map k φ.toLinearEquiv.toLinearMap (map k φ.symm.toLinearEquiv.toLinearMap u) = u
      rw [← LinearMap.comp_apply, ← map_comp]
      have h : φ.toLinearEquiv.toLinearMap.comp φ.symm.toLinearEquiv.toLinearMap = LinearMap.id := by
        ext v
        exact φ.apply_symm_apply v
      rw [h, map_id]
      rfl)

@[simp]
theorem mapContinuousLinearEquiv_apply (k : ℕ) (φ : E ≃L[ℝ] F) (u : ⋀[ℝ]^k E) :
    mapContinuousLinearEquiv k φ u = map k φ.toLinearEquiv.toLinearMap u := rfl

@[simp]
theorem mapContinuousLinearEquiv_symm_apply (k : ℕ) (φ : E ≃L[ℝ] F) (u : ⋀[ℝ]^k F) :
    (mapContinuousLinearEquiv k φ).symm u = map k φ.symm.toLinearEquiv.toLinearMap u := rfl

@[simp]
theorem mapContinuousLinearEquiv_toContinuousLinearMap (k : ℕ) (φ : E ≃L[ℝ] F) :
    (mapContinuousLinearEquiv k φ).toContinuousLinearMap =
      mapContinuousLinearMap k φ.toContinuousLinearMap := rfl

@[simp]
theorem mapContinuousLinearEquiv_symm (k : ℕ) (φ : E ≃L[ℝ] F) :
    (mapContinuousLinearEquiv k φ).symm = mapContinuousLinearEquiv k φ.symm := rfl

def mapLinearIsometryEquiv (k : ℕ) (φ : E ≃ₗᵢ[ℝ] F) : (⋀[ℝ]^k E) ≃ₗᵢ[ℝ] ⋀[ℝ]^k F where
  toLinearEquiv := (mapContinuousLinearEquiv k φ.toContinuousLinearEquiv).toLinearEquiv
  norm_map' := (LinearMap.norm_map_iff_inner_map_map
    (map k φ.toLinearIsometry.toLinearMap)).mpr (inner_map_linearIsometry k φ.toLinearIsometry)

@[simp]
theorem mapLinearIsometryEquiv_toContinuousLinearEquiv (k : ℕ) (φ : E ≃ₗᵢ[ℝ] F) :
    (mapLinearIsometryEquiv k φ).toContinuousLinearEquiv =
      mapContinuousLinearEquiv k φ.toContinuousLinearEquiv := rfl

@[simp]
theorem mapLinearIsometryEquiv_apply (k : ℕ) (φ : E ≃ₗᵢ[ℝ] F) (u : ⋀[ℝ]^k E) :
    mapLinearIsometryEquiv k φ u = map k φ.toLinearIsometry.toLinearMap u := rfl

end exteriorPower
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ExteriorPowerSmooth.lean ======
