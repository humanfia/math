import Submission.SingularExcision.Subcomplexes

/-!
# The standard simplex and geometric cone construction

The quotient-of-a-cylinder model of a simplex and the induced cone operation on singular chains.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u v w

/-! ## Standard simplices, barycenters, and convex estimates -/

/-! ## The simplex as a quotient of a cylinder -/

/-- The quotient map from a cylinder on a standard simplex to the next standard simplex. -/
def qMap (n : ℕ) (t : unitInterval) (x : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex ℝ (Fin (n + 2)) := by
  refine ⟨Fin.cases (t : ℝ) (fun i ↦ (1 - (t : ℝ)) * x i), ?_⟩
  constructor
  · intro k
    refine Fin.cases t.property.1 (fun i ↦ mul_nonneg (sub_nonneg.mpr t.property.2)
      (stdSimplex.zero_le x i)) k
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, stdSimplex.sum_eq_one]
    ring

@[simp]
lemma qMap_zero_coord (n : ℕ) (t : unitInterval) (x : stdSimplex ℝ (Fin (n + 1))) :
    qMap n t x 0 = t := rfl

@[simp]
lemma qMap_succ_coord (n : ℕ) (t : unitInterval) (x : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) : qMap n t x i.succ = (1 - (t : ℝ)) * x i := rfl

lemma stdSimplex.map_succ_zero {n : ℕ} (x : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map Fin.succ x (0 : Fin (n + 2)) = 0 := by
  change FunOnFinite.linearMap ℝ ℝ Fin.succ x 0 = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp

lemma stdSimplex.map_succ_succ {n : ℕ} (x : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) : stdSimplex.map Fin.succ x i.succ = x i := by
  change FunOnFinite.linearMap ℝ ℝ Fin.succ x i.succ = x i
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_single i <;> simp

lemma qMap_coe (n : ℕ) (t : unitInterval) (x : stdSimplex ℝ (Fin (n + 1))) :
    (qMap n t x : Fin (n + 2) → ℝ) =
      (t : ℝ) • Pi.single 0 1 +
        (1 - (t : ℝ)) • (stdSimplex.map Fin.succ x : Fin (n + 2) → ℝ) := by
  funext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · have hz := stdSimplex.map_succ_zero x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [hz]
    simp
  · have hs := stdSimplex.map_succ_succ x i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [hs]
    simp

lemma qMap_zero (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    qMap n 0 x = stdSimplex.map Fin.succ x := by
  apply Subtype.ext
  change (qMap n 0 x : Fin (n + 2) → ℝ) =
    (stdSimplex.map Fin.succ x : Fin (n + 2) → ℝ)
  calc
    _ = ((0 : ℝ) • Pi.single 0 1 +
        (1 - (0 : ℝ)) • (stdSimplex.map Fin.succ x : Fin (n + 2) → ℝ)) :=
      qMap_coe n 0 x
    _ = _ := by simp

lemma qMap_one_zero (x : stdSimplex ℝ (Fin 1)) :
    qMap 0 1 x = stdSimplex.map (Fin.last 1).succAbove x := by
  apply Subtype.ext
  funext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · change 1 = FunOnFinite.linearMap ℝ ℝ (Fin.last 1).succAbove x 0
    rw [FunOnFinite.linearMap_apply_apply]
    symm
    calc
      ∑ a with (Fin.last 1).succAbove a = 0, x a = x 0 := by
        apply Finset.sum_eq_single 0 <;> simp [Fin.succAbove]
      _ = 1 := by simp
  · have hq := congrFun (qMap_coe 0 1 x) i.succ
    refine hq.trans ?_
    rw [show ((1 : unitInterval) : ℝ) = 1 by rfl]
    calc
      ((1 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ) + (1 - (1 : ℝ)) •
          (stdSimplex.map Fin.succ x : Fin 2 → ℝ)) i.succ = 0 := by simp
      _ = stdSimplex.map (Fin.last 1).succAbove x i.succ := by
        symm
        change FunOnFinite.linearMap ℝ ℝ (Fin.last 1).succAbove x i.succ = 0
        rw [FunOnFinite.linearMap_apply_apply]
        simp [Fin.succAbove, Fin.ext_iff]

lemma qMap_coface {n : ℕ} (j : Fin (n + 2)) (t : unitInterval)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    qMap (n + 1) t (stdSimplex.map j.succAbove x) =
      stdSimplex.map j.succ.succAbove (qMap n t x) := by
  apply Subtype.ext
  have hfun : (j.succ.succAbove ∘ Fin.succ : Fin (n + 1) → Fin (n + 3)) =
      Fin.succ ∘ j.succAbove := by
    funext k
    simp only [Function.comp_apply]
    simp [Fin.succAbove]
    split <;> rfl
  change (qMap (n + 1) t (stdSimplex.map j.succAbove x) : Fin (n + 3) → ℝ) =
    FunOnFinite.linearMap ℝ ℝ j.succ.succAbove (qMap n t x : Fin (n + 2) → ℝ)
  rw [qMap_coe, qMap_coe]
  change (t : ℝ) • Pi.single 0 1 +
      (1 - (t : ℝ)) •
        FunOnFinite.linearMap ℝ ℝ Fin.succ
          (FunOnFinite.linearMap ℝ ℝ j.succAbove x) =
    FunOnFinite.linearMap ℝ ℝ j.succ.succAbove
      ((t : ℝ) • Pi.single 0 1 +
        (1 - (t : ℝ)) • FunOnFinite.linearMap ℝ ℝ Fin.succ x)
  rw [map_add, map_smul, map_smul, FunOnFinite.linearMap_piSingle]
  have hz : j.succ.succAbove (0 : Fin (n + 2)) = 0 := by
    simp [Fin.succAbove]
  rw [hz]
  congr 1
  · rw [← LinearMap.comp_apply, ← FunOnFinite.linearMap_comp,
      ← LinearMap.comp_apply, ← FunOnFinite.linearMap_comp, hfun]

lemma qMap_continuous (n : ℕ) : Continuous fun p : unitInterval × stdSimplex ℝ (Fin (n + 1)) ↦
    qMap n p.1 p.2 := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · exact continuous_subtype_val.comp continuous_fst
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- The quotient map from the cylinder on `Δ[n]` to `Δ[n+1]`. -/
def qContinuousMap (n : ℕ) :
    C(unitInterval × stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨fun p ↦ qMap n p.1 p.2, qMap_continuous n⟩

/-- A section of the cylinder quotient away from the top vertex. -/
def qSection (n : ℕ) :
    C({ σ : stdSimplex ℝ (Fin (n + 2)) // σ 0 ≠ 1 },
      unitInterval × stdSimplex ℝ (Fin (n + 1))) where
  toFun σ :=
    let t := (σ.1 0 : ℝ)
    let ht : 0 < 1 - t := by
      have hle := stdSimplex.le_one σ.1 0
      exact sub_pos.mpr (lt_of_le_of_ne hle σ.2)
    (⟨t, stdSimplex.zero_le σ.1 0, stdSimplex.le_one σ.1 0⟩,
      ⟨fun i ↦ σ.1 (Fin.succ i) / (1 - t),
        ⟨fun i ↦ div_nonneg (stdSimplex.zero_le σ.1 (Fin.succ i)) (le_of_lt ht), by
          rw [← Finset.sum_div]
          have hsum := stdSimplex.sum_eq_one σ.1
          rw [Fin.sum_univ_succ] at hsum
          have hs : ∑ i : Fin (n + 1), σ.1 (Fin.succ i) = 1 - t := by
            dsimp [t]
            linarith
          rw [hs, div_self (ne_of_gt ht)]⟩⟩)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (continuous_apply (0 : Fin (n + 2))).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      apply Continuous.div
      · exact (continuous_apply i.succ).comp
          (continuous_subtype_val.comp continuous_subtype_val)
      · exact continuous_const.sub <| (continuous_apply (0 : Fin (n + 2))).comp
          (continuous_subtype_val.comp continuous_subtype_val)
      · intro σ hzero
        exact σ.2 (sub_eq_zero.mp hzero).symm

lemma qMap_qSection (n : ℕ) (σ : stdSimplex ℝ (Fin (n + 2))) (h : σ 0 ≠ 1) :
    qMap n (qSection n ⟨σ, h⟩).1 (qSection n ⟨σ, h⟩).2 = σ := by
  apply Subtype.ext
  funext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rfl
  · change (1 - σ 0) * (σ (Fin.succ i) / (1 - σ 0)) = σ (Fin.succ i)
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h.symm)]

lemma qContinuousMap_surjective (n : ℕ) : Function.Surjective (qContinuousMap n) := by
  intro σ
  by_cases h : σ 0 = 1
  · let x : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.barycenter
    refine ⟨((1 : unitInterval), x), ?_⟩
    apply Subtype.ext
    funext k
    refine Fin.cases h.symm (fun i ↦ ?_) k
    change (1 - (1 : ℝ)) * x i = σ (Fin.succ i)
    rw [sub_self, zero_mul]
    symm
    have hsum := stdSimplex.sum_eq_one σ
    rw [Fin.sum_univ_succ, h] at hsum
    have hs : ∑ j : Fin (n + 1), σ (Fin.succ j) = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ stdSimplex.zero_le σ (Fin.succ j))).mp hs i (Finset.mem_univ i)
  · exact ⟨qSection n ⟨σ, h⟩, qMap_qSection n σ h⟩

lemma qContinuousMap_isQuotientMap (n : ℕ) : Topology.IsQuotientMap (qContinuousMap n) := by
  letI : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))
  exact (qMap_continuous n).isClosedMap.isQuotientMap
    (qMap_continuous n) (qContinuousMap_surjective n)

lemma qMap_fiber {n : ℕ} {p q : unitInterval × stdSimplex ℝ (Fin (n + 1))}
    (h : qMap n p.1 p.2 = qMap n q.1 q.2) :
    (p.1 = 1 ∧ q.1 = 1) ∨ p = q := by
  have ht : p.1 = q.1 := by
    apply Subtype.ext
    exact congrArg (fun z : stdSimplex ℝ (Fin (n + 2)) ↦ z 0) h
  by_cases hp : p.1 = 1
  · exact Or.inl ⟨hp, ht ▸ hp⟩
  · right
    apply Prod.ext ht
    apply Subtype.ext
    funext i
    have hi := congrArg (fun z : stdSimplex ℝ (Fin (n + 2)) ↦ z (Fin.succ i)) h
    simp only [qMap_succ_coord] at hi
    rw [ht] at hi
    have hq1 : (1 : ℝ) ≠ (q.1 : ℝ) := by
      intro h1
      exact hp (ht.trans (Subtype.ext h1).symm)
    exact mul_left_cancel₀ (sub_ne_zero.mpr hq1) hi

section GeometricCone

variable {X : Type u} [TopologicalSpace X] (x₀ : X)
variable (H : TopCat.Homotopy (𝟙 (TopCat.of X))
  (TopCat.ofHom (ContinuousMap.const X x₀)))

/-- The map on the cylinder whose quotient lift is the cone on `σ`. -/
def coneCylinder {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    C(unitInterval × stdSimplex ℝ (Fin (n + 1)), X) :=
  H.toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap σ)

lemma coneCylinder_factorsThrough {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    Function.FactorsThrough (coneCylinder x₀ H σ) (qContinuousMap n) := by
  intro p q hpq
  rcases qMap_fiber hpq with hpq | rfl
  · rcases hpq with ⟨hp, hq⟩
    change H (p.1, σ p.2) = H (q.1, σ q.2)
    rw [hp, hq]
    exact (H.map_one_left (σ p.2)).trans (H.map_one_left (σ q.2)).symm
  · rfl

/-- The singular simplex obtained by descending a compatible map from the simplex cylinder. -/
def coneConstructionLiftSimplex {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    C(stdSimplex ℝ (Fin (n + 2)), X) :=
  (qContinuousMap_isQuotientMap n).lift
    (coneCylinder x₀ H σ) (coneCylinder_factorsThrough x₀ H σ)

lemma coneConstructionLiftSimplex_spec {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (coneConstructionLiftSimplex x₀ H σ).comp (qContinuousMap n) =
      coneCylinder x₀ H σ :=
  (qContinuousMap_isQuotientMap n).lift_comp _ _

lemma coneConstructionLiftSimplex_naturality
    {Y : Type u} [TopologicalSpace Y] (y₀ : Y)
    (H' : TopCat.Homotopy (𝟙 (TopCat.of Y))
      (TopCat.ofHom (ContinuousMap.const Y y₀)))
    (f : C(X, Y))
    (hf : ∀ t : unitInterval, ∀ x : X, f (H (t, x)) = H' (t, f x))
    {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    f.comp (coneConstructionLiftSimplex x₀ H σ) =
      coneConstructionLiftSimplex y₀ H' (f.comp σ) := by
  apply ContinuousMap.ext
  intro z
  rcases qContinuousMap_surjective n z with ⟨p, rfl⟩
  have hX := congrArg (fun g ↦ f (g p))
    (coneConstructionLiftSimplex_spec x₀ H σ)
  have hY := congrArg (fun g ↦ g p)
    (coneConstructionLiftSimplex_spec y₀ H' (f.comp σ))
  exact hX.trans ((hf p.1 (σ p.2)).trans hY.symm)

lemma coneConstructionLiftSimplex_base {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (coneConstructionLiftSimplex x₀ H σ).comp
        ⟨stdSimplex.map Fin.succ, stdSimplex.continuous_map Fin.succ⟩ = σ := by
  apply ContinuousMap.ext
  intro z
  have hspec := congrArg (fun f ↦ f ((0 : unitInterval), z))
    (coneConstructionLiftSimplex_spec x₀ H σ)
  change coneConstructionLiftSimplex x₀ H σ (qMap n 0 z) = H (0, σ z) at hspec
  rw [qMap_zero] at hspec
  exact hspec.trans (H.map_zero_left (σ z))

lemma coneConstructionLiftSimplex_face {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) (j : Fin (n + 2)) :
    (coneConstructionLiftSimplex x₀ H σ).comp
        ⟨stdSimplex.map j.succ.succAbove, stdSimplex.continuous_map j.succ.succAbove⟩ =
      coneConstructionLiftSimplex x₀ H
        (σ.comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map j.succAbove⟩) := by
  apply ContinuousMap.ext
  intro z
  rcases qContinuousMap_surjective n z with ⟨p, rfl⟩
  have hspec₁ := congrArg (fun f ↦ f (p.1, stdSimplex.map j.succAbove p.2))
    (coneConstructionLiftSimplex_spec x₀ H σ)
  have hspec₂ := congrArg (fun f ↦ f p)
    (coneConstructionLiftSimplex_spec x₀ H
      (σ.comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map j.succAbove⟩))
  change coneConstructionLiftSimplex x₀ H σ
      (qMap (n + 1) p.1 (stdSimplex.map j.succAbove p.2)) =
    H (p.1, σ (stdSimplex.map j.succAbove p.2)) at hspec₁
  change coneConstructionLiftSimplex x₀ H
      (σ.comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map j.succAbove⟩)
      (qMap n p.1 p.2) = H (p.1, σ (stdSimplex.map j.succAbove p.2)) at hspec₂
  rw [qMap_coface] at hspec₁
  exact hspec₁.trans hspec₂.symm

/-- The singular simplex represented by the geometric cone on `σ`. -/
def coneConstructionSimplex {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)) :
    (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌) :=
  (Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n + 1⦌)).symm
    (coneConstructionLiftSimplex x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)) σ))

lemma coneConstructionSimplex_δ_zero {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ (0 : Fin (n + 2))
        (coneConstructionSimplex x₀ H σ) = σ := by
  apply (Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [Submission.legacyObjEquiv_δ_apply]
  have hbase := congrArg (fun f ↦ f z) <|
    coneConstructionLiftSimplex_base x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)) σ)
  change coneConstructionLiftSimplex x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)) σ)
      (stdSimplex.map Fin.succ z) =
    (Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)) σ z at hbase
  exact hbase

lemma coneConstructionSimplex_δ_one_zero
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋0⦌)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ (1 : Fin 2)
        (coneConstructionSimplex x₀ H σ) = singularZeroSimplexOfPt x₀ := by
  apply (Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋0⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [Submission.legacyObjEquiv_δ_apply]
  have hspec := congrArg (fun f ↦ f ((1 : unitInterval), z)) <|
    coneConstructionLiftSimplex_spec x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋0⦌)) σ)
  change coneConstructionLiftSimplex x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋0⦌)) σ)
      (qMap 0 1 z) = H (1, _) at hspec
  rw [qMap_one_zero] at hspec
  exact hspec.trans (H.map_one_left _)

lemma coneConstructionSimplex_δ_succ {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌))
    (j : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ j.succ (coneConstructionSimplex x₀ H σ) =
      coneConstructionSimplex x₀ H ((TopCat.toSSet.obj (TopCat.of X)).δ j σ) := by
  apply (Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n + 1⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [Submission.legacyObjEquiv_δ_apply]
  have hface := congrArg (fun f ↦ f z) <|
    coneConstructionLiftSimplex_face x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n + 1⦌)) σ) j
  change coneConstructionLiftSimplex x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n + 1⦌)) σ)
      (stdSimplex.map j.succ.succAbove z) =
    coneConstructionLiftSimplex x₀ H
      (((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n + 1⦌)) σ).comp
        ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map j.succAbove⟩) z at hface
  change coneConstructionLiftSimplex x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n + 1⦌)) σ)
      (stdSimplex.map j.succ.succAbove z) =
    coneConstructionLiftSimplex x₀ H
      ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)
        ) ((TopCat.toSSet.obj (TopCat.of X)).δ j σ)) z
  have hδ :
      (Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌))
          ((TopCat.toSSet.obj (TopCat.of X)).δ j σ) =
        ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n + 1⦌)) σ).comp
          ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map j.succAbove⟩ := by
    apply ContinuousMap.ext
    intro w
    rw [Submission.legacyObjEquiv_δ_apply]
    rfl
  rw [hδ]
  exact hface

/-- The degree-raising linear map on singular chains induced by the geometric cone construction. -/
def coneConstructionHom (R : Type u) [Ring R] (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌) →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌) →₀ R) :=
  Finsupp.lmapDomain R R (coneConstructionSimplex x₀ H)

/-- The augmentation map on singular zero-chains. -/
def εHom (R : Type u) [Ring R] :
    ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋0⦌) →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋0⦌) →₀ R) :=
  Finsupp.lmapDomain R R (fun _ ↦ singularZeroSimplexOfPt x₀)

@[simp]
lemma coneConstructionHom_simplex (R : Type u) [Ring R] {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)) :
    coneConstructionHom x₀ H R n (simplexToChain σ R) =
      simplexToChain (coneConstructionSimplex x₀ H σ) R := by
  change Finsupp.mapDomain (coneConstructionSimplex x₀ H) (Finsupp.single σ 1) =
    Finsupp.single (coneConstructionSimplex x₀ H σ) 1
  exact Finsupp.mapDomain_single

lemma coneConstructionHom_single (R : Type u) [Ring R] {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)) (r : R) :
    coneConstructionHom x₀ H R n (Finsupp.single σ r) =
      Finsupp.single (coneConstructionSimplex x₀ H σ) r := by
  change Finsupp.mapDomain (coneConstructionSimplex x₀ H) (Finsupp.single σ r) = _
  exact Finsupp.mapDomain_single

lemma coneConstructionHom_naturality
    {Y : Type u} [TopologicalSpace Y] (y₀ : Y)
    (H' : TopCat.Homotopy (𝟙 (TopCat.of Y))
      (TopCat.ofHom (ContinuousMap.const Y y₀)))
    (f : C(X, Y))
    (hf : ∀ t : unitInterval, ∀ x : X, f (H (t, x)) = H' (t, f x))
    (R : Type u) [Ring R] (n : ℕ) :
    ModuleCat.ofHom (coneConstructionHom x₀ H R n) ≫
        ((singularChainComplex R).map (TopCat.ofHom f)).f (n + 1) =
      ((singularChainComplex R).map (TopCat.ofHom f)).f n ≫
        ModuleCat.ofHom (coneConstructionHom y₀ H' R n) := by
  apply ModuleCat.hom_ext
  apply (singularChainComplexBasis R (TopCat.of X) n).ext
  intro σ
  rw [singularChainComplexBasis_apply]
  change
    (((singularChainComplex R).map (TopCat.ofHom f)).f (n + 1)).hom
        (coneConstructionHom x₀ H R n (simplexToChain σ R)) =
      coneConstructionHom y₀ H' R n
        ((((singularChainComplex R).map (TopCat.ofHom f)).f n).hom
          (simplexToChain σ R))
  rw [coneConstructionHom_simplex, singularChainComplex_map,
    singularChainComplex_map, coneConstructionHom_simplex]
  congr 1
  apply (Submission.legacyObjEquiv (TopCat.of Y) (Opposite.op ⦋n + 1⦌)).injective
  exact coneConstructionLiftSimplex_naturality x₀ H y₀ H' f hf
    ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)) σ)

/-- The alternating singular boundary written on the canonical `Finsupp` model. -/
def singularBoundaryRaw (R : Type u) [Ring R] (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌) →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌) →₀ R) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    Finsupp.lmapDomain R R ((TopCat.toSSet.obj (TopCat.of X)).δ i)

lemma singularBoundaryRaw_single (R : Type u) [Ring R] (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌)) (r : R) :
    singularBoundaryRaw R n (Finsupp.single σ r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) r := by
  ext a
  simp [singularBoundaryRaw, Finsupp.lmapDomain_apply]

lemma freeComplexOnSSet_boundary_eq_raw (R : Type u) [Ring R] (n : ℕ)
    (c : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌) →₀ R) :
    (((freeComplexOnSSet R).obj (TopCat.toSSet.obj (TopCat.of X))).d (n + 1) n).hom c =
      singularBoundaryRaw R n c := by
  let d :
      ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌) →₀ R) →ₗ[R]
        ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌) →₀ R) :=
    (((freeComplexOnSSet R).obj (TopCat.toSSet.obj (TopCat.of X))).d (n + 1) n).hom
  change d c = singularBoundaryRaw R n c
  induction c using Finsupp.induction_linear with
  | zero => exact d.map_zero.trans (singularBoundaryRaw R n).map_zero.symm
  | add c₁ c₂ h₁ h₂ =>
      rw [d.map_add, (singularBoundaryRaw R n).map_add, h₁, h₂]
  | single σ r =>
      have hs : Finsupp.single σ r = r • Finsupp.single σ (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs]
      rw [d.map_smul, (singularBoundaryRaw R n).map_smul]
      congr 1
      change (((freeComplexOnSSet R).obj (TopCat.toSSet.obj (TopCat.of X))).d
          (n + 1) n).hom (simplexToChain σ R) =
        singularBoundaryRaw R n (Finsupp.single σ 1)
      rw [freeComplexOnSSet_differential_desc, singularBoundaryRaw_single]
      simp only [simplexToChain_eq_single]
      apply Finset.sum_congr rfl
      intro i _
      rfl

lemma coneConstructionHom_boundary_zero_raw (R : Type u) [Ring R]
    (c : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋0⦌) →₀ R) :
    singularBoundaryRaw R 0 (coneConstructionHom x₀ H R 0 c) =
      c - εHom x₀ R c := by
  have heq : (singularBoundaryRaw R 0).comp (coneConstructionHom x₀ H R 0) =
      LinearMap.id - εHom x₀ R := by
    apply Finsupp.lhom_ext
    intro σ r
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [coneConstructionHom_single, singularBoundaryRaw_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul,
      coneConstructionSimplex_δ_zero, coneConstructionSimplex_δ_one_zero, εHom]
    ext a
    simp [sub_eq_add_neg]
  exact congrArg (fun f ↦ f c) heq

lemma coneConstructionHom_boundary_raw (R : Type u) [Ring R] {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌) →₀ R) :
    singularBoundaryRaw R (n + 1)
        (coneConstructionHom x₀ H R (n + 1) c) =
      c - coneConstructionHom x₀ H R n (singularBoundaryRaw R n c) := by
  have heq : (singularBoundaryRaw R (n + 1)).comp
        (coneConstructionHom x₀ H R (n + 1)) =
      LinearMap.id - (coneConstructionHom x₀ H R n).comp
        (singularBoundaryRaw R n) := by
    apply Finsupp.lhom_ext
    intro σ r
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [coneConstructionHom_single, singularBoundaryRaw_single,
      singularBoundaryRaw_single]
    rw [map_sum]
    simp_rw [map_zsmul, coneConstructionHom_single]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, coneConstructionSimplex_δ_zero,
      Fin.val_succ, pow_succ]
    simp_rw [coneConstructionSimplex_δ_succ]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show ((-1 : ℤ) ^ (j : ℕ) * -1) = -((-1 : ℤ) ^ (j : ℕ)) by ring,
      neg_zsmul]
  exact congrArg (fun f ↦ f c) heq

lemma coneConstructionHom_boundary_zero (R : Type u) [Ring R]
    (c : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋0⦌) →₀ R) :
    (((freeComplexOnSSet R).obj (TopCat.toSSet.obj (TopCat.of X))).d 1 0).hom
        (coneConstructionHom x₀ H R 0 c) = c - εHom x₀ R c := by
  calc
    _ = singularBoundaryRaw R 0 (coneConstructionHom x₀ H R 0 c) :=
      freeComplexOnSSet_boundary_eq_raw R 0 _
    _ = _ := coneConstructionHom_boundary_zero_raw x₀ H R c

lemma coneConstructionHom_boundary (R : Type u) [Ring R] {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n + 1⦌) →₀ R) :
    (((freeComplexOnSSet R).obj (TopCat.toSSet.obj (TopCat.of X))).d
        (n + 2) (n + 1)).hom (coneConstructionHom x₀ H R (n + 1) c) =
      c - coneConstructionHom x₀ H R n
        ((((freeComplexOnSSet R).obj (TopCat.toSSet.obj (TopCat.of X))).d
          (n + 1) n).hom c) := by
  have h₁ :
      (((freeComplexOnSSet R).obj (TopCat.toSSet.obj (TopCat.of X))).d
          (n + 2) (n + 1)).hom (coneConstructionHom x₀ H R (n + 1) c) =
        singularBoundaryRaw R (n + 1)
          (coneConstructionHom x₀ H R (n + 1) c) :=
    freeComplexOnSSet_boundary_eq_raw R (n + 1) _
  have h₂ :
      singularBoundaryRaw R (n + 1)
          (coneConstructionHom x₀ H R (n + 1) c) =
        c - coneConstructionHom x₀ H R n (singularBoundaryRaw R n c) :=
    coneConstructionHom_boundary_raw x₀ H R c
  have h₃ :
      c - coneConstructionHom x₀ H R n (singularBoundaryRaw R n c) =
        c - coneConstructionHom x₀ H R n
          ((((freeComplexOnSSet R).obj (TopCat.toSSet.obj (TopCat.of X))).d
            (n + 1) n).hom c) :=
    congrArg (fun d :
        (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌) →₀ R ↦
      c - coneConstructionHom x₀ H R n d)
      (freeComplexOnSSet_boundary_eq_raw R n c).symm
  exact h₁.trans (h₂.trans h₃)

end GeometricCone

end

end Submission.SingularExcision
