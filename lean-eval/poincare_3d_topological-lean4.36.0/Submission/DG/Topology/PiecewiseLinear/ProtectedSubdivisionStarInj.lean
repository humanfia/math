-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/AdmissibleVertexMapVocabulary.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlaneBoxGraphPerturbation.lean, DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockPerturbation.lean, DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionTools.lean, DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionClauses.lean, DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionStarInj.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SingularCell
import Submission.DG.Topology.PiecewiseLinear.Derived
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.SheetBlockAssembly
import Submission.DG.Topology.PiecewiseLinear.CollarSectorPolyhedron
import Submission.DG.Topology.PiecewiseLinear.Manifold
import Submission.DG.Topology.PiecewiseLinear.OpenStar
import Submission.DG.Topology.PiecewiseLinear.StarComplex
import Submission.DG.Topology.PiecewiseLinear.SingularGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.GluedCellGlobalInvariants
import Submission.DG.Topology.PiecewiseLinear.GenericDoublePointSheets
import Submission.DG.Topology.PiecewiseLinear.MapApproximation
import Submission.DG.Topology.PiecewiseLinear.StdSimplexCone
import Submission.DG.Topology.PiecewiseLinear.Mesh

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AdmissibleVertexMapVocabulary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

def AdmissibleVertexMap (D : SingularTwoCell M)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : Prop :=
  (Bv : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices ∧
    (∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space) ∧
    (∀ v ∈ R.vertices, dist (φ v) (ec (D v)) < τ) ∧
    (∀ v ∈ R.vertices, v ∈ Ac.space → φ v = ec (D v)) ∧
    (∀ v ∈ R.vertices, v ∈ Bv → ℓ (φ v) = 0) ∧
    ∀ v ∈ R.vertices, v ∉ Bv → 0 < ℓ (φ v)

theorem AdmissibleVertexMap.mono {D : SingularTwoCell M}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {τ τ' : ℝ}
    (h : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ) (hle : τ ≤ τ') :
    AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ' :=
  ⟨h.1, h.2.1, fun v hv => lt_of_lt_of_le (h.2.2.1 v hv) hle, h.2.2.2⟩

open Classical in
theorem exists_admissibleVertexMap_of_adaptedChart (D : SingularTwoCell M) {BdM C V : Set M}
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hVec : V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hRsfin : R.faces.Finite) (hsub : IsSubdivision R Rc)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain) {τ : ℝ} (hτ : 0 < τ) :
    ∃ Bv : Finset (EuclideanSpace ℝ (Fin 2)),
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv (fun v => ec (D v)) τ := by
  classical
  have hvfin : R.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn hRsfin
  have hvR : ∀ v ∈ R.vertices, v ∈ Rc.space := by
    intro v hv
    rw [← hsub.space_eq]
    exact Geometry.SimplicialComplex.vertices_subset_space hv
  have hsrc : ∀ v ∈ R.vertices, D v ∈ ec.source := fun v hv => hVec (hRV (hvR v hv))
  have hmemBv : ∀ v, v ∈ hvfin.toFinset.filter (fun w => w ∈ Lc.space) ↔
      v ∈ R.vertices ∧ v ∈ Lc.space := by
    intro v
    simp [Finset.mem_filter, hvfin.mem_toFinset]
  refine ⟨hvfin.toFinset.filter fun w => w ∈ Lc.space, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ((hmemBv v).1 (Finset.mem_coe.mp hv)).1
  · exact fun v hv => ⟨fun h => ((hmemBv v).1 h).2, fun h => (hmemBv v).2 ⟨hv, h⟩⟩
  · intro v _
    simpa using hτ
  · exact fun _ _ _ => rfl
  · intro v hv hvB
    have hvL : v ∈ Lc.space := ((hmemBv v).1 hvB).2
    rw [hLspace] at hvL
    have hmem : v ∈ D.domain ∩ ⇑D ⁻¹' BdM := by
      rw [hproper]
      exact hvL.2
    exact (hBdchart (D v) (hsrc v hv)).1 hmem.2
  · intro v hv hvB
    have hvRc : v ∈ Rc.space := hvR v hv
    have hvL : v ∉ Lc.space := fun h => hvB ((hmemBv v).2 ⟨hv, h⟩)
    have hne : ℓ (ec (D v)) ≠ 0 := by
      intro h
      have hBd : D v ∈ BdM := (hBdchart (D v) (hsrc v hv)).2 h
      have hfr : v ∈ frontier D.domain := by
        rw [← hproper]
        exact ⟨hRdom hvRc, hBd⟩
      exact hvL (by rw [hLspace]; exact ⟨hvRc, hfr⟩)
    exact lt_of_le_of_ne ((hCchart (D v) (hsrc v hv)).1 (hmapC (hRdom hvRc))) (Ne.symm hne)

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AdmissibleVertexMapVocabulary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlaneBoxGraphPerturbation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def planeBoxClamp (s tl : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (max (-s) (min s w.1), max tl (min s w.2))

theorem planeBoxClamp_mem {s tl : ℝ} (hs : 0 ≤ s) (htl : tl ≤ s) (w : ℝ × ℝ) :
    planeBoxClamp s tl w ∈ Icc (-s) s ×ˢ Icc tl s :=
  ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le htl (min_le_left _ _)⟩⟩

theorem planeBoxClamp_eq_self {s tl : ℝ} {w : ℝ × ℝ} (hw : w ∈ Icc (-s) s ×ˢ Icc tl s) :
    planeBoxClamp s tl w = w := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  simp only [planeBoxClamp, min_eq_right h2, max_eq_right h1, min_eq_right h4, max_eq_right h3]

theorem abs_max_min_sub_le (c d x y : ℝ) :
    |max c (min d x) - max c (min d y)| ≤ |x - y| := by
  have h := ((LipschitzWith.id.const_min d).const_max c).dist_le_mul x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id] using h

theorem lipschitzWith_planeBoxClamp (s tl : ℝ) : LipschitzWith 1 (planeBoxClamp s tl) := by
  have h1 := ((LipschitzWith.id.const_min s).const_max (-s)).comp
    (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
  have h2 := ((LipschitzWith.id.const_min s).const_max tl).comp
    (LipschitzWith.prod_snd (α := ℝ) (β := ℝ))
  have h := h1.prodMk h2
  simp only [mul_one, max_self] at h
  exact h

theorem isPiecewiseAffineOn_planeBoxClamp (s tl : ℝ) :
    IsPiecewiseAffineOn (planeBoxClamp s tl) univ := by
  have hfst : IsPiecewiseAffineOn (fun w : ℝ × ℝ => w.1) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ ℝ ℝ).toAffineMap isOpen_univ
  have hsnd : IsPiecewiseAffineOn (fun w : ℝ × ℝ => w.2) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ ℝ ℝ).toAffineMap isOpen_univ
  have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : ℝ × ℝ => c) univ := fun c =>
    isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (ℝ × ℝ) c) isOpen_univ
  exact ((hc (-s)).max ((hc s).min hfst)).prod_mk ((hc tl).max ((hc s).min hsnd))

theorem exists_graph_of_planeBoxClamp_perturbation {s tl La : ℝ} {Lt μ : NNReal}
    (hs : 0 ≤ s) (htl : tl ≤ s) (hLa : 0 ≤ La) {a eU : ℝ × ℝ → ℝ} {eP : ℝ × ℝ → ℝ × ℝ}
    (ha : IsPiecewiseAffineOn a univ)
    (haLip : ∀ v v' t : ℝ, |a (v, t) - a (v', t)| ≤ La * |v - v'|)
    (haT : LipschitzOnWith Lt a (Icc (-s) s ×ˢ Icc tl s))
    (heU : IsPiecewiseAffineOn eU (Icc (-s) s ×ˢ Icc tl s))
    (heP : IsPiecewiseAffineOn eP (Icc (-s) s ×ˢ Icc tl s))
    (heULip : LipschitzOnWith μ eU (Icc (-s) s ×ˢ Icc tl s))
    (hePLip : LipschitzOnWith μ eP (Icc (-s) s ×ˢ Icc tl s)) (hμ : (μ : ℝ) ≤ 1 / 2) :
    ∃ a' : ℝ × ℝ → ℝ,
      IsPLHomeomorphOn (fun w => w + eP (planeBoxClamp s tl w)) univ univ ∧
        IsPiecewiseAffineOn a' univ ∧
        (∀ w ∈ Icc (-s) s ×ˢ Icc tl s, a' (w + eP w) = a w + eU w) ∧
        ∀ v v' t : ℝ, |a' (v, t) - a' (v', t)| ≤ (La + 2 * (La + Lt + 1) * μ) * |v - v'| := by
  set B : Set (ℝ × ℝ) := Icc (-s) s ×ˢ Icc tl s
  have hclB : ∀ w, planeBoxClamp s tl w ∈ B := planeBoxClamp_mem hs htl
  have hclid : ∀ w ∈ B, planeBoxClamp s tl w = w := fun w hw => planeBoxClamp_eq_self hw
  have hclPL := isPiecewiseAffineOn_planeBoxClamp s tl
  have hclset : univ ∩ planeBoxClamp s tl ⁻¹' B = univ := by
    ext w
    simp only [mem_inter_iff, mem_univ, mem_preimage, true_and, iff_true]
    exact hclB w
  set h : ℝ × ℝ → ℝ × ℝ := fun w => eP (planeBoxClamp s tl w) with hh
  have hhLip : LipschitzWith μ h := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    have h1 := hePLip.dist_le_mul _ (hclB w) _ (hclB w')
    have h2 := (lipschitzWith_planeBoxClamp s tl).dist_le_mul w w'
    simp only [NNReal.coe_one, one_mul] at h2
    calc dist (h w) (h w') ≤ μ * dist (planeBoxClamp s tl w) (planeBoxClamp s tl w') := h1
      _ ≤ μ * dist w w' := mul_le_mul_of_nonneg_left h2 μ.2
  have hhPL : IsPiecewiseAffineOn h univ := by
    have hc := heP.comp hclPL
    rw [hclset] at hc
    exact hc
  have hμ1 : μ < 1 := by
    have : (μ : ℝ) < 1 := by linarith
    exact_mod_cast this
  have hψ : IsPLHomeomorphOn (fun w => w + h w) univ univ :=
    isPLHomeomorphOn_id_add_of_lipschitz hhPL hhLip hμ1
  set ψi := Function.invFunOn (fun w => w + h w) univ
  have hψψi : ∀ z, ψi z + h (ψi z) = z := fun z => hψ.bijOn.invOn_invFunOn.2 (mem_univ z)
  have hψiψ : ∀ w, ψi (w + h w) = w := fun w => hψ.bijOn.invOn_invFunOn.1 (mem_univ w)
  have haPL : IsPiecewiseAffineOn (fun w => a (planeBoxClamp s tl w)) univ := by
    have hc := ha.comp hclPL
    rw [preimage_univ, inter_univ] at hc
    exact hc
  have heUPL : IsPiecewiseAffineOn (fun w => eU (planeBoxClamp s tl w)) univ := by
    have hc := heU.comp hclPL
    rw [hclset] at hc
    exact hc
  have hsumPL := haPL.add heUPL
  have ha'PL := hsumPL.comp hψ.isPiecewiseAffineOn_invFunOn
  rw [preimage_univ, inter_univ] at ha'PL
  refine ⟨fun z => a (planeBoxClamp s tl (ψi z)) + eU (planeBoxClamp s tl (ψi z)), hψ, ha'PL,
    ?_, ?_⟩
  · intro w hw
    have hhw : h w = eP w := by simp only [hh, hclid w hw]
    have hw' : ψi (w + eP w) = w := by rw [← hhw]; exact hψiψ w
    simp only [hw', hclid w hw]
  · intro v v' t
    set w₁ := ψi (v, t)
    set w₂ := ψi (v', t)
    have h1 : w₁ + h w₁ = (v, t) := hψψi (v, t)
    have h2 : w₂ + h w₂ = (v', t) := hψψi (v', t)
    have hdiff : w₁ - w₂ = ((v - v', 0) : ℝ × ℝ) - (h w₁ - h w₂) := by
      have e : w₁ - w₂ = (w₁ + h w₁) - (w₂ + h w₂) - (h w₁ - h w₂) := by abel
      rw [e, h1, h2]
      congr 1
      ext <;> simp
    have hhd : ‖h w₁ - h w₂‖ ≤ μ * ‖w₁ - w₂‖ := by
      simpa only [dist_eq_norm] using hhLip.dist_le_mul w₁ w₂
    have hnorm0 : ‖((v - v', 0) : ℝ × ℝ)‖ = |v - v'| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    set D := ‖w₁ - w₂‖
    have hD0 : 0 ≤ D := norm_nonneg _
    have hμ0 : (0 : ℝ) ≤ μ := μ.2
    have hD : D ≤ 2 * |v - v'| := by
      have htri := norm_sub_le ((v - v', 0) : ℝ × ℝ) (h w₁ - h w₂)
      rw [← hdiff, hnorm0] at htri
      nlinarith
    have hh1 : |(h w₁ - h w₂).1| ≤ μ * D := (norm_fst_le _).trans hhd
    have hh2 : |(h w₁ - h w₂).2| ≤ μ * D := (norm_snd_le _).trans hhd
    have hw1 : |w₁.1 - w₂.1| ≤ |v - v'| + μ * D := by
      have e : w₁.1 - w₂.1 = (v - v') - (h w₁ - h w₂).1 := by
        have := congrArg Prod.fst hdiff
        simpa using this
      rw [e]
      exact (abs_sub _ _).trans (add_le_add le_rfl hh1)
    have hw2 : |w₁.2 - w₂.2| ≤ μ * D := by
      have e : w₁.2 - w₂.2 = -(h w₁ - h w₂).2 := by
        have := congrArg Prod.snd hdiff
        simpa using this
      rw [e, abs_neg]
      exact hh2
    set c₁ := planeBoxClamp s tl w₁
    set c₂ := planeBoxClamp s tl w₂
    have hcc1 : |c₁.1 - c₂.1| ≤ |w₁.1 - w₂.1| := abs_max_min_sub_le (-s) s w₁.1 w₂.1
    have hcc2 : |c₁.2 - c₂.2| ≤ |w₁.2 - w₂.2| := abs_max_min_sub_le tl s w₁.2 w₂.2
    have hc₁B : c₁ ∈ B := hclB w₁
    have hc₂B : c₂ ∈ B := hclB w₂
    have hmixB : ((c₂.1, c₁.2) : ℝ × ℝ) ∈ B := ⟨hc₂B.1, hc₁B.2⟩
    have hdcc : dist c₁ c₂ ≤ D := by
      have := (lipschitzWith_planeBoxClamp s tl).dist_le_mul w₁ w₂
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using this
    have hA1 : |a (c₁.1, c₁.2) - a (c₂.1, c₁.2)| ≤ La * |c₁.1 - c₂.1| := haLip _ _ _
    have hA2 : |a (c₂.1, c₁.2) - a c₂| ≤ Lt * |c₁.2 - c₂.2| := by
      have hd : dist ((c₂.1, c₁.2) : ℝ × ℝ) c₂ = |c₁.2 - c₂.2| := by
        simp only [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_eq_right (abs_nonneg _)
      have := haT.dist_le_mul _ hmixB _ hc₂B
      rwa [Real.dist_eq, hd] at this
    have hE : |eU c₁ - eU c₂| ≤ μ * D := by
      have := heULip.dist_le_mul _ hc₁B _ hc₂B
      rw [Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_left hdcc hμ0)
    have hsplit : a c₁ + eU c₁ - (a c₂ + eU c₂) =
        (a (c₁.1, c₁.2) - a (c₂.1, c₁.2)) + (a (c₂.1, c₁.2) - a c₂) + (eU c₁ - eU c₂) := by
      simp only [Prod.mk.eta]
      ring
    have hLt0 : (0 : ℝ) ≤ Lt := Lt.2
    change |a c₁ + eU c₁ - (a c₂ + eU c₂)| ≤ _
    rw [hsplit]
    calc |(a (c₁.1, c₁.2) - a (c₂.1, c₁.2)) + (a (c₂.1, c₁.2) - a c₂) + (eU c₁ - eU c₂)|
        ≤ |a (c₁.1, c₁.2) - a (c₂.1, c₁.2)| + |a (c₂.1, c₁.2) - a c₂| + |eU c₁ - eU c₂| :=
          abs_add_three _ _ _
      _ ≤ La * (|v - v'| + μ * D) + Lt * (μ * D) + μ * D :=
          add_le_add (add_le_add (hA1.trans (mul_le_mul_of_nonneg_left (hcc1.trans hw1) hLa))
            (hA2.trans (mul_le_mul_of_nonneg_left (hcc2.trans hw2) hLt0))) hE
      _ = La * |v - v'| + (La + Lt + 1) * μ * D := by ring
      _ ≤ La * |v - v'| + (La + Lt + 1) * μ * (2 * |v - v'|) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hD
            (mul_nonneg (by linarith : (0 : ℝ) ≤ La + Lt + 1) hμ0))
      _ = (La + 2 * (La + Lt + 1) * μ) * |v - v'| := by ring

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlaneBoxGraphPerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockPerturbation.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem IsPiecewiseAffineOn.exists_lipschitzOnWith_of_isPolyhedron {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {P : Set E} (hf : IsPiecewiseAffineOn f P)
    (hP : IsPolyhedron P) : ∃ k : NNReal, LipschitzOnWith k f P := by
  obtain ⟨g, k, -, hk, hgf, -, -⟩ := hf.exists_lipschitz_extension hP isOpen_univ (subset_univ P)
  refine ⟨k, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [← hgf hx, ← hgf hy]
  exact hk.dist_le_mul x y

theorem AffineEquiv.apply_add_eq_add_linear (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ)
    (z v : EuclideanSpace ℝ (Fin 3)) : A (z + v) = A z + A.linear v := by
  have h := A.map_vadd z v
  rw [vadd_eq_add, vadd_eq_add] at h
  rw [add_comm z v, h, add_comm]

section Ambient

variable {M : Type u} [TopologicalSpace M]

theorem blockSheetProjA_perturbation {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S SA : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r' tlo' s tl : ℝ}
    {a' c : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hpl : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA))
    (hB₀ : Icc (-s) s ×ˢ Icc tl s ⊆ blockSheetProjA ec A f '' SA)
    (hψ : IsPLHomeomorphOn ψ univ univ)
    (hc : IsPiecewiseAffineOn c (Icc (-s) s ×ˢ Icc tl s))
    (ha' : ∀ q ∈ Icc (-s) s ×ˢ Icc tl s, a' (ψ q) = c q)
    (hnew : ∀ x ∈ SA, blockSheetProjA ec A f x ∈ Icc (-s) s ×ˢ Icc tl s →
      g x ∈ ec.source ∧
        A (ec (g x)) = (c (blockSheetProjA ec A f x), ψ (blockSheetProjA ec A f x)))
    (hbox : ∀ x ∈ SA, g x ∈ chartBlock ec A r' tlo' →
      |(blockSheetProjA ec A f x).1| < s ∧ (blockSheetProjA ec A f x).2 < s ∧
        (tl < (blockSheetProjA ec A f x).2 ∨ tlo' = 0))
    (hr' : 0 < r') (htlo' : tlo' = -r' ∨ tlo' = 0)
    (hlow : tlo' = 0 → tl = 0 ∧ (∀ x ∈ SA, 0 ≤ (blockSheetProjA ec A f x).2) ∧
      (∀ q : ℝ × ℝ, q.2 < 0 → (ψ q).2 < 0) ∧ ∀ x ∈ SA, 0 ≤ (A (ec (g x))).2.2)
    (hSnhds : ∀ x ∈ SA, g x ∈ innerChartBlock ec A r' tlo' → SA ∈ 𝓝[S] x) :
    (∀ x ∈ SA ∩ g ⁻¹' chartBlock ec A r' tlo', (A (ec (g x))).1 =
        a' ((A (ec (g x))).2.1, (A (ec (g x))).2.2)) ∧
      IsPLHomeomorphOn (blockSheetProjA ec A g) (SA ∩ g ⁻¹' chartBlock ec A r' tlo')
        (blockSheetProjA ec A g '' (SA ∩ g ⁻¹' chartBlock ec A r' tlo')) ∧
      ∀ x ∈ SA ∩ g ⁻¹' chartBlock ec A r' tlo', g x ∈ innerChartBlock ec A r' tlo' →
        SA ∩ g ⁻¹' chartBlock ec A r' tlo' ∈ 𝓝[S] x ∧
          blockSheetProjA ec A g '' (SA ∩ g ⁻¹' chartBlock ec A r' tlo') ∈
            𝓝[blockHalfPlane tlo'] (blockSheetProjA ec A g x) := by
  set B₀ : Set (ℝ × ℝ) := Icc (-s) s ×ˢ Icc tl s
  set N := chartBlock ec A r' tlo'
  set pA := blockSheetProjA ec A f
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (c q, ψ q)
  have hK1 : ∀ q : ℝ × ℝ, |q.1| < s → q.2 < s → (tl < q.2 ∨ tlo' = 0) →
      (tlo' = 0 → 0 ≤ q.2) → q ∈ B₀ := by
    intro q h1 h2 h3 h4
    refine ⟨⟨by linarith [neg_abs_le q.1], by linarith [le_abs_self q.1]⟩, ?_, h2.le⟩
    rcases h3 with h3 | h3
    · exact h3.le
    · rw [(hlow h3).1]
      exact h4 h3
  have hmemN : ∀ x ∈ SA, g x ∈ N ↔ pA x ∈ B₀ ∧ F (pA x) ∈ blockBox r' tlo' := by
    intro x hx
    constructor
    · intro hxN
      obtain ⟨hb1, hb2, hb3⟩ := hbox x hx hxN
      have hq : pA x ∈ B₀ := hK1 _ hb1 hb2 hb3 fun h0 => (hlow h0).2.1 x hx
      refine ⟨hq, ?_⟩
      have h := hxN.2
      rw [mem_preimage, mem_preimage, (hnew x hx hq).2] at h
      exact h
    · rintro ⟨hq, hF⟩
      refine ⟨(hnew x hx hq).1, ?_⟩
      rw [mem_preimage, mem_preimage, (hnew x hx hq).2]
      exact hF
  have hproj' : ∀ x ∈ SA, pA x ∈ B₀ → blockSheetProjA ec A g x = ψ (pA x) := by
    intro x hx hq
    simp only [blockSheetProjA, (hnew x hx hq).2, Prod.mk.eta]
  set P : Set (ℝ × ℝ) := B₀ ∩ F ⁻¹' blockBox r' tlo'
  have hSA' : SA ∩ g ⁻¹' N = SA ∩ pA ⁻¹' P := by
    ext x
    exact ⟨fun hx => ⟨hx.1, (hmemN x hx.1).1 hx.2⟩, fun hx => ⟨hx.1, (hmemN x hx.1).2 hx.2⟩⟩
  have hB₀poly : IsPolyhedron B₀ := (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  have hψB : IsPiecewiseAffineOn ψ B₀ :=
    hψ.isPiecewiseAffineOn.mono_of_isPolyhedron hB₀poly (subset_univ _)
  have hFpl : IsPiecewiseAffineOn F B₀ := hc.prod_mk hψB
  have hPpoly : IsPolyhedron P :=
    hFpl.isPolyhedron_inter_preimage_of_isPolyhedron hB₀poly
      (isHPolytope_blockBox r' tlo').isPolyhedron
  have himage : blockSheetProjA ec A g '' (SA ∩ g ⁻¹' N) = ψ '' (pA '' (SA ∩ g ⁻¹' N)) := by
    rw [image_image]
    exact image_congr fun x hx => hproj' x hx.1 ((hmemN x hx.1).1 hx.2).1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hq := ((hmemN x hx.1).1 hx.2).1
    rw [(hnew x hx.1 hq).2]
    change c (pA x) = a' ((ψ (pA x)).1, (ψ (pA x)).2)
    rw [Prod.mk.eta]
    exact (ha' _ hq).symm
  · have h2 := (hpl.inter_preimage_of_isPolyhedron hPpoly).comp_of_univ hψ
    rw [← hSA'] at h2
    rw [himage]
    exact h2.congr fun x hx => hproj' x hx.1 ((hmemN x hx.1).1 hx.2).1
  · intro x hx hxin
    have hq : pA x ∈ B₀ := ((hmemN x hx.1).1 hx.2).1
    obtain ⟨hb1, hb2, hb3⟩ := hbox x hx.1 hx.2
    have hin : F (pA x) ∈ blockBox (r' / 2) (tlo' / 2) := by
      have h := hxin.2
      rw [mem_preimage, mem_preimage, (hnew x hx.1 hq).2] at h
      exact h
    have hin1 : |(F (pA x)).1| ≤ r' / 2 := hin.1
    have hin2 : |(F (pA x)).2.1| ≤ r' / 2 := hin.2.1
    have hin3 : tlo' / 2 ≤ (F (pA x)).2.2 := hin.2.2.1
    have hin4 : (F (pA x)).2.2 ≤ r' / 2 := hin.2.2.2
    let W : Set (ℝ × ℝ × ℝ) :=
      {w | |w.1| < r' ∧ |w.2.1| < r' ∧ w.2.2 < r' ∧ tlo' / 2 - r' / 2 < w.2.2}
    have hWo : IsOpen W :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
          ((isOpen_lt continuous_snd.snd continuous_const).inter
            (isOpen_lt continuous_const continuous_snd.snd)))
    have hFW : F (pA x) ∈ W := ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hK2 : ∀ q : ℝ × ℝ, F q ∈ W → (tlo' = 0 → 0 ≤ (F q).2.2) → F q ∈ blockBox r' tlo' := by
      intro q hqW hq0
      obtain ⟨h1, h2, h3, h4⟩ := hqW
      refine ⟨h1.le, h2.le, ?_, h3.le⟩
      rcases htlo' with ht | ht
      · rw [ht] at h4 ⊢
        linarith
      · rw [ht]
        exact hq0 ht
    have hFc : ContinuousWithinAt F B₀ (pA x) := hFpl.continuousOn _ hq
    obtain ⟨V₁, hV₁o, hpV₁, hV₁sub⟩ :=
      mem_nhdsWithin.mp (hFc.preimage_mem_nhdsWithin (hWo.mem_nhds hFW))
    let G₀ : Set (ℝ × ℝ) := {q | |q.1| < s ∧ q.2 < s ∧ (tl < q.2 ∨ tlo' = 0)}
    have hG₀o : IsOpen G₀ := by
      have e : G₀ = {q : ℝ × ℝ | |q.1| < s} ∩ ({q : ℝ × ℝ | q.2 < s} ∩
          ({q : ℝ × ℝ | tl < q.2} ∪ {_q : ℝ × ℝ | tlo' = 0})) := by
        ext q
        simp only [G₀, mem_ofPred_eq, mem_inter_iff, mem_union]
      rw [e]
      exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).union isOpen_const))
    have hpG₀ : pA x ∈ G₀ := ⟨hb1, hb2, hb3⟩
    have hgood : ∀ q ∈ G₀ ∩ V₁, (tlo' = 0 → 0 ≤ q.2) → (tlo' = 0 → 0 ≤ (ψ q).2) →
        q ∈ P := by
      intro q hq hq0 hψ0
      have hqB : q ∈ B₀ := hK1 q hq.1.1 hq.1.2.1 hq.1.2.2 hq0
      exact ⟨hqB, hK2 q (hV₁sub ⟨hq.2, hqB⟩) hψ0⟩
    refine ⟨?_, ?_⟩
    · have hpc : ContinuousWithinAt pA SA x := hpl.isPiecewiseAffineOn.continuousOn x hx.1
      have h1 : pA ⁻¹' (G₀ ∩ V₁) ∈ 𝓝[SA] x :=
        hpc.preimage_mem_nhdsWithin ((hG₀o.inter hV₁o).mem_nhds ⟨hpG₀, hpV₁⟩)
      have hSn := hSnhds x hx.1 hxin
      have h2 : pA ⁻¹' (G₀ ∩ V₁) ∈ 𝓝[S] x := nhdsWithin_le_of_mem hSn h1
      filter_upwards [hSn, h2] with x' hx'SA hx'O
      refine ⟨hx'SA, (hmemN x' hx'SA).2 ?_⟩
      have hq0 : tlo' = 0 → 0 ≤ (pA x').2 := fun h0 => (hlow h0).2.1 x' hx'SA
      have hqB : pA x' ∈ B₀ := hK1 _ hx'O.1.1 hx'O.1.2.1 hx'O.1.2.2 hq0
      have hψ0 : tlo' = 0 → 0 ≤ (ψ (pA x')).2 := by
        intro h0
        have h := (hlow h0).2.2.2 x' hx'SA
        rw [(hnew x' hx'SA hqB).2] at h
        exact h
      exact hgood _ hx'O hq0 hψ0
    · rw [himage, hproj' x hx.1 hq]
      have hV : ψ '' (G₀ ∩ V₁) ∈ 𝓝 (ψ (pA x)) :=
        hψ.image_mem_nhds_of_univ ((hG₀o.inter hV₁o).mem_nhds ⟨hpG₀, hpV₁⟩)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (blockHalfPlane tlo') hV) ?_
      rintro z ⟨hzH, q, hqV, rfl⟩
      have hψ0 : tlo' = 0 → 0 ≤ (ψ q).2 := hzH
      have hq0 : tlo' = 0 → 0 ≤ q.2 := by
        intro h0
        by_contra hneg
        exact absurd (hψ0 h0) (not_le.mpr ((hlow h0).2.2.1 q (not_le.mp hneg)))
      have hqP := hgood q hqV hq0 hψ0
      obtain ⟨x', hx', hx'q⟩ := hB₀ hqP.1
      refine ⟨pA x', ⟨x', ⟨hx', (hmemN x' hx').2 ?_⟩, rfl⟩, by rw [hx'q]⟩
      rw [hx'q]
      exact hqP

theorem exists_perturbed_blockSheetA {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S SA : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r' tlo' s tl La : ℝ}
    {a : ℝ × ℝ → ℝ} {Lσ Lt Lℓ lam : NNReal}
    {δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hs : 0 < s) (htl : tl ≤ 0) (hLa : 0 ≤ La)
    (hgraph : ∀ x ∈ SA, (A (ec (f x))).1 = a (blockSheetProjA ec A f x))
    (hpl : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA))
    (ha : IsPiecewiseAffineOn a univ)
    (haLip : ∀ v v' t : ℝ, |a (v, t) - a (v', t)| ≤ La * |v - v'|)
    (hB₀ : Icc (-s) s ×ˢ Icc tl s ⊆ blockSheetProjA ec A f '' SA)
    (hσ : LipschitzOnWith Lσ (Function.invFunOn (blockSheetProjA ec A f) SA)
      (Icc (-s) s ×ˢ Icc tl s))
    (haT : LipschitzOnWith Lt a (Icc (-s) s ×ˢ Icc tl s))
    (hAL : LipschitzWith Lℓ A.linear)
    (hδ : IsPiecewiseAffineOn δ univ) (hδL : LipschitzWith lam δ)
    (hμ : ((Lℓ * (lam * Lσ) : NNReal) : ℝ) ≤ 1 / 2)
    (hG : ∀ x ∈ SA, g x ∈ ec.source ∧ ec (g x) = ec (f x) + δ x)
    (hbox : ∀ x ∈ SA, g x ∈ chartBlock ec A r' tlo' →
      |(blockSheetProjA ec A f x).1| < s ∧ (blockSheetProjA ec A f x).2 < s ∧
        (tl < (blockSheetProjA ec A f x).2 ∨ tlo' = 0))
    (hr' : 0 < r') (htlo' : tlo' = -r' ∨ tlo' = 0)
    (hlow : tlo' = 0 → tl = 0 ∧ (∀ x ∈ SA, 0 ≤ (blockSheetProjA ec A f x).2) ∧
      (∀ x ∈ SA, (A (ec (f x))).2.2 = 0 → (A.linear (δ x)).2.2 = 0) ∧
      ∀ x ∈ SA, 0 ≤ (A (ec (g x))).2.2)
    (hSnhds : ∀ x ∈ SA, g x ∈ innerChartBlock ec A r' tlo' → SA ∈ 𝓝[S] x) :
    ∃ a' : ℝ × ℝ → ℝ, IsPiecewiseAffineOn a' univ ∧
      (∀ v v' t : ℝ, |a' (v, t) - a' (v', t)| ≤
        (La + 2 * (La + Lt + 1) * ((Lℓ * (lam * Lσ) : NNReal) : ℝ)) * |v - v'|) ∧
      (∀ x ∈ SA ∩ g ⁻¹' chartBlock ec A r' tlo', (A (ec (g x))).1 =
        a' ((A (ec (g x))).2.1, (A (ec (g x))).2.2)) ∧
      IsPLHomeomorphOn (blockSheetProjA ec A g) (SA ∩ g ⁻¹' chartBlock ec A r' tlo')
        (blockSheetProjA ec A g '' (SA ∩ g ⁻¹' chartBlock ec A r' tlo')) ∧
      ∀ x ∈ SA ∩ g ⁻¹' chartBlock ec A r' tlo', g x ∈ innerChartBlock ec A r' tlo' →
        SA ∩ g ⁻¹' chartBlock ec A r' tlo' ∈ 𝓝[S] x ∧
          blockSheetProjA ec A g '' (SA ∩ g ⁻¹' chartBlock ec A r' tlo') ∈
            𝓝[blockHalfPlane tlo'] (blockSheetProjA ec A g x) := by
  set B₀ : Set (ℝ × ℝ) := Icc (-s) s ×ˢ Icc tl s
  set pA := blockSheetProjA ec A f
  set σ := Function.invFunOn pA SA
  have hB₀poly : IsPolyhedron B₀ := (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  have hσPL : IsPiecewiseAffineOn σ B₀ :=
    hpl.isPiecewiseAffineOn_invFunOn.mono_of_isPolyhedron hB₀poly hB₀
  have hσmem : ∀ q ∈ B₀, σ q ∈ SA ∧ pA (σ q) = q := fun q hq =>
    ⟨hpl.bijOn.surjOn.mapsTo_invFunOn (hB₀ hq), hpl.bijOn.invOn_invFunOn.2 (hB₀ hq)⟩
  have hσpA : ∀ x ∈ SA, σ (pA x) = x := fun x hx => hpl.bijOn.invOn_invFunOn.1 hx
  set e : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => A.linear (δ (σ q)) with he
  have hePL : IsPiecewiseAffineOn e B₀ := by
    have h1 := hδ.comp hσPL
    rw [preimage_univ, inter_univ] at h1
    exact h1.affine_comp A.linear.toAffineMap
  have heLip : LipschitzOnWith (Lℓ * (lam * Lσ)) e B₀ :=
    hAL.comp_lipschitzOnWith (hδL.comp_lipschitzOnWith hσ)
  have heUPL : IsPiecewiseAffineOn (fun q => (e q).1) B₀ :=
    hePL.affine_comp (LinearMap.fst ℝ ℝ (ℝ × ℝ)).toAffineMap
  have hePPL : IsPiecewiseAffineOn (fun q => (e q).2) B₀ :=
    hePL.affine_comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)).toAffineMap
  have heULip : LipschitzOnWith (Lℓ * (lam * Lσ)) (fun q => (e q).1) B₀ := by
    have h := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ × ℝ)).comp_lipschitzOnWith heLip
    rw [one_mul] at h
    exact h
  have hePLip : LipschitzOnWith (Lℓ * (lam * Lσ)) (fun q => (e q).2) B₀ := by
    have h := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ)).comp_lipschitzOnWith heLip
    rw [one_mul] at h
    exact h
  obtain ⟨a', hψ, ha'PL, ha'eq, ha'Lip⟩ := exists_graph_of_planeBoxClamp_perturbation hs.le
    (by linarith) hLa ha haLip haT heUPL hePPL heULip hePLip hμ
  set ψ : ℝ × ℝ → ℝ × ℝ := fun w => w + (e (planeBoxClamp s tl w)).2 with hψdef
  set c : ℝ × ℝ → ℝ := fun q => a q + (e q).1
  have hψB : ∀ q ∈ B₀, ψ q = q + (e q).2 := by
    intro q hq
    simp only [hψdef, planeBoxClamp_eq_self hq]
  have hnew : ∀ x ∈ SA, pA x ∈ B₀ → g x ∈ ec.source ∧ A (ec (g x)) = (c (pA x), ψ (pA x)) := by
    intro x hx hq
    obtain ⟨hgs, hgeq⟩ := hG x hx
    refine ⟨hgs, ?_⟩
    have h1 : A (ec (g x)) = A (ec (f x)) + A.linear (δ x) := by
      rw [hgeq, AffineEquiv.apply_add_eq_add_linear]
    have h2 : A (ec (f x)) = (a (pA x), pA x) := Prod.ext (hgraph x hx) rfl
    have h3 : A.linear (δ x) = e (pA x) := by
      simp only [he, hσpA x hx]
    rw [h1, h2, h3, hψB _ hq]
    rfl
  have hc : IsPiecewiseAffineOn c B₀ :=
    (ha.mono_of_isPolyhedron hB₀poly (subset_univ _)).add heUPL
  have ha' : ∀ q ∈ B₀, a' (ψ q) = c q := by
    intro q hq
    rw [hψB q hq]
    exact ha'eq q hq
  have hlow' : tlo' = 0 → tl = 0 ∧ (∀ x ∈ SA, 0 ≤ (pA x).2) ∧
      (∀ q : ℝ × ℝ, q.2 < 0 → (ψ q).2 < 0) ∧ ∀ x ∈ SA, 0 ≤ (A (ec (g x))).2.2 := by
    intro h0
    obtain ⟨htl0, hpos, hfr, hg0⟩ := hlow h0
    refine ⟨htl0, hpos, fun q hq => ?_, hg0⟩
    have hclB : planeBoxClamp s tl q ∈ B₀ := planeBoxClamp_mem hs.le (by linarith) q
    have hcl2 : (planeBoxClamp s tl q).2 = 0 := by
      change max tl (min s q.2) = 0
      rw [htl0]
      exact max_eq_left ((min_le_right _ _).trans hq.le)
    obtain ⟨hσS, hσq⟩ := hσmem _ hclB
    have hf0 : (A (ec (f (σ (planeBoxClamp s tl q))))).2.2 = 0 := by
      have h := congrArg Prod.snd hσq
      change (A (ec (f (σ (planeBoxClamp s tl q))))).2.2 = (planeBoxClamp s tl q).2 at h
      rw [h, hcl2]
    have he0 : (e (planeBoxClamp s tl q)).2.2 = 0 := hfr _ hσS hf0
    change q.2 + (e (planeBoxClamp s tl q)).2.2 < 0
    rw [he0, add_zero]
    exact hq
  obtain ⟨hC1, hC2, hC3⟩ := blockSheetProjA_perturbation hpl hB₀ hψ hc ha' hnew hbox hr'
    htlo' hlow' hSnhds
  exact ⟨a', ha'PL, ha'Lip, hC1, hC2, hC3⟩

theorem mem_blockBox_add_of_norm_sub_le {w w' : ℝ × ℝ × ℝ} {ρ t d : ℝ}
    (hw : w ∈ blockBox ρ t) (hd : ‖w - w'‖ ≤ d) : w' ∈ blockBox (ρ + d) (t - d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have d1 : |w.1 - w'.1| ≤ d := (norm_fst_le (w - w')).trans hd
  have d2 : |w.2.1 - w'.2.1| ≤ d :=
    ((norm_fst_le (w - w').2).trans (norm_snd_le (w - w'))).trans hd
  have d3 : |w.2.2 - w'.2.2| ≤ d :=
    ((norm_snd_le (w - w').2).trans (norm_snd_le (w - w'))).trans hd
  have e1 := abs_sub_abs_le_abs_sub w'.1 w.1
  have e2 := abs_sub_abs_le_abs_sub w'.2.1 w.2.1
  rw [abs_sub_comm] at e1 e2
  obtain ⟨e3, e4⟩ := abs_le.mp d3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem blockBox_mono {ρ ρ' t t' : ℝ} (hρ : ρ ≤ ρ') (ht : t' ≤ t) :
    blockBox ρ t ⊆ blockBox ρ' t' := by
  rintro w ⟨h1, h2, h3, h4⟩
  exact ⟨h1.trans hρ, h2.trans hρ, ht.trans h3, h4.trans hρ⟩

theorem perturbed_margin_le {La Lb η cA cB μ₀ μA μB : ℝ} (hLa : 0 ≤ La) (hLb : 0 ≤ Lb)
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (hμA0 : 0 ≤ μA) (hμB0 : 0 ≤ μB) (hμA : μA ≤ μ₀)
    (hμB : μB ≤ μ₀) (hμ₀1 : μ₀ ≤ 1 / 2)
    (hμ₀2 : μ₀ * (4 * (cA * Lb + cB * La + cA * cB) + 4) ≤ η) (hmar : La * Lb ≤ 1 - η) :
    (La + 2 * cA * μA) * (Lb + 2 * cB * μB) ≤ 1 - η / 2 := by
  have hμ₀0 : 0 ≤ μ₀ := hμA0.trans hμA
  have e1 : La + 2 * cA * μA ≤ La + 2 * cA * μ₀ := by
    have := mul_le_mul_of_nonneg_left hμA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcA)
    linarith
  have e2 : Lb + 2 * cB * μB ≤ Lb + 2 * cB * μ₀ := by
    have := mul_le_mul_of_nonneg_left hμB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcB)
    linarith
  have hprod : (La + 2 * cA * μA) * (Lb + 2 * cB * μB) ≤
      (La + 2 * cA * μ₀) * (Lb + 2 * cB * μ₀) :=
    mul_le_mul e1 e2 (add_nonneg hLb (mul_nonneg (mul_nonneg (by norm_num) hcB) hμB0))
      (add_nonneg hLa (mul_nonneg (mul_nonneg (by norm_num) hcA) hμ₀0))
  have hsq : 4 * cA * cB * μ₀ ^ 2 ≤ 2 * cA * cB * μ₀ := by
    have h1 : 0 ≤ cA * cB * μ₀ := mul_nonneg (mul_nonneg hcA hcB) hμ₀0
    nlinarith
  nlinarith [hprod, hsq, hμ₀2, hmar, hμ₀0]

theorem IsStableCrossingBlock.exists_pos_squares_subset_sheetProj
    {f : EuclideanSpace ℝ (Fin 2) → M} {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η) {y₀ : M}
    (hy₀ : y₀ ∈ doublePointSet f S) (hy₀s : y₀ ∈ ec.source) (hA0 : A (ec y₀) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
      Icc (-s) s ×ˢ Icc (tlo * (s / r)) s ⊆ blockSheetProjA ec A f '' SA ∧
        Icc (-s) s ×ˢ Icc (tlo * (s / r)) s ⊆ blockSheetProjB ec A f '' SB := by
  obtain ⟨hr, -, -, -, -, -, -, hside, -, -, -, -, -, -, hnA, hnB, -, -, -, -⟩ := id h
  have htlo : tlo = -r ∨ tlo = 0 := hside.imp (fun h => h.1) (fun h => h.1)
  have htle : tlo ≤ 0 := by rcases htlo with ht | ht <;> linarith
  have htge : -r ≤ tlo := by rcases htlo with ht | ht <;> linarith
  have h0box : ∀ ρ : ℝ, 0 ≤ ρ → ∀ t : ℝ, t ≤ 0 → (0 : ℝ × ℝ × ℝ) ∈ blockBox ρ t := by
    intro ρ hρ t ht
    change |(0 : ℝ)| ≤ ρ ∧ |(0 : ℝ)| ≤ ρ ∧ t ≤ 0 ∧ (0 : ℝ) ≤ ρ
    rw [abs_zero]
    exact ⟨hρ, hρ, ht, hρ⟩
  have hy₀B : y₀ ∈ chartBlock ec A r tlo := by
    refine ⟨hy₀s, ?_⟩
    rw [mem_preimage, mem_preimage, hA0]
    exact h0box r hr.le tlo htle
  have hy₀in : y₀ ∈ innerChartBlock ec A r tlo := by
    refine ⟨hy₀s, ?_⟩
    rw [mem_preimage, mem_preimage, hA0]
    exact h0box (r / 2) (by linarith) (tlo / 2) (by linarith)
  obtain ⟨⟨xA, hxA, hfxA⟩, ⟨xB, hxB, hfxB⟩⟩ :=
    sheets_nonempty_of_isStableCrossingBlock h hy₀ hy₀B
  have hfxA' : f xA = y₀ := hfxA
  have hfxB' : f xB = y₀ := hfxB
  have hpA0 : blockSheetProjA ec A f xA = 0 := by
    change ((A (ec (f xA))).2.1, (A (ec (f xA))).2.2) = 0
    rw [hfxA', hA0]
    rfl
  have hpB0 : blockSheetProjB ec A f xB = 0 := by
    change ((A (ec (f xB))).1, (A (ec (f xB))).2.2) = 0
    rw [hfxB', hA0]
    rfl
  have himA := (hnA xA hxA (by rw [hfxA']; exact hy₀in)).2
  have himB := (hnB xB hxB (by rw [hfxB']; exact hy₀in)).2
  rw [hpA0] at himA
  rw [hpB0] at himB
  obtain ⟨εA, hεA, hballA⟩ := Metric.mem_nhdsWithin_iff.mp himA
  obtain ⟨εB, hεB, hballB⟩ := Metric.mem_nhdsWithin_iff.mp himB
  refine ⟨min εA εB, lt_min hεA hεB, fun s hs hsε => ?_⟩
  have hsA : s < εA := hsε.trans_le (min_le_left _ _)
  have hsB : s < εB := hsε.trans_le (min_le_right _ _)
  have hsr0 : 0 ≤ s / r := (div_pos hs hr).le
  have htls : -s ≤ tlo * (s / r) := by
    have h1 : -r * (s / r) = -s := by rw [neg_mul, mul_div_cancel₀ s hr.ne']
    have h2 : -r * (s / r) ≤ tlo * (s / r) := mul_le_mul_of_nonneg_right htge hsr0
    linarith
  have hmem : ∀ q ∈ Icc (-s) s ×ˢ Icc (tlo * (s / r)) s,
      ‖q‖ ≤ s ∧ q ∈ blockHalfPlane tlo := by
    intro q hq
    refine ⟨?_, fun h0 => ?_⟩
    · rw [Prod.norm_def]
      exact max_le (abs_le.mpr ⟨hq.1.1, hq.1.2⟩) (abs_le.mpr ⟨by linarith [hq.2.1], hq.2.2⟩)
    · have h1 := hq.2.1
      rw [h0, zero_mul] at h1
      exact h1
  refine ⟨fun q hq => hballA ⟨?_, (hmem q hq).2⟩, fun q hq => hballB ⟨?_, (hmem q hq).2⟩⟩
  · rw [mem_ball, dist_zero_right]
    linarith [(hmem q hq).1]
  · rw [mem_ball, dist_zero_right]
    linarith [(hmem q hq).1]

theorem exists_perturbed_blockSheet_of_block {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S SA : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {A A₁ : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ}
    {r tlo s r' tlo' La : ℝ} {a : ℝ × ℝ → ℝ} {Lσ Lt Lℓ lam : NNReal}
    {δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r / 2) (hr' : r' = s / 4)
    (htlo : tlo = -r ∨ tlo = 0) (htlo' : tlo' = tlo * (r' / r))
    (hA₁box : ∀ ρ t, chartBlock ec A₁ ρ t = chartBlock ec A ρ t)
    (hA₁t : ∀ z, (A₁ z).2.2 = (A z).2.2)
    (hA₁mem : ∀ z ρ t, A₁ z ∈ blockBox ρ t ↔ A z ∈ blockBox ρ t)
    (hLa : 0 ≤ La) (hgraph : ∀ x ∈ SA, (A₁ (ec (f x))).1 = a (blockSheetProjA ec A₁ f x))
    (hpl : IsPLHomeomorphOn (blockSheetProjA ec A₁ f) SA (blockSheetProjA ec A₁ f '' SA))
    (ha : IsPiecewiseAffineOn a univ)
    (haLip : ∀ v v' t : ℝ, |a (v, t) - a (v', t)| ≤ La * |v - v'|)
    (hsq : Icc (-s) s ×ˢ Icc (tlo * (s / r)) s ⊆ blockSheetProjA ec A₁ f '' SA)
    (hσ : LipschitzOnWith Lσ (Function.invFunOn (blockSheetProjA ec A₁ f) SA)
      (Icc (-s) s ×ˢ Icc (tlo * (s / r)) s))
    (haT : LipschitzOnWith Lt a (Icc (-s) s ×ˢ Icc (tlo * (s / r)) s))
    (hAL : LipschitzWith Lℓ A₁.linear)
    (hδ : IsPiecewiseAffineOn δ univ) (hδL : LipschitzWith lam δ)
    (hμ : ((Lℓ * (lam * Lσ) : NNReal) : ℝ) ≤ 1 / 2)
    (hSA : ∀ x ∈ SA, x ∈ S ∧ f x ∈ chartBlock ec A r tlo)
    (hside0 : tlo = 0 → (∀ z, (A z).2.2 = ℓ z) ∧
      ∀ x ∈ SA, (x ∈ frontier S ↔ (A (ec (f x))).2.2 = 0))
    (hnb : ∀ x ∈ SA, f x ∈ innerChartBlock ec A r tlo → SA ∈ 𝓝[S] x)
    (hclose : ∀ x ∈ S, g x ∈ chartBlock ec A r' tlo' →
      f x ∈ ec.source ∧ ‖A (ec (g x)) - A (ec (f x))‖ ≤ s / 4)
    (hG1' : tlo = 0 → ∀ x ∈ S, f x ∈ ec.source → 0 ≤ ℓ (ec (f x)))
    (hG : ∀ x ∈ SA, g x ∈ ec.source ∧ ec (g x) = ec (f x) + δ x)
    (hG4 : tlo = 0 → ∀ x ∈ SA, 0 ≤ ℓ (ec (g x)) ∧ (x ∈ frontier S ↔ ℓ (ec (g x)) = 0)) :
    ∃ a' : ℝ × ℝ → ℝ, IsPiecewiseAffineOn a' univ ∧
      (∀ v v' t : ℝ, |a' (v, t) - a' (v', t)| ≤
        (La + 2 * (La + Lt + 1) * ((Lℓ * (lam * Lσ) : NNReal) : ℝ)) * |v - v'|) ∧
      (∀ x ∈ SA ∩ g ⁻¹' chartBlock ec A r' tlo', (A₁ (ec (g x))).1 =
        a' ((A₁ (ec (g x))).2.1, (A₁ (ec (g x))).2.2)) ∧
      IsPLHomeomorphOn (blockSheetProjA ec A₁ g) (SA ∩ g ⁻¹' chartBlock ec A r' tlo')
        (blockSheetProjA ec A₁ g '' (SA ∩ g ⁻¹' chartBlock ec A r' tlo')) ∧
      ∀ x ∈ SA ∩ g ⁻¹' chartBlock ec A r' tlo', g x ∈ innerChartBlock ec A r' tlo' →
        SA ∩ g ⁻¹' chartBlock ec A r' tlo' ∈ 𝓝[S] x ∧
          blockSheetProjA ec A₁ g '' (SA ∩ g ⁻¹' chartBlock ec A r' tlo') ∈
            𝓝[blockHalfPlane tlo'] (blockSheetProjA ec A₁ g x) := by
  have hr'0 : 0 < r' := by
    rw [hr']
    exact div_pos hs (by norm_num)
  have hr'r : 0 < r' / r := div_pos hr'0 hr
  have htle : tlo ≤ 0 := by rcases htlo with ht | ht <;> linarith
  have htlo'eq : tlo' = -r' ∨ tlo' = 0 := by
    rcases htlo with ht | ht
    · left
      rw [htlo', ht, neg_mul, mul_div_cancel₀ r' hr.ne']
    · right
      rw [htlo', ht, zero_mul]
  have htlo'0 : tlo' = 0 → tlo = 0 := by
    intro h0
    rw [htlo'] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact h1
    · exact absurd h1 hr'r.ne'
  have htlo'ge : -r' ≤ tlo' := by rcases htlo'eq with ht | ht <;> linarith
  have htlo'le : tlo' ≤ 0 := by rcases htlo'eq with ht | ht <;> linarith
  have htl_neg : tlo ≠ 0 → tlo * (s / r) = -s := by
    intro ht
    rcases htlo with ht' | ht'
    · rw [ht', neg_mul, mul_div_cancel₀ s hr.ne']
    · exact absurd ht' ht
  have hA₁inner : ∀ ρ t, innerChartBlock ec A₁ ρ t = innerChartBlock ec A ρ t :=
    fun ρ t => hA₁box (ρ / 2) (t / 2)
  have hfbox : ∀ x ∈ S, g x ∈ chartBlock ec A r' tlo' → f x ∈ ec.source ∧
      A (ec (f x)) ∈ blockBox (s / 2) (-(s / 2)) := by
    intro x hx hxN
    obtain ⟨hfs, hd⟩ := hclose x hx hxN
    exact ⟨hfs, blockBox_mono (by linarith) (by linarith)
      (mem_blockBox_add_of_norm_sub_le hxN.2 hd)⟩
  have hfinner : ∀ x ∈ S, g x ∈ innerChartBlock ec A r' tlo' →
      f x ∈ innerChartBlock ec A r tlo := by
    intro x hx hxin
    have hxN : g x ∈ chartBlock ec A r' tlo' :=
      chartBlock_mono_of_half ec A hr'0.le htlo'le hxin
    obtain ⟨hfs, hd⟩ := hclose x hx hxN
    obtain ⟨f1, f2, f3, f4⟩ := mem_blockBox_add_of_norm_sub_le hxin.2 hd
    refine ⟨hfs, f1.trans (by linarith), f2.trans (by linarith), ?_, f4.trans (by linarith)⟩
    rcases htlo with ht | ht
    · rw [ht]
      linarith
    · rw [ht, zero_div, (hside0 ht).1]
      exact hG1' ht x hx hfs
  have hbox : ∀ x ∈ SA, g x ∈ chartBlock ec A₁ r' tlo' →
      |(blockSheetProjA ec A₁ f x).1| < s ∧ (blockSheetProjA ec A₁ f x).2 < s ∧
        (tlo * (s / r) < (blockSheetProjA ec A₁ f x).2 ∨ tlo' = 0) := by
    intro x hx hxN
    rw [hA₁box] at hxN
    obtain ⟨-, hb⟩ := hfbox x (hSA x hx).1 hxN
    obtain ⟨-, b2, b3, b4⟩ := (hA₁mem _ _ _).2 hb
    refine ⟨?_, ?_, ?_⟩
    · change |(A₁ (ec (f x))).2.1| < s
      linarith
    · change (A₁ (ec (f x))).2.2 < s
      linarith
    · by_cases ht : tlo' = 0
      · exact Or.inr ht
      · left
        have htlo0 : tlo ≠ 0 := fun h0 => ht (by rw [htlo', h0, zero_mul])
        rw [htl_neg htlo0]
        change -s < (A₁ (ec (f x))).2.2
        linarith
  have hlow : tlo' = 0 → tlo * (s / r) = 0 ∧ (∀ x ∈ SA, 0 ≤ (blockSheetProjA ec A₁ f x).2) ∧
      (∀ x ∈ SA, (A₁ (ec (f x))).2.2 = 0 → (A₁.linear (δ x)).2.2 = 0) ∧
      ∀ x ∈ SA, 0 ≤ (A₁ (ec (g x))).2.2 := by
    intro h0
    have ht := htlo'0 h0
    obtain ⟨hAℓ, hfr⟩ := hside0 ht
    refine ⟨by rw [ht, zero_mul], fun x hx => ?_, fun x hx hx0 => ?_, fun x hx => ?_⟩
    · obtain ⟨-, -, -, hb3, -⟩ := (hSA x hx).2
      rw [ht] at hb3
      change 0 ≤ (A₁ (ec (f x))).2.2
      rw [hA₁t]
      exact hb3
    · have hx0' : (A (ec (f x))).2.2 = 0 := by rw [← hA₁t]; exact hx0
      have hxfr : x ∈ frontier S := (hfr x hx).2 hx0'
      have hg0 : (A₁ (ec (g x))).2.2 = 0 := by
        rw [hA₁t, hAℓ]
        exact (hG4 ht x hx).2.1 hxfr
      have e := AffineEquiv.apply_add_eq_add_linear A₁ (ec (f x)) (δ x)
      rw [← (hG x hx).2] at e
      have e2 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) e
      simp only [Prod.snd_add] at e2
      linarith
    · rw [hA₁t, hAℓ]
      exact (hG4 ht x hx).1
  have hSnhds : ∀ x ∈ SA, g x ∈ innerChartBlock ec A₁ r' tlo' → SA ∈ 𝓝[S] x := by
    intro x hx hxin
    rw [hA₁inner] at hxin
    exact hnb x hx (hfinner x (hSA x hx).1 hxin)
  have hS1 := exists_perturbed_blockSheetA (S := S) (SA := SA) (A := A₁) (a := a) (g := g)
    (r' := r') (tlo' := tlo') hs (mul_nonpos_of_nonpos_of_nonneg htle (div_pos hs hr).le) hLa
    hgraph hpl ha haLip hsq hσ haT hAL hδ hδL hμ hG hbox hr'0 htlo'eq hlow hSnhds
  rw [hA₁box, hA₁inner] at hS1
  exact hS1

theorem IsStableCrossingBlock.perturbation_of_squares {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η s r' tlo' μ₀ : ℝ} {LσA LσB LtA LtB LℓA LℓB lam : NNReal}
    {δA δB : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hs : 0 < s) (hsr : s ≤ r / 2) (hr' : r' = s / 4) (htlo' : tlo' = tlo * (r' / r))
    (hsqA : Icc (-s) s ×ˢ Icc (tlo * (s / r)) s ⊆ blockSheetProjA ec A f '' SA)
    (hsqB : Icc (-s) s ×ˢ Icc (tlo * (s / r)) s ⊆ blockSheetProjB ec A f '' SB)
    (hσA : LipschitzOnWith LσA (Function.invFunOn (blockSheetProjA ec A f) SA)
      (Icc (-s) s ×ˢ Icc (tlo * (s / r)) s))
    (hσB : LipschitzOnWith LσB (Function.invFunOn (blockSheetProjB ec A f) SB)
      (Icc (-s) s ×ˢ Icc (tlo * (s / r)) s))
    (htA : LipschitzOnWith LtA a (Icc (-s) s ×ˢ Icc (tlo * (s / r)) s))
    (htB : LipschitzOnWith LtB b (Icc (-s) s ×ˢ Icc (tlo * (s / r)) s))
    (hALA : LipschitzWith LℓA A.linear) (hALB : LipschitzWith LℓB (A.trans blockSwap).linear)
    (hμA : ((LℓA * (lam * LσA) : NNReal) : ℝ) ≤ μ₀)
    (hμB : ((LℓB * (lam * LσB) : NNReal) : ℝ) ≤ μ₀) (hμ₀1 : μ₀ ≤ 1 / 2)
    (hμ₀2 : μ₀ * (4 * ((La + LtA + 1) * Lb + (Lb + LtB + 1) * La +
      (La + LtA + 1) * (Lb + LtB + 1)) + 4) ≤ η)
    (hδA : IsPiecewiseAffineOn δA univ) (hδAL : LipschitzWith lam δA)
    (hδB : IsPiecewiseAffineOn δB univ) (hδBL : LipschitzWith lam δB)
    (hclose : ∀ x ∈ S, g x ∈ chartBlock ec A r' tlo' →
      f x ∈ ec.source ∧ ‖A (ec (g x)) - A (ec (f x))‖ ≤ s / 4)
    (hG1' : tlo = 0 → ∀ x ∈ S, f x ∈ ec.source → 0 ≤ ℓ (ec (f x)))
    (hGA : ∀ x ∈ SA, g x ∈ ec.source ∧ ec (g x) = ec (f x) + δA x)
    (hGB : ∀ x ∈ SB, g x ∈ ec.source ∧ ec (g x) = ec (f x) + δB x)
    (hG4 : tlo = 0 → ∀ x ∈ SA ∪ SB,
      0 ≤ ℓ (ec (g x)) ∧ (x ∈ frontier S ↔ ℓ (ec (g x)) = 0)) :
    ∃ (a' b' : ℝ × ℝ → ℝ) (La' Lb' : ℝ),
      IsStableCrossingBlock g S ec ℓ BdM A r' tlo' (SA ∩ g ⁻¹' chartBlock ec A r' tlo')
        (SB ∩ g ⁻¹' chartBlock ec A r' tlo') a' b' La' Lb' (η / 2) := by
  obtain ⟨hr, hη, hLa, hLb, hmar, hcpt, hsrc, hside, hpre, hdisj, hgrA, hgrB, hplA, hplB, hnA,
    hnB, hLipa, hLipb, hpa, hpb⟩ := h
  have htlo : tlo = -r ∨ tlo = 0 := hside.imp (fun h => h.1) (fun h => h.1)
  have hsideA : tlo = 0 → (∀ z, (A z).2.2 = ℓ z) ∧
      ∀ x ∈ SA ∪ SB, (x ∈ frontier S ↔ (A (ec (f x))).2.2 = 0) := by
    intro ht
    rcases hside with ⟨ht', -⟩ | ⟨-, hz, hfr⟩
    · exfalso
      linarith
    · exact ⟨hz, hfr⟩
  have hSAS : ∀ x ∈ SA, x ∈ S ∧ f x ∈ chartBlock ec A r tlo := by
    intro x hx
    have h1 : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by
      rw [hpre]
      exact Or.inl hx
    exact h1
  have hSBS : ∀ x ∈ SB, x ∈ S ∧ f x ∈ chartBlock ec A r tlo := by
    intro x hx
    have h1 : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by
      rw [hpre]
      exact Or.inr hx
    exact h1
  have hr'0 : 0 < r' := by
    rw [hr']
    exact div_pos hs (by norm_num)
  have hr'r1 : r' / r ≤ 1 := (div_le_one hr).mpr (by linarith)
  have htle : tlo ≤ 0 := by rcases htlo with ht | ht <;> linarith
  have htlotlo' : tlo ≤ tlo' := by
    have h1 : tlo * 1 ≤ tlo * (r' / r) := mul_le_mul_of_nonpos_left hr'r1 htle
    rw [htlo']
    linarith
  have hsubB : chartBlock ec A r' tlo' ⊆ chartBlock ec A r tlo := by
    rintro z ⟨hzs, hzb⟩
    exact ⟨hzs, blockBox_mono (by linarith) htlotlo' hzb⟩
  obtain ⟨a', ha'PL, ha'Lip, hC1A, hC2A, hC3A⟩ := exists_perturbed_blockSheet_of_block
    (A := A) (A₁ := A) (a := a) hr hs hsr hr' htlo htlo' (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ => Iff.rfl) hLa hgrA hplA hpa hLipa hsqA hσA htA hALA hδA hδAL
    (hμA.trans hμ₀1) hSAS (fun ht => ⟨(hsideA ht).1, fun x hx => (hsideA ht).2 x (Or.inl hx)⟩)
    (fun x hx hfin => (hnA x hx hfin).1) hclose hG1' hGA
    (fun ht x hx => hG4 ht x (Or.inl hx))
  obtain ⟨b', hb'PL, hb'Lip, hC1B, hC2B, hC3B⟩ := exists_perturbed_blockSheet_of_block
    (A := A) (A₁ := A.trans blockSwap) (a := b) hr hs hsr hr' htlo htlo'
    (chartBlock_trans_blockSwap ec A) (fun _ => rfl) (fun _ _ _ => blockSwap_mem_blockBox_iff)
    hLb hgrB hplB hpb hLipb hsqB hσB htB hALB hδB hδBL (hμB.trans hμ₀1) hSBS
    (fun ht => ⟨(hsideA ht).1, fun x hx => (hsideA ht).2 x (Or.inr hx)⟩)
    (fun x hx hfin => (hnB x hx hfin).1) hclose hG1' hGB
    (fun ht x hx => hG4 ht x (Or.inr hx))
  have hLtA0 : (0 : ℝ) ≤ LtA := NNReal.coe_nonneg _
  have hLtB0 : (0 : ℝ) ≤ LtB := NNReal.coe_nonneg _
  have hcA0 : (0 : ℝ) ≤ La + LtA + 1 := by linarith
  have hcB0 : (0 : ℝ) ≤ Lb + LtB + 1 := by linarith
  have hμA0 : (0 : ℝ) ≤ ((LℓA * (lam * LσA) : NNReal) : ℝ) := NNReal.coe_nonneg _
  have hμB0 : (0 : ℝ) ≤ ((LℓB * (lam * LσB) : NNReal) : ℝ) := NNReal.coe_nonneg _
  have hmar' := perturbed_margin_le hLa hLb hcA0 hcB0 hμA0 hμB0 hμA hμB hμ₀1 hμ₀2 hmar
  refine ⟨a', b', La + 2 * (La + LtA + 1) * ((LℓA * (lam * LσA) : NNReal) : ℝ),
    Lb + 2 * (Lb + LtB + 1) * ((LℓB * (lam * LσB) : NNReal) : ℝ), hr'0, half_pos hη,
    add_nonneg hLa (mul_nonneg (mul_nonneg (by norm_num) hcA0) hμA0),
    add_nonneg hLb (mul_nonneg (mul_nonneg (by norm_num) hcB0) hμB0), hmar',
    hcpt.of_isClosed_subset isClosed_closure (closure_mono hsubB),
    (closure_mono hsubB).trans hsrc, ?_, ?_, hdisj.mono inter_subset_left inter_subset_left,
    hC1A, hC1B, hC2A, hC2B, hC3A, hC3B, ha'Lip, hb'Lip, ha'PL, hb'PL⟩
  · rcases htlo with ht | ht
    · left
      refine ⟨?_, ?_⟩
      · rw [htlo', ht, neg_mul, mul_div_cancel₀ r' hr.ne']
      · rcases hside with ⟨-, hdis⟩ | ⟨ht0, -⟩
        · exact hdis.mono_left hsubB
        · exfalso
          linarith
    · right
      obtain ⟨hAℓ, -⟩ := hsideA ht
      refine ⟨by rw [htlo', ht, zero_mul], hAℓ, fun x hx => ?_⟩
      have hxAB : x ∈ SA ∪ SB := hx.imp (fun h => h.1) (fun h => h.1)
      rw [hAℓ]
      exact (hG4 ht x hxAB).2
  · ext x
    constructor
    · rintro ⟨hxS, hxN⟩
      obtain ⟨hfs, hb⟩ := hclose x hxS hxN
      have hfx : f x ∈ chartBlock ec A r tlo := by
        refine ⟨hfs, ?_⟩
        obtain ⟨f1, f2, f3, f4⟩ := mem_blockBox_add_of_norm_sub_le hxN.2 hb
        refine ⟨f1.trans (by linarith), f2.trans (by linarith), ?_, f4.trans (by linarith)⟩
        rcases htlo with ht | ht
        · have : -r' ≤ tlo' := by
            rw [htlo', ht, neg_mul, mul_div_cancel₀ r' hr.ne']
          rw [ht]
          linarith
        · rw [ht, (hsideA ht).1]
          exact hG1' ht x hxS hfs
      have hxAB : x ∈ SA ∪ SB := by
        rw [← hpre]
        exact ⟨hxS, hfx⟩
      rcases hxAB with hxA' | hxB'
      · exact Or.inl ⟨hxA', hxN⟩
      · exact Or.inr ⟨hxB', hxN⟩
    · rintro (⟨hxA', hxN⟩ | ⟨hxB', hxN⟩)
      · exact ⟨(hSAS x hxA').1, hxN⟩
      · exact ⟨(hSBS x hxB').1, hxN⟩

theorem IsStableCrossingBlock.exists_perturbation {f : EuclideanSpace ℝ (Fin 2) → M}
    {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η) {y₀ : M}
    (hy₀ : y₀ ∈ doublePointSet f S) (hy₀s : y₀ ∈ ec.source) (hA0 : A (ec y₀) = 0) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧
      (∀ z ∈ ec.source, ‖A (ec z)‖ < r' / 2 → (tlo = 0 → 0 ≤ (A (ec z)).2.2) →
        z ∈ innerChartBlock ec A r' (tlo * (r' / r))) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ lam₀ : ℝ, 0 < lam₀ ∧
        ∀ (g : EuclideanSpace ℝ (Fin 2) → M)
          (δA δB : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (lam : NNReal),
          (lam : ℝ) ≤ lam₀ →
          IsPiecewiseAffineOn δA univ → LipschitzWith lam δA →
          IsPiecewiseAffineOn δB univ → LipschitzWith lam δB →
          (∀ x ∈ S, g x ∈ chartBlock ec A r' (tlo * (r' / r)) →
            f x ∈ ec.source ∧ ‖ec (g x) - ec (f x)‖ ≤ ε₀) →
          (tlo = 0 → ∀ x ∈ S, f x ∈ ec.source → 0 ≤ ℓ (ec (f x))) →
          (∀ x ∈ SA, g x ∈ ec.source ∧ ec (g x) = ec (f x) + δA x) →
          (∀ x ∈ SB, g x ∈ ec.source ∧ ec (g x) = ec (f x) + δB x) →
          (tlo = 0 → ∀ x ∈ SA ∪ SB,
            0 ≤ ℓ (ec (g x)) ∧ (x ∈ frontier S ↔ ℓ (ec (g x)) = 0)) →
          ∃ (a' b' : ℝ × ℝ → ℝ) (La' Lb' : ℝ),
            IsStableCrossingBlock g S ec ℓ BdM A r' (tlo * (r' / r))
              (SA ∩ g ⁻¹' chartBlock ec A r' (tlo * (r' / r)))
              (SB ∩ g ⁻¹' chartBlock ec A r' (tlo * (r' / r))) a' b' La' Lb' (η / 2) := by
  obtain ⟨hr, hη, hLa, hLb, -, -, -, hside, -, -, -, -, hplA, hplB, -, -, -, -, hpa, hpb⟩ :=
    id h
  have htlo : tlo = -r ∨ tlo = 0 := hside.imp (fun h => h.1) (fun h => h.1)
  obtain ⟨ε, hε, hsq⟩ := h.exists_pos_squares_subset_sheetProj hy₀ hy₀s hA0
  set s : ℝ := min ε r / 2 with hsdef
  have hs : 0 < s := half_pos (lt_min hε hr)
  have hsε : s < ε := by
    have := min_le_left ε r
    linarith
  have hsr : s ≤ r / 2 := by
    have := min_le_right ε r
    linarith
  obtain ⟨hsqA, hsqB⟩ := hsq s hs hsε
  have hB₀poly : IsPolyhedron (Icc (-s) s ×ˢ Icc (tlo * (s / r)) s) :=
    (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  obtain ⟨LσA, hσA⟩ := (hplA.isPiecewiseAffineOn_invFunOn.mono_of_isPolyhedron hB₀poly
    hsqA).exists_lipschitzOnWith_of_isPolyhedron hB₀poly
  obtain ⟨LσB, hσB⟩ := (hplB.isPiecewiseAffineOn_invFunOn.mono_of_isPolyhedron hB₀poly
    hsqB).exists_lipschitzOnWith_of_isPolyhedron hB₀poly
  obtain ⟨LtA, htA⟩ := (hpa.mono_of_isPolyhedron hB₀poly
    (subset_univ _)).exists_lipschitzOnWith_of_isPolyhedron hB₀poly
  obtain ⟨LtB, htB⟩ := (hpb.mono_of_isPolyhedron hB₀poly
    (subset_univ _)).exists_lipschitzOnWith_of_isPolyhedron hB₀poly
  set LℓA : NNReal := ‖LinearMap.toContinuousLinearMap A.linear.toLinearMap‖₊
  set LℓB : NNReal := ‖LinearMap.toContinuousLinearMap (A.trans blockSwap).linear.toLinearMap‖₊
  have hALA : LipschitzWith LℓA A.linear :=
    (LinearMap.toContinuousLinearMap A.linear.toLinearMap).lipschitzWith
  have hALB : LipschitzWith LℓB (A.trans blockSwap).linear :=
    (LinearMap.toContinuousLinearMap (A.trans blockSwap).linear.toLinearMap).lipschitzWith
  have hAnorm : ∀ v : EuclideanSpace ℝ (Fin 3), ‖A.linear v‖ ≤ LℓA * ‖v‖ := fun v =>
    (LinearMap.toContinuousLinearMap A.linear.toLinearMap).le_opNorm v
  have hLtA0 : (0 : ℝ) ≤ LtA := NNReal.coe_nonneg _
  have hLtB0 : (0 : ℝ) ≤ LtB := NNReal.coe_nonneg _
  set Q : ℝ := (La + LtA + 1) * Lb + (Lb + LtB + 1) * La + (La + LtA + 1) * (Lb + LtB + 1)
    with hQdef
  have hQ : 0 ≤ Q := by
    have h1 : 0 ≤ La + LtA + 1 := by linarith
    have h2 : 0 ≤ Lb + LtB + 1 := by linarith
    have := mul_nonneg h1 hLb
    have := mul_nonneg h2 hLa
    have := mul_nonneg h1 h2
    linarith
  set μ₀ : ℝ := min (1 / 2) (η / (4 * Q + 4))
  have hμ₀pos : 0 < μ₀ := lt_min (by norm_num) (div_pos hη (by linarith))
  have hμ₀1 : μ₀ ≤ 1 / 2 := min_le_left _ _
  have hμ₀2 : μ₀ * (4 * Q + 4) ≤ η := by
    have h1 : μ₀ ≤ η / (4 * Q + 4) := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at h1
  set K : ℝ := LℓA * LσA + LℓB * LσB + 1 with hK
  have hKpos : 0 < K := by
    have := mul_nonneg (NNReal.coe_nonneg LℓA) (NNReal.coe_nonneg LσA)
    have := mul_nonneg (NNReal.coe_nonneg LℓB) (NNReal.coe_nonneg LσB)
    linarith
  set ε₀ : ℝ := s / (4 * (LℓA + 1)) with hε₀
  have hε₀pos : 0 < ε₀ := div_pos hs (by positivity)
  have hLε : (LℓA : ℝ) * ε₀ ≤ s / 4 := by
    rw [hε₀, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [NNReal.coe_nonneg LℓA]
  refine ⟨s / 4, div_pos hs (by norm_num), by linarith, ?_, ε₀, hε₀pos, μ₀ / K,
    div_pos hμ₀pos hKpos, ?_⟩
  · intro z hz hzn hz0
    refine ⟨hz, ?_⟩
    rw [mem_preimage, mem_preimage]
    have h1 := (norm_fst_le (A (ec z))).trans hzn.le
    have h2 := ((norm_fst_le (A (ec z)).2).trans (norm_snd_le (A (ec z)))).trans hzn.le
    have h3 := ((norm_snd_le (A (ec z)).2).trans (norm_snd_le (A (ec z)))).trans hzn.le
    rw [Real.norm_eq_abs] at h1 h2 h3
    have h3' := abs_le.mp h3
    refine ⟨h1, h2, ?_, h3'.2⟩
    rcases htlo with ht | ht
    · have e : tlo * (s / 4 / r) / 2 = -(s / 4 / 2) := by
        rw [ht, neg_mul, mul_div_cancel₀ (s / 4) hr.ne', neg_div]
      rw [e]
      exact h3'.1
    · rw [ht, zero_mul, zero_div]
      exact hz0 ht
  intro g δA δB lam hlam hδA hδAL hδB hδBL hG1 hG1' hGA hGB hG4
  have hlamK : (lam : ℝ) * K ≤ μ₀ := by
    rwa [le_div_iff₀ hKpos] at hlam
  have hμA : ((LℓA * (lam * LσA) : NNReal) : ℝ) ≤ μ₀ := by
    have e : ((LℓA * (lam * LσA) : NNReal) : ℝ) = (lam : ℝ) * (LℓA * LσA) := by
      push_cast
      ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg lam)) hlamK
    have := mul_nonneg (NNReal.coe_nonneg LℓB) (NNReal.coe_nonneg LσB)
    rw [hK]
    linarith
  have hμB : ((LℓB * (lam * LσB) : NNReal) : ℝ) ≤ μ₀ := by
    have e : ((LℓB * (lam * LσB) : NNReal) : ℝ) = (lam : ℝ) * (LℓB * LσB) := by
      push_cast
      ring
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg lam)) hlamK
    have := mul_nonneg (NNReal.coe_nonneg LℓA) (NNReal.coe_nonneg LσA)
    rw [hK]
    linarith
  have hclose : ∀ x ∈ S, g x ∈ chartBlock ec A (s / 4) (tlo * (s / 4 / r)) →
      f x ∈ ec.source ∧ ‖A (ec (g x)) - A (ec (f x))‖ ≤ s / 4 := by
    intro x hx hxN
    obtain ⟨hfs, hd⟩ := hG1 x hx hxN
    refine ⟨hfs, ?_⟩
    have e : A (ec (g x)) - A (ec (f x)) = A.linear (ec (g x) - ec (f x)) := by
      have h1 := AffineEquiv.apply_add_eq_add_linear A (ec (f x)) (ec (g x) - ec (f x))
      rw [add_sub_cancel] at h1
      rw [h1, add_sub_cancel_left]
    rw [e]
    calc ‖A.linear (ec (g x) - ec (f x))‖ ≤ LℓA * ‖ec (g x) - ec (f x)‖ := hAnorm _
      _ ≤ LℓA * ε₀ := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _)
      _ ≤ s / 4 := hLε
  exact h.perturbation_of_squares hs hsr rfl rfl hsqA hsqB hσA hσB htA htB hALA hALB hμA hμB
    hμ₀1 hμ₀2 hδA hδAL hδB hδBL hclose hG1' hGA hGB hG4

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockPerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionTools.lean ======
section


open Set Topology Metric
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem exists_isOpen_inter_space_subset_closedStar (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] {z : E} (hz : z ∈ K.space) :
    ∃ w ∈ K.vertices, ∃ G : Set E, IsOpen G ∧ z ∈ G ∧ G ∩ K.space ⊆ closedStar K w := by
  obtain ⟨w, hw, hzw⟩ := exists_vertex_mem_openStar K hz
  refine ⟨w, hw, (avoidingUnion K w)ᶜ, (isClosed_avoidingUnion K w).isOpen_compl, hzw.2, ?_⟩
  rintro x ⟨hxG, hxK⟩
  exact openStar_subset_closedStar K hw ⟨hxK, hxG⟩

open Classical in
theorem exists_injOn_closedStar_of_small_vertex_perturbation [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (φ₀ : E → F)
    (hinj : ∀ v ∈ K.vertices, InjOn (simplicialMap K φ₀) (closedStar K v)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : E → F, (∀ v ∈ K.vertices, dist (φ v) (φ₀ v) < δ) →
      ∀ v ∈ K.vertices, InjOn (simplicialMap K φ) (closedStar K v) := by
  obtain ⟨δ, hδ, h⟩ := exists_injOn_starComplex_of_small_vertex_perturbation K φ₀
    fun v hv => by
      rw [starComplex_space K v hv]
      exact hinj v hv
  refine ⟨δ, hδ, fun φ hφ v hv => ?_⟩
  have h1 := h φ hφ v hv
  rwa [starComplex_space K v hv] at h1

open Classical in
theorem starInj_of_forall_injOn_nhds [FiniteDimensional ℝ E] {X : Type*} [MetricSpace X]
    (T : Geometry.SimplicialComplex ℝ E) [Finite T.faces] {D : E → X}
    (hD : ContinuousOn D T.space) (hTstar : StarInj T D) (P : (E → X) → Prop)
    (hloc : ∀ z ∈ T.space, ∃ G : Set E, IsOpen G ∧ z ∈ G ∧ ∀ g, P g → InjOn g (T.space ∩ G)) :
    ∃ m : ℝ, 0 < m ∧ ∀ g, P g → (∀ x ∈ T.space, dist (g x) (D x) < m) → StarInj T g := by
  choose G hGo hzG hGinj using hloc
  have hTc : IsCompact T.space := (isPolyhedron_space T).isCompact
  obtain ⟨β, hβ, hleb⟩ := lebesgue_number_lemma_of_metric hTc
    (c := fun p : T.space => G p p.2) (fun p => hGo p p.2)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hzG x hx⟩)
  have hvert : T.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite T.faces)
  have hStS : ∀ v, (starComplex T v).space ⊆ T.space := fun v =>
    space_mono_of_faces_subset (starComplex_faces_subset T v)
  have hStc : ∀ v, IsCompact (starComplex T v).space := by
    intro v
    have : Finite (starComplex T v).faces := (starComplex_faces_finite T v).to_subtype
    exact (isPolyhedron_space (starComplex T v)).isCompact
  set P₀ : Set (E × E) := ⋃ v ∈ T.vertices,
    ((starComplex T v).space ×ˢ (starComplex T v).space) ∩ {p | β ≤ dist p.1 p.2} with hP₀
  have hP₀c : IsCompact P₀ := hvert.isCompact_biUnion fun v _ =>
    ((hStc v).prod (hStc v)).inter_right (isClosed_le continuous_const continuous_dist)
  have hP₀T : ∀ p ∈ P₀, p.1 ∈ T.space ∧ p.2 ∈ T.space := by
    intro p hp
    obtain ⟨v, -, hpv⟩ := mem_iUnion₂.mp hp
    exact ⟨hStS v hpv.1.1, hStS v hpv.1.2⟩
  have hnear : ∀ g, P g → ∀ v, ∀ x ∈ (starComplex T v).space, ∀ y ∈ (starComplex T v).space,
      dist x y < β → g x = g y → x = y := by
    intro g hg v x hx y hy hd hxy
    obtain ⟨p, hp⟩ := hleb x (hStS v hx)
    exact hGinj p p.2 g hg ⟨hStS v hx, hp (mem_ball_self hβ)⟩
      ⟨hStS v hy, hp (by rw [mem_ball, dist_comm]; exact hd)⟩ hxy
  by_cases hne : P₀.Nonempty
  · have hF1 : ContinuousOn (fun p : E × E => D p.1) P₀ :=
      hD.comp continuous_fst.continuousOn fun p hp => (hP₀T p hp).1
    have hF2 : ContinuousOn (fun p : E × E => D p.2) P₀ :=
      hD.comp continuous_snd.continuousOn fun p hp => (hP₀T p hp).2
    have hF : ContinuousOn (fun p : E × E => dist (D p.1) (D p.2)) P₀ :=
      continuous_dist.comp_continuousOn (hF1.prodMk hF2)
    obtain ⟨p₀, hp₀, hmin⟩ := hP₀c.exists_isMinOn hne hF
    obtain ⟨v₀, hv₀, hp₀v⟩ := mem_iUnion₂.mp hp₀
    have hm₁ : 0 < dist (D p₀.1) (D p₀.2) := by
      refine dist_pos.mpr fun heq => ?_
      have h1 : p₀.1 = p₀.2 := hTstar v₀ hv₀ hp₀v.1.1 hp₀v.1.2 heq
      have h2 : β ≤ dist p₀.1 p₀.2 := hp₀v.2
      rw [h1, dist_self] at h2
      linarith
    refine ⟨dist (D p₀.1) (D p₀.2) / 2, half_pos hm₁, fun g hg hgD => ?_⟩
    unfold StarInj
    intro v hv x hx y hy hxy
    by_cases hd : dist x y < β
    · exact hnear g hg v x hx y hy hd hxy
    · exfalso
      have hpP : (x, y) ∈ P₀ := mem_iUnion₂.mpr ⟨v, hv, ⟨hx, hy⟩, not_lt.mp hd⟩
      have h1 : dist (D p₀.1) (D p₀.2) ≤ dist (D x) (D y) := isMinOn_iff.mp hmin _ hpP
      have h2 : dist (D x) (D y) ≤ dist (D x) (g x) + dist (g y) (D y) := by
        calc dist (D x) (D y) ≤ dist (D x) (g x) + dist (g x) (D y) := dist_triangle _ _ _
          _ = dist (D x) (g x) + dist (g y) (D y) := by rw [hxy]
      have h3 := hgD x (hStS v hx)
      have h4 := hgD y (hStS v hy)
      rw [dist_comm] at h3
      linarith
  · refine ⟨1, one_pos, fun g hg _ => ?_⟩
    unfold StarInj
    intro v hv x hx y hy hxy
    by_cases hd : dist x y < β
    · exact hnear g hg v x hx y hy hd hxy
    · exact absurd ⟨(x, y), mem_iUnion₂.mpr ⟨v, hv, ⟨hx, hy⟩, not_lt.mp hd⟩⟩ hne

theorem IsSubdivision.convexHull_carrierFace_subset {K K' L : Geometry.SimplicialComplex ℝ E}
    (h : IsSubdivision K' K) (hLK : L.faces ⊆ K.faces) {x : E} (hx : x ∈ L.space) :
    convexHull ℝ ((carrierFace K' x : Finset E) : Set E) ⊆ L.space := by
  obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hx
  have hxK : x ∈ K.space := K.convexHull_subset_space (hLK ht) hxt
  have hxK' : x ∈ K'.space := h.space_eq ▸ hxK
  exact (h.convexHull_subset_of_mem_openSimplex (hLK ht) (carrierFace_mem hxK')
    (mem_openSimplex_carrierFace hxK') hxt).trans (L.convexHull_subset_space ht)

theorem IsSubdivision.simplicialMap_eqOn_of_eqOn_vertices
    {K K' L : Geometry.SimplicialComplex ℝ E} (h : IsSubdivision K' K) (hLK : L.faces ⊆ K.faces)
    {φ ψ : E → F} (hφψ : ∀ v ∈ K'.vertices, v ∈ L.space → φ v = ψ v) :
    EqOn (simplicialMap K' φ) (simplicialMap K' ψ) L.space := by
  intro x hx
  have hxK : x ∈ K.space := by
    obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hx
    exact K.convexHull_subset_space (hLK ht) hxt
  have hxK' : x ∈ K'.space := h.space_eq ▸ hxK
  have hc := carrierFace_mem hxK'
  have hxc := mem_convexHull_carrierFace hxK'
  have hsub := h.convexHull_carrierFace_subset hLK hx
  rw [simplicialMap_eq_of_mem K' φ hc hxc, simplicialMap_eq_of_mem K' ψ hc hxc]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hφψ v (K'.down_closed hc (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)) (hsub (subset_convexHull ℝ _ hv))]

theorem simplicialMap_sub (K : Geometry.SimplicialComplex ℝ E) (φ ψ : E → F) {x : E}
    (hx : x ∈ K.space) :
    simplicialMap K (fun v => φ v - ψ v) x = simplicialMap K φ x - simplicialMap K ψ x := by
  have hc := carrierFace_mem hx
  have hxc := mem_convexHull_carrierFace hx
  rw [simplicialMap_eq_of_mem K _ hc hxc, simplicialMap_eq_of_mem K φ hc hxc,
    simplicialMap_eq_of_mem K ψ hc hxc, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => smul_sub _ _ _

end Model

theorem OpenPartialHomeomorph.exists_pos_dist_symm_lt {X : Type*} [MetricSpace X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    {K₁ : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K₁) (hKt : K₁ ⊆ e.target) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ k ∈ K₁, ∀ z, dist z k < τ →
      z ∈ e.target ∧ dist (e.symm z) (e.symm k) < θ := by
  obtain ⟨ρ, hρ, hsub⟩ := hK.exists_cthickening_subset_open e.open_target hKt
  have hKc : IsCompact (cthickening ρ K₁) := hK.cthickening
  have huc : UniformContinuousOn e.symm (cthickening ρ K₁) :=
    hKc.uniformContinuousOn_of_continuous (e.continuousOn_symm.mono hsub)
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := Metric.uniformContinuousOn_iff.mp huc θ hθ
  refine ⟨min ρ τ₁, lt_min hρ hτ₁, fun k hk z hz => ?_⟩
  have hzc : z ∈ cthickening ρ K₁ :=
    mem_cthickening_of_dist_le z k ρ K₁ hk (hz.le.trans (min_le_left _ _))
  have hkc : k ∈ cthickening ρ K₁ := self_subset_cthickening K₁ hk
  exact ⟨hsub hzc, hτ₁' z hzc k hkc (hz.trans_le (min_le_right _ _))⟩

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem SingularTwoCell.isPiecewiseAffineWithinAt_chart_comp (D : SingularTwoCell M)
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.domain) (hxs : D x ∈ ec.source) :
    IsPiecewiseAffineWithinAt (fun y => ec (D y)) (D.domain ∩ ⇑D ⁻¹' ec.source) x := by
  obtain ⟨hcont, hpl⟩ := D.isPLOn x hx
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) (D x)
  have hcoord : IsPiecewiseAffineWithinAt (⇑c ∘ ⇑D) D.domain x := hpl
  have hT : c.symm ≫ₕ ec ∈ plGroupoid 3 :=
    StructureGroupoid.compatible_of_mem_maximalAtlas_right hec
  have hTpl := (mem_plGroupoid_iff.mp hT).1
  have hDxc : D x ∈ c.source := mem_chart_source _ _
  have hmem : c (D x) ∈ (c.symm ≫ₕ ec).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨c.map_source hDxc, ?_⟩
    rw [mem_preimage, c.left_inv hDxc]
    exact hxs
  have hcomp := IsPiecewiseAffineWithinAt.comp (f := ⇑c ∘ ⇑D) (x := x) (hTpl (c (D x)) hmem)
    hcoord
  obtain ⟨W, hWo, hxW, hWsub⟩ :=
    mem_nhdsWithin.mp (hcont.preimage_mem_nhdsWithin (c.open_source.mem_nhds hDxc))
  have hset : (D.domain ∩ (⇑c ∘ ⇑D) ⁻¹' (c.symm ≫ₕ ec).source) ∩ W =
      (D.domain ∩ ⇑D ⁻¹' ec.source) ∩ W := by
    ext y
    constructor
    · rintro ⟨⟨hyD, hyT⟩, hyW⟩
      have hyc : D y ∈ c.source := hWsub ⟨hyW, hyD⟩
      refine ⟨⟨hyD, ?_⟩, hyW⟩
      rw [mem_preimage, Function.comp_apply, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source] at hyT
      have h2 := hyT.2
      rw [mem_preimage, c.left_inv hyc] at h2
      exact h2
    · rintro ⟨⟨hyD, hyE⟩, hyW⟩
      have hyc : D y ∈ c.source := hWsub ⟨hyW, hyD⟩
      refine ⟨⟨hyD, ?_⟩, hyW⟩
      rw [mem_preimage, Function.comp_apply, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source]
      refine ⟨c.map_source hyc, ?_⟩
      rw [mem_preimage, c.left_inv hyc]
      exact hyE
  have h1 := hcomp.inter_of_mem_nhds (hWo.mem_nhds hxW)
  rw [hset] at h1
  refine (h1.congr ?_).of_inter_of_mem_nhds (hWo.mem_nhds hxW)
  rintro y ⟨⟨hyD, -⟩, hyW⟩
  have hyc : D y ∈ c.source := hWsub ⟨hyW, hyD⟩
  simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans, c.left_inv hyc]

theorem SingularTwoCell.isPiecewiseAffineOn_chart_comp (D : SingularTwoCell M)
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPolyhedron P) (hPD : P ⊆ D.domain) (hPs : P ⊆ ⇑D ⁻¹' ec.source) :
    IsPiecewiseAffineOn (fun y => ec (D y)) P := fun _ hx =>
  (D.isPiecewiseAffineWithinAt_chart_comp hec (hPD hx) (hPs hx)).mono_of_isPolyhedron hP
    fun _ hy => ⟨hPD hy, hPs hy⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionTools.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionClauses.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem closure_sdiff_subset_of_frontier_cover {E : Type*} [TopologicalSpace E]
    {Rsp Asp Ω Nb : Set E} (hRc : IsClosed Rsp) (hNb : IsOpen Nb) (hNbfr : Rsp \ Ω ⊆ Nb)
    (hNbA : Rsp ∩ Nb ⊆ Asp) : closure (Rsp \ Asp) ⊆ Ω := by
  intro z hz
  by_contra hzΩ
  have hzR : z ∈ Rsp := hRc.closure_subset (closure_mono sdiff_subset hz)
  have hzN : z ∈ Nb := hNbfr ⟨hzR, hzΩ⟩
  obtain ⟨w, hwN, hwR, hwA⟩ := mem_closure_iff.mp hz Nb hNb hzN
  exact hwA (hNbA ⟨hwR, hwN⟩)

theorem exists_pos_cthickening_chart_nhds {X : Type*} [MetricSpace X]
    (ec : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) {V L : Set X} (hV : IsOpen V)
    (hVs : V ⊆ ec.source) (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ ρ : ℝ, 0 < ρ ∧ cthickening ρ (ec '' L) ⊆ ec '' V ∧
      IsCompact (ec.symm '' cthickening ρ (ec '' L)) ∧ ec.symm '' cthickening ρ (ec '' L) ⊆ V ∧
      L ⊆ interior (ec.symm '' cthickening ρ (ec '' L)) := by
  have hVo : IsOpen (ec '' V) := ec.isOpen_image_of_subset_source hV hVs
  have hLc : IsCompact (ec '' L) := hL.image_of_continuousOn (ec.continuousOn.mono (hLV.trans hVs))
  obtain ⟨ρ, hρ, hsub⟩ := hLc.exists_cthickening_subset_open hVo (image_mono hLV)
  have hVt : ec '' V ⊆ ec.target := by
    rintro _ ⟨v, hv, rfl⟩
    exact ec.map_source (hVs hv)
  refine ⟨ρ, hρ, hsub, hLc.cthickening.image_of_continuousOn
    (ec.continuousOn_symm.mono (hsub.trans hVt)), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hsub hz
    rw [ec.left_inv (hVs hv)]
    exact hv
  · intro l hl
    have hth : thickening ρ (ec '' L) ⊆ ec.symm.source :=
      (thickening_subset_cthickening ρ _).trans (hsub.trans hVt)
    have ho : IsOpen (ec.symm '' thickening ρ (ec '' L)) :=
      ec.symm.isOpen_image_of_subset_source isOpen_thickening hth
    refine interior_maximal (image_mono (thickening_subset_cthickening ρ _)) ho ⟨ec l, ?_, ?_⟩
    · exact self_subset_thickening hρ _ (mem_image_of_mem ec hl)
    · exact ec.left_inv (hVs (hLV hl))

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_isSubdivision_affine_injOn_closedStar_mesh (D : SingularTwoCell M)
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (hRfin : Rc.faces.Finite)
    (hRdom : Rc.space ⊆ D.domain) (hRsrc : Rc.space ⊆ ⇑D ⁻¹' ec.source) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)), IsSubdivision R Rc ∧
      R.faces.Finite ∧
      (∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ v ∈ R.vertices, InjOn (⇑D) (closedStar R v)) ∧
      ∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))),
          dist (ec (D x)) (ec (D y)) < θ := by
  have : Finite Rc.faces := hRfin.to_subtype
  have hPL : IsPiecewiseAffineOn (fun x => ec (D x)) Rc.space :=
    D.isPiecewiseAffineOn_chart_comp hec (isPolyhedron_space Rc) hRdom hRsrc
  obtain ⟨R₁, hR₁, hR₁fin, hR₁aff⟩ := hPL.exists_isSubdivision_affineOn_faces Rc
  have : Finite R₁.faces := hR₁fin.to_subtype
  have hRcc : IsCompact Rc.space := (isPolyhedron_space Rc).isCompact
  obtain ⟨β, hβ, hβ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hRcc.uniformContinuousOn_of_continuous hPL.continuousOn) θ hθ
  have hO : ∀ x ∈ D.domain, ∃ O : Set (EuclideanSpace ℝ (Fin 2)), IsOpen O ∧ x ∈ O ∧
      InjOn (⇑D) (O ∩ D.domain) := by
    intro x hx
    obtain ⟨U, hU, hinj⟩ := hloc x hx
    obtain ⟨O, hOo, hxO, hOU⟩ := mem_nhdsWithin.mp hU
    exact ⟨O, hOo, hxO, hinj.mono hOU⟩
  choose O hOo hxO hOinj using hO
  let U : D.domain → Set (EuclideanSpace ℝ (Fin 2)) := fun p =>
    ball (p : EuclideanSpace ℝ (Fin 2)) (β / 2) ∩ O p p.2
  have hUo : ∀ p, IsOpen (((↑) : R₁.space → EuclideanSpace ℝ (Fin 2)) ⁻¹' U p) := fun p =>
    (isOpen_ball.inter (hOo p p.2)).preimage continuous_subtype_val
  have hcover : R₁.space ⊆ ⋃ p, U p := by
    intro x hx
    have hxD : x ∈ D.domain := hRdom (hR₁.space_eq ▸ hx)
    exact mem_iUnion.mpr ⟨⟨x, hxD⟩, mem_ball_self (half_pos hβ), hxO x hxD⟩
  obtain ⟨R, hR, hRfin', hRU⟩ := exists_isSubdivision_closedStars_subset_cover R₁ U hUo hcover
  have hRspace : R.space = Rc.space := hR.space_eq.trans hR₁.space_eq
  refine ⟨R, hR.trans hR₁, hRfin', ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, hst⟩ := hR.exists_face_subset hs
    obtain ⟨A, hA⟩ := hR₁aff t ht
    exact ⟨A, hA.mono hst⟩
  · intro v hv
    obtain ⟨p, hp⟩ := hRU {v} hv
    have hsub : closedStar R v ⊆ U p := fun y hy =>
      hp (mem_iUnion₂.mpr ⟨v, Finset.mem_singleton_self v, hy⟩)
    have hsub2 : closedStar R v ⊆ O p p.2 ∩ D.domain := fun y hy =>
      ⟨(hsub hy).2, hRdom (hRspace ▸ closedStar_subset_space R v hy)⟩
    exact (hOinj p p.2).mono hsub2
  · intro s hs x hx y hy
    obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces hs
    obtain ⟨p, hp⟩ := hRU s hs
    have hcs : convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedStar R v :=
      fun z hz => mem_biUnion ⟨hs, subset_convexHull ℝ _ hv⟩ hz
    have hxU := hp (mem_iUnion₂.mpr ⟨v, hv, hcs hx⟩)
    have hyU := hp (mem_iUnion₂.mpr ⟨v, hv, hcs hy⟩)
    have hxy : dist x y < β := by
      have h1 := hxU.1
      have h2 := hyU.1
      rw [mem_ball] at h1 h2
      calc dist x y ≤ dist x (p : EuclideanSpace ℝ (Fin 2)) +
            dist y (p : EuclideanSpace ℝ (Fin 2)) := dist_triangle_right _ _ _
        _ < β / 2 + β / 2 := add_lt_add h1 h2
        _ = β := by ring
    have hxR : x ∈ Rc.space := hRspace ▸ R.convexHull_subset_space hs hx
    have hyR : y ∈ Rc.space := hRspace ▸ R.convexHull_subset_space hs hy
    exact hβ' x hxR y hyR hxy

theorem simplicialMap_eq_of_affine_faces {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → F}
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] F,
      EqOn f A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R.space) : simplicialMap R f x = f x := by
  obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hx
  obtain ⟨A, hA⟩ := hlinear s hs
  exact simplicialMap_eqOn_of_affineOn R f hs hA hxs

theorem regionGluedMap_chart_of_mem (D : SingularTwoCell M) {V : Set M}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hVs : V ⊆ ec.source)
    (R Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hmaps : MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Rc.space) :
    regionGluedMap D ec R φ Rc x ∈ V ∧ ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x := by
  rw [regionGluedMap_of_mem D ec R φ hx]
  obtain ⟨v, hv, hveq⟩ := hmaps hx
  rw [← hveq, ec.left_inv (hVs hv)]
  exact ⟨hv, rfl⟩

theorem regionGluedMap_of_notMem (D : SingularTwoCell M)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (R Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Rc.space) : regionGluedMap D ec R φ Rc x = D x := by
  classical
  simp only [regionGluedMap, ite_eq_right hx]

theorem admissibleVertexMap_region_clauses (D : SingularTwoCell M) {BdM C V W K : Set M}
    {τ ε d₀ ρ : ℝ} (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hVs : V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsub : IsSubdivision R Rc) (hRfin : R.faces.Finite)
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hAR : Ac.faces ⊆ Rc.faces) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hd₀ : ∀ a ∈ Ac.space, ∀ w ∈ closure W, d₀ ≤ dist (ec (D a)) (ec w))
    (hmesh : ∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))),
        dist (ec (D x)) (ec (D y)) < d₀ / 2)
    (hτd : τ ≤ d₀ / 2) (hτε : τ ≤ ε)
    (hconvV : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → z ∈ ⇑ec '' V)
    (hτρ : τ ≤ ρ) (hK : ec.symm '' cthickening ρ (⇑ec '' (⇑D '' Rc.space)) ⊆ K)
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hadm : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ) :
    IsPiecewiseAffineOn (simplicialMap R φ) Rc.space ∧
      (∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ec (D x)) < τ) ∧
      EqOn (simplicialMap R φ) (fun x => ec (D x)) Ac.space ∧
      (∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x)) ∧
      (∀ x ∈ Rc.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space) ∧
      (∀ σ ∈ R.faces, (∃ v ∈ σ, v ∈ Ac.space) →
        Disjoint (simplicialMap R φ '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))
          (⇑ec '' closure W)) ∧
      MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V) ∧
      regionGluedMap D ec R φ Rc '' Rc.space ⊆ K := by
  obtain ⟨-, hBvL, hdist, hfixA, hBv0, hBvpos⟩ := hadm
  have : Finite R.faces := hRfin.to_subtype
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hvR : ∀ v ∈ R.vertices, v ∈ Rc.space := fun v hv =>
    hRsp ▸ R.convexHull_subset_space hv (subset_convexHull ℝ _ (Finset.mem_singleton_self v))
  have hsrc : ∀ x ∈ Rc.space, D x ∈ ec.source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := fun x hx =>
    simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hclose : ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ec (D x)) < τ := by
    intro x hx
    rw [← hlin' x hx]
    exact dist_simplicialMap_lt_of_dist_vertices_lt R hdist (hRsp ▸ hx)
  have hmaps : MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V) := fun x hx =>
    hconvV x hx _ ((hclose x hx).trans_le hτε)
  have hfixed : EqOn (simplicialMap R φ) (fun x => ec (D x)) Ac.space := by
    intro x hx
    have hxR : x ∈ Rc.space := by
      obtain ⟨t, ht, hxt⟩ := Ac.mem_space_iff.mp hx
      exact Rc.convexHull_subset_space (hAR ht) hxt
    rw [hsub.simplicialMap_eqOn_of_eqOn_vertices hAR (ψ := fun v => ec (D v))
      (fun v hv hvA => hfixA v hv hvA) hx]
    exact hlin' x hxR
  have hℓD : ∀ x ∈ Rc.space, (ℓ (ec (D x)) = 0 ↔ x ∈ Lc.space) := by
    intro x hx
    rw [← hBdchart (D x) (hsrc x hx), hLspace]
    constructor
    · intro hB
      have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := ⟨hRdom hx, hB⟩
      rw [hproper] at hmem
      exact ⟨hx, hmem⟩
    · rintro ⟨-, hfr⟩
      have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := by rw [hproper]; exact hfr
      exact hmem.2
  have hℓD0 : ∀ x ∈ Rc.space, 0 ≤ ℓ (ec (D x)) := fun x hx =>
    (hCchart (D x) (hsrc x hx)).mp (hmapC (hRdom hx))
  have hℓφ0 : ∀ v ∈ R.vertices, 0 ≤ ℓ (φ v) := by
    intro v hv
    by_cases hB : v ∈ Bv
    · exact (hBv0 v hv hB).ge
    · exact (hBvpos v hv hB).le
  have hℓeq : ∀ v ∈ R.vertices, (ℓ (φ v) = 0 ↔ ℓ (ec (D v)) = 0) := by
    intro v hv
    rw [hℓD v (hvR v hv), ← hBvL v hv]
    constructor
    · intro h0
      by_contra hB
      exact (hBvpos v hv hB).ne' h0
    · exact hBv0 v hv
  refine ⟨?_, hclose, hfixed, ?_, ?_, ?_, hmaps, ?_⟩
  · rw [← hRsp]
    exact isPiecewiseAffineOn_simplicialMap R φ
  · intro x hx
    rw [linearMap_simplicialMap R φ ℓ x]
    exact simplicialMap_nonneg_of_nonneg_vertices R _ hℓφ0 (hRsp ▸ hx)
  · intro x hx
    rw [linearMap_simplicialMap R φ ℓ x, simplicialMap_eq_zero_iff_of_eq_zero_on_vertices R
      (ℓ ∘ φ) (fun v => ℓ (ec (D v))) hℓφ0 (fun v hv => hℓD0 v (hvR v hv)) hℓeq (hRsp ▸ hx)]
    have e : simplicialMap R (fun v => ℓ (ec (D v))) x = ℓ (ec (D x)) := by
      have h1 := linearMap_simplicialMap R (fun v => ec (D v)) ℓ x
      rw [hlin' x hx] at h1
      exact h1.symm
    rw [e]
    exact hℓD x hx
  · rintro σ hσ ⟨v, hvσ, hvA⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxσ, rfl⟩ ⟨w, hw, hwx⟩
    have hvhull : v ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ hvσ
    have hxR : x ∈ Rc.space := hRsp ▸ R.convexHull_subset_space hσ hxσ
    have h1 := hd₀ v hvA w hw
    rw [hwx] at h1
    have h2 := hmesh σ hσ v hvhull x hxσ
    have h3 := hclose x hxR
    have h4 : dist (ec (D v)) (simplicialMap R φ x) ≤
        dist (ec (D v)) (ec (D x)) + dist (simplicialMap R φ x) (ec (D x)) := by
      calc dist (ec (D v)) (simplicialMap R φ x)
          ≤ dist (ec (D v)) (ec (D x)) + dist (ec (D x)) (simplicialMap R φ x) :=
            dist_triangle _ _ _
        _ = dist (ec (D v)) (ec (D x)) + dist (simplicialMap R φ x) (ec (D x)) := by
            rw [dist_comm (ec (D x))]
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    apply hK
    refine ⟨simplicialMap R φ x, ?_, ?_⟩
    · exact mem_cthickening_of_dist_le _ (ec (D x)) ρ _ (mem_image_of_mem ec
        (mem_image_of_mem D hx)) ((hclose x hx).le.trans hτρ)
    · rw [regionGluedMap_of_mem D ec R φ hx]

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionClauses.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionStarInj.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_pos_starInj_regionGluedMap (D : SingularTwoCell M) {V : Set M}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hVs : V ⊆ ec.source)
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))} (hsub : IsSubdivision R Rc) (hRfin : R.faces.Finite)
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hAR : Ac.faces ⊆ Rc.faces) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hinjR : ∀ v ∈ R.vertices, InjOn (⇑D) (closedStar R v))
    (hΩ : IsOpen Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (hTfin : T.faces.Finite)
    (hTspace : T.space = D.domain) (hTstar : StarInj T (⇑D)) {ε : ℝ} (hε : 0 < ε)
    (hconvV : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → z ∈ ⇑ec '' V) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ → StarInj T (regionGluedMap D ec R φ Rc) := by
  have : Finite R.faces := hRfin.to_subtype
  have : Finite T.faces := hTfin.to_subtype
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hsrc : ∀ x ∈ Rc.space, D x ∈ ec.source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := fun x hx =>
    simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hinj₀ : ∀ v ∈ R.vertices,
      InjOn (simplicialMap R (fun v => ec (D v))) (closedStar R v) := by
    intro v hv x hx y hy hxy
    have hxR : x ∈ Rc.space := hRsp ▸ closedStar_subset_space R v hx
    have hyR : y ∈ Rc.space := hRsp ▸ closedStar_subset_space R v hy
    rw [hlin' x hxR, hlin' y hyR] at hxy
    exact hinjR v hv hx hy (ec.injOn (hsrc x hxR) (hsrc y hyR) hxy)
  obtain ⟨δR, hδR, hδRinj⟩ :=
    exists_injOn_closedStar_of_small_vertex_perturbation R (fun v => ec (D v)) hinj₀
  set τ₀ : ℝ := min δR ε
  have hτ₀pos : 0 < τ₀ := lt_min hδR hε
  have hRcc : IsClosed Rc.space := hRsp ▸ (isPolyhedron_space R).isCompact.isClosed
  have hKc : closure (Rc.space \ Ac.space) ⊆ Ω :=
    closure_sdiff_subset_of_frontier_cover hRcc hNb hNbfr hNbA
  have hclose : ∀ {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
      {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {τ : ℝ},
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ →
        ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ec (D x)) < τ := by
    intro Bv φ τ hadm x hx
    rw [← hlin' x hx]
    exact dist_simplicialMap_lt_of_dist_vertices_lt R hadm.2.2.1 (hRsp ▸ hx)
  have hfixA : ∀ {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
      {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {τ : ℝ},
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ →
        ∀ x ∈ Ac.space, simplicialMap R φ x = ec (D x) := by
    intro Bv φ τ hadm x hx
    have hxR : x ∈ Rc.space := by
      obtain ⟨t, ht, hxt⟩ := Ac.mem_space_iff.mp hx
      exact Rc.convexHull_subset_space (hAR ht) hxt
    rw [hsub.simplicialMap_eqOn_of_eqOn_vertices hAR (ψ := fun v => ec (D v))
      (fun v hv hvA => hadm.2.2.2.1 v hv hvA) hx]
    exact hlin' x hxR
  let P : (EuclideanSpace ℝ (Fin 2) → M) → Prop := fun g =>
    ∃ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ₀ ∧ g = regionGluedMap D ec R φ Rc
  have hmapsP : ∀ {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
      {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)},
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ₀ →
        MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V) := fun hadm x hx =>
    hconvV x hx _ ((hclose hadm x hx).trans_le (min_le_right _ _))
  have hlocal : ∀ z ∈ T.space, ∃ G : Set (EuclideanSpace ℝ (Fin 2)), IsOpen G ∧ z ∈ G ∧
      ∀ g, P g → InjOn g (T.space ∩ G) := by
    intro z hz
    rw [hTspace] at hz
    by_cases hzΩ : z ∈ Ω
    · have hzR : z ∈ R.space := hRsp ▸ hΩR ⟨hz, hzΩ⟩
      obtain ⟨w, hw, G₁, hG₁o, hzG₁, hG₁sub⟩ := exists_isOpen_inter_space_subset_closedStar R hzR
      refine ⟨Ω ∩ G₁, hΩ.inter hG₁o, ⟨hzΩ, hzG₁⟩, ?_⟩
      rintro g ⟨Bv, φ, hadm, rfl⟩ x hx y hy hxy
      rw [hTspace] at hx hy
      have hxR : x ∈ Rc.space := hΩR ⟨hx.1, hx.2.1⟩
      have hyR : y ∈ Rc.space := hΩR ⟨hy.1, hy.2.1⟩
      have hxS : x ∈ closedStar R w := hG₁sub ⟨hx.2.2, hRsp ▸ hxR⟩
      have hyS : y ∈ closedStar R w := hG₁sub ⟨hy.2.2, hRsp ▸ hyR⟩
      have hpx := (regionGluedMap_chart_of_mem D ec hVs R Rc φ (hmapsP hadm) hxR).2
      have hpy := (regionGluedMap_chart_of_mem D ec hVs R Rc φ (hmapsP hadm) hyR).2
      have hpxy : simplicialMap R φ x = simplicialMap R φ y := by
        rw [← hpx, ← hpy, hxy]
      exact hδRinj φ (fun v hv => (hadm.2.2.1 v hv).trans_le (min_le_left _ _)) w hw hxS hyS hpxy
    · have hzK : z ∉ closure (Rc.space \ Ac.space) := fun h => hzΩ (hKc h)
      obtain ⟨U, hU, hUinj⟩ := hloc z hz
      obtain ⟨O, hOo, hzO, hOU⟩ := mem_nhdsWithin.mp hU
      refine ⟨(closure (Rc.space \ Ac.space))ᶜ ∩ O, isClosed_closure.isOpen_compl.inter hOo,
        ⟨hzK, hzO⟩, ?_⟩
      rintro g ⟨Bv, φ, hadm, rfl⟩
      rw [hTspace]
      have heq : EqOn (⇑D) (regionGluedMap D ec R φ Rc)
          (D.domain ∩ ((closure (Rc.space \ Ac.space))ᶜ ∩ O)) := by
        rintro x ⟨hxD, hxK, -⟩
        by_cases hxR : x ∈ Rc.space
        · have hxA : x ∈ Ac.space := by
            by_contra hxA
            exact hxK (subset_closure ⟨hxR, hxA⟩)
          rw [regionGluedMap_of_mem D ec R φ hxR, hfixA hadm x hxA, ec.left_inv (hsrc x hxR)]
        · rw [regionGluedMap_of_notMem D ec R Rc φ hxR]
      refine (hUinj.mono ?_).congr heq
      rintro x ⟨hxD, -, hxO⟩
      exact hOU ⟨hxO, hxD⟩
  have hDc : ContinuousOn (⇑D) T.space := hTspace ▸ D.continuousOn
  obtain ⟨m, hm, hmT⟩ := starInj_of_forall_injOn_nhds T hDc hTstar P hlocal
  have hRcomp : IsCompact Rc.space := hRsp ▸ (isPolyhedron_space R).isCompact
  have hK₁ : IsCompact (⇑ec '' (⇑D '' Rc.space)) :=
    (hRcomp.image_of_continuousOn (D.continuousOn.mono hRdom)).image_of_continuousOn
      (ec.continuousOn.mono fun _ ⟨x, hx, hxy⟩ => hxy ▸ hsrc x hx)
  have hK₁t : ⇑ec '' (⇑D '' Rc.space) ⊆ ec.target := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ec.map_source (hsrc x hx)
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := OpenPartialHomeomorph.exists_pos_dist_symm_lt ec hK₁ hK₁t hm
  refine ⟨min τ₀ τ₁, lt_min hτ₀pos hτ₁, fun Bv φ hadm => ?_⟩
  have hadm₀ : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ₀ := hadm.mono (min_le_left _ _)
  refine hmT _ ⟨Bv, φ, hadm₀, rfl⟩ fun x hx => ?_
  rw [hTspace] at hx
  by_cases hxR : x ∈ Rc.space
  · have hk : ec (D x) ∈ ⇑ec '' (⇑D '' Rc.space) := mem_image_of_mem ec (mem_image_of_mem D hxR)
    have h1 := (hτ₁' _ hk _ ((hclose hadm x hxR).trans_le (min_le_right _ _))).2
    rw [regionGluedMap_of_mem D ec R φ hxR]
    rwa [ec.left_inv (hsrc x hxR)] at h1
  · rw [regionGluedMap_of_notMem D ec R Rc φ hxR, dist_self]
    exact hm

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionStarInj.lean ======
