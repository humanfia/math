-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskBoundaryPseudoIsotopy.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ArcFamilyPseudoIsotopy.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CellularDiskPseudoIsotopy.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FourSpokePseudoIsotopy.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FourSpokePseudoIsotopySquare.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCylinderUntwisting.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34UntwistedCrossingDiagram.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBoundaryExtension
import Submission.DG.Topology.PiecewiseLinear.Section34PeriodicLateralExtension
import Submission.DG.Topology.PiecewiseLinear.BallMarkedExtension
import Submission.DG.Topology.PiecewiseLinear.CircleAnnulusIsotopy
import Submission.DG.Topology.PiecewiseLinear.FiniteGluing
import Submission.DG.Topology.PiecewiseLinear.FourSpokeSectorFrontier
import Submission.DG.Topology.PiecewiseLinear.FourSpokeSquareWitness
import Submission.DG.Topology.PiecewiseLinear.CylindricalDiagram

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskBoundaryPseudoIsotopy.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_PL_disk_pseudoisotopy_with_prescribed_side
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {u : E → E} (hu : IsPLHomeomorphOn u D D) {φ : E × ℝ → E × ℝ}
    (hφ : IsPLHomeomorphOn φ ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
      ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1))
    (hφ₀ : ∀ x ∈ r '' stdSimplexBoundary 2, φ (x, 0) = (x, 0))
    (hφ₁ : ∀ x ∈ r '' stdSimplexBoundary 2, φ (x, 1) = (u x, 1)) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (D ×ˢ Icc (0 : ℝ) 1) (D ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ D, Φ (x, 0) = (x, 0)) ∧ (∀ x ∈ D, Φ (x, 1) = (u x, 1)) ∧
      EqOn Φ φ ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) := by
  classical
  let _ : DecidableEq E := Classical.decEq _
  let J := r '' stdSimplexBoundary 2
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hJ : IsPolyhedron J := hr.isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hJD : J ⊆ D := (image_mono (s := stdSimplexBoundary 2)
    (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have huJ : u '' J = J := by
    have h := (hr.trans hu).image_stdSimplexBoundary_congr hr
    rwa [image_comp] at h
  have husing : IsPolyhedron ({1} : Set ℝ) := (isHPolytope_singleton 1).isPolyhedron
  have hzero := isPolyhedron_prod_singleton hD.isPolyhedron 0
  have hone := isPolyhedron_prod_singleton hD.isPolyhedron 1
  have hdis : Disjoint (D ×ˢ ({0} : Set ℝ)) (D ×ˢ ({1} : Set ℝ)) := by
    exact disjoint_left.mpr fun x hx hy => zero_ne_one (hx.2.symm.trans hy.2)
  obtain ⟨c, hc, hc₀, hc₁⟩ := exists_isPLHomeomorphOn_union hzero hone
    hzero.isPLHomeomorphOn_id (hu.prodMap husing.isPLHomeomorphOn_id)
    (by rw [hdis.inter_eq]; exact eqOn_empty _ _)
    (by rw [hdis.inter_eq]; exact surjOn_empty _ _)
  have hc0 (x : E) (hx : x ∈ D) : c (x, 0) = (x, 0) := hc₀ ⟨hx, rfl⟩
  have hc1 (x : E) (hx : x ∈ D) : c (x, 1) = (u x, 1) := hc₁ ⟨hx, rfl⟩
  rw [← prod_union, singleton_union] at hc
  have hcaps := hzero.union hone
  rw [← prod_union, singleton_union] at hcaps
  have hside := hJ.prod (show IsPolyhedron (Icc (0 : ℝ) 1) from
    isHPolytope_Icc.isPolyhedron)
  have hcompat : EqOn c φ ((D ×ˢ ({0, 1} : Set ℝ)) ∩ (J ×ˢ Icc (0 : ℝ) 1)) := by
    intro x hx
    rcases hx.1.2 with hz | ho
    · have heq : x = (x.1, 0) := Prod.ext rfl hz
      rw [heq, hc0 x.1 hx.1.1, hφ₀ x.1 hx.2.1]
    · have heq : x = (x.1, 1) := Prod.ext rfl ho
      rw [heq, hc1 x.1 hx.1.1, hφ₁ x.1 hx.2.1]
  have hsurj : SurjOn c ((D ×ˢ ({0, 1} : Set ℝ)) ∩ (J ×ˢ Icc (0 : ℝ) 1))
      ((D ×ˢ ({0, 1} : Set ℝ)) ∩ (J ×ˢ Icc (0 : ℝ) 1)) := by
    intro z hz
    rcases hz.1.2 with hz0 | hz1
    · refine ⟨(z.1, 0), ⟨⟨hz.1.1, Or.inl rfl⟩, hz.2.1, by norm_num⟩, ?_⟩
      exact (hc0 z.1 hz.1.1).trans (Prod.ext rfl hz0.symm)
    · obtain ⟨x, hx, hux⟩ := huJ.symm.subset hz.2.1
      refine ⟨(x, 1), ⟨⟨hJD hx, Or.inr rfl⟩, hx, by norm_num⟩, ?_⟩
      exact (hc1 x (hJD hx)).trans (Prod.ext hux hz1.symm)
  obtain ⟨b, hb, hbcap, hbside⟩ :=
    exists_isPLHomeomorphOn_union hcaps hside hc hφ hcompat hsurj
  obtain ⟨K, hKfin, hKspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ hD
  have hKbd : (boundaryComplex 2 K).space = J :=
    (hr.image_stdSimplexBoundary_eq_boundaryComplex K hKspace).symm
  have hprism := isPLBall_three_prod hD (isPLBall_Icc (zero_lt_one' ℝ))
  obtain ⟨L, hLfin, hLspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 3 L.space := hLspace.symm ▸ hprism
  have hbd := boundaryComplex_space_prism K hK (zero_lt_one' ℝ) L
    (hLspace.trans (congrArg (· ×ˢ Icc (0 : ℝ) 1) hKspace.symm))
  rw [hKspace, hKbd] at hbd
  have hbb : IsPLHomeomorphOn b (boundaryComplex 3 L).space
      (boundaryComplex 3 L).space := by rw [hbd]; exact hb
  obtain ⟨Φ, hΦ, hΦb⟩ := exists_isPLHomeomorphOn_of_boundaryComplex L L hL hL hbb
  rw [hLspace] at hΦ
  rw [hbd] at hΦb
  refine ⟨Φ, hΦ, ?_, ?_, fun z hz => (hΦb (Or.inr hz)).trans (hbside hz)⟩
  · intro x hx
    have hc : (x, (0 : ℝ)) ∈ D ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inl rfl⟩
    exact (hΦb (Or.inl hc)).trans ((hbcap hc).trans (hc0 x hx))
  · intro x hx
    have hc : (x, (1 : ℝ)) ∈ D ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inr rfl⟩
    exact (hΦb (Or.inl hc)).trans ((hbcap hc).trans (hc1 x hx))

theorem exists_PL_disk_family_pseudoisotopy_with_prescribed_sides
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {D : ι → Set E} {r : ι → (Fin 3 → ℝ) → E}
    (hr : ∀ i, IsPLHomeomorphOn (r i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hinter : ∀ i j, i ≠ j → D i ∩ D j ⊆ r i '' stdSimplexBoundary 2)
    {u : E → E} (hu : ∀ i, IsPLHomeomorphOn u (D i) (D i)) {φ : E × ℝ → E × ℝ}
    (hφ : IsPLHomeomorphOn φ ((⋃ i, r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
      ((⋃ i, r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1))
    (hφrim : ∀ i, φ '' ((r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) =
      (r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1)
    (hφ₀ : ∀ x ∈ ⋃ i, r i '' stdSimplexBoundary 2, φ (x, 0) = (x, 0))
    (hφ₁ : ∀ x ∈ ⋃ i, r i '' stdSimplexBoundary 2, φ (x, 1) = (u x, 1)) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ ((⋃ i, D i) ×ˢ Icc (0 : ℝ) 1)
        ((⋃ i, D i) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ⋃ i, D i, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ ⋃ i, D i, Φ (x, 1) = (u x, 1)) ∧
      EqOn Φ φ ((⋃ i, r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ i, Φ '' (D i ×ˢ Icc (0 : ℝ) 1) = D i ×ˢ Icc (0 : ℝ) 1 := by
  classical
  let J : ι → Set E := fun i => r i '' stdSimplexBoundary 2
  have hJ (i : ι) : IsPolyhedron (J i) :=
    (hr i).isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hJD (i : ι) : J i ⊆ D i :=
    (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      (fun _ hx => hx.1)).trans (hr i).image_eq.subset
  have hsub (i : ι) : J i ×ˢ Icc (0 : ℝ) 1 ⊆ (⋃ i, J i) ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono_left (subset_iUnion J i)
  have hφi (i : ι) : IsPLHomeomorphOn φ (J i ×ˢ Icc (0 : ℝ) 1)
      (J i ×ˢ Icc (0 : ℝ) 1) := by
    have h := hφ.restrict ((hJ i).prod isHPolytope_Icc.isPolyhedron) (hsub i)
    rwa [hφrim i] at h
  choose Ψ hΨ hΨ₀ hΨ₁ hfix using fun i =>
    exists_PL_disk_pseudoisotopy_with_prescribed_side (hr i) (hu i) (hφi i)
      (fun x hx => hφ₀ x (mem_iUnion.mpr ⟨i, hx⟩))
      (fun x hx => hφ₁ x (mem_iUnion.mpr ⟨i, hx⟩))
  have hmeet (i j : ι) (hij : i ≠ j) :
      (D i ×ˢ Icc (0 : ℝ) 1) ∩ (D j ×ˢ Icc (0 : ℝ) 1) =
        (J i ×ˢ Icc (0 : ℝ) 1) ∩ (J j ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · exact fun x hx => ⟨⟨hinter i j hij ⟨hx.1.1, hx.2.1⟩, hx.1.2⟩,
        hinter j i hij.symm ⟨hx.2.1, hx.1.1⟩, hx.2.2⟩
    · exact inter_subset_inter (prod_mono_left (hJD i)) (prod_mono_left (hJD j))
  have hcompat (i j : ι) : EqOn (Ψ i) (Ψ j)
      ((D i ×ˢ Icc (0 : ℝ) 1) ∩ (D j ×ˢ Icc (0 : ℝ) 1)) := by
    rcases eq_or_ne i j with rfl | hij
    · exact fun _ _ => rfl
    · rw [hmeet i j hij]
      exact fun _ hx => (hfix i hx.1).trans (hfix j hx.2).symm
  have hmeetImage (i j : ι) :
      Ψ i '' ((D i ×ˢ Icc (0 : ℝ) 1) ∩ (D j ×ˢ Icc (0 : ℝ) 1)) =
        (D i ×ˢ Icc (0 : ℝ) 1) ∩ (D j ×ˢ Icc (0 : ℝ) 1) := by
    rcases eq_or_ne i j with rfl | hij
    · rw [inter_self]
      exact (hΨ i).image_eq
    · rw [hmeet i j hij, ((hfix i).mono inter_subset_left).image_eq,
        hφ.bijOn.injOn.image_inter (hsub i) (hsub j), hφrim i, hφrim j]
  obtain ⟨Φ, hΦ, hΦi⟩ := exists_isPLHomeomorphOn_iUnion
    (fun i => (show IsPLBall 2 (D i) from ⟨r i, hr i⟩).isPolyhedron.prod
      isHPolytope_Icc.isPolyhedron) hΨ hcompat hmeetImage
  rw [← iUnion_prod_const] at hΦ
  refine ⟨Φ, hΦ, ?_, ?_, ?_, fun i => (hΦi i).image_eq.trans (hΨ i).image_eq⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hΦi i ⟨hi, by norm_num⟩).trans (hΨ₀ i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hΦi i ⟨hi, by norm_num⟩).trans (hΨ₁ i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    exact (hΦi i ⟨hJD i hi, hx.2⟩).trans (hfix i ⟨hi, hx.2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskBoundaryPseudoIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ArcFamilyPseudoIsotopy.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_PL_arc_family_pseudoisotopy
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {A : ι → Set E} {γ : ι → ℝ → E}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1) (A i))
    (hinter : ∀ i j, i ≠ j → A i ∩ A j ⊆ {γ i 0, γ i 1})
    {u : E → E} (hu : ∀ i, IsPLHomeomorphOn u (A i) (A i))
    (hzero : ∀ i, u (γ i 0) = γ i 0) (hone : ∀ i, u (γ i 1) = γ i 1) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ ((⋃ i, A i) ×ˢ Icc (0 : ℝ) 1)
        ((⋃ i, A i) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ⋃ i, A i, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ ⋃ i, A i, Φ (x, 1) = (u x, 1)) ∧
      (∀ i, Φ '' (A i ×ˢ Icc (0 : ℝ) 1) = A i ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (γ i 0, t) = (γ i 0, t) ∧ Φ (γ i 1, t) = (γ i 1, t) := by
  choose Ψ hΨ hΨ0 hΨ1 hΨleft hΨright using fun i =>
    exists_isPLHomeomorphOn_arc_prod_of_fixed_endpoints (hγ i) (hu i) (hzero i) (hone i)
  have hpoly (i : ι) : IsPolyhedron (A i ×ˢ Icc (0 : ℝ) 1) :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (hγ i)).isPolyhedron.prod
      isHPolytope_Icc.isPolyhedron
  have hfix (i j : ι) (hij : i ≠ j) : EqOn (Ψ i) id
      ((A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1)) := by
    rintro ⟨x, t⟩ ⟨⟨hxi, ht⟩, hxj, -⟩
    rcases hinter i j hij ⟨hxi, hxj⟩ with hx | hx
    · change x = γ i 0 at hx
      simpa only [hx, id_eq] using hΨleft i t ht
    · change x = γ i 1 at hx
      simpa only [hx, id_eq] using hΨright i t ht
  have hcompat (i j : ι) : EqOn (Ψ i) (Ψ j)
      ((A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1)) := by
    rcases eq_or_ne i j with rfl | hij
    · exact fun _ _ => rfl
    · exact fun _ hx => (hfix i j hij hx).trans (hfix j i hij.symm ⟨hx.2, hx.1⟩).symm
  have hmeet (i j : ι) :
      Ψ i '' ((A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1)) =
        (A i ×ˢ Icc (0 : ℝ) 1) ∩ (A j ×ˢ Icc (0 : ℝ) 1) := by
    rcases eq_or_ne i j with rfl | hij
    · rw [inter_self]
      exact (hΨ i).image_eq
    · exact (hfix i j hij).image_eq.trans (image_id _)
  obtain ⟨Φ, hΦ, hΦi⟩ := exists_isPLHomeomorphOn_iUnion hpoly hΨ hcompat hmeet
  rw [← iUnion_prod_const] at hΦ
  refine ⟨Φ, hΦ, ?_, ?_, fun i => (hΦi i).image_eq.trans (hΨ i).image_eq, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hΦi i ⟨hi, by norm_num⟩).trans (hΨ0 i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (hΦi i ⟨hi, by norm_num⟩).trans (hΨ1 i x hi)
  · intro i t ht
    exact ⟨(hΦi i ⟨(hγ i).bijOn.mapsTo (by norm_num), ht⟩).trans (hΨleft i t ht),
      (hΦi i ⟨(hγ i).bijOn.mapsTo (by norm_num), ht⟩).trans (hΨright i t ht)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ArcFamilyPseudoIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CellularDiskPseudoIsotopy.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_PL_cellular_disk_pseudoisotopy
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] [Finite κ] {D : ι → Set E} {r : ι → (Fin 3 → ℝ) → E}
    (hr : ∀ i, IsPLHomeomorphOn (r i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hinter : ∀ i j, i ≠ j → D i ∩ D j ⊆ r i '' stdSimplexBoundary 2)
    {A : κ → Set E} {γ : κ → ℝ → E}
    (hγ : ∀ e, IsPLHomeomorphOn (γ e) (Icc 0 1) (A e))
    (hAinter : ∀ e f, e ≠ f → A e ∩ A f ⊆ {γ e 0, γ e 1})
    (edges : ι → Finset κ)
    (hboundary : ∀ i, r i '' stdSimplexBoundary 2 = ⋃ e ∈ edges i, A e)
    (hincident : ∀ e, ∃ i, e ∈ edges i)
    {u : E → E} (hu : ∀ i, IsPLHomeomorphOn u (D i) (D i))
    (huA : ∀ e, IsPLHomeomorphOn u (A e) (A e))
    (hzero : ∀ e, u (γ e 0) = γ e 0) (hone : ∀ e, u (γ e 1) = γ e 1) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ ((⋃ i, D i) ×ˢ Icc (0 : ℝ) 1)
        ((⋃ i, D i) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ⋃ i, D i, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ ⋃ i, D i, Φ (x, 1) = (u x, 1)) ∧
      (∀ i, Φ '' (D i ×ˢ Icc (0 : ℝ) 1) = D i ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ e, Φ '' (A e ×ˢ Icc (0 : ℝ) 1) = A e ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (γ e 0, t) = (γ e 0, t) ∧ Φ (γ e 1, t) = (γ e 1, t) := by
  have hgraph : (⋃ i, r i '' stdSimplexBoundary 2) = ⋃ e, A e := by
    apply Subset.antisymm
    · refine iUnion_subset fun i => ?_
      rw [hboundary i]
      exact iUnion₂_subset fun e _ => subset_iUnion A e
    · refine iUnion_subset fun e => ?_
      obtain ⟨i, hi⟩ := hincident e
      intro x hx
      apply mem_iUnion.mpr
      exact ⟨i, (hboundary i).symm.subset (mem_iUnion₂.mpr ⟨e, hi, hx⟩)⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨA, hΨends⟩ :=
    exists_PL_arc_family_pseudoisotopy hγ hAinter huA hzero hone
  have hΨrim (i : ι) : Ψ '' ((r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) =
      (r i '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1 := by
    rw [hboundary i]
    simp only [iUnion_prod_const, image_iUnion, hΨA]
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦΨ, hΦD⟩ :=
    exists_PL_disk_family_pseudoisotopy_with_prescribed_sides hr hinter hu
      (hgraph.symm ▸ hΨ) hΨrim (hgraph.symm ▸ hΨ0) (hgraph.symm ▸ hΨ1)
  rw [hgraph] at hΦΨ
  refine ⟨Φ, hΦ, hΦ0, hΦ1, hΦD, ?_, ?_⟩
  · intro e
    exact (hΦΨ.mono (prod_mono (subset_iUnion A e) Subset.rfl)).image_eq.trans (hΨA e)
  · intro e t ht
    exact ⟨(hΦΨ ⟨mem_iUnion.mpr ⟨e, (hγ e).bijOn.mapsTo (by norm_num)⟩, ht⟩).trans
      (hΨends e t ht).1,
      (hΦΨ ⟨mem_iUnion.mpr ⟨e, (hγ e).bijOn.mapsTo (by norm_num)⟩, ht⟩).trans
        (hΨends e t ht).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CellularDiskPseudoIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FourSpokePseudoIsotopy.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Schoenflies

private theorem image_arc_eq_of_preserves_fixed_pairs
    {S A : Set Plane} (hS : IsPLSphere 1 S) {p q : Plane}
    (hA : IsArcBetween A p q) (hAS : A ⊆ S) {u : Plane → Plane}
    (hu : PreservesArcsAtFixedPairs S u) (hp : u p = p) (hq : u q = q) :
    u '' A = A := by
  obtain ⟨B, hcut, hAb, hBb⟩ :=
    exists_isCutPair_of_isArcBetween_subset_isPLSphere hS hA hAS
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hAb hA
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hBb hcut.snd
  exact hu A B γ δ hγ hδ (hδ0.trans hγ0.symm) (hδ1.trans hγ1.symm)
    hcut.union_eq (by simpa only [hγ0, hγ1] using hcut.inter_eq)
    (by simpa only [hγ0] using hp) (by simpa only [hγ1] using hq)

private theorem image_disk_eq_of_preserves_frontier
    {D S : Set Plane} {u : Plane → Plane} (hu : IsPLHomeomorphOn u D D)
    (hS : IsPLBall 2 S) (hSD : S ⊆ D) (hfront : u '' frontier S = frontier S) :
    u '' S = S := by
  obtain ⟨r, hr⟩ := hS
  have hru := hr.trans (hu.restrict (IsPLBall.isPolyhedron ⟨r, hr⟩) hSD)
  have himage : IsPLBall 2 (u '' S) := ⟨u ∘ r, hru⟩
  have hfr : frontier (u '' S) = frontier S := by
    rw [← hru.image_stdSimplexBoundary_eq_frontier, image_comp,
      hr.image_stdSimplexBoundary_eq_frontier, hfront]
  calc
    u '' S = closure (inside (frontier (u '' S))) := by
      rw [← himage.interior_eq_inside_frontier, himage.closure_interior]
    _ = S := by
      rw [hfr, ← (show IsPLBall 2 S from ⟨r, hr⟩).interior_eq_inside_frontier,
        (show IsPLBall 2 S from ⟨r, hr⟩).closure_interior]

private theorem four_boundary_arcs_inter
    {D A₁ A₂ : Set Plane} {v : Fin 4 → Plane} {α : Fin 4 → Set Plane}
    (hcut : IsCutPair (frontier D) (v 0) (v 2) A₁ A₂)
    (hα : ∀ i, IsArcBetween (α i) (v i) (v (i + 1)))
    (h01 : α 0 ∪ α 1 = A₁) (h01i : α 0 ∩ α 1 = {v 1})
    (h23 : α 2 ∪ α 3 = A₂) (h23i : α 2 ∩ α 3 = {v 3}) :
    ∀ i j, i ≠ j → α i ∩ α j ⊆ {v i, v (i + 1)} := by
  have hcross : (α 0 ∪ α 1) ∩ (α 2 ∪ α 3) = {v 0, v 2} := by
    rw [h01, h23, hcut.inter_eq]
  have h0 : v 0 ∈ α 0 := (hα 0).left_mem
  have h1 : v 1 ∈ α 0 := (hα 0).right_mem
  have h2 : v 2 ∈ α 1 := (hα 1).right_mem
  have h2' : v 2 ∈ α 2 := (hα 2).left_mem
  have h3 : v 3 ∈ α 2 := (hα 2).right_mem
  have h4 : v 0 ∈ α 3 := (hα 3).right_mem
  intro i j hij x hx
  have h01x : x ∈ α 0 → x ∈ α 1 → x = v 1 := fun h k => h01i.subset ⟨h, k⟩
  have h23x : x ∈ α 2 → x ∈ α 3 → x = v 3 := fun h k => h23i.subset ⟨h, k⟩
  have hcx : (x ∈ α 0 ∨ x ∈ α 1) → (x ∈ α 2 ∨ x ∈ α 3) →
      x = v 0 ∨ x = v 2 := fun h k => hcross.subset ⟨h, k⟩
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  all_goals norm_num only [Fin.reduceAdd, mem_insert_iff, mem_singleton_iff]
  all_goals
    simp only [mem_inter_iff] at hx
    aesop

theorem exists_PL_four_spoke_disk_pseudoisotopy
    {D A₁ A₂ : Set Plane} {c : Plane} {T : Fin 4 → Set Plane} {v : Fin 4 → Plane}
    (hD : IsPLBall 2 D) (hT : ∀ i, IsPLBall 1 (T i))
    (harc : ∀ i, IsArcBetween (T i) c (v i)) (hTD : ∀ i, T i ⊆ D)
    (hTf : ∀ i, T i ∩ frontier D = {v i})
    (hTT : ∀ i j, i ≠ j → T i ∩ T j = {c})
    (hcut : IsCutPair (frontier D) (v 0) (v 2) A₁ A₂)
    (hv1 : v 1 ∈ A₁) (hv3 : v 3 ∈ A₂)
    {u : Plane → Plane} (hu : IsPLHomeomorphOn u D D)
    (huT : ∀ i, u '' T i = T i) (huv : ∀ i, u (v i) = v i) :
    ∃ Φ : Plane × ℝ → Plane × ℝ,
      IsPLHomeomorphOn Φ (D ×ˢ Icc (0 : ℝ) 1) (D ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ D, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ D, Φ (x, 1) = (u x, 1)) ∧
      (∀ i, Φ '' (T i ×ˢ Icc (0 : ℝ) 1) = T i ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (c, t) = (c, t)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Φ (v i, t) = (v i, t) := by
  classical
  have hvne : ∀ i j : Fin 4, i ≠ j → v i ≠ v j := by
    intro i j hij heq
    have hm : v i ∈ T i ∩ T j :=
      ⟨(harc i).right_mem, heq ▸ (harc j).right_mem⟩
    exact ne_of_isArcBetween (harc i) ((hTT i j hij).subset hm).symm
  have huc : u c = c := by
    apply (hTT 0 1 (by decide)).subset
    exact ⟨(huT 0).subset ⟨c, (harc 0).left_mem, rfl⟩,
      (huT 1).subset ⟨c, (harc 1).left_mem, rfl⟩⟩
  have hvf (i : Fin 4) : v i ∈ frontier D := ((hTf i).symm.subset rfl).2
  have huf : u '' frontier D = frontier D := by
    obtain ⟨r, hr⟩ := hD
    rw [← hr.image_stdSimplexBoundary_eq_frontier, ← image_comp]
    exact (hr.trans hu).image_stdSimplexBoundary_congr hr
  have hpres : PreservesArcsAtFixedPairs (frontier D) u :=
    preservesArcsAtFixedPairs_of_three_fixed
      (by
        simpa only [huf] using hu.restrict hD.isPLSphere_frontier.isPolyhedron
          hD.isPolyhedron.isCompact.isClosed.frontier_subset)
      (hvf 0) (hvf 1) (hvf 2) (hvne 0 1 (by decide))
      (hvne 0 2 (by decide)) (hvne 1 2 (by decide)) (huv 0) (huv 1) (huv 2)
  obtain ⟨α, hα, h01, h01i, h23, h23i⟩ :=
    exists_boundary_arcs_of_isCutPair hcut hv1 hv3 hvne
  have hαf (i : Fin 4) : α i ⊆ frontier D := by
    fin_cases i
    · exact (h01 ▸ subset_union_left).trans hcut.fst_subset
    · exact (h01 ▸ subset_union_right).trans hcut.fst_subset
    · exact (h23 ▸ subset_union_left).trans hcut.snd_subset
    · exact (h23 ▸ subset_union_right).trans hcut.snd_subset
  have hαb (i : Fin 4) : IsPLBall 1 (α i) :=
    isPLBall_of_isArc_subset_isPLSphere hD.isPLSphere_frontier (hα i).isArc (hαf i)
  have huα (i : Fin 4) : u '' α i = α i :=
    image_arc_eq_of_preserves_fixed_pairs hD.isPLSphere_frontier (hα i) (hαf i)
      hpres (huv i) (huv (i + 1))
  obtain ⟨hS, hcover, hinter⟩ := fourSpokeSector_spec hD hT harc hTD hTf hTT
    hcut hv1 hv3 hα h01 h01i h23 h23i
  have hfour (B : Fin 4 → Set Plane) : (⋃ i, B i) = B 0 ∪ B 1 ∪ (B 2 ∪ B 3) := by
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  have hSD : (⋃ i, fourSpokeSector T α i) = D := (hfour _).trans hcover
  have hsub (i : Fin 4) : fourSpokeSector T α i ⊆ D :=
    hSD ▸ subset_iUnion (fourSpokeSector T α) i
  have huS (i : Fin 4) : u '' fourSpokeSector T α i = fourSpokeSector T α i := by
    apply image_disk_eq_of_preserves_frontier hu (hS i).1 (hsub i)
    rw [(hS i).2, image_union, image_union, huT, huT, huα]
  have hthin : interior (⋃ i, T i) = ∅ :=
    interior_iUnion_eq_empty_of_finite (fun i => (hT i).isPolyhedron.isClosed)
      fun i => (hT i).interior_eq_empty_of_lt_finrank (by simp)
  have hSinter (i j : Fin 4) (hij : i ≠ j) :
      fourSpokeSector T α i ∩ fourSpokeSector T α j ⊆ frontier (fourSpokeSector T α i) := by
    have hempty : interior (fourSpokeSector T α i) ∩
        interior (fourSpokeSector T α j) = ∅ := by
      rw [← interior_inter]
      exact subset_empty_iff.mp (hthin ▸ interior_mono (hinter i j hij))
    intro x hx
    refine ⟨subset_closure hx.1, fun hxi => ?_⟩
    have hxcl := isOpen_interior.inter_closure
      ⟨hxi, (hS j).1.closure_interior.symm ▸ hx.2⟩
    simp only [hempty, closure_empty, mem_empty_iff_false] at hxcl
  choose r hr using fun i => (hS i).1
  choose γ hγ hγ0 hγ1 using fun i =>
    exists_isPLHomeomorphOn_Icc_of_isArcBetween (hT i) (harc i)
  choose δ hδ hδ0 hδ1 using fun i =>
    exists_isPLHomeomorphOn_Icc_of_isArcBetween (hαb i) (hα i)
  let A : Fin 4 ⊕ Fin 4 → Set Plane := Sum.elim T α
  let ε : Fin 4 ⊕ Fin 4 → ℝ → Plane := Sum.elim γ δ
  have hε : ∀ e, IsPLHomeomorphOn (ε e) (Icc 0 1) (A e) := by
    intro e
    cases e with
    | inl i => exact hγ i
    | inr i => exact hδ i
  have hAf (i j : Fin 4) : T i ∩ α j ⊆ {v i} := by
    intro x hx
    exact (hTf i).subset ⟨hx.1, hαf j hx.2⟩
  have hαinter := four_boundary_arcs_inter hcut hα h01 h01i h23 h23i
  have hAinter : ∀ e f, e ≠ f → A e ∩ A f ⊆ {ε e 0, ε e 1} := by
    intro e f hef
    cases e with
    | inl i =>
      cases f with
      | inl j =>
        change T i ∩ T j ⊆ {γ i 0, γ i 1}
        rw [hγ0, hγ1, hTT i j (fun h => hef (congrArg Sum.inl h))]
        exact singleton_subset_iff.mpr (by simp)
      | inr j =>
        change T i ∩ α j ⊆ {γ i 0, γ i 1}
        rw [hγ0, hγ1]
        exact (hAf i j).trans (singleton_subset_iff.mpr (by simp))
    | inr i =>
      cases f with
      | inl j =>
        change α i ∩ T j ⊆ {δ i 0, δ i 1}
        rw [hδ0, hδ1]
        intro x hx
        have hxv : x = v j := hAf j i ⟨hx.2, hx.1⟩
        by_cases hij : i = j
        · exact Or.inl (hxv.trans (congrArg v hij.symm))
        · have hxαj : x ∈ α j := hxv ▸ (hα j).left_mem
          exact hαinter i j hij ⟨hx.1, hxαj⟩
      | inr j =>
        change α i ∩ α j ⊆ {δ i 0, δ i 1}
        rw [hδ0, hδ1]
        exact hαinter i j (fun h => hef (congrArg Sum.inr h))
  let edges (i : Fin 4) : Finset (Fin 4 ⊕ Fin 4) :=
    {Sum.inl i, Sum.inr i, Sum.inl (i + 1)}
  have hboundary (i : Fin 4) :
      r i '' stdSimplexBoundary 2 = ⋃ e ∈ edges i, A e := by
    rw [(hr i).image_stdSimplexBoundary_eq_frontier, (hS i).2]
    simp only [edges, Finset.set_biUnion_insert, Finset.set_biUnion_singleton,
      A, Sum.elim_inl, Sum.elim_inr, union_assoc]
  have hincident (e : Fin 4 ⊕ Fin 4) : ∃ i, e ∈ edges i := by
    cases e with
    | inl i => exact ⟨i, by simp [edges]⟩
    | inr i => exact ⟨i, by simp [edges]⟩
  have huA (e : Fin 4 ⊕ Fin 4) : IsPLHomeomorphOn u (A e) (A e) := by
    cases e with
    | inl i => simpa only [A, Sum.elim_inl, huT] using hu.restrict (hT i).isPolyhedron (hTD i)
    | inr i =>
      simpa only [A, Sum.elim_inr, huα] using hu.restrict (hαb i).isPolyhedron
        ((hαf i).trans hD.isPolyhedron.isClosed.frontier_subset)
  have hzero (e : Fin 4 ⊕ Fin 4) : u (ε e 0) = ε e 0 := by
    cases e with
    | inl i => simpa only [ε, Sum.elim_inl, hγ0] using huc
    | inr i => simpa only [ε, Sum.elim_inr, hδ0] using huv i
  have hone (e : Fin 4 ⊕ Fin 4) : u (ε e 1) = ε e 1 := by
    cases e with
    | inl i => simpa only [ε, Sum.elim_inl, hγ1] using huv i
    | inr i => simpa only [ε, Sum.elim_inr, hδ1] using huv (i + 1)
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, -, hΦA, hΦends⟩ :=
    exists_PL_cellular_disk_pseudoisotopy hr
      (fun i j hij => (hr i).image_stdSimplexBoundary_eq_frontier.symm ▸ hSinter i j hij)
      hε hAinter edges hboundary hincident
      (fun i => by simpa only [huS] using hu.restrict (hS i).1.isPolyhedron (hsub i))
      huA hzero hone
  rw [hSD] at hΦ hΦ0 hΦ1
  refine ⟨Φ, hΦ, hΦ0, hΦ1, fun i => hΦA (Sum.inl i), ?_, ?_⟩
  · intro t ht
    simpa only [ε, Sum.elim_inl, hγ0] using (hΦends (Sum.inl 0) t ht).1
  · intro i t ht
    simpa only [ε, Sum.elim_inl, hγ1] using (hΦends (Sum.inl i) t ht).2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FourSpokePseudoIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FourSpokePseudoIsotopySquare.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_PL_splice_square_pseudoisotopy_of_preserves_spokes
    {u : ℝ × ℝ → ℝ × ℝ} (hu : IsPLHomeomorphOn u spliceSquare spliceSquare)
    (huT : ∀ i, u '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i))
    (huv : ∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf i) :
    ∃ Φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ,
      IsPLHomeomorphOn Φ (spliceSquare ×ˢ Icc (0 : ℝ) 1)
        (spliceSquare ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ spliceSquare, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ spliceSquare, Φ (x, 1) = (u x, 1)) ∧
      (∀ i, Φ '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = (0, t)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ (fourSpokeModelLeaf i, t) = (fourSpokeModelLeaf i, t) := by
  let e := fourSpokePlaneEquiv
  have he : IsPLHomeomorphOn e spliceSquare fourSpokeSquare :=
    isPLHomeomorphOn_fourSpokePlaneEquiv isPLBall_spliceSquare.isPolyhedron
  have hei : IsPLHomeomorphOn e.symm fourSpokeSquare spliceSquare := by
    apply he.symm.congr
    intro x hx
    have h := congrArg e.symm (he.bijOn.invOn_invFunOn.2 hx)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h.symm
  have hback (S : Set (ℝ × ℝ)) : e.symm '' (e '' S) = S := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hxy⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hxy ▸ hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  let v := e ∘ u ∘ e.symm
  have hv : IsPLHomeomorphOn v fourSpokeSquare fourSpokeSquare :=
    (hei.trans hu).trans he
  have hvT (i : Fin 4) : v '' fourSpokeArm i = fourSpokeArm i := by
    rw [fourSpokeArm_eq_image]
    change (e ∘ u ∘ e.symm) '' (e '' _) = e '' _
    rw [image_comp, image_comp, hback, huT]
  have hvv (i : Fin 4) : v (fourSpokeLeaf i) = fourSpokeLeaf i := by
    change e (u (e.symm (e (fourSpokeModelLeaf i)))) = e (fourSpokeModelLeaf i)
    rw [e.symm_apply_apply, huv]
  obtain ⟨A₁, A₂, hcut, hv1, hv3⟩ := exists_isCutPair_fourSpokeSquare
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨT, hΨc, hΨv⟩ :=
    exists_PL_four_spoke_disk_pseudoisotopy isPLBall_fourSpokeSquare isPLBall_fourSpokeArm
      isArcBetween_fourSpokeArm fourSpokeArm_subset fourSpokeArm_inter_frontier
      (fun _ _ h => fourSpokeArm_inter h) hcut hv1 hv3 hv hvT hvv
  have hI : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let Φ := Prod.map e.symm id ∘ Ψ ∘ Prod.map e id
  have hΦ : IsPLHomeomorphOn Φ (spliceSquare ×ˢ Icc (0 : ℝ) 1)
      (spliceSquare ×ˢ Icc (0 : ℝ) 1) :=
    ((he.prodMap hI).trans hΨ).trans (hei.prodMap hI)
  refine ⟨Φ, hΦ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change Prod.map e.symm id (Ψ (e x, 0)) = (x, 0)
    rw [hΨ0 (e x) (he.bijOn.mapsTo hx)]
    simp only [Prod.map_apply, id_eq, ContinuousLinearEquiv.symm_apply_apply]
  · intro x hx
    change Prod.map e.symm id (Ψ (e x, 1)) = (u x, 1)
    rw [hΨ1 (e x) (he.bijOn.mapsTo hx)]
    simp only [Prod.map_apply, id_eq, v, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  · intro i
    change (Prod.map e.symm id ∘ Ψ ∘ Prod.map e id) '' _ = _
    rw [image_comp, image_comp, prodMap_image_prod, image_id]
    change Prod.map e.symm id '' (Ψ ''
      ((fourSpokePlaneEquiv '' segment ℝ 0 (fourSpokeModelLeaf i)) ×ˢ Icc 0 1)) = _
    rw [← fourSpokeArm_eq_image, hΨT, prodMap_image_prod, image_id, fourSpokeArm_eq_image]
    exact congrArg (· ×ˢ Icc (0 : ℝ) 1) (hback _)
  · intro t ht
    change Prod.map e.symm id (Ψ (fourSpokeCentre, t)) = (0, t)
    rw [hΨc t ht]
    simp only [Prod.map_apply, id_eq, fourSpokeCentre, e,
      ContinuousLinearEquiv.symm_apply_apply]
  · intro i t ht
    change Prod.map e.symm id (Ψ (fourSpokeLeaf i, t)) = (fourSpokeModelLeaf i, t)
    rw [hΨv i t ht]
    simp only [Prod.map_apply, id_eq, fourSpokeLeaf, e,
      ContinuousLinearEquiv.symm_apply_apply]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FourSpokePseudoIsotopySquare.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCylinderUntwisting.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsCylindricalDiagram.precomp_preserving_caps [FiniteDimensional ℝ E]
    {g : E × ℝ → F} {P : Set E} {S : Set F} (hg : IsCylindricalDiagram g P S)
    {H : E × ℝ → E × ℝ}
    (hH : IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1))
    (hcap : ∀ a ∈ ({0, 1} : Set ℝ), H '' (P ×ˢ {a}) = P ×ˢ {a}) :
    IsCylindricalDiagram (g ∘ H) P S := by
  have hlevel (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) {x : E × ℝ}
      (hx : x ∈ P ×ˢ Icc (0 : ℝ) 1) (hxa : (H x).2 = a) : x.2 = a := by
    have hmem : H x ∈ P ×ˢ {a} := ⟨(hH.bijOn.mapsTo hx).1, hxa⟩
    obtain ⟨z, hz, heq⟩ := (hcap a ha).symm.subset hmem
    have haI : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> norm_num
    have hzI : z ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.symm ▸ haI⟩
    exact (congrArg Prod.snd (hH.bijOn.injOn hx hzI heq.symm)).trans hz.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hg.isPiecewiseAffineOn.comp hH.isPiecewiseAffineOn
    rwa [inter_eq_left.mpr (show P ×ˢ Icc (0 : ℝ) 1 ⊆ H ⁻¹' (P ×ˢ Icc 0 1) from
      hH.bijOn.mapsTo)] at h
  · rw [image_comp, hH.image_eq, hg.image_eq]
  · rw [image_comp, image_comp, hcap 0 (by simp), hcap 1 (by simp)]
    exact hg.image_top_eq_bottom
  · intro x hx y hy hxy
    rcases hg.eq_or_endpoints (H x) (hH.bijOn.mapsTo hx) (H y) (hH.bijOn.mapsTo hy) hxy
      with heq | hends | hends
    · exact Or.inl (hH.bijOn.injOn hx hy heq)
    · exact Or.inr (Or.inl
        ⟨hlevel 0 (by simp) hx hends.1, hlevel 1 (by simp) hy hends.2⟩)
    · exact Or.inr (Or.inr
        ⟨hlevel 1 (by simp) hx hends.1, hlevel 0 (by simp) hy hends.2⟩)

theorem IsCylindricalDiagram.untwist_with_marked_pseudoisotopy [FiniteDimensional ℝ E]
    {g : E × ℝ → F} {P : Set E} {S : Set F} (hg : IsCylindricalDiagram g P S)
    {u : E → E} (hu : IsPLHomeomorphOn u P P)
    (hends : ∀ x ∈ P, g (x, 0) = g (u x, 1)) {H : E × ℝ → E × ℝ}
    (hH : IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1))
    (hzero : ∀ x ∈ P, H (x, 0) = (x, 0))
    (hone : ∀ x ∈ P, H (x, 1) = (u x, 1)) :
    IsCylindricalDiagram (g ∘ H) P S ∧
      (∀ x ∈ P, (g ∘ H) (x, 0) = (g ∘ H) (x, 1)) ∧
      (∀ x ∈ P, (g ∘ H) (x, 0) = g (x, 0)) ∧
      ∀ X : Set E, H '' (X ×ˢ Icc (0 : ℝ) 1) = X ×ˢ Icc (0 : ℝ) 1 →
        (g ∘ H) '' (X ×ˢ Icc (0 : ℝ) 1) = g '' (X ×ˢ Icc (0 : ℝ) 1) := by
  have hcap : ∀ a ∈ ({0, 1} : Set ℝ), H '' (P ×ˢ {a}) = P ×ˢ {a} := by
    intro a ha
    rcases ha with rfl | rfl
    · have heq : EqOn H id (P ×ˢ ({0} : Set ℝ)) := by
        rintro ⟨x, t⟩ ⟨hx, rfl⟩
        exact hzero x hx
      exact heq.image_eq.trans (image_id _)
    · have heq : EqOn H (Prod.map u id) (P ×ˢ ({1} : Set ℝ)) := by
        rintro ⟨x, t⟩ ⟨hx, rfl⟩
        exact hone x hx
      rw [heq.image_eq, prodMap_image_prod, hu.image_eq, image_id]
  refine ⟨hg.precomp_preserving_caps hH hcap, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Function.comp_apply, hzero x hx, hone x hx, hends x hx]
  · intro x hx
    rw [Function.comp_apply, hzero x hx]
  · intro X hX
    rw [image_comp, hX]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCylinderUntwisting.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34UntwistedCrossingDiagram.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsCylindricalDiagram.exists_untwisted_four_spoke_diagram
    {g : (ℝ × ℝ) × ℝ → E} {S : Set E} (hg : IsCylindricalDiagram g spliceSquare S)
    {u : ℝ × ℝ → ℝ × ℝ} (hu : IsPLHomeomorphOn u spliceSquare spliceSquare)
    (hends : ∀ x ∈ spliceSquare, g (x, 0) = g (u x, 1))
    (hspokes : ∀ i, u '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i))
    (hleaves : ∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf i) :
    ∃ f : (ℝ × ℝ) × ℝ → E, IsCylindricalDiagram f spliceSquare S ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      (∀ x ∈ spliceSquare, f (x, 0) = g (x, 0)) ∧
      (∀ i, f '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        g '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (0, t) = g (0, t)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, f (fourSpokeModelLeaf i, t) = g (fourSpokeModelLeaf i, t) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦT, hΦc, hΦv⟩ :=
    exists_PL_splice_square_pseudoisotopy_of_preserves_spokes hu hspokes hleaves
  obtain ⟨hnew, hnewends, hnew0, hnewimages⟩ :=
    hg.untwist_with_marked_pseudoisotopy hu hends hΦ hΦ0 hΦ1
  exact ⟨g ∘ Φ, hnew, hnewends, hnew0,
    fun i => hnewimages _ (hΦT i), fun t ht => congrArg g (hΦc t ht),
    fun i t ht => congrArg g (hΦv i t ht)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34UntwistedCrossingDiagram.lean ======
