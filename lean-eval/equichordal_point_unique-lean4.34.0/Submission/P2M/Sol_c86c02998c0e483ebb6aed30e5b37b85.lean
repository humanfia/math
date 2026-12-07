import Submission.P2M.Context_065ecbdce9b44e2780c69d8ba51e872a
import Submission.Theorems.Thm_Geometry_Equichordal_projective_compatible_proper_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_holomorphic_central_reversal
import Submission.Theorems.Thm_Geometry_Equichordal_affineToCP2_denseRange
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_bounded_connection_quotient
import Submission.Theorems.Thm_Geometry_Equichordal_proper_finite_map_derivedSet_image
import Mathlib.Topology.DenseEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Data.Set.Finite.Lattice
                                                                                   
                                                                                          
                                                               
                                                                            
                                                                                          
                                                                           
                                      
                                                      
                                      

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff

private theorem scalar_open_no_constant
    {M : Type*} [TopologicalSpace M] (f : M → ℂ)
    (hc : Continuous f) (ho : IsOpenMap f) :
    ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x := by
  intro x h
  have hs : ({f x} : Set ℂ) ∈ 𝓝 (f x) := by
    rw [← ho.map_nhds_eq hc.continuousAt]
    exact h
  exact not_isOpen_singleton (f x) (isOpen_iff_mem_nhds.mpr (by
    rintro y (rfl : y = f x)
    exact hs))

theorem _root_.P2M_Sol_c86c02998c0e483ebb6aed30e5b37b85.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : IsProperMap P) (hPf : ∀ y, (P ⁻¹' {y}).Finite)
    (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P))
    (hqo : IsOpenMap (T.parameter ∘ P))
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P))
    (hphaseN : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) :
    ∃ J : CP2 ≃ₜ CP2,
      Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      ∃ (X : Type) (t : TopologicalSpace X), letI := t;
        T2Space X ∧ SecondCountableTopology X ∧
        ∃ c : ChartedSpace ℂ X, letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × M,
            ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧
            range π = {p : M × M | T.phase (P p.1) = J (T.phase (P p.2)) ∧
              Filter.map (T.phase ∘ P) (𝓝 p.1) =
                Filter.map (J ∘ T.phase ∘ P) (𝓝 p.2)} ∧
            range π = derivedSet {p : M × M | T.phase (P p.1) = J (T.phase (P p.2))} ∧
            IsProperMap π ∧ (∀ y, (π ⁻¹' {y}).Finite) ∧
            (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn π U) ∧
            Injective (pointedImageGerm π) ∧
            IsProperMap (fun x => (P (π x).1, P (π x).2)) ∧
            (∀ y, ((fun x => (P (π x).1, P (π x).2)) ⁻¹' {y}).Finite) ∧
            range (fun x => (P (π x).1, P (π x).2)) =
              derivedSet {y | y.1 ∈ range P ∧ y.2 ∈ range P ∧
                T.phase y.1 = J (T.phase y.2)} ∧
            (IsOpenMap (fun x => (π x).1) ∧
              ∀ y, IsDiscrete ((fun x => (π x).1) ⁻¹' {y})) ∧
            (IsOpenMap (fun x => (π x).2) ∧
              ∀ y, IsDiscrete ((fun x => (π x).2) ⁻¹' {y})) ∧
            HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (P (π x).1)) ∧
            (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P (π y).1) = T.phase (P (π x).1)) ∧
            let s : X → ℂ := fun x => T.parameter (P (π x).1)
            let u : X → ℂ := fun x => T.parameter (P (π x).2)
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s ∧ IsOpenMap s ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u ∧ IsOpenMap u ∧
            (∀ x, (¬ ∀ᶠ y in 𝓝 x, s y = s x) ∧
              (¬ ∀ᶠ y in 𝓝 x, u y = u x)) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (s x * u x)⁻¹) ∧
            ∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
              ∀ x, s x ≠ 0 ∧ u x ≠ 0 ∧ D.B.μ * δ^2 ≤ ‖s x * u x‖ ∧
                (s x * u x)⁻¹ ≠ 0 ∧ ‖(s x * u x)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹ := by
  letI := (complexProjective_compact_hausdorff 2).2.1
  obtain ⟨J, hJi, hJa, hJr, hJh⟩ := cartesian_projective_holomorphic_central_reversal
  let Φ := T.phase ∘ P
  have hJn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, (J ∘ Φ) y = (J ∘ Φ) x := by
    intro x h
    exact hphaseN x (h.mono fun y hy => J.injective hy)
  obtain ⟨X, t, hT2, hcount, c, hman, π, hπ, hrange, hderived, hΦπ,
      hπproper, hπfinite, hlocal, hsep, hfst, hsnd, hnonconst⟩ :=
    projective_compatible_proper_normalization 2 Φ (J ∘ Φ)
      hphase (hJh Φ hphase) hphaseN hJn
  letI := t
  letI := hT2
  letI := c
  letI := hman
  have hrawproper : IsProperMap (fun x => (P (π x).1, P (π x).2)) :=
    (hP.prodMap hP).comp hπproper
  have hrawfinite (y : (DirectLimit (BoundaryAnchoredHistory D) T.transition) ×
      (DirectLimit (BoundaryAnchoredHistory D) T.transition)) :
      ((fun x => (P (π x).1, P (π x).2)) ⁻¹' {y}).Finite := by
    apply Set.Finite.of_finite_fibers π
    · apply ((hPf y.1).prod (hPf y.2)).subset
      rintro v ⟨x, hx, rfl⟩
      change (P (π x).1, P (π x).2) = y at hx
      exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
    · intro v hv
      exact (hπfinite v).subset inter_subset_right
  let F := Prod.map P P
  let E : Set (M × M) := {p | T.phase (P p.1) = J (T.phase (P p.2))}
  have hFf (y) : (F ⁻¹' {y}).Finite := by
    apply ((hPf y.1).prod (hPf y.2)).subset
    intro z hz
    change (P z.1, P z.2) = y at hz
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  have himage : F '' E = {y | y.1 ∈ range P ∧ y.2 ∈ range P ∧
      T.phase y.1 = J (T.phase y.2)} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_range_self _, mem_range_self _, hz⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
      exact ⟨(a, b), by simpa only [E, mem_setOf_eq, ha, hb] using h, Prod.ext ha hb⟩
  have hrawrange : range (fun x => (P (π x).1, P (π x).2)) =
      derivedSet {y | y.1 ∈ range P ∧ y.2 ∈ range P ∧
        T.phase y.1 = J (T.phase y.2)} := by
    change range (F ∘ π) = _
    rw [range_comp, hderived]
    change F '' derivedSet E = _
    rw [← proper_finite_map_derivedSet_image F (hP.prodMap hP) hFf E, himage]
  obtain ⟨J₀, -, hJ₀a, -, -, -, -, -, act, -, -, -, -, δ, hδ, hδr, -, hbound, -⟩ :=
    rawBoundaryTrajectory_bounded_connection_quotient cfg D T
  have hJJ : (J : CP2 → CP2) = J₀ :=
    affineToCP2_denseRange.equalizer J.continuous J₀.continuous
      (funext fun p => (hJa p).trans (hJ₀a p).symm)
  let s : X → ℂ := fun x => T.parameter (P (π x).1)
  let u : X → ℂ := fun x => T.parameter (P (π x).2)
  have hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s := hq.comp hπ.fst
  have hu : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u := hq.comp hπ.snd
  have hso : IsOpenMap s := hqo.comp hfst.1
  have huo : IsOpenMap u := hqo.comp hsnd.1
  have hb (x : X) : s x ≠ 0 ∧ u x ≠ 0 ∧ D.B.μ * δ^2 ≤ ‖s x * u x‖ ∧
      ‖(s x * u x)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹ := by
    have hrel : T.phase (P (π x).1) = J₀ (T.phase (P (π x).2)) := by
      have h : π x ∈ range π := mem_range_self x
      rw [hrange] at h
      exact h.1.trans (congrFun hJJ _)
    exact hbound ⟨(P (π x).1, P (π x).2), hrel⟩
  refine ⟨J, hJi, hJa, hJr, X, t, hT2, hcount, c, hman, π, hπ, hrange,
    hderived, hπproper, hπfinite, hlocal, hsep, hrawproper, hrawfinite,
    hrawrange, hfst, hsnd, hΦπ, (fun x => (hnonconst x).2.2), hs, hso, hu, huo, ?_, ?_,
    δ, hδ, hδr, ?_⟩
  · intro x
    exact ⟨scalar_open_no_constant s hs.continuous hso x,
      scalar_open_no_constant u hu.continuous huo x⟩
  · exact (hs.mul hu).inv₀ (fun x => mul_ne_zero (hb x).1 (hb x).2.1)
  · intro x
    exact ⟨(hb x).1, (hb x).2.1, (hb x).2.2.1,
      inv_ne_zero (mul_ne_zero (hb x).1 (hb x).2.1), (hb x).2.2.2⟩

