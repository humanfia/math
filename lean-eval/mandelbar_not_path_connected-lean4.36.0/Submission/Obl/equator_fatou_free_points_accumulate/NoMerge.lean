import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Fatou

/-!
# Touching Fatou components do not merge

If two distinct Fatou components have a common boundary point `p`, their images under
`Tantibar c` are distinct, provided the image component is a Jordan domain. The map is a local
homeomorphism at `p` (the critical point `0` lies in `interior K`), and a Jordan domain has
connected approach regions at its boundary points.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- A continuous local inverse of `Tantibar c` near a point `p ≠ 0`. -/
private lemma nm_local_inverse (c : ℂ) {p : ℂ} (hp : p ≠ 0) :
    ∃ N' : Set ℂ, IsOpen N' ∧ Tantibar c p ∈ N' ∧ ∃ h : ℂ → ℂ, ContinuousOn h N' ∧
      (∀ y ∈ N', Tantibar c (h y) = y) ∧ ∀ᶠ x in 𝓝 p, h (Tantibar c x) = x := by
  set u0 : ℂ := (starRingEnd ℂ) p with hu0
  have hu0ne : (2 : ℂ) * u0 ≠ 0 :=
    mul_ne_zero two_ne_zero (by rw [hu0]; exact (map_ne_zero _).mpr hp)
  have hq : HasStrictDerivAt (fun u : ℂ => u ^ 2 + c) (2 * u0) u0 := by
    have := (hasStrictDerivAt_pow 2 u0).add_const c
    simpa using this
  have hF := hq.hasStrictFDerivAt_equiv hu0ne
  let e := hF.toOpenPartialHomeomorph (fun u : ℂ => u ^ 2 + c)
  have he : ∀ u, e u = u ^ 2 + c := fun u => rfl
  refine ⟨e.target, e.open_target, ?_, fun y => starRingEnd ℂ (e.symm y), ?_, ?_, ?_⟩
  · exact hF.image_mem_toOpenPartialHomeomorph_target
  · exact Complex.continuous_conj.comp_continuousOn e.continuousOn_symm
  · intro y hy
    simp only [Tantibar, Complex.conj_conj]
    rw [← he]
    exact e.right_inv hy
  · have hsrc : e.source ∈ 𝓝 u0 :=
      e.open_source.mem_nhds hF.mem_toOpenPartialHomeomorph_source
    have hev : ∀ᶠ x in 𝓝 p, starRingEnd ℂ x ∈ e.source :=
      Complex.continuous_conj.continuousAt.preimage_mem_nhds hsrc
    filter_upwards [hev] with x hx
    simp only [Tantibar]
    rw [← he, e.left_inv hx, Complex.conj_conj]

theorem fcomp_no_merge {c : ℂ} (h0 : (0 : ℂ) ∈ interior (filledJulia c))
    {v w : ℂ} (hv : v ∈ interior (filledJulia c)) (hw : w ∈ interior (filledJulia c))
    (hJ : ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧
      range γ = frontier (fcomp c (Tantibar c v)))
    (hne : fcomp c v ≠ fcomp c w)
    (hp : (closure (fcomp c v) ∩ closure (fcomp c w)).Nonempty) :
    fcomp c (Tantibar c v) ≠ fcomp c (Tantibar c w) := by
  intro heq
  obtain ⟨p, hpv, hpw⟩ := hp
  -- Step 1: `p` is not in `interior K`.
  have hpK : p ∉ interior (filledJulia c) := by
    intro hpi
    exact hne ((fcomp_eq_of_mem_closure hpi hpv).symm.trans (fcomp_eq_of_mem_closure hpi hpw))
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hpK h0
  -- Step 2: a continuous local inverse of `Tantibar c` near `p`.
  obtain ⟨N', hN'o, hpN', h, hhc, hfh, hhf⟩ := nm_local_inverse c hp0
  -- Step 3: `Tantibar c p` is a boundary point of `U'`.
  have hfpcl : Tantibar c p ∈ closure (fcomp c (Tantibar c v)) := by
    have := mapsTo_closure_fcomp c hv 1 hpv
    simpa using this
  have hfpK : Tantibar c p ∉ interior (filledJulia c) := by
    intro h'
    exact hpK ((Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
      c p 1).mp (by simpa using h'))
  have hfpfr : Tantibar c p ∈ frontier (fcomp c (Tantibar c v)) := by
    refine ⟨hfpcl, ?_⟩
    rw [(isOpen_fcomp c _).interior_eq]
    intro h'
    exact hfpK (fcomp_subset_interior c _ h')
  -- Step 4: connected approach regions in the Jordan domain `U'`.
  obtain ⟨ε, hε, hεN'⟩ := Metric.isOpen_iff.mp hN'o (Tantibar c p) hpN'
  have hU'conn : IsConnected (fcomp c (Tantibar c v)) := by
    refine ⟨⟨Tantibar c v, mem_fcomp ?_⟩, isPreconnected_fcomp c _⟩
    simpa using iterate_mem_interior hv 1
  have hU'b : Bornology.IsBounded (fcomp c (Tantibar c v)) :=
    (Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c).isBounded.subset
      (fcomp_subset c _)
  obtain ⟨δ, hδ, C, hCsub, hCpre, hδC⟩ :=
    Submission.Obl.parabolic_boundary_conjugacy_germs.jordan_approach (isOpen_fcomp c _)
      hU'conn hU'b hJ hfpfr hε
  -- Step 5: the pull-back of `C` is a preconnected subset of `interior K`.
  have hCN' : C ⊆ N' := fun y hy => hεN' (hCsub hy).2
  have hhCpre : IsPreconnected (h '' C) := hCpre.image h (hhc.mono hCN')
  have hhCK : h '' C ⊆ interior (filledJulia c) := by
    rintro _ ⟨y, hy, rfl⟩
    apply (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
      c (h y) 1).mp
    rw [Function.iterate_one, hfh y (hCN' hy)]
    exact fcomp_subset_interior c _ (hCsub hy).1
  -- Step 6: the pull-back meets both components.
  have hmeet : ∀ u : ℂ, u ∈ interior (filledJulia c) → p ∈ closure (fcomp c u) →
      fcomp c (Tantibar c u) = fcomp c (Tantibar c v) → (h '' C ∩ fcomp c u).Nonempty := by
    intro u hu hpu hU
    have hnhds : {x | h (Tantibar c x) = x} ∩ Tantibar c ⁻¹' ball (Tantibar c p) δ ∈ 𝓝 p :=
      inter_mem hhf
        ((Submission.Obl.parabolic_characteristic_component_properties.continuous_tantibar
          c).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ))
    obtain ⟨a, ⟨hah, haδ⟩, hau⟩ := mem_closure_iff_nhds.mp hpu _ hnhds
    have hfa : Tantibar c a ∈ fcomp c (Tantibar c v) := by
      rw [← hU]
      have := mapsTo_fcomp c hu 1 hau
      simpa using this
    have hfaC : Tantibar c a ∈ C := hδC ⟨hfa, haδ⟩
    exact ⟨a, ⟨Tantibar c a, hfaC, hah⟩, hau⟩
  obtain ⟨a, ha1, ha2⟩ := hmeet v hv hpv rfl
  obtain ⟨b, hb1, hb2⟩ := hmeet w hw hpw heq.symm
  -- Step 7: hence the two components coincide.
  have hsub : h '' C ⊆ fcomp c a := hhCpre.subset_connectedComponentIn ha1 hhCK
  have hbA : b ∈ fcomp c a := hsub hb1
  exact hne ((fcomp_eq_of_mem ha2).symm.trans ((fcomp_eq_of_mem hbA).symm.trans
    (fcomp_eq_of_mem hb2)))

end Submission.Obl.equator_fatou_free_points_accumulate
