import Submission.P2M.Context_737260ab780f4bf8a9fa8a42c1738d89
import Submission.Theorems.Thm_Geometry_Equichordal_locally_analytic_subset_curve_structure
import Submission.Theorems.Thm_Geometry_Equichordal_isClosedMap_image_closed_discrete
import Mathlib.Topology.Connected.Clopen
                                                                                
                                                                          
                                        

open Geometry.Equichordal Filter Set Topology

theorem _root_.P2M_Sol_7c978809f9f748beb75200fb58e5a2b2.solution {M B ι : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace B]
    [PreconnectedSpace B] [Finite ι]
    (q : M → B) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (Z : ι → Set M)
    (hlocal : ∀ i x, ∃ f : ℂ → ℂ,
      AnalyticAt ℂ f ((chartAt ℂ x) x) ∧
      ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
        (chartAt ℂ x).symm z ∈ Z i ↔ f z = 0)
    (b : B) (havoid : ∀ x, q x = b → ∀ i, x ∉ Z i) :
    let S : Set M := ⋃ i, Z i
    let E : Set B := q '' S
    (∀ i x, ¬ ∀ᶠ t in 𝓝 x, t ∈ Z i) ∧
    IsClosed S ∧ IsDiscrete S ∧
    IsClosed E ∧ IsDiscrete E ∧ IsOpen Eᶜ ∧ Dense Eᶜ ∧ b ∉ E ∧
    (∀ K : Set B, IsCompact K → (K ∩ E).Finite) ∧
    (∀ y ∉ E, ∀ x, q x = y → ∀ i, x ∉ Z i) := by
  dsimp only
  have hzero : ∀ i, IsClosed (Z i) ∧ IsDiscrete (Z i) ∧ interior (Z i) = ∅ := by
    intro i
    obtain ⟨hZ, hI, hdiscrete⟩ := locally_analytic_subset_curve_structure (Z i) (hlocal i)
    have hIE : interior (Z i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have himage : IsClopen (q '' interior (Z i)) :=
        ⟨hclosed _ hI.isClosed, hopen _ hI.isOpen⟩
      have hall := himage.eq_univ ⟨q x, x, hx, rfl⟩
      obtain ⟨t, ht, htb⟩ : b ∈ q '' interior (Z i) := by rw [hall]; trivial
      exact havoid t htb i (interior_subset ht)
    exact ⟨hZ, by simpa only [hIE, sdiff_empty] using hdiscrete, hIE⟩
  have hgerm : ∀ i x, ¬ ∀ᶠ t in 𝓝 x, t ∈ Z i := by
    intro i x hx
    have hmem : x ∈ interior (Z i) := mem_interior_iff_mem_nhds.mpr hx
    rw [(hzero i).2.2] at hmem
    exact hmem
  have hSclosed : IsClosed (⋃ i, Z i) := isClosed_iUnion_of_finite (fun i => (hzero i).1)
  have hSdiscrete : IsDiscrete (⋃ i, Z i) :=
    IsDiscrete.iUnion (fun i => (hzero i).2.1) (fun i => (hzero i).1)
  obtain ⟨hEclosed, hEdiscrete⟩ :=
    isClosedMap_image_closed_discrete q hclosed (⋃ i, Z i) hSclosed hSdiscrete
  let E : Set B := q '' (⋃ i, Z i)
  have hb : b ∉ E := by
    rintro ⟨x, hx, hxb⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact havoid x hxb i hi
  have hdense : Dense Eᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyE : y ∈ E := interior_subset hy
    obtain ⟨U, hUopen, hUE⟩ :=
      isDiscrete_iff_forall_mem_exists_isOpen.mp hEdiscrete y hyE
    have hsing : U ∩ interior E = {y} := by
      apply subset_antisymm
      · exact (inter_subset_inter_right U interior_subset).trans (le_of_eq hUE)
      · intro z hz
        have hzy : z = y := hz
        subst z
        have hyU : y ∈ U ∩ E := by rw [hUE]; exact mem_singleton y
        exact ⟨hyU.1, hy⟩
    have hsingopen : IsOpen ({y} : Set B) := hsing ▸ hUopen.inter isOpen_interior
    have hsingclosed : IsClosed ({y} : Set B) :=
      isClosed_of_subset_discrete_closed (singleton_subset_iff.mpr hyE)
        hEdiscrete hEclosed
    have hwhole : ({y} : Set B) = univ :=
      (show IsClopen ({y} : Set B) from ⟨hsingclosed, hsingopen⟩).eq_univ
        (singleton_nonempty y)
    apply hb
    have hby : b ∈ ({y} : Set B) := by rw [hwhole]; trivial
    exact (singleton_subset_iff.mpr hyE) hby
  refine ⟨hgerm, hSclosed, hSdiscrete, hEclosed, hEdiscrete,
    hEclosed.isOpen_compl, hdense, hb, ?_, ?_⟩
  · intro K hK
    exact (hK.inter_right hEclosed).finite (hEdiscrete.mono inter_subset_right)
  · intro y hy x hx i hi
    exact hy ⟨x, mem_iUnion.mpr ⟨i, hi⟩, hx⟩

