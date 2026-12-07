import Submission.Tower.Cohomology.FiniteRationalAveraging
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Finite-quotient descent for integral cochains on a profinite group

An integer-valued continuous cochain is locally constant.  Compactness makes
that local constancy uniform, and total disconnectedness supplies an open
normal subgroup on which every coordinate can be varied without changing the
cochain.  This is the topological input needed before applying finite-group
averaging.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open scoped Filter Topology

namespace Submission.Tower.ProfiniteCochainDescent

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The compact-family uniformity lemma for a locally constant function with
an arbitrary codomain.  This is the topology-free coefficient version of
`exists_openNormal_invariant`. -/
theorem exists_openNormal_invariant_locallyConstant
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : LocallyConstant X Y) (shift : X × G → X) (hshift : Continuous shift)
    (hshift_one : ∀ x : X, shift (x, 1) = x) :
    ∃ N : OpenNormalSubgroup G, ∀ (x : X) (a : G),
      a ∈ N → f (shift (x, a)) = f x := by
  let E : Set (X × G) := {xa | f (shift xa) = f xa.1}
  have hEopen : IsOpen E := by
    have hleft : IsLocallyConstant (fun xa : X × G => f (shift xa)) :=
      f.isLocallyConstant.comp_continuous hshift
    have hright : IsLocallyConstant (fun xa : X × G => f xa.1) :=
      f.isLocallyConstant.comp_continuous continuous_fst
    have hpair : IsLocallyConstant
        (fun xa : X × G => (f (shift xa), f xa.1)) :=
      hleft.prodMk hright
    exact hpair {z : Y × Y | z.1 = z.2}
  have hcontains : ∀ x : X, (x, (1 : G)) ∈ E := by
    intro x
    change f (shift (x, 1)) = f x
    rw [hshift_one]
  have hlocal : ∀ x ∈ (Set.univ : Set X),
      E ∈ 𝓝 x ×ˢ 𝓝 (1 : G) := by
    intro x _
    rw [← nhds_prod_eq]
    exact hEopen.mem_nhds (hcontains x)
  have htube : E ∈ (𝓝ˢ (Set.univ : Set X)) ×ˢ 𝓝 (1 : G) :=
    isCompact_univ.mem_nhdsSet_prod_of_forall hlocal
  rw [nhdsSet_univ] at htube
  rcases Filter.mem_prod_iff.mp htube with ⟨A, hA, B, hB, hAB⟩
  have hAeq : A = Set.univ := by simpa using hA
  obtain ⟨U, hUB, hUopen, h1U⟩ := mem_nhds_iff.mp hB
  obtain ⟨N, hNU⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen h1U
  refine ⟨N, ?_⟩
  intro x a ha
  exact hAB ⟨by simpa [hAeq], hUB (hNU ha)⟩

/-- A locally constant function on `G × G` is invariant under independent
right multiplication in both coordinates by one open normal subgroup. -/
theorem exists_openNormal_prod2_right_invariant_locallyConstant
    {Y : Type*} (f : LocallyConstant (G × G) Y) :
    ∃ N : OpenNormalSubgroup G, ∀ g h a b : G,
      a ∈ N → b ∈ N → f (g * a, h * b) = f (g, h) := by
  let shift0 : (G × G) × G → G × G :=
    fun xa => (xa.1.1 * xa.2, xa.1.2)
  let shift1 : (G × G) × G → G × G :=
    fun xa => (xa.1.1, xa.1.2 * xa.2)
  have hshift0 : Continuous shift0 :=
    ((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
  have hshift1 : Continuous shift1 :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd)
  obtain ⟨N0, hN0⟩ :=
    exists_openNormal_invariant_locallyConstant G f shift0 hshift0 (by simp [shift0])
  obtain ⟨N1, hN1⟩ :=
    exists_openNormal_invariant_locallyConstant G f shift1 hshift1 (by simp [shift1])
  refine ⟨N0 ⊓ N1, ?_⟩
  intro g h a b ha hb
  calc
    f (g * a, h * b) = f (g * a, h) := hN1 (g * a, h) b hb.2
    _ = f (g, h) := hN0 (g, h) a ha.1

/-- A locally constant function on `G × G × G` is invariant under
independent right multiplication in all coordinates by one open normal
subgroup. -/
theorem exists_openNormal_prod3_right_invariant_locallyConstant
    {Y : Type*} (f : LocallyConstant (G × G × G) Y) :
    ∃ N : OpenNormalSubgroup G, ∀ g h k a b d : G,
      a ∈ N → b ∈ N → d ∈ N →
        f (g * a, h * b, k * d) = f (g, h, k) := by
  let shift0 : (G × G × G) × G → G × G × G :=
    fun xa => (xa.1.1 * xa.2, xa.1.2.1, xa.1.2.2)
  let shift1 : (G × G × G) × G → G × G × G :=
    fun xa => (xa.1.1, xa.1.2.1 * xa.2, xa.1.2.2)
  let shift2 : (G × G × G) × G → G × G × G :=
    fun xa => (xa.1.1, xa.1.2.1, xa.1.2.2 * xa.2)
  have hshift0 : Continuous shift0 :=
    ((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hshift1 : Continuous shift1 :=
    (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_fst)).mul continuous_snd).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hshift2 : Continuous shift2 :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul continuous_snd))
  obtain ⟨N0, hN0⟩ :=
    exists_openNormal_invariant_locallyConstant G f shift0 hshift0 (by simp [shift0])
  obtain ⟨N1, hN1⟩ :=
    exists_openNormal_invariant_locallyConstant G f shift1 hshift1 (by simp [shift1])
  obtain ⟨N2, hN2⟩ :=
    exists_openNormal_invariant_locallyConstant G f shift2 hshift2 (by simp [shift2])
  refine ⟨(N0 ⊓ N1) ⊓ N2, ?_⟩
  intro g h k a b d ha hb hd
  calc
    f (g * a, h * b, k * d) = f (g * a, h * b, k) :=
      hN2 (g * a, h * b, k) d hd.2
    _ = f (g * a, h, k) := hN1 (g * a, h, k) b hb.1.2
    _ = f (g, h, k) := hN0 (g, h, k) a ha.1.1

/-- A compact-family version of local constancy: if a continuous integral
function is unchanged by a continuous deformation at the identity, then it
is unchanged for every parameter in one open normal subgroup. -/
theorem exists_openNormal_invariant
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℤ)) (shift : X × G → X) (hshift : Continuous shift)
    (hshift_one : ∀ x : X, shift (x, 1) = x) :
    ∃ N : OpenNormalSubgroup G, ∀ (x : X) (a : G),
      a ∈ N → f (shift (x, a)) = f x := by
  let E : Set (X × G) := {xa | f (shift xa) = f xa.1}
  have hEopen : IsOpen E := by
    have hleft : Continuous (fun xa : X × G ↦ f (shift xa)) :=
      f.continuous.comp hshift
    have hright : Continuous (fun xa : X × G ↦ f xa.1) :=
      f.continuous.comp continuous_fst
    change IsOpen
      ((fun xa : X × G ↦ (f (shift xa), f xa.1)) ⁻¹'
        {z : ℤ × ℤ | z.1 = z.2})
    exact (isOpen_discrete {z : ℤ × ℤ | z.1 = z.2}).preimage
      (hleft.prodMk hright)
  have hcontains : ∀ x : X, (x, (1 : G)) ∈ E := by
    intro x
    change f (shift (x, 1)) = f x
    rw [hshift_one]
  have hlocal : ∀ x ∈ (Set.univ : Set X),
      E ∈ 𝓝 x ×ˢ 𝓝 (1 : G) := by
    intro x _
    rw [← nhds_prod_eq]
    exact hEopen.mem_nhds (hcontains x)
  have htube : E ∈ (𝓝ˢ (Set.univ : Set X)) ×ˢ 𝓝 (1 : G) :=
    isCompact_univ.mem_nhdsSet_prod_of_forall hlocal
  rw [nhdsSet_univ] at htube
  rcases Filter.mem_prod_iff.mp htube with ⟨A, hA, B, hB, hAB⟩
  have hAeq : A = Set.univ := by simpa using hA
  obtain ⟨U, hUB, hUopen, h1U⟩ := mem_nhds_iff.mp hB
  obtain ⟨N, hNU⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUopen h1U
  refine ⟨N, ?_⟩
  intro x a ha
  exact hAB ⟨by simpa [hAeq], hUB (hNU ha)⟩

/-- A continuous integral function on `G × G` is simultaneously invariant
under right multiplication of both coordinates by one open normal subgroup. -/
theorem exists_openNormal_prod2_right_invariant (f : C(G × G, ℤ)) :
    ∃ N : OpenNormalSubgroup G, ∀ g h a b : G,
      a ∈ N → b ∈ N → f (g * a, h * b) = f (g, h) := by
  let shift0 : (G × G) × G → G × G :=
    fun xa ↦ (xa.1.1 * xa.2, xa.1.2)
  let shift1 : (G × G) × G → G × G :=
    fun xa ↦ (xa.1.1, xa.1.2 * xa.2)
  have hshift0 : Continuous shift0 :=
    ((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
  have hshift1 : Continuous shift1 :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).mul continuous_snd)
  obtain ⟨N0, hN0⟩ := exists_openNormal_invariant G f shift0 hshift0 (by simp [shift0])
  obtain ⟨N1, hN1⟩ := exists_openNormal_invariant G f shift1 hshift1 (by simp [shift1])
  refine ⟨N0 ⊓ N1, ?_⟩
  intro g h a b ha hb
  have ha0 : a ∈ N0 := ha.1
  have hb1 : b ∈ N1 := hb.2
  calc
    f (g * a, h * b) = f (g * a, h) := hN1 (g * a, h) b hb1
    _ = f (g, h) := hN0 (g, h) a ha0

/-- A continuous integral function on `G × G × G` is simultaneously
invariant under right multiplication in all three coordinates. -/
theorem exists_openNormal_prod3_right_invariant (f : C(G × G × G, ℤ)) :
    ∃ N : OpenNormalSubgroup G, ∀ g h k a b d : G,
      a ∈ N → b ∈ N → d ∈ N →
        f (g * a, h * b, k * d) = f (g, h, k) := by
  let shift0 : (G × G × G) × G → G × G × G :=
    fun xa ↦ (xa.1.1 * xa.2, xa.1.2.1, xa.1.2.2)
  let shift1 : (G × G × G) × G → G × G × G :=
    fun xa ↦ (xa.1.1, xa.1.2.1 * xa.2, xa.1.2.2)
  let shift2 : (G × G × G) × G → G × G × G :=
    fun xa ↦ (xa.1.1, xa.1.2.1, xa.1.2.2 * xa.2)
  have hshift0 : Continuous shift0 :=
    ((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hshift1 : Continuous shift1 :=
    (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_fst)).mul continuous_snd).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hshift2 : Continuous shift2 :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul continuous_snd))
  obtain ⟨N0, hN0⟩ := exists_openNormal_invariant G f shift0 hshift0 (by simp [shift0])
  obtain ⟨N1, hN1⟩ := exists_openNormal_invariant G f shift1 hshift1 (by simp [shift1])
  obtain ⟨N2, hN2⟩ := exists_openNormal_invariant G f shift2 hshift2 (by simp [shift2])
  refine ⟨(N0 ⊓ N1) ⊓ N2, ?_⟩
  intro g h k a b d ha hb hd
  have ha0 : a ∈ N0 := ha.1.1
  have hb1 : b ∈ N1 := hb.1.2
  have hd2 : d ∈ N2 := hd.2
  calc
    f (g * a, h * b, k * d) = f (g * a, h * b, k) :=
      hN2 (g * a, h * b, k) d hd2
    _ = f (g * a, h, k) := hN1 (g * a, h, k) b hb1
    _ = f (g, h, k) := hN0 (g, h, k) a ha0

end Submission.Tower.ProfiniteCochainDescent
