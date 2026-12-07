import Submission.Tower.Cohomology.LocallyConstantGroupPullback
import Submission.Tower.Cohomology.ProfiniteCochainDescent
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite-quotient descent of torsion two-classes

A torsion class in locally constant degree-two cohomology has both a
locally constant cocycle representative and a locally constant primitive for
the relevant multiple.  Compactness lets both functions descend through one
finite quotient.  This file retains the primitive, so the descended class is
provably torsion already at the finite level.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace Submission.Tower.FiniteQuotientTorsionDescent

open LocallyConstantCochains
open LocallyConstantClassAPI
open LocallyConstantGroupPullback
open ProfiniteCochainDescent

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Type) [AddCommGroup A]

/-- A two-cocycle on an abstract group together with a primitive for its
`m`-fold multiple. -/
structure FiniteTorsionCocycle (Q : Type) [Group Q] (m : ℕ) where
  cocycle : Q × Q → A
  primitive : Q → A
  cocycle_condition : ∀ g h k : Q,
    cocycle (h, k) - cocycle (g * h, k) + cocycle (g, h * k) -
      cocycle (g, h) = 0
  torsion_condition : ∀ g h : Q,
    m • cocycle (g, h) =
      primitive h - primitive (g * h) + primitive g

/-- Finite-quotient data whose pullback is the specified cocycle and
primitive on `G`. -/
structure Descent (m : ℕ) (c : Cochain G A 2) (b : Cochain G A 1) where
  N : OpenNormalSubgroup G
  original_cocycle : d G A 2 c = 0
  original_torsion : m • c = d G A 1 b
  data : FiniteTorsionCocycle A (G ⧸ (N : Subgroup G)) m
  pullback_cocycle : ∀ g h : G,
    data.cocycle
        ((QuotientGroup.mk g : G ⧸ (N : Subgroup G)),
          (QuotientGroup.mk h : G ⧸ (N : Subgroup G))) =
      c ![g, h]
  pullback_primitive : ∀ g : G,
    data.primitive (QuotientGroup.mk g : G ⧸ (N : Subgroup G)) =
      b ![g]

/-- A categorical torsion class, a representing cocycle and torsion
primitive, and their common finite-quotient descent. -/
structure HomologyDescent (m : ℕ)
    (x : ((complex G A).homology 2 : Type)) where
  representative : Cocycles G A 2
  primitive : Cochain G A 1
  represents :
    cohomologyLinearEquiv G A 2 (classMap G A 2 representative) = x
  torsion_witness :
    m • (representative : Cochain G A 2) = d G A 1 primitive
  descent : Descent G A m representative primitive

/-- Product coordinates for a locally constant one-cochain. -/
def toProd1 (b : Cochain G A 1) : LocallyConstant G A where
  toFun g := b ![g]
  isLocallyConstant :=
    b.isLocallyConstant.comp_continuous (by fun_prop)

@[simp]
theorem toProd1_apply (b : Cochain G A 1) (g : G) :
    toProd1 G A b g = b ![g] := rfl

/-- Product coordinates for a locally constant two-cochain. -/
def toProd2 (c : Cochain G A 2) : LocallyConstant (G × G) A :=
  LocallyConstant.comap
    ⟨(Homeomorph.finTwoArrow (X := G)).symm,
      (Homeomorph.finTwoArrow (X := G)).symm.continuous⟩ c

@[simp]
theorem toProd2_apply (c : Cochain G A 2) (g h : G) :
    toProd2 G A c (g, h) = c ![g, h] := rfl

theorem toProd2_cocycle_condition (c : Cochain G A 2)
    (hc : d G A 2 c = 0) : ∀ g h k : G,
    toProd2 G A c (h, k) - toProd2 G A c (g * h, k) +
      toProd2 G A c (g, h * k) - toProd2 G A c (g, h) = 0 := by
  intro g h k
  have hv := DFunLike.congr_fun hc ![g, h, k]
  change d G A 2 c ![g, h, k] = 0 at hv
  rw [d_two_apply] at hv
  simpa only [toProd2_apply] using hv

theorem toProd_torsion_condition (m : ℕ) (c : Cochain G A 2)
    (b : Cochain G A 1) (hcb : m • c = d G A 1 b) : ∀ g h : G,
    m • toProd2 G A c (g, h) =
      toProd1 G A b h - toProd1 G A b (g * h) + toProd1 G A b g := by
  intro g h
  have hv := DFunLike.congr_fun hcb ![g, h]
  change m • c ![g, h] = d G A 1 b ![g, h] at hv
  rw [d_one_apply] at hv
  simpa only [toProd1_apply, toProd2_apply] using hv

/-- A cocycle and a primitive for its `m`-fold multiple descend through one
open normal subgroup. -/
theorem exists_descent (m : ℕ) (c : Cochain G A 2) (hc : d G A 2 c = 0)
    (b : Cochain G A 1) (hcb : m • c = d G A 1 b) :
    Nonempty (Descent G A m c b) := by
  classical
  let cp : LocallyConstant (G × G) A := toProd2 G A c
  let bp : LocallyConstant G A := toProd1 G A b
  obtain ⟨Nc, hNc⟩ :=
    exists_openNormal_prod2_right_invariant_locallyConstant G cp
  let shift : G × G → G := fun ga => ga.1 * ga.2
  have hshift : Continuous shift := continuous_fst.mul continuous_snd
  obtain ⟨Nb, hNb⟩ :=
    exists_openNormal_invariant_locallyConstant G bp shift hshift
      (by simp [shift])
  let N : OpenNormalSubgroup G := Nc ⊓ Nb
  let Q := G ⧸ (N : Subgroup G)
  let sec : Q → G := Quotient.out
  have hsec (q : Q) : (sec q : Q) = q := QuotientGroup.out_eq' q
  let cbar : Q × Q → A := fun q => cp (sec q.1, sec q.2)
  let bbar : Q → A := fun q => bp (sec q)
  have hpullc (g h : G) :
      cbar ((QuotientGroup.mk g : Q), QuotientGroup.mk h) = cp (g, h) := by
    let a : G := g⁻¹ * sec (QuotientGroup.mk g : Q)
    let e : G := h⁻¹ * sec (QuotientGroup.mk h : Q)
    have ha : a ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [a, hsec]
    have he : e ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [e, hsec]
    have hga : g * a = sec (QuotientGroup.mk g : Q) := by simp [a]
    have hhe : h * e = sec (QuotientGroup.mk h : Q) := by simp [e]
    simpa only [cbar, hga, hhe] using
      hNc g h a e ha.1 he.1
  have hpullb (g : G) :
      bbar (QuotientGroup.mk g : Q) = bp g := by
    let a : G := g⁻¹ * sec (QuotientGroup.mk g : Q)
    have ha : a ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [a, hsec]
    have hga : g * a = sec (QuotientGroup.mk g : Q) := by simp [a]
    simpa only [bbar, shift, hga] using hNb g a ha.2
  have hcbar : ∀ q r s : Q,
      cbar (r, s) - cbar (q * r, s) + cbar (q, r * s) -
        cbar (q, r) = 0 := by
    intro q r s
    refine Quotient.inductionOn' q ?_
    intro g
    refine Quotient.inductionOn' r ?_
    intro h
    refine Quotient.inductionOn' s ?_
    intro k
    simpa only [← QuotientGroup.mk_mul (N : Subgroup G), hpullc] using
      toProd2_cocycle_condition G A c hc g h k
  have hmbar : ∀ q r : Q,
      m • cbar (q, r) = bbar r - bbar (q * r) + bbar q := by
    intro q r
    refine Quotient.inductionOn' q ?_
    intro g
    refine Quotient.inductionOn' r ?_
    intro h
    simpa only [← QuotientGroup.mk_mul (N : Subgroup G), hpullc, hpullb] using
      toProd_torsion_condition G A m c b hcb g h
  let data : FiniteTorsionCocycle A Q m :=
    { cocycle := cbar
      primitive := bbar
      cocycle_condition := hcbar
      torsion_condition := hmbar }
  refine ⟨⟨N, hc, hcb, data, ?_, ?_⟩⟩
  · intro g h
    exact hpullc g h
  · intro g
    exact hpullb g

/-- Every categorical torsion class has explicit cocycle and primitive data
on some finite quotient.  The quotient is allowed to depend on the class. -/
theorem homology_torsion_finite_descent (m : ℕ)
    (x : ((complex G A).homology 2 : Type)) (hx : m • x = 0) :
    Nonempty (HomologyDescent G A m x) := by
  obtain ⟨c, b, hrep, hcb⟩ :=
    exists_cocycle_primitive_of_homology_nsmul_eq_zero G A 1 m x hx
  obtain ⟨desc⟩ := exists_descent G A m c c.property b hcb
  exact ⟨⟨c, b, hrep, hcb, desc⟩⟩

/-- The quotient carried by a descent datum is finite because its defining
normal subgroup is open in the compact group. -/
theorem quotient_finite {m : ℕ} {c : Cochain G A 2} {b : Cochain G A 1}
    (D : Descent G A m c b) :
    Finite (G ⧸ (D.N : Subgroup G)) :=
  Subgroup.quotient_finite_of_isOpen (D.N : Subgroup G) D.N.isOpen

namespace Descent

variable {G A}

/-- The quotient homomorphism attached to a descent datum. -/
def quotientHom {m : ℕ} {c : Cochain G A 2} {b : Cochain G A 1}
    (D : Descent G A m c b) : G →* G ⧸ (D.N : Subgroup G) :=
  QuotientGroup.mk' (D.N : Subgroup G)

theorem continuous_quotientHom {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b) :
    Continuous D.quotientHom :=
  QuotientGroup.continuous_mk

/-- The descended raw two-cocycle as a locally constant cochain on the
finite quotient. -/
noncomputable def quotientCochain {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b) :
    Cochain (G ⧸ (D.N : Subgroup G)) A 2 := by
  let Q := G ⧸ (D.N : Subgroup G)
  letI : Finite Q := quotient_finite G A D
  letI : IsClosed (D.N : Set G) := D.N.toOpenSubgroup.isClosed
  letI : T1Space Q := QuotientGroup.instT1Space
  letI : DiscreteTopology Q := Finite.instDiscreteTopology
  exact
    { toFun := fun q => D.data.cocycle (q 0, q 1)
      isLocallyConstant := IsLocallyConstant.of_discrete _ }

@[simp]
theorem quotientCochain_apply {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b)
    (q : Fin 2 → G ⧸ (D.N : Subgroup G)) :
    D.quotientCochain q = D.data.cocycle (q 0, q 1) := rfl

/-- The descended primitive as a locally constant one-cochain on the finite
quotient. -/
noncomputable def quotientPrimitive {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b) :
    Cochain (G ⧸ (D.N : Subgroup G)) A 1 := by
  let Q := G ⧸ (D.N : Subgroup G)
  letI : Finite Q := quotient_finite G A D
  letI : IsClosed (D.N : Set G) := D.N.toOpenSubgroup.isClosed
  letI : T1Space Q := QuotientGroup.instT1Space
  letI : DiscreteTopology Q := Finite.instDiscreteTopology
  exact
    { toFun := fun q => D.data.primitive (q 0)
      isLocallyConstant := IsLocallyConstant.of_discrete _ }

@[simp]
theorem quotientPrimitive_apply {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b)
    (q : Fin 1 → G ⧸ (D.N : Subgroup G)) :
    D.quotientPrimitive q = D.data.primitive (q 0) := rfl

/-- The descended cochain is a genuine cocycle. -/
noncomputable def quotientRepresentative {m : ℕ}
    {c : Cochain G A 2} {b : Cochain G A 1} (D : Descent G A m c b) :
    Cocycles (G ⧸ (D.N : Subgroup G)) A 2 :=
  ⟨D.quotientCochain, by
    apply Cochain.ext
    intro q
    rw [show q = ![q 0, q 1, q 2] by
      ext i
      fin_cases i <;> rfl]
    rw [d_two_apply]
    change
      D.data.cocycle (q 1, q 2) -
          D.data.cocycle (q 0 * q 1, q 2) +
          D.data.cocycle (q 0, q 1 * q 2) -
        D.data.cocycle (q 0, q 1) = 0
    exact D.data.cocycle_condition (q 0) (q 1) (q 2)⟩

/-- The torsion witness survives on the finite quotient. -/
theorem quotient_torsion_witness {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b) :
    m • (D.quotientRepresentative :
      Cochain (G ⧸ (D.N : Subgroup G)) A 2) =
      d (G ⧸ (D.N : Subgroup G)) A 1 D.quotientPrimitive := by
  apply Cochain.ext
  intro q
  rw [show q = ![q 0, q 1] by
    ext i
    fin_cases i <;> rfl]
  rw [d_one_apply]
  change m • D.data.cocycle (q 0, q 1) =
    D.data.primitive (q 1) - D.data.primitive (q 0 * q 1) +
      D.data.primitive (q 0)
  exact D.data.torsion_condition (q 0) (q 1)

/-- The concrete cohomology class on the finite quotient. -/
noncomputable def quotientClass {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b) :
    Cohomology (G ⧸ (D.N : Subgroup G)) A 2 :=
  classMap (G ⧸ (D.N : Subgroup G)) A 2 D.quotientRepresentative

/-- The finite-quotient class is killed by `m`. -/
theorem quotientClass_nsmul_eq_zero {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b) :
    m • D.quotientClass = 0 := by
  change classMap (G ⧸ (D.N : Subgroup G)) A 2
    (m • D.quotientRepresentative) = 0
  apply (classMap_eq_zero_iff
    (G ⧸ (D.N : Subgroup G)) A 2 _).mpr
  change m • (D.quotientRepresentative :
    Cochain (G ⧸ (D.N : Subgroup G)) A 2) ∈
      LinearMap.range (d (G ⧸ (D.N : Subgroup G)) A 1)
  exact ⟨D.quotientPrimitive, D.quotient_torsion_witness.symm⟩

/-- Pullback of the finite quotient representative is the original
cocycle. -/
theorem cocyclePullback_quotientRepresentative {m : ℕ}
    {c : Cochain G A 2} {b : Cochain G A 1} (D : Descent G A m c b) :
    cocyclePullback G (G ⧸ (D.N : Subgroup G)) A
        D.quotientHom D.continuous_quotientHom 2
        D.quotientRepresentative =
      ⟨c, D.original_cocycle⟩ := by
  apply Subtype.ext
  apply Cochain.ext
  intro g
  rw [show g = ![g 0, g 1] by
    ext i
    fin_cases i <;> rfl]
  change D.data.cocycle
      ((QuotientGroup.mk (g 0) : G ⧸ (D.N : Subgroup G)),
        QuotientGroup.mk (g 1)) = c ![g 0, g 1]
  exact D.pullback_cocycle (g 0) (g 1)

/-- Inflation on the concrete quotient model. -/
noncomputable def inflation {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b) :
    Cohomology (G ⧸ (D.N : Subgroup G)) A 2 →ₗ[ℤ]
      Cohomology G A 2 :=
  inflationTwo G (G ⧸ (D.N : Subgroup G)) A
    D.quotientHom D.continuous_quotientHom

/-- The finite quotient class inflates to the class of the original
representative. -/
theorem inflation_quotientClass {m : ℕ} {c : Cochain G A 2}
    {b : Cochain G A 1} (D : Descent G A m c b) :
    D.inflation D.quotientClass =
      classMap G A 2 ⟨c, D.original_cocycle⟩ := by
  calc
    D.inflation D.quotientClass =
        classMap G A 2
          (cocyclePullback G (G ⧸ (D.N : Subgroup G)) A
            D.quotientHom D.continuous_quotientHom 2
            D.quotientRepresentative) := by
      exact inflationTwo_classMap G (G ⧸ (D.N : Subgroup G)) A
        D.quotientHom D.continuous_quotientHom D.quotientRepresentative
    _ = classMap G A 2 ⟨c, D.original_cocycle⟩ := by
      rw [D.cocyclePullback_quotientRepresentative]

end Descent

namespace HomologyDescent

variable {G A}

/-- The finite quotient class in a homology descent is killed by `m`. -/
theorem quotientClass_nsmul_eq_zero {m : ℕ}
    {x : ((complex G A).homology 2 : Type)}
    (D : HomologyDescent G A m x) :
    m • D.descent.quotientClass = 0 :=
  D.descent.quotientClass_nsmul_eq_zero

/-- After concrete inflation and the checked quotient-to-categorical
identification, the finite quotient class is the original class `x`. -/
theorem inflation_quotientClass {m : ℕ}
    {x : ((complex G A).homology 2 : Type)}
    (D : HomologyDescent G A m x) :
    cohomologyLinearEquiv G A 2
        (D.descent.inflation D.descent.quotientClass) = x := by
  rw [D.descent.inflation_quotientClass]
  exact D.represents

end HomologyDescent

end Submission.Tower.FiniteQuotientTorsionDescent
