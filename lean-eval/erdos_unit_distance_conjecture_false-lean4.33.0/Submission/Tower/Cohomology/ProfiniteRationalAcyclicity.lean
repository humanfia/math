import Submission.Tower.Cohomology.ProfiniteCochainDescent

/-!
# Rational primitives for integral cocycles on profinite groups

Continuous integer-valued cochains on a profinite group descend to a finite
quotient.  Averaging on that quotient gives a rational primitive.  We record
the construction in degrees two and three, the two degrees required by the
integral coefficient sequence used later.
-/

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

namespace Submission.Tower.ProfiniteRationalAcyclicity

open FiniteRationalAveraging
open ProfiniteCochainDescent

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The integral degree-two cocycle equation, in product coordinates. -/
def IsIntegralCocycle2 (c : C(G × G, ℤ)) : Prop :=
  ∀ g h k : G,
    c (h, k) - c (g * h, k) + c (g, h * k) - c (g, h) = 0

/-- The integral degree-three cocycle equation, in product coordinates. -/
def IsIntegralCocycle3 (c : C(G × G × G, ℤ)) : Prop :=
  ∀ g h k l : G,
    c (h, k, l) - c (g * h, k, l) + c (g, h * k, l) -
      c (g, h, k * l) + c (g, h, k) = 0

/-- Every continuous integral two-cocycle on a profinite group has a
continuous rational primitive. -/
theorem exists_rational_primitive1
    (c : C(G × G, ℤ)) (hc : IsIntegralCocycle2 G c) :
    ∃ b : C(G, ℚ), IsLocallyConstant b ∧ ∀ g h : G,
      (c (g, h) : ℚ) = b h - b (g * h) + b g := by
  classical
  obtain ⟨N, hN⟩ := exists_openNormal_prod2_right_invariant G c
  let QG := G ⧸ (N : Subgroup G)
  letI : Finite QG :=
    Subgroup.quotient_finite_of_isOpen (N : Subgroup G) N.isOpen
  letI : Fintype QG := Fintype.ofFinite QG
  letI : IsClosed (N : Set G) := N.toOpenSubgroup.isClosed
  letI : T1Space QG := QuotientGroup.instT1Space
  letI : DiscreteTopology QG := Finite.instDiscreteTopology
  let sec : QG → G := Quotient.out
  have hsec (q : QG) : (sec q : QG) = q :=
    QuotientGroup.out_eq' q
  let cbarZ : QG × QG → ℤ :=
    fun q ↦ c (sec q.1, sec q.2)
  have hpull (g h : G) :
      cbarZ ((QuotientGroup.mk g : QG), QuotientGroup.mk h) = c (g, h) := by
    let a : G := g⁻¹ * sec (QuotientGroup.mk g : QG)
    let d : G := h⁻¹ * sec (QuotientGroup.mk h : QG)
    have ha : a ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [a, hsec]
    have hd : d ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [d, hsec]
    have hga : g * a = sec (QuotientGroup.mk g : QG) := by
      simp [a]
    have hhd : h * d = sec (QuotientGroup.mk h : QG) := by
      simp [d]
    simpa only [cbarZ, hga, hhd] using hN g h a d ha hd
  let cbarQ : QG × QG → ℚ := fun q ↦ (cbarZ q : ℚ)
  have hcbar : FiniteRationalAveraging.IsCocycle2 QG cbarQ := by
    intro qg qh qk
    refine Quotient.inductionOn' qg ?_
    intro g
    refine Quotient.inductionOn' qh ?_
    intro h
    refine Quotient.inductionOn' qk ?_
    intro k
    simp only [
      ← QuotientGroup.mk_mul (N : Subgroup G) g h,
      ← QuotientGroup.mk_mul (N : Subgroup G) h k,
      cbarQ, hpull]
    exact_mod_cast hc g h k
  let bbar : QG → ℚ := primitive1 QG cbarQ
  have hbbar : Continuous bbar := continuous_of_discreteTopology
  let b : C(G, ℚ) :=
    { toFun := fun g ↦ bbar (QuotientGroup.mk g : QG)
      continuous_toFun :=
        hbbar.comp QuotientGroup.continuous_mk }
  have hquotLocallyConstant :
      IsLocallyConstant (fun g : G ↦ (QuotientGroup.mk g : QG)) :=
    (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk
  have hbLocallyConstant : IsLocallyConstant b :=
    hquotLocallyConstant.comp bbar
  refine ⟨b, hbLocallyConstant, ?_⟩
  intro g h
  have hprimitive := primitive1_spec QG cbarQ hcbar
    (QuotientGroup.mk g : QG) (QuotientGroup.mk h : QG)
  simp only [cbarQ, hpull] at hprimitive
  change (c (g, h) : ℚ) =
    bbar (QuotientGroup.mk h : QG) -
      bbar (QuotientGroup.mk (g * h) : QG) +
        bbar (QuotientGroup.mk g : QG)
  rw [QuotientGroup.mk_mul (N : Subgroup G)]
  exact hprimitive

/-- Every continuous integral three-cocycle on a profinite group has a
continuous rational two-cochain primitive. -/
theorem exists_rational_primitive2
    (c : C(G × G × G, ℤ)) (hc : IsIntegralCocycle3 G c) :
    ∃ b : C(G × G, ℚ), IsLocallyConstant b ∧ ∀ g h k : G,
      (c (g, h, k) : ℚ) =
        b (h, k) - b (g * h, k) + b (g, h * k) - b (g, h) := by
  classical
  obtain ⟨N, hN⟩ := exists_openNormal_prod3_right_invariant G c
  let QG := G ⧸ (N : Subgroup G)
  letI : Finite QG :=
    Subgroup.quotient_finite_of_isOpen (N : Subgroup G) N.isOpen
  letI : Fintype QG := Fintype.ofFinite QG
  letI : IsClosed (N : Set G) := N.toOpenSubgroup.isClosed
  letI : T1Space QG := QuotientGroup.instT1Space
  letI : DiscreteTopology QG := Finite.instDiscreteTopology
  let sec : QG → G := Quotient.out
  have hsec (q : QG) : (sec q : QG) = q :=
    QuotientGroup.out_eq' q
  let cbarZ : QG × QG × QG → ℤ :=
    fun q ↦ c (sec q.1, sec q.2.1, sec q.2.2)
  have hpull (g h k : G) :
      cbarZ ((QuotientGroup.mk g : QG), QuotientGroup.mk h,
        QuotientGroup.mk k) = c (g, h, k) := by
    let a : G := g⁻¹ * sec (QuotientGroup.mk g : QG)
    let d : G := h⁻¹ * sec (QuotientGroup.mk h : QG)
    let e : G := k⁻¹ * sec (QuotientGroup.mk k : QG)
    have ha : a ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [a, hsec]
    have hd : d ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [d, hsec]
    have he : e ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [e, hsec]
    have hga : g * a = sec (QuotientGroup.mk g : QG) := by simp [a]
    have hhd : h * d = sec (QuotientGroup.mk h : QG) := by simp [d]
    have hke : k * e = sec (QuotientGroup.mk k : QG) := by simp [e]
    simpa only [cbarZ, hga, hhd, hke] using hN g h k a d e ha hd he
  let cbarQ : QG × QG × QG → ℚ := fun q ↦ (cbarZ q : ℚ)
  have hcbar : FiniteRationalAveraging.IsCocycle3 QG cbarQ := by
    intro qg qh qk ql
    refine Quotient.inductionOn' qg ?_
    intro g
    refine Quotient.inductionOn' qh ?_
    intro h
    refine Quotient.inductionOn' qk ?_
    intro k
    refine Quotient.inductionOn' ql ?_
    intro l
    simp only [
      ← QuotientGroup.mk_mul (N : Subgroup G) g h,
      ← QuotientGroup.mk_mul (N : Subgroup G) h k,
      ← QuotientGroup.mk_mul (N : Subgroup G) k l,
      cbarQ, hpull]
    exact_mod_cast hc g h k l
  let bbar : QG → QG → ℚ := primitive2 QG cbarQ
  have hbbar : Continuous (fun q : QG × QG ↦ bbar q.1 q.2) :=
    continuous_of_discreteTopology
  let b : C(G × G, ℚ) :=
    { toFun := fun gh ↦ bbar (QuotientGroup.mk gh.1 : QG) (QuotientGroup.mk gh.2 : QG)
      continuous_toFun := by
        exact hbbar.comp
          (QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk) }
  have hquotLocallyConstant : IsLocallyConstant
      (fun gh : G × G ↦
        ((QuotientGroup.mk gh.1 : QG), (QuotientGroup.mk gh.2 : QG))) :=
    (IsLocallyConstant.iff_continuous _).mpr
      (QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk)
  have hbLocallyConstant : IsLocallyConstant b :=
    hquotLocallyConstant.comp (fun q : QG × QG ↦ bbar q.1 q.2)
  refine ⟨b, hbLocallyConstant, ?_⟩
  intro g h k
  have hprimitive := primitive2_spec QG cbarQ hcbar
    (QuotientGroup.mk g : QG) (QuotientGroup.mk h : QG)
    (QuotientGroup.mk k : QG)
  simp only [cbarQ, hpull] at hprimitive
  change (c (g, h, k) : ℚ) =
    bbar (QuotientGroup.mk h : QG) (QuotientGroup.mk k : QG) -
      bbar (QuotientGroup.mk (g * h) : QG) (QuotientGroup.mk k : QG) +
        bbar (QuotientGroup.mk g : QG) (QuotientGroup.mk (h * k) : QG) -
          bbar (QuotientGroup.mk g : QG) (QuotientGroup.mk h : QG)
  rw [QuotientGroup.mk_mul (N : Subgroup G),
    QuotientGroup.mk_mul (N : Subgroup G)]
  exact hprimitive

end Submission.Tower.ProfiniteRationalAcyclicity
