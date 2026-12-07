import Submission.Tower.Cohomology.LocallyConstantCochains
import Submission.Tower.Cohomology.ProfiniteCochainDescent
import Submission.Tower.Cohomology.FiniteRationalAveraging
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Low-degree acyclicity of discrete rational profinite cochains

Locally constant rational cochains are the continuous cochains for the
discrete coefficient module `ℚ`.  They descend to finite quotients, where
first-coordinate averaging supplies primitives.  This file proves exactness
of the rational cochain complex in degrees one, two, and three.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace Submission.Tower.LocallyConstantRationalAcyclicity

open FiniteRationalAveraging
open ProfiniteCochainDescent
open LocallyConstantCochains

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

def IsCocycle2 (c : LocallyConstant (G × G) ℚ) : Prop :=
  ∀ g h k : G,
    c (h, k) - c (g * h, k) + c (g, h * k) - c (g, h) = 0

def IsCocycle3 (c : LocallyConstant (G × G × G) ℚ) : Prop :=
  ∀ g h k l : G,
    c (h, k, l) - c (g * h, k, l) + c (g, h * k, l) -
      c (g, h, k * l) + c (g, h, k) = 0

/-- Every locally constant rational two-cocycle has a locally constant
one-cochain primitive. -/
theorem exists_primitive1 (c : LocallyConstant (G × G) ℚ)
    (hc : IsCocycle2 G c) :
    ∃ b : LocallyConstant G ℚ, ∀ g h : G,
      c (g, h) = b h - b (g * h) + b g := by
  classical
  obtain ⟨N, hN⟩ :=
    exists_openNormal_prod2_right_invariant_locallyConstant G c
  let QG := G ⧸ (N : Subgroup G)
  letI : Finite QG :=
    Subgroup.quotient_finite_of_isOpen (N : Subgroup G) N.isOpen
  letI : Fintype QG := Fintype.ofFinite QG
  letI : IsClosed (N : Set G) := N.toOpenSubgroup.isClosed
  letI : T1Space QG := QuotientGroup.instT1Space
  letI : DiscreteTopology QG := Finite.instDiscreteTopology
  let sec : QG → G := Quotient.out
  have hsec (q : QG) : (sec q : QG) = q := QuotientGroup.out_eq' q
  let cbar : QG × QG → ℚ := fun q => c (sec q.1, sec q.2)
  have hpull (g h : G) :
      cbar ((QuotientGroup.mk g : QG), QuotientGroup.mk h) = c (g, h) := by
    let a : G := g⁻¹ * sec (QuotientGroup.mk g : QG)
    let d : G := h⁻¹ * sec (QuotientGroup.mk h : QG)
    have ha : a ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [a, hsec]
    have hd : d ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [d, hsec]
    have hga : g * a = sec (QuotientGroup.mk g : QG) := by simp [a]
    have hhd : h * d = sec (QuotientGroup.mk h : QG) := by simp [d]
    simpa only [cbar, hga, hhd] using hN g h a d ha hd
  have hcbar : FiniteRationalAveraging.IsCocycle2 QG cbar := by
    intro qg qh qk
    refine Quotient.inductionOn' qg ?_
    intro g
    refine Quotient.inductionOn' qh ?_
    intro h
    refine Quotient.inductionOn' qk ?_
    intro k
    simpa only [
      ← QuotientGroup.mk_mul (N : Subgroup G) g h,
      ← QuotientGroup.mk_mul (N : Subgroup G) h k,
      hpull] using hc g h k
  let bbar : QG → ℚ := primitive1 QG cbar
  have hquotLocallyConstant :
      IsLocallyConstant (fun g : G => (QuotientGroup.mk g : QG)) :=
    (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk
  let b : LocallyConstant G ℚ :=
    { toFun := fun g => bbar (QuotientGroup.mk g : QG)
      isLocallyConstant := hquotLocallyConstant.comp bbar }
  refine ⟨b, ?_⟩
  intro g h
  have hprimitive := primitive1_spec QG cbar hcbar
    (QuotientGroup.mk g : QG) (QuotientGroup.mk h : QG)
  simp only [hpull] at hprimitive
  change c (g, h) =
    bbar (QuotientGroup.mk h : QG) -
      bbar (QuotientGroup.mk (g * h) : QG) +
        bbar (QuotientGroup.mk g : QG)
  rw [QuotientGroup.mk_mul (N : Subgroup G)]
  exact hprimitive

/-- Every locally constant rational three-cocycle has a locally constant
two-cochain primitive. -/
theorem exists_primitive2 (c : LocallyConstant (G × G × G) ℚ)
    (hc : IsCocycle3 G c) :
    ∃ b : LocallyConstant (G × G) ℚ, ∀ g h k : G,
      c (g, h, k) =
        b (h, k) - b (g * h, k) + b (g, h * k) - b (g, h) := by
  classical
  obtain ⟨N, hN⟩ :=
    exists_openNormal_prod3_right_invariant_locallyConstant G c
  let QG := G ⧸ (N : Subgroup G)
  letI : Finite QG :=
    Subgroup.quotient_finite_of_isOpen (N : Subgroup G) N.isOpen
  letI : Fintype QG := Fintype.ofFinite QG
  letI : IsClosed (N : Set G) := N.toOpenSubgroup.isClosed
  letI : T1Space QG := QuotientGroup.instT1Space
  letI : DiscreteTopology QG := Finite.instDiscreteTopology
  let sec : QG → G := Quotient.out
  have hsec (q : QG) : (sec q : QG) = q := QuotientGroup.out_eq' q
  let cbar : QG × QG × QG → ℚ :=
    fun q => c (sec q.1, sec q.2.1, sec q.2.2)
  have hpull (g h k : G) :
      cbar ((QuotientGroup.mk g : QG), QuotientGroup.mk h,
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
    simpa only [cbar, hga, hhd, hke] using hN g h k a d e ha hd he
  have hcbar : FiniteRationalAveraging.IsCocycle3 QG cbar := by
    intro qg qh qk ql
    refine Quotient.inductionOn' qg ?_
    intro g
    refine Quotient.inductionOn' qh ?_
    intro h
    refine Quotient.inductionOn' qk ?_
    intro k
    refine Quotient.inductionOn' ql ?_
    intro l
    simpa only [
      ← QuotientGroup.mk_mul (N : Subgroup G) g h,
      ← QuotientGroup.mk_mul (N : Subgroup G) h k,
      ← QuotientGroup.mk_mul (N : Subgroup G) k l,
      hpull] using hc g h k l
  let bbar : QG → QG → ℚ := primitive2 QG cbar
  have hquotLocallyConstant : IsLocallyConstant
      (fun gh : G × G =>
        ((QuotientGroup.mk gh.1 : QG), (QuotientGroup.mk gh.2 : QG))) :=
    (IsLocallyConstant.iff_continuous _).mpr
      (QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk)
  let b : LocallyConstant (G × G) ℚ :=
    { toFun := fun gh =>
        bbar (QuotientGroup.mk gh.1 : QG) (QuotientGroup.mk gh.2 : QG)
      isLocallyConstant :=
        hquotLocallyConstant.comp (fun q : QG × QG => bbar q.1 q.2) }
  refine ⟨b, ?_⟩
  intro g h k
  have hprimitive := primitive2_spec QG cbar hcbar
    (QuotientGroup.mk g : QG) (QuotientGroup.mk h : QG)
    (QuotientGroup.mk k : QG)
  simp only [hpull] at hprimitive
  change c (g, h, k) =
    bbar (QuotientGroup.mk h : QG) (QuotientGroup.mk k : QG) -
      bbar (QuotientGroup.mk (g * h) : QG) (QuotientGroup.mk k : QG) +
        bbar (QuotientGroup.mk g : QG) (QuotientGroup.mk (h * k) : QG) -
          bbar (QuotientGroup.mk g : QG) (QuotientGroup.mk h : QG)
  rw [QuotientGroup.mk_mul (N : Subgroup G),
    QuotientGroup.mk_mul (N : Subgroup G)]
  exact hprimitive

/-- Product coordinates for a locally constant rational two-cochain. -/
def toProd2 (f : Cochain G ℚ 2) : LocallyConstant (G × G) ℚ :=
  LocallyConstant.comap
    ⟨(Homeomorph.finTwoArrow (X := G)).symm,
      (Homeomorph.finTwoArrow (X := G)).symm.continuous⟩ f

@[simp]
theorem toProd2_apply (f : Cochain G ℚ 2) (g h : G) :
    toProd2 G f (g, h) = f ![g, h] := rfl

/-- Product coordinates for a locally constant rational three-cochain. -/
def toProd3 (f : Cochain G ℚ 3) : LocallyConstant (G × G × G) ℚ :=
  LocallyConstant.comap
    { toFun := fun ghk => ![ghk.1, ghk.2.1, ghk.2.2]
      continuous_toFun := by fun_prop } f

@[simp]
theorem toProd3_apply (f : Cochain G ℚ 3) (g h k : G) :
    toProd3 G f (g, h, k) = f ![g, h, k] := rfl

theorem isCocycle2_toProd2_of_d_eq_zero (f : Cochain G ℚ 2)
    (hf : d G ℚ 2 f = 0) : IsCocycle2 G (toProd2 G f) := by
  intro g h k
  have hv := DFunLike.congr_fun hf ![g, h, k]
  change d G ℚ 2 f ![g, h, k] = 0 at hv
  rw [d_two_apply] at hv
  simpa only [toProd2_apply] using hv

theorem isCocycle3_toProd3_of_d_eq_zero (f : Cochain G ℚ 3)
    (hf : d G ℚ 3 f = 0) : IsCocycle3 G (toProd3 G f) := by
  intro g h k l
  have hv := DFunLike.congr_fun hf ![g, h, k, l]
  change d G ℚ 3 f ![g, h, k, l] = 0 at hv
  rw [d_three_apply] at hv
  simpa only [toProd3_apply] using hv

/-- Exactness of the discrete rational complex at degree two. -/
theorem exact_d_one_d_two :
    Function.Exact (d G ℚ 1) (d G ℚ 2) := by
  intro f
  constructor
  · intro hf
    obtain ⟨b, hb⟩ := exists_primitive1 G (toProd2 G f)
      (isCocycle2_toProd2_of_d_eq_zero G f hf)
    let bFin : Cochain G ℚ 1 :=
      { toFun := fun x => b (x 0)
        isLocallyConstant :=
          b.isLocallyConstant.comp_continuous (continuous_apply 0) }
    refine ⟨bFin, ?_⟩
    apply Cochain.ext G ℚ
    intro x
    rw [show x = ![x 0, x 1] by ext i; fin_cases i <;> rfl]
    rw [d_one_apply]
    change b (x 1) - b (x 0 * x 1) + b (x 0) = f ![x 0, x 1]
    exact (hb (x 0) (x 1)).symm
  · rintro ⟨b, rfl⟩
    exact LinearMap.congr_fun (d_comp_d G ℚ 1) b

/-- Exactness of the discrete rational complex at degree three. -/
theorem exact_d_two_d_three :
    Function.Exact (d G ℚ 2) (d G ℚ 3) := by
  intro f
  constructor
  · intro hf
    obtain ⟨b, hb⟩ := exists_primitive2 G (toProd3 G f)
      (isCocycle3_toProd3_of_d_eq_zero G f hf)
    let bFin : Cochain G ℚ 2 :=
      { toFun := fun x => b (x 0, x 1)
        isLocallyConstant := b.isLocallyConstant.comp_continuous
          ((continuous_apply 0).prodMk (continuous_apply 1)) }
    refine ⟨bFin, ?_⟩
    apply Cochain.ext G ℚ
    intro x
    rw [show x = ![x 0, x 1, x 2] by ext i; fin_cases i <;> rfl]
    rw [d_two_apply]
    change b (x 1, x 2) - b (x 0 * x 1, x 2) +
      b (x 0, x 1 * x 2) - b (x 0, x 1) = f ![x 0, x 1, x 2]
    exact (hb (x 0) (x 1) (x 2)).symm
  · rintro ⟨b, rfl⟩
    exact LinearMap.congr_fun (d_comp_d G ℚ 2) b

/-- A locally constant homomorphism from a compact group to the additive
group of rationals is zero.  This supplies exactness in degree one. -/
theorem exact_d_zero_d_one :
    Function.Exact (d G ℚ 0) (d G ℚ 1) := by
  intro f
  constructor
  · intro hf
    let c : LocallyConstant G ℚ :=
      { toFun := fun g => f ![g]
        isLocallyConstant := f.isLocallyConstant.comp_continuous (by fun_prop) }
    have hc (g h : G) : c (g * h) = c g + c h := by
      have hv := DFunLike.congr_fun hf ![g, h]
      change d G ℚ 1 f ![g, h] = 0 at hv
      rw [d_one_apply] at hv
      change f ![g * h] = f ![g] + f ![h]
      linarith
    have hc_one : c 1 = 0 := by
      have hh : c 1 = c 1 + c 1 := by
        simpa only [one_mul] using hc 1 1
      linarith
    let phi : G →* Multiplicative ℚ :=
      { toFun := fun g => Multiplicative.ofAdd (c g)
        map_one' := by
          change c 1 = 0
          exact hc_one
        map_mul' := by
          intro g h
          change c (g * h) = c g + c h
          exact hc g h }
    have hphiRange : (Set.range phi).Finite := by
      refine (c.range_finite.image Multiplicative.ofAdd).subset ?_
      rintro y ⟨g, rfl⟩
      exact ⟨c g, ⟨g, rfl⟩, rfl⟩
    haveI : Finite phi.range := by
      exact hphiRange.to_subtype
    have hphi_zero (g : G) : phi g = 1 := by
      let x : phi.range := ⟨phi g, ⟨g, rfl⟩⟩
      have hx_sub : IsOfFinOrder x := isOfFinOrder_of_finite x
      have hx : IsOfFinOrder (phi g) := phi.range.subtype.isOfFinOrder hx_sub
      exact (isOfFinOrder_iff_eq_one (phi g)).mp hx
    refine ⟨0, ?_⟩
    rw [map_zero]
    apply Cochain.ext G ℚ
    intro x
    change 0 = f x
    rw [show x = ![x 0] by ext i; fin_cases i; rfl]
    have hx := hphi_zero (x 0)
    change c (x 0) = 0 at hx
    exact hx.symm
  · rintro ⟨a, rfl⟩
    exact LinearMap.congr_fun (d_comp_d G ℚ 0) a

end Submission.Tower.LocallyConstantRationalAcyclicity
