import Submission.P2M.Context_2601617bf6ca495ebce5636a4d9a9337
import Submission.Theorems.Thm_Geometry_Equichordal_binomial_curve_branch_normalizations
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Basic
                                                                             
                                         
                                        

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_bd370843e9ba4df68d380a456af4ee35.solution (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hcop : m.Coprime n) :
    let R : Set ℂ := {ζ | ζ ^ d = 1}
    R.Finite ∧ R.ncard = d ∧
      ∃ α : R → ℂ, (∀ ζ, α ζ ^ n = ζ.val) ∧
        let ν : R × ℂ → ℂ × ℂ := fun q => (α q.1 * q.2 ^ m, q.2 ^ n)
        (∀ ζ, AnalyticOnNhd ℂ (fun t : ℂ => ν (ζ, t)) univ) ∧
        IsProperMap ν ∧
        range ν = {p : ℂ × ℂ | p.1 ^ (n * d) = p.2 ^ (m * d)} ∧
        (∀ p, (ν ⁻¹' {p}).Finite) ∧
        ν ⁻¹' {0} = {q | q.2 = 0} ∧
        (ν ⁻¹' {0}).ncard = d ∧
        ∀ p : ℂ × ℂ, p.1 ^ (n * d) = p.2 ^ (m * d) → p ≠ 0 →
          ∃! q : R × ℂ, ν q = p := by
  classical
  let R : Set ℂ := {ζ | ζ ^ d = 1}
  let B : ℂ → Set (ℂ × ℂ) := fun ζ => {p | p.1 ^ n = ζ * p.2 ^ m}
  obtain ⟨hR, hcard, hcover, hbranch, hinter, _⟩ :=
    binomial_curve_branch_normalizations m n d hm hn hd hcop
  change R.Finite at hR
  change {p : ℂ × ℂ | p.1 ^ (n * d) = p.2 ^ (m * d)} = ⋃ ζ ∈ R, B ζ at hcover
  change ∀ ζ ∈ R, ∀ η ∈ R, ζ ≠ η → B ζ ∩ B η = {0} at hinter
  let : Fintype R := hR.fintype
  choose α hα ha he hr hhomeo using fun ζ : R => hbranch ζ.val ζ.property
  change ∀ ζ : R, range (fun t : ℂ => (α ζ * t ^ m, t ^ n)) = B ζ.val at hr
  let ν : R × ℂ → ℂ × ℂ := fun q => (α q.1 * q.2 ^ m, q.2 ^ n)
  have hc : Continuous ν :=
    (((continuous_of_discreteTopology : Continuous α).comp continuous_fst).mul
      (continuous_snd.pow m)).prodMk (continuous_snd.pow n)
  have hclosed : IsClosedMap ν := by
    intro S hS
    have hparts : ν '' S = ⋃ ζ : R,
        (fun t : ℂ => ν (ζ, t)) '' ((fun t : ℂ => (ζ, t)) ⁻¹' S) := by
      ext p
      constructor
      · rintro ⟨⟨ζ, t⟩, ht, rfl⟩
        exact mem_iUnion.mpr ⟨ζ, t, ht, rfl⟩
      · intro hp
        obtain ⟨ζ, t, ht, htp⟩ := mem_iUnion.mp hp
        exact ⟨(ζ, t), ht, htp⟩
    rw [hparts]
    exact isClosed_iUnion_of_finite fun ζ => (he ζ).isClosedMap _
      (hS.preimage (continuous_const.prodMk continuous_id))
  have hfinite : ∀ p, (ν ⁻¹' {p}).Finite := by
    intro p
    apply (finite_univ : (univ : Set R).Finite).of_injOn
      (f := Prod.fst) (mapsTo_univ _ _)
    intro q hq r hr hqr
    rcases q with ⟨ζ, t⟩
    rcases r with ⟨η, s⟩
    change ζ = η at hqr
    subst η
    have ht : t = s := (he ζ).injective (hq.trans hr.symm)
    exact Prod.ext rfl ht
  have hproper : IsProperMap ν :=
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨hc, hclosed, fun p => (hfinite p).isCompact⟩
  have hrange : range ν = {p : ℂ × ℂ | p.1 ^ (n * d) = p.2 ^ (m * d)} := by
    rw [hcover]
    ext p
    constructor
    · rintro ⟨⟨ζ, t⟩, rfl⟩
      exact mem_iUnion₂.mpr ⟨ζ.val, ζ.property, (hr ζ) ▸ mem_range_self t⟩
    · intro hp
      obtain ⟨ζ, hζ, hpζ⟩ := mem_iUnion₂.mp hp
      rw [← hr ⟨ζ, hζ⟩] at hpζ
      obtain ⟨t, ht⟩ := hpζ
      exact ⟨(⟨ζ, hζ⟩, t), ht⟩
  have hzero : ν ⁻¹' {0} = {q | q.2 = 0} := by
    ext q
    constructor
    · intro hq
      exact (pow_eq_zero_iff hn.ne').mp (congrArg Prod.snd hq)
    · intro hq
      change ν q = 0
      simp [ν, show q.2 = 0 from hq, hm.ne', hn.ne']
  have hzero_image : ν ⁻¹' {0} = (fun ζ : R => (ζ, (0 : ℂ))) '' univ := by
    rw [hzero]
    ext q
    constructor
    · intro hq
      exact ⟨q.1, mem_univ _, Prod.ext rfl hq.symm⟩
    · rintro ⟨ζ, _, rfl⟩
      rfl
  have hzero_card : (ν ⁻¹' {0}).ncard = d := by
    rw [hzero_image, (show Function.Injective (fun ζ : R => (ζ, (0 : ℂ))) from
      fun _ _ h => congrArg Prod.fst h).injOn.ncard_image, ncard_univ]
    simpa only [Nat.card_coe_set_eq] using hcard
  refine ⟨hR, hcard, α, hα, ha, hproper, hrange, hfinite, hzero, hzero_card, ?_⟩
  intro p hp hp0
  obtain ⟨q, hq⟩ := (show p ∈ range ν from hrange ▸ hp)
  refine ⟨q, hq, ?_⟩
  intro r hrp
  have hlabels : r.1 = q.1 := by
    by_contra hne
    have hnval : r.1.val ≠ q.1.val := fun h => hne (Subtype.ext h)
    have hpB : p ∈ B r.1.val ∩ B q.1.val := by
      constructor
      · rw [← hr r.1]
        exact ⟨r.2, hrp⟩
      · rw [← hr q.1]
        exact ⟨q.2, hq⟩
    rw [hinter r.1.val r.1.property q.1.val q.1.property hnval] at hpB
    exact hp0 hpB
  apply Prod.ext hlabels
  apply (he q.1).injective
  change ν (q.1, r.2) = ν (q.1, q.2)
  simpa only [ν, hlabels] using hrp.trans hq.symm

