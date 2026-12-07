-- Adapted from: here:o004
import Submission.Lib.BraidLee

namespace Submission.Lib.LeeFiltered

open Submission.Lib.BraidLee Module

noncomputable section

abbrev Chain (b : KnotBraid) (i : ℤ) := Basis b i → ℚ
abbrev High (b : KnotBraid) := {a : Basis b 0 // 1 ≤ quantumDegree a.val}
abbrev Low (b : KnotBraid) := {a : Basis b 0 // quantumDegree a.val < 1}

local instance basisFintype (b : KnotBraid) (i : ℤ) : Fintype (Basis b i) := Fintype.ofFinite _
local instance highFintype (b : KnotBraid) : Fintype (High b) := Fintype.ofFinite _

/-- The maps adjacent to homological degree zero, in enhancement coordinates. -/
def inMatrix (b : KnotBraid) : Matrix (Basis b 0) (Basis b (-1)) ℚ :=
  fun z a => coefficient a.val z.val

def incomingMap (b : KnotBraid) : Chain b (-1) →ₗ[ℚ] Chain b 0 :=
  (inMatrix b).mulVecLin

def outgoingMap (b : KnotBraid) : Chain b 0 →ₗ[ℚ] Chain b 1 :=
  (differential b 0).mulVecLin

def lowProjection (b : KnotBraid) : Chain b 0 →ₗ[ℚ] (Low b → ℚ) :=
  LinearMap.funLeft ℚ ℚ Subtype.val

/-- Chains supported on the enhancements of quantum degree at least one. -/
def highSpace (b : KnotBraid) : Submodule ℚ (Chain b 0) := (lowProjection b).ker

def cycles (b : KnotBraid) : Submodule ℚ (Chain b 0) := (outgoingMap b).ker

def boundaries (b : KnotBraid) : Submodule ℚ (Chain b 0) := (incomingMap b).range

/-- Realize homology in the quotient of all chains by boundaries. -/
def homology (b : KnotBraid) : Submodule ℚ (Chain b 0 ⧸ boundaries b) :=
  (cycles b).map (boundaries b).mkQ

def filteredImage (b : KnotBraid) : Submodule ℚ (Chain b 0 ⧸ boundaries b) :=
  (highSpace b ⊓ cycles b).map (boundaries b).mkQ

theorem filteredImage_le_homology (b : KnotBraid) : filteredImage b ≤ homology b :=
  Submodule.map_mono inf_le_right

private def highInclusion (b : KnotBraid) : (High b → ℚ) →ₗ[ℚ] Chain b 0 where
  toFun v a := if h : 1 ≤ quantumDegree a.val then v ⟨a, h⟩ else 0
  map_add' x y := by ext a; dsimp; split <;> simp
  map_smul' r x := by ext a; dsimp; split <;> simp

private theorem highInclusion_injective (b : KnotBraid) : Function.Injective (highInclusion b) := by
  intro v w h
  ext i
  simpa [highInclusion, i.property] using congrFun h i.val

private theorem range_highInclusion (b : KnotBraid) : (highInclusion b).range = highSpace b := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    change lowProjection b (highInclusion b w) = 0
    ext i
    change (if h : 1 ≤ quantumDegree i.val.val then w ⟨i.val, h⟩ else 0) = 0
    simp [not_le.mpr i.property]
  · intro h
    change lowProjection b v = 0 at h
    refine ⟨fun i => v i.val, ?_⟩
    ext a
    by_cases ha : 1 ≤ quantumDegree a.val
    · simp [highInclusion, ha]
    · simpa [highInclusion, lowProjection, ha, LinearMap.funLeft] using
        (congrFun h (⟨a, lt_of_not_ge ha⟩ : Low b)).symm

private theorem outgoing_comp_high (b : KnotBraid) :
    (outgoingMap b).comp (highInclusion b) =
      ((differential b 0).submatrix id (Subtype.val : High b → Basis b 0)).mulVecLin := by
  classical
  apply LinearMap.ext
  intro v
  funext z
  change (∑ a : Basis b 0, differential b 0 z a * (highInclusion b v a)) =
    ∑ a : High b, differential b 0 z a.val * v a
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a : Basis b 0 => 1 ≤ quantumDegree a.val)]
  have h_high (a : High b) : highInclusion b v a.val = v a := by
    simp [highInclusion, a.property]
  have h_low (a : {a : Basis b 0 // ¬ 1 ≤ quantumDegree a.val}) :
      highInclusion b v a.val = 0 := by simp [highInclusion, a.property]
  simp [h_high, h_low]
  congr 3
  apply Subsingleton.elim

private theorem finrank_map_add_inf {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W]
    (p : Submodule ℚ V) (f : V →ₗ[ℚ] W) :
    finrank ℚ (p.map f) + finrank ℚ (p ⊓ f.ker : Submodule ℚ V) = finrank ℚ p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq p, Submodule.map_comap_subtype] at h
  exact h

/-- The four terms in the frozen rank formula compute the image of the high cycles
in the quotient by boundaries, provided consecutive differentials compose to zero. -/
theorem rankAtOne_eq_finrank_filteredImage (b : KnotBraid) (hd : boundaries b ≤ cycles b) :
    rankAtOne b = (finrank ℚ (filteredImage b) : ℤ) := by
  classical
  let H := highSpace b
  let B := boundaries b
  let Z := cycles b
  have hh : finrank ℚ H = Nat.card (High b) := by
    rw [show H = (highInclusion b).range from (range_highInclusion b).symm,
      LinearMap.finrank_range_of_inj (highInclusion_injective b), finrank_pi,
      Nat.card_eq_fintype_card]
  have ho : ((differential b 0).submatrix id (Subtype.val : High b → Basis b 0)).rank =
      finrank ℚ (H.map (outgoingMap b)) := by
    change finrank ℚ (LinearMap.range _) = _
    rw [← outgoing_comp_high, LinearMap.range_comp, range_highInclusion]
    rfl
  have hl : ((inMatrix b).submatrix (Subtype.val : Low b → Basis b 0) id).rank =
      finrank ℚ (B.map (lowProjection b)) := by
    change finrank ℚ (LinearMap.range ((lowProjection b).comp (incomingMap b))) = _
    rw [LinearMap.range_comp]
    rfl
  change (Nat.card (High b) : ℤ) - (((differential b 0).submatrix id
    (Subtype.val : High b → Basis b 0)).rank : ℤ) - ((inMatrix b).rank : ℤ) +
    (((inMatrix b).submatrix (Subtype.val : Low b → Basis b 0) id).rank : ℤ) = _
  rw [ho, hl, ← hh]
  change (finrank ℚ H : ℤ) - _ - (finrank ℚ B : ℤ) + _ = _
  have h₁ := finrank_map_add_inf H (outgoingMap b)
  have h₂ := finrank_map_add_inf B (lowProjection b)
  have h₃ := finrank_map_add_inf (H ⊓ Z) B.mkQ
  change _ + finrank ℚ (H ⊓ Z : Submodule ℚ _) = _ at h₁
  change _ + finrank ℚ (B ⊓ H : Submodule ℚ _) = _ at h₂
  rw [Submodule.ker_mkQ, inf_assoc, inf_eq_right.mpr hd, inf_comm H B] at h₃
  change finrank ℚ (filteredImage b) + _ = _ at h₃
  omega

/-- The same filtered image viewed inside degree-zero homology. -/
def filteredHomology (b : KnotBraid) : Submodule ℚ (homology b) :=
  (filteredImage b).comap (homology b).subtype

theorem rankAtOne_eq_finrank_filteredHomology (b : KnotBraid) (hd : boundaries b ≤ cycles b) :
    rankAtOne b = (finrank ℚ (filteredHomology b) : ℤ) := by
  rw [rankAtOne_eq_finrank_filteredImage b hd]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq (homology b), filteredHomology,
    Submodule.map_comap_subtype, inf_eq_right.mpr (filteredImage_le_homology b)]

/-- In the crossingless unknot model the two basis vectors are 1 and X, of degrees 1 and −1. -/
def unknotHigh : Submodule ℚ (ℚ × ℚ) := (LinearMap.inl ℚ ℚ ℚ).range

theorem finrank_unknotHigh : finrank ℚ unknotHigh = 1 := by
  rw [unknotHigh, LinearMap.finrank_range_of_inj LinearMap.inl_injective, CommSemiring.finrank_self]

private theorem filtered_finrank_le {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {A : Submodule ℚ U}
    {B : Submodule ℚ V} (f : U →ₗ[ℚ] V) (hinj : Function.Injective f) (h : A.map f ≤ B) :
    finrank ℚ A ≤ finrank ℚ B :=
  (Submodule.equivMapOfInjective f hinj A).finrank_eq.le.trans (Submodule.finrank_mono h)

/-- It suffices for the two annulus maps to be injective on homology and preserve
filtration ≥1. There is no inverse-map condition on these two cobordisms. -/
theorem rankAtOne_of_concordance_maps (b : KnotBraid) (hd : boundaries b ≤ cycles b)
    (forward : homology b →ₗ[ℚ] ℚ × ℚ) (backward : (ℚ × ℚ) →ₗ[ℚ] homology b)
    (hf : Function.Injective forward) (hb : Function.Injective backward)
    (hfilt : (filteredHomology b).map forward ≤ unknotHigh)
    (hbilt : unknotHigh.map backward ≤ filteredHomology b) :
    rankAtOne b = 1 := by
  have h₁ := filtered_finrank_le forward hf hfilt
  have h₂ := filtered_finrank_le backward hb hbilt
  rw [finrank_unknotHigh] at h₁ h₂
  rw [rankAtOne_eq_finrank_filteredHomology b hd, le_antisymm h₁ h₂]
  rfl

end

end Submission.Lib.LeeFiltered
