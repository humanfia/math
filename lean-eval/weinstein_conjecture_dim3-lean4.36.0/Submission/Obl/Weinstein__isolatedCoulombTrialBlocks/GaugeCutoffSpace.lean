-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, GaugeCutoffSpace.lean.
-- Adapted from this LOT tree, o060/x0156 at f9926de, GaugeCutoffSpace.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, GaugeCutoffSpace.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.IndexCutoff

/-! Scalar, Coulomb and phase-transverse coordinates in a reference
spectral window. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Module Set
open scoped RealInnerProductSpace
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (D : Reference V) (S : End ℝ V)

def scalarSpace (n : ℕ) : Submodule ℝ V := space D n ⊓ (S-LinearMap.id).ker

def spatialSpace (n : ℕ) : Submodule ℝ V := space D n ⊓ (S.ker ⊓ (S.comp D.op).ker)

def transverseSpace (ψ : V) (n : ℕ) : Submodule ℝ V :=
  spatialSpace D S n ⊓ ((innerₛₗ ℝ) ψ).ker

theorem mem_scalarSpace (n : ℕ) (x : V) : x ∈ scalarSpace D S n ↔ x ∈ space D n ∧ S x = x := by
  change (_ ∧ S x - x = 0) ↔ _
  rw [sub_eq_zero]
  rfl

theorem mem_spatialSpace (n : ℕ) (x : V) :
    x ∈ spatialSpace D S n ↔ x ∈ space D n ∧ S x = 0 ∧ S (D.op x) = 0 := Iff.rfl

theorem mem_transverseSpace (ψ : V) (n : ℕ) (x : V) :
    x ∈ transverseSpace D S ψ n ↔ x ∈ spatialSpace D S n ∧ ⟪x,ψ⟫ = 0 := by
  change (_ ∧ ⟪ψ,x⟫ = 0) ↔ _
  rw [real_inner_comm x ψ]
  rfl

scoped instance (n : ℕ) : FiniteDimensional ℝ (scalarSpace D S n) :=
  Submodule.finiteDimensional_of_le (show scalarSpace D S n ≤ space D n from inf_le_left)

scoped instance (n : ℕ) : FiniteDimensional ℝ (spatialSpace D S n) :=
  Submodule.finiteDimensional_of_le (show spatialSpace D S n ≤ space D n from inf_le_left)

scoped instance (ψ : V) (n : ℕ) : FiniteDimensional ℝ (transverseSpace D S ψ n) :=
  Submodule.finiteDimensional_of_le (show transverseSpace D S ψ n ≤ spatialSpace D S n from inf_le_left)

variable (hs : S.IsSymmetric) (idem : ∀ v, S (S v) = S v)
  (orth : ∀ v, S (D.op (S v)) = 0)

include hs idem orth in
/-- The reference window is the sum of Coulomb tests, derivatives of scalar
tests, and scalar tests. All three components stay inside the window. -/
theorem reference_decompose (n : ℕ) (inv : ∀ v ∈ space D n, S v ∈ space D n)
    (x : space D n) : ∃ c ∈ spatialSpace D S n, ∃ f ∈ scalarSpace D S n,
      ∃ z ∈ scalarSpace D S n, (x:V) = c + D.op f + z := by
  let Z := scalarSpace D S n
  let G := D.op.comp Z.subtype
  let U := G.range
  let z := S (x:V)
  have hz : z ∈ scalarSpace D S n := (mem_scalarSpace D S n _).mpr ⟨inv _ x.property,idem _⟩
  let q := (x:V)-z
  let v := U.starProjection q
  obtain ⟨f,hf⟩ := U.starProjection_apply_mem q
  change D.op (f:V) = v at hf
  let c := q-v
  have ff := (mem_scalarSpace D S n (f:V)).mp f.property
  have cw : c ∈ space D n := (space D n).sub_mem
    ((space D n).sub_mem x.property ((mem_scalarSpace D S n _).mp hz).1)
    (hf ▸ preserves_band _ _ ff.1)
  have df : S v = 0 := by rw [← hf,← ff.2]; exact orth _
  have sc : S c = 0 := by
    change S (((x:V)-S (x:V))-v) = _
    rw [map_sub,map_sub,idem,df,sub_self,sub_zero]
  have dcw := preserves_band D.op _ cw
  let s := S (D.op c)
  have sz : s ∈ Z := (mem_scalarSpace D S n _).mpr ⟨inv _ dcw,idem _⟩
  have ort : ⟪c,D.op s⟫ = 0 := U.starProjection_inner_eq_zero q _ ⟨⟨s,sz⟩,rfl⟩
  have e : ⟪s,s⟫ = 0 := by
    calc
      _ = ⟪D.op c,S s⟫ := hs _ _
      _ = ⟪D.op c,s⟫ := by rw [show S s = s from idem _]
      _ = 0 := (D.symmetric c s).trans ort
  refine ⟨c,(mem_spatialSpace D S n c).mpr ⟨cw,sc,inner_self_eq_zero.mp e⟩,f.val,f.property,z,hz,?_⟩
  rw [hf]
  change (x:V) = ((x:V)-z-v)+v+z
  abel

theorem proj_spatial (n : ℕ) (inv : ∀ v ∈ space D n, S v ∈ space D n)
    (hs : S.IsSymmetric) {v : V} (h : S v = 0) (h' : S (D.op v) = 0) :
    (space D n).starProjection v ∈ spatialSpace D S n := by
  let P := (space D n).starProjection
  have commute (w : V) : P (S w) = S (P w) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (inv _ ((space D n).starProjection_apply_mem w))
    intro a ha
    rw [← map_sub,hs]
    exact (space D n).starProjection_inner_eq_zero _ _ (inv a ha)
  exact (mem_spatialSpace D S n _).mpr ⟨(space D n).starProjection_apply_mem v,
    (commute v).symm.trans (by rw [h,map_zero]),
    by rw [← project_reference,← commute,h',map_zero]⟩

include hs idem orth in
/-- At a window that detects the constant phase, projected true gauge
directions together with phase-transverse Coulomb fields cover the full
reference window, including its scalar-constant coordinate. -/
theorem projected_decompose (n : ℕ) (A : End ℝ V) (inv : ∀ v ∈ space D n, S v ∈ space D n)
    (mix : ∀ f ∈ scalarSpace D S n, S (A f-D.op f) = 0 ∧ S (D.op (A f-D.op f)) = 0)
    (p : V) (hp : p ∈ scalarSpace D S n) (dp : D.op p = 0)
    (detected : (space D n).starProjection (A p) ≠ 0) (x : space D n) :
    ∃ c ∈ transverseSpace D S (A p) n, ∃ f ∈ scalarSpace D S n, ∃ z ∈ scalarSpace D S n,
      (space D n).starProjection (c+z+A f) = (x:V) := by
  let P := (space D n).starProjection
  obtain ⟨b,hb,f,hf,z,hz,he⟩ := reference_decompose D S hs idem orth n inv x
  let K := A-D.op
  have kmem (u : V) (hu : u ∈ scalarSpace D S n) : P (K u) ∈ spatialSpace D S n :=
    proj_spatial D S n inv hs (mix u hu).1 (mix u hu).2
  let c := b-P (K f)
  have hc : c ∈ spatialSpace D S n := (spatialSpace D S n).sub_mem hb (kmem f hf)
  let ψ := P (A p)
  have pp : ψ ∈ spatialSpace D S n := by
    have hh := kmem p hp
    change P (A p-D.op p) ∈ _ at hh
    simpa only [dp,sub_zero] using hh
  let t := ⟪c,ψ⟫ / ‖ψ‖^2
  let c₀ := c-t • ψ
  have hc₀ : c₀ ∈ spatialSpace D S n :=
    (spatialSpace D S n).sub_mem hc ((spatialSpace D S n).smul_mem t pp)
  have ht : ⟪c₀,A p⟫ = 0 := by
    have w := ((mem_spatialSpace D S n _).mp hc₀).1
    have proj : ⟪c₀,A p⟫ = ⟪c₀,ψ⟫ := by
      change _ = ⟪c₀,(space D n).starProjection (A p)⟫
      rw [← (space D n).inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr w]
    rw [proj]
    change ⟪c-t • ψ,ψ⟫ = _
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr detected))).symm
  refine ⟨c₀,(mem_transverseSpace D S (A p) n c₀).mpr ⟨hc₀,ht⟩,f+t • p,
    (scalarSpace D S n).add_mem hf ((scalarSpace D S n).smul_mem t hp),z,hz,?_⟩
  change P (c₀+z+A (f+t • p)) = _
  have w₀ := ((mem_spatialSpace D S n _).mp hc₀).1
  have wz := ((mem_scalarSpace D S n _).mp hz).1
  have wdf : D.op f ∈ space D n := preserves_band _ _ (((mem_scalarSpace D S n _).mp hf).1)
  rw [map_add,Submodule.starProjection_eq_self_iff.mpr ((space D n).add_mem w₀ wz),
    map_add,map_smul,map_add,map_smul,he]
  change (b-P (A f-D.op f)-t • ψ+z)+(P (A f)+t • ψ) = b+D.op f+z
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr wdf]
  abel

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex
