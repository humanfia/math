-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FoldCorner.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TerminalCorner

/-! Turn a transverse intersection of two sublevel sets into a half-space
by straightening its quadrant. The same chart reads both the region and
its full two-face rim. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Topology LeanEval.KnotTheory
open scoped ContDiff

namespace CornerModel
abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × Plane

/-- Remember the larger height and the signed difference of the two
heights. The larger height cuts out the whole quadrant. -/
def fold : ((ℝ × ℝ) × ℝ) ≃ₜ Space where
  toFun z := (max z.1.1 z.1.2,z.1.1-z.1.2,z.2)
  invFun z := ((z.1 + min z.2.1 0, z.1 - max z.2.1 0),z.2.2)
  left_inv := by
    rintro ⟨⟨a,b⟩,c⟩
    by_cases le : a ≤ b
    · simp [max_eq_right le,min_eq_left (sub_nonpos.mpr le),max_eq_right (sub_nonpos.mpr le)]
    · have le' := le_of_not_ge le
      simp [max_eq_left le',min_eq_right (sub_nonneg.mpr le'),max_eq_left (sub_nonneg.mpr le')]
  right_inv := by
    rintro ⟨s,u,c⟩
    by_cases le : u ≤ 0
    · simp [min_eq_left le,max_eq_right le,max_eq_right (show s+u ≤ s by linarith)]
    · have le' := le_of_not_ge le
      simp [min_eq_right le',max_eq_left le',max_eq_left (show s-u ≤ s by linarith)]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def half : Set Space := {z | z.1 ≤ 0}

def face : Set Space := {z | z.1 = 0}

theorem frontier_half : frontier half = face := by
  have hh : half = Set.Iic (0:ℝ) ×ˢ (univ : Set Plane) := by ext; simp [half]
  rw [hh]
  rw [frontier_prod_univ_eq,frontier_Iic]
  ext z
  simp [face]

/-- A submersion from physical space to the real line provides the first
coordinate of a chart into three real coordinates. -/
theorem one_coordinate {b : R3 → ℝ} {U : Set R3} {x : R3} (op : IsOpen U) (hx : x ∈ U)
    (smooth : ContDiffOn ℝ ∞ b U) (reg : fderiv ℝ b x ≠ 0) :
    ∃ e : OpenPartialHomeomorph R3 Space, x ∈ e.source ∧ e.source ⊆ U ∧ ∀ z, (e z).1 = b z := by
  let L := fderiv ℝ b x
  have pick : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact reg (ContinuousLinearMap.ext h)
  obtain ⟨v,hv⟩ := pick
  have surj : Surjective L := fun t => ⟨(t/L v) • v,by rw [map_smul]; change t / L v * L v = t; field_simp⟩
  obtain ⟨a,xa,au,_,_,first,_⟩ := CornerCoordinates.exists_submersion_chart op hx smooth surj
  have dim : Module.finrank ℝ L.ker = Module.finrank ℝ Plane := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ L.range + Module.finrank ℝ L.ker = Module.finrank ℝ R3 at h
    rw [LinearMap.range_eq_top.mpr surj,finrank_top] at h
    simp [R3,Plane,Module.finrank_prod] at h ⊢
    omega
  let k := ContinuousLinearEquiv.ofFinrankEq dim
  let m := (Homeomorph.refl ℝ).prodCongr k.toHomeomorph
  exact ⟨a.trans m.toOpenPartialHomeomorph,⟨xa,trivial⟩,fun _ hz => au hz.1,first⟩

private theorem max_zero (a b : ℝ) :
    max a b = 0 ↔ (a ≤ 0 ∧ b ≤ 0) ∧ (a = 0 ∨ b = 0) := by
  constructor
  · intro h
    refine ⟨max_le_iff.mp h.le,?_⟩
    rcases le_total a b with le|le
    · exact Or.inr ((max_eq_right le).symm.trans h)
    · exact Or.inl ((max_eq_left le).symm.trans h)
  · rintro ⟨⟨la,lb⟩,rfl|rfl⟩
    · exact max_eq_left lb
    · exact max_eq_right la

theorem local_fold {Y : Type} [TopologicalSpace Y] (p : Y → R3) (hp : IsLocalHomeomorph p)
    {ρ : R3 → ℝ} (sρ : ContDiff ℝ ∞ ρ) (rρ : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (σ : ℝ) (unit : σ = 1 ∨ σ = -1) (Ψ : RegularCutoff p ρ) (y : Y)
    (hy : y ∈ cornerRim p ρ σ Ψ.height) :
    ∃ e : OpenPartialHomeomorph Y Space, y ∈ e.source ∧ e.IsImage (cornerRegion p ρ σ Ψ.height) half ∧
      e.IsImage (cornerRim p ρ σ Ψ.height) face := by
  obtain ⟨b,yb,pb⟩ := hp y
  have read (z : Y) : b z = p z := congrFun pb.symm z
  let x := b y
  have xb := b.map_source yb
  let u := Ψ.height ∘ b.symm
  let v (z : R3) := σ * ρ z
  have su : ContDiffOn ℝ ∞ u b.target := Ψ.smooth b read
  have sv : ContDiff ℝ ∞ v := contDiff_const.mul sρ
  have ur (z : Y) (zsrc : z ∈ b.source) : u (b z) = Ψ.height z := congrArg Ψ.height (b.left_inv zsrc)
  have vr (z : Y) : v (b z) = σ * ρ (p z) := congrArg (fun t => σ * ρ t) (read z)
  have nz : σ ≠ 0 := by rcases unit with h|h <;> rw [h] <;> norm_num
  have vz (z : Y) : v (b z) = 0 ↔ ρ (p z) = 0 := by rw [vr,mul_eq_zero]; simp [nz]
  have dv : fderiv ℝ v x = σ • fderiv ℝ ρ x := ((sρ.differentiable (by simp) x).hasFDerivAt.const_mul σ).fderiv
  have vreg (h : v x = 0) : fderiv ℝ v x ≠ 0 := by
    rw [dv]
    exact smul_ne_zero nz (rρ x ((mul_eq_zero.mp h).resolve_left nz))
  have uy : u x ≤ 0 := (ur y yb).symm ▸ hy.1.1
  have vy : v x ≤ 0 := (vr y).symm ▸ hy.1.2
  by_cases hu : u x = 0
  · have reg := Ψ.regular b read x xb hu
    by_cases hv : v x = 0
    · have indep (c : ℝ) : fderiv ℝ u x ≠ c • fderiv ℝ v x := by
        rw [dv,smul_smul]
        exact reg.2 ((mul_eq_zero.mp hv).resolve_left nz) _
      obtain ⟨a,xa,_,_,_,heights,_⟩ := CornerCoordinates.exists_three_dimensional_corner_chart b.open_target xb sv.contDiffOn su (vreg hv) indep
      let e := (b.trans a).trans fold.toOpenPartialHomeomorph
      have ht (z : Y) : (e z).1 = max (v (b z)) (u (b z)) := congrArg (fun t : ℝ × ℝ => max t.1 t.2) (heights (b z))
      refine ⟨e,⟨⟨yb,xa⟩,trivial⟩,fun {z} hz => ?_,fun {z} hz => ?_⟩
      · change (e z).1 ≤ 0 ↔ _
        rw [ht,max_le_iff,vr,ur _ hz.1.1]
        exact and_comm
      · change (e z).1 = 0 ↔ _
        rw [ht,max_zero,vz,ur _ hz.1.1,vr]
        exact and_congr and_comm or_comm
    · let U := b.target ∩ {z | v z < 0}
      have op : IsOpen U := b.open_target.inter (isOpen_lt sv.continuous continuous_const)
      obtain ⟨a,xa,inside,ht⟩ := one_coordinate op ⟨xb,lt_of_le_of_ne vy hv⟩ (su.mono inter_subset_left) reg.1
      let e := b.trans a
      have stay (z : Y) (hz : z ∈ e.source) : σ*ρ (p z) < 0 := (vr z) ▸ (inside hz.2).2
      have first (z : Y) (hz : z ∈ e.source) : (e z).1 = Ψ.height z := (ht _).trans (ur z hz.1)
      refine ⟨e,⟨yb,xa⟩,fun {z} hz => ?_,fun {z} hz => ?_⟩
      · change (e z).1 ≤ 0 ↔ _
        simp [cornerRegion,first z hz,(stay z hz).le]
      · have nρ : ρ (p z) ≠ 0 := fun h => (stay z hz).ne (by rw [h,mul_zero])
        change (e z).1 = 0 ↔ _
        rw [first z hz]
        exact ⟨fun h => ⟨⟨h.le,(stay z hz).le⟩,Or.inl h⟩,fun h => h.2.resolve_right nρ⟩
  · have hu' := lt_of_le_of_ne uy hu
    have hv : v x = 0 := (vz y).mpr (hy.2.resolve_left (fun h => hu ((ur y yb).trans h)))
    let U := b.target ∩ {z | u z < 0}
    have op : IsOpen U := su.continuousOn.isOpen_inter_preimage b.open_target isOpen_Iio
    obtain ⟨a,xa,inside,ht⟩ := one_coordinate op ⟨xb,hu'⟩ sv.contDiffOn (vreg hv)
    let e := b.trans a
    have stay (z : Y) (hz : z ∈ e.source) : Ψ.height z < 0 := (ur z hz.1) ▸ (inside hz.2).2
    have first (z : Y) : (e z).1 = v (b z) := ht _
    refine ⟨e,⟨yb,xa⟩,fun {z} hz => ?_,fun {z} hz => ?_⟩
    · change (e z).1 ≤ 0 ↔ _
      simp [cornerRegion,first,vr,(stay z hz).le]
    · change (e z).1 = 0 ↔ _
      rw [first,vz]
      exact ⟨fun h => ⟨⟨(stay z hz).le,by rw [h,mul_zero]⟩,Or.inr h⟩,fun h => h.2.resolve_left (stay z hz).ne⟩

end CornerModel
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
