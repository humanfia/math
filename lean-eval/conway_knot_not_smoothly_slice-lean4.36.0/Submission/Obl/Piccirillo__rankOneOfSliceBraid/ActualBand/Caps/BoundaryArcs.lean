-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/BoundaryArcs.lean.
-- Adapted from o108/x0322, BoundaryArcs.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.FootPatch
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimParameters

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Set Function Filter Topology Metric LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__matchSplitRims (unitCircle_range unitCircle_simpleLoop)
open scoped unitInterval

noncomputable section

/-- Two complementary arcs, with the same ordered endpoints. -/
structure BoundaryArcs (K : Set Plane) where
  long : C(I,Plane)
  short : C(I,Plane)
  long_inj : Injective long
  short_inj : Injective short
  meet : ∀ {t u}, long t = short u → (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = 1)
  zero : long 0 = short 0
  one : long 1 = short 1
  cover : range long ∪ range short = frontier K

/-- Cut at the given clock and at a second clock less than one turn ahead. -/
private theorem cut_clock (c : C(ℝ,Plane)) {K : Set Plane}
    (cov : range c = frontier K) (clock : ∀ t u, c t = c u ↔ ∃ k : ℤ, t = u+k)
    (a δ : ℝ) (hδ : 0 < δ) (lt : δ < 1) :
    ∃ S : BoundaryArcs K, ∀ t, S.short t = c (a+δ*t) := by
  let l (t : I) := a - (1-δ)*t
  let r (t : I) := a + δ*t
  let f : C(I,Plane) := ⟨c ∘ l, c.continuous.comp (by dsimp [l]; fun_prop)⟩
  let g : C(I,Plane) := ⟨c ∘ r, c.continuous.comp (by dsimp [r]; fun_prop)⟩
  have ld := sub_pos.mpr lt
  have bl (t : I) : l t ∈ Icc (a-(1-δ)) a := by
    dsimp [l]; constructor <;> nlinarith [mul_nonneg ld.le t.2.1,mul_le_of_le_one_right ld.le t.2.2]
  have br (t : I) : r t ∈ Icc a (a+δ) := by
    dsimp [r]; constructor <;> nlinarith [mul_nonneg hδ.le t.2.1,mul_le_of_le_one_right hδ.le t.2.2]
  have short_eq {t u : ℝ} (h : c t = c u) (lo : u-1<t) (hi : t<u+1) : t = u := by
    obtain ⟨k,hk⟩ := (clock ..).mp h
    have le : (-1:ℝ) < (k:ℝ) := by linarith
    have ge : (k:ℝ) < 1 := by linarith
    have h₀ : k = 0 := by exact_mod_cast (show k = 0 by
      have : -1 < k := by exact_mod_cast le
      have : k < 1 := by exact_mod_cast ge
      omega)
    simpa [h₀] using hk
  have per : Periodic c 1 := fun t => (clock ..).mpr ⟨1,by simp⟩
  refine ⟨⟨f,g,?_,?_,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro t u he
    have eq := short_eq (t := l t) (u := l u) he (by linarith [(bl t).1,(bl u).2])
      (by linarith [(bl t).2,(bl u).1])
    apply Subtype.ext
    exact mul_left_cancel₀ ld.ne' (sub_right_injective eq)
  · intro t u he
    have eq := short_eq (t := r t) (u := r u) he (by linarith [(br t).1,(br u).2])
      (by linarith [(br t).2,(br u).1])
    exact Subtype.ext (mul_left_cancel₀ hδ.ne' (add_left_cancel eq))
  · intro t u he
    obtain ⟨k,hk⟩ := (clock (l t) (r u)).mp he
    have lo : (-1:ℝ) ≤ (k:ℝ) := by linarith [(bl t).1,(br u).2]
    have hi : (k:ℝ) ≤ 0 := by linarith [(bl t).2,(br u).1]
    have ek : k = 0 ∨ k = -1 := by
      have : -1 ≤ k := by exact_mod_cast lo
      have : k ≤ 0 := by exact_mod_cast hi
      omega
    dsimp [l,r] at hk
    rcases ek with rfl | rfl <;> norm_num at hk
    · have ht : (1-δ)*(t:ℝ) = 0 := by linarith [mul_nonneg ld.le t.2.1,mul_nonneg hδ.le u.2.1]
      have hu : δ*(u:ℝ) = 0 := by linarith [mul_nonneg ld.le t.2.1,mul_nonneg hδ.le u.2.1]
      exact Or.inl ⟨Subtype.ext ((mul_eq_zero.mp ht).resolve_left ld.ne'),
        Subtype.ext ((mul_eq_zero.mp hu).resolve_left hδ.ne')⟩
    · have l0 := mul_nonneg ld.le (sub_nonneg.mpr t.2.2)
      have r0 := mul_nonneg hδ.le (sub_nonneg.mpr u.2.2)
      have ht : (1-δ)*(1-(t:ℝ)) = 0 := by nlinarith
      have hu : δ*(1-(u:ℝ)) = 0 := by nlinarith
      exact Or.inr ⟨Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left ld.ne')).symm,
        Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hδ.ne')).symm⟩
  · simp [f,g,l,r]
  · apply (clock ..).mpr
    exact ⟨-1,by simp [l,r]; ring⟩
  · rw [← cov]
    apply Subset.antisymm (union_subset (by rintro _ ⟨t,rfl⟩; exact mem_range_self (l t))
      (by rintro _ ⟨t,rfl⟩; exact mem_range_self (r t)))
    rw [← per.image_Icc zero_lt_one (a-(1-δ))]
    rintro _ ⟨x,⟨hx,hy⟩,rfl⟩
    by_cases h : x ≤ a
    · left
      let t : I := ⟨(a-x)/(1-δ),div_nonneg (sub_nonneg.mpr h) ld.le,
        (div_le_one ld).mpr (by linarith)⟩
      exact ⟨t,congrArg c (by dsimp [l,t]; field_simp; ring)⟩
    · right
      let t : I := ⟨(x-a)/δ,div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hδ.le,
        (div_le_one hδ).mpr (by linarith)⟩
      exact ⟨t,congrArg c (by dsimp [r,t]; field_simp; ring)⟩

theorem local_boundary_arcs {d : ℕ} (B : Presentation d) (i : Fin B.disks)
    (P : FootPatch (diskSet B i)) {R : ℝ} (hr : 0 < R) (hr' : R ≤ P.radius) :
    ∃ (S : BoundaryArcs (diskSet B i)) (v : C(I,ℝ)), Injective v ∧
      (∀ t, |v t| < R) ∧ ∀ t, S.short t = P.coord (0,v t) := by
  let base (t : ℝ) : ↥disk2 := ⟨unitCircle t,(show unitCircle t ∈ circle1 from
    unitCircle_range ▸ mem_range_self t).le⟩
  let c : C(ℝ,Plane) := ⟨diskBoundaryParam B i,(B.disk i).continuous.comp
    (show Continuous base from unitCircle_simpleLoop.cont.subtype_mk _)⟩
  have cov : range c = frontier (diskSet B i) := range_diskBoundaryParam B i
  obtain ⟨a,ha⟩ := (cov.symm ▸ P.center : P.coord 0 ∈ range c)
  have src : (0:Plane) ∈ P.coord.source := P.available (mem_ball_self P.positive)
  have inv : P.coord.symm (c a) = 0 := ha ▸ P.coord.left_inv src
  have tmp : Tendsto (P.coord.symm ∘ c) (𝓝 a) (𝓝 (0:Plane)) := by
    rw [← inv]
    exact (P.coord.continuousAt_symm (ha ▸ P.coord.map_source src)).comp c.continuous.continuousAt
  have ev : ∀ᶠ t in 𝓝 a, P.coord.symm (c t) ∈ ball 0 R ∧ c t ∈ P.coord.target :=
    (tmp.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).and
      (c.continuous.continuousAt.eventually (P.coord.open_target.mem_nhds (ha ▸ P.coord.map_source src)))
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp ev
  let δ := min ε 1 / 2
  have hδ : 0 < δ := half_pos (lt_min hε zero_lt_one)
  have small : δ < ε := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left ..)
  have short : δ < 1 := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_right ..)
  have clock (t u : ℝ) : c t = c u ↔ ∃ k : ℤ, t = u+k := by
    have h : c t = c u ↔ base t = base u := (disk_embedding B i).injective.eq_iff
    rw [h,Subtype.ext_iff]
    exact Complex.equivRealProdCLM.symm.injective.eq_iff.symm.trans
      (Piccirillo__polygonalClosureOfBoundaryClass.phase_eq_iff t u)
  obtain ⟨S,hs⟩ := cut_clock c cov clock a δ hδ short
  have near (t : I) : P.coord.symm (S.short t) ∈ ball 0 R ∧ S.short t ∈ P.coord.target := by
    rw [hs]
    apply sub
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg (mul_nonneg hδ.le t.2.1)]
    exact (mul_le_of_le_one_right hδ.le t.2.2).trans_lt small
  let x (t : I) := P.coord.symm (S.short t)
  let v : C(I,ℝ) := ⟨fun t => (x t).2, continuous_snd.comp
    (P.coord.continuousOn_symm.comp_continuous S.short.continuous fun t => (near t).2)⟩
  have hx (t : I) : x t = (0,v t) := by
    have fr : S.short t ∈ frontier (diskSet B i) := S.cover ▸ Or.inr (mem_range_self t)
    have m := (near t).1
    have mh : x t ∈ ball 0 P.radius := ball_subset_ball hr' m
    have eq : P.coord (x t) = S.short t := P.coord.right_inv (near t).2
    have le := (P.side _ mh).mp (eq ▸ (diskSet_closed B i).frontier_subset fr)
    exact Prod.ext (le_antisymm le (le_of_not_gt fun lt => fr.2 (eq ▸ P.inner mh lt))) rfl
  have eq (t : I) : S.short t = P.coord (0,v t) := by rw [← hx]; exact (P.coord.right_inv (near t).2).symm
  refine ⟨S,v,fun t u h => S.short_inj (by rw [eq t,eq u,h]),?_,eq⟩
  intro t
  have m := (near t).1
  change x t ∈ ball 0 R at m
  simpa [hx,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs] using m

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
