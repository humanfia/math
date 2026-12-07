-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Counts/Axis.lean.
-- Adapted from o108/x0243, Axis.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Counts.Halves
import Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.MeridianGaps

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts

open Function Set Topology LeanEval.KnotTheory Submission.Lib.RibbonSurface
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
  (domain_iff planeDist planeDist_nonneg planeDist_sq capSquaredDist center unitLen unitLen_pos)
open Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians
  (Base slit exists_gap)

noncomputable section

private def gap {d : ℕ} (j : Fin (d+1)) : Set ℝ :=
  {x | x ∈ Icc (-1 : ℝ) 1 ∧
    (∀ i : Fin d, i.val < j.val → (center i).1 + 4*unitLen d ≤ x) ∧
    (∀ i : Fin d, j.val ≤ i.val → x ≤ (center i).1 - 4*unitLen d)}

private theorem gap_compact {d : ℕ} (j : Fin (d+1)) : IsCompact (gap j) := by
  have hg : gap j = Icc (-1 : ℝ) 1 ∩ (⋂ i : {i : Fin d // i.val < j.val}, Ici ((center i.val).1+4*unitLen d)) ∩
      (⋂ i : {i : Fin d // j.val ≤ i.val}, Iic ((center i.val).1-4*unitLen d)) := by
    ext x
    simp [gap, and_assoc]
  rw [hg]
  exact (isCompact_Icc.inter_right (isClosed_iInter fun _ => isClosed_Ici)).inter_right
    (isClosed_iInter fun _ => isClosed_Iic)

private theorem gap_connected {d : ℕ} (j : Fin (d+1)) : IsConnected (gap j) := by
  have ord : OrdConnected (gap j) := ⟨by
    intro a ha b hb x hx
    exact ⟨⟨ha.1.1.trans hx.1,hx.2.trans hb.1.2⟩,fun i hi => (ha.2.1 i hi).trans hx.1,
      fun i hi => hx.2.trans (hb.2.2 i hi)⟩⟩
  refine ⟨⟨16*unitLen d*((j.val : ℝ)+1/2),?_⟩,isPreconnected_iff_ordConnected.mpr ord⟩
  have len : 16*unitLen d*((d:ℝ)+1)=1 := by unfold unitLen; field_simp
  have ju : (j.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hpos := unitLen_pos d
  constructor
  · constructor
    · have z : 0 ≤ 16*unitLen d*((j.val : ℝ)+1/2) := by positivity
      linarith
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ju) hpos.le,len,hpos]
  constructor
  · intro i hi
    have e : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast hi
    change 16*unitLen d*((i.val : ℝ)+1)+4*unitLen d ≤ _
    nlinarith only [mul_nonneg (sub_nonneg.mpr e) hpos.le,hpos]
  · intro i hi
    have e : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi
    change _ ≤ 16*unitLen d*((i.val : ℝ)+1)-4*unitLen d
    nlinarith only [mul_nonneg (sub_nonneg.mpr e) hpos.le,hpos]

private theorem axis_mem {d : ℕ} {x : ℝ} : (x,0) ∈ domain d ↔
    x ∈ Icc (-1 : ℝ) 1 ∧ ∀ i : Fin d, 4*unitLen d ≤ |x-(center i).1| := by
  have he (i : Fin d) : planeDist (x,0) (center i) = |x-(center i).1| := by
    apply (sq_eq_sq₀ (planeDist_nonneg ..) (abs_nonneg _)).mp
    rw [planeDist_sq,sq_abs]
    simp [capSquaredDist,Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.center]
  rw [domain_iff]
  simp only [he]
  apply and_congr_left'
  change x^2+0^2≤1 ↔ -1≤x ∧ x≤1
  constructor
  · intro h
    constructor <;> nlinarith only [h]
  · rintro ⟨lo,hi⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1+x by linarith only [lo])]

private theorem gap_in_domain {d : ℕ} {j : Fin (d+1)} {x : ℝ} (h : x ∈ gap j) :
    (x,0) ∈ domain d := by
  refine axis_mem.mpr ⟨h.1,fun i => ?_⟩
  rcases lt_or_ge i.val j.val with e | e
  · exact (show 4*unitLen d ≤ x-(center i).1 by linarith only [h.2.1 i e]).trans (le_abs_self _)
  · exact (show 4*unitLen d ≤ -(x-(center i).1) by linarith only [h.2.2 i e]).trans (neg_le_abs _)

private theorem axis_in_gap {d : ℕ} {x : ℝ} (hx : (x,0) ∈ domain d) : ∃ j : Fin (d+1), x ∈ gap j := by
  obtain ⟨box,sep⟩ := axis_mem.mp hx
  let c (i : Fin d) : ℂ := (center i).1
  have hpos := unitLen_pos d
  have ne (i : Fin d) : x ≠ (center i).1 := by
    intro e
    have h := sep i
    rw [e,sub_self,abs_zero] at h
    linarith
  let p : Base c := ⟨(x:ℂ),by simpa using abs_le.mpr box, fun i e => ne i (congrArg Complex.re e)⟩
  have mono : StrictMono (fun i => (c i).re) := by
    intro i j h
    have h' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast h
    change 16*unitLen d*((i.val : ℝ)+1) < 16*unitLen d*((j.val : ℝ)+1)
    gcongr
  have overlap : p ∈ slit c (-1) ∩ slit c 1 := ⟨fun i e => (ne i e).elim,fun i e => (ne i e).elim⟩
  obtain ⟨j,lo,hi⟩ := exists_gap mono overlap
  refine ⟨j,box, fun i e => ?_, fun i e => ?_⟩
  · have neg : (center i).1 < x := lo i e
    have h := sep i
    rw [abs_of_nonneg (sub_nonneg.mpr neg.le)] at h
    linarith
  · have pos : x < (center i).1 := hi i e
    have h := sep i
    rw [abs_of_nonpos (sub_nonpos.mpr pos.le)] at h
    linarith

private theorem gap_unique {d : ℕ} {j k : Fin (d+1)} {x : ℝ} (h : x ∈ gap j) (g : x ∈ gap k) :
    j=k := by
  have no {u v : Fin (d+1)} (hu : x ∈ gap u) (hv : x ∈ gap v) (lt : u < v) : False := by
    let i : Fin d := ⟨u.val,by have := v.isLt; change u.val < v.val at lt; omega⟩
    have a := hu.2.2 i le_rfl
    have b := hv.2.1 i lt
    linarith only [a,b,unitLen_pos d]
  exact le_antisymm (le_of_not_gt (no g h)) (le_of_not_gt (no h g))

private def gapCharts (d : ℕ) [∀ j : Fin (d+1), CompactSpace ↥(gap j)] :
    (Σ j : Fin (d+1), ↥(gap j)) ≃ₜ (halves d).overlap := by
  let f (x : Σ j : Fin (d+1), ↥(gap j)) : Plane := (x.2.val,0)
  apply chartsOn _ f (continuous_sigma_iff.mpr fun j => continuous_subtype_val.prodMk continuous_const)
  · rintro ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ e
    obtain rfl : x=y := congrArg Prod.fst e
    obtain rfl := gap_unique hx hy
    rfl
  · intro p
    exact gap_in_domain p.2.property
  · rintro ⟨⟨x,y⟩,h⟩
    rw [mem_halves_overlap]
    constructor
    · rintro (rfl : y=0)
      obtain ⟨j,hj⟩ := axis_in_gap h
      exact ⟨⟨j,⟨x,hj⟩⟩,rfl⟩
    · rintro ⟨z,e⟩
      exact (congrArg Prod.snd e).symm

/-- A disk with d holes has d independent circle windings. -/
theorem winding_rank_domain (d : ℕ) : Module.finrank ℤ (Winding (domain d)) = d := by
  let _ : ContractibleSpace ((halves d).A) := half_contractible d 1 (by norm_num)
  let _ : ContractibleSpace ((halves d).B) := half_contractible d (-1) (by norm_num)
  let _ : ConnectedSpace (domain d) := isConnected_iff_connectedSpace.mp (domain_connected d)
  let _ (j : Fin (d+1)) : CompactSpace ↥(gap j) := isCompact_iff_compactSpace.mp (gap_compact j)
  let _ (j : Fin (d+1)) : ConnectedSpace ↥(gap j) := isConnected_iff_connectedSpace.mp (gap_connected j)
  have h := (halves d).count (componentCount_connected _) (componentCount_connected _)
    (componentCount_charts (gapCharts d)) (componentCount_connected _) (hasLifts_contractible _)
    (hasLifts_contractible _)
  simp only [Fintype.card_fin] at h
  omega

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts
