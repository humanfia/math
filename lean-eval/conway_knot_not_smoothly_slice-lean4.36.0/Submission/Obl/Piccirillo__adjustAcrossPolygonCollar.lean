import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbySplice
import Submission.Lib.SpliceCollar
import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.StripCharts
import Submission.Lib.ConwayLongitude.EditPaths

/-! Cut the base polygon at its first two vertices. Moving the first arc from
the lower rim and the complementary arc from the upper rim gives the same
intermediate loop along the two vertical seams. -/

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands Submission.Lib.SpliceCollar

theorem rims_reachable {p s : Loop} (C : Collar p s) (hp : Simple p) {O : Set Point}
    (clear : Disjoint (C.map '' cylinder p) O) : reach O (locus p) = reach O (locus s) := by
  let n : ℚ := p.length
  have n₁ : 1 < n := by dsimp [n]; exact_mod_cast (show 1 < p.length by have := hp.1; omega)
  let up := AffineMap.id ℚ ℚ
  let down : ℚ →ᵃ[ℚ] ℚ := lineMap (1:ℚ) 0
  have up_full : up '' unitI = unitI := image_id _
  have down_full : down '' unitI = unitI := by
    rw [show down '' unitI = segment ℚ (1:ℚ) 0 from line_unit 1 0,segment_symm,segment_eq_Icc zero_le_one]
  let U := intervalView hp 0 1 le_rfl n₁.le zero_lt_one (Or.inr n₁) up up_full Function.injective_id
  let V := intervalView hp 1 n zero_le_one le_rfl n₁ (Or.inl zero_lt_one) down down_full
    (lineMap_injective ℚ one_ne_zero)
  have ug₀ : U.g 0 = clock p 0 := by change clock p (lineMap (0:ℚ) 1 0) = _; rw [lineMap_apply_zero]
  have ug₁ : U.g 1 = clock p 1 := by change clock p (lineMap (0:ℚ) 1 1) = _; rw [lineMap_apply_one]
  have vg₀ : V.g 0 = clock p 1 := by change clock p (lineMap (1:ℚ) n 0) = _; rw [lineMap_apply_zero]
  have vg₁ : V.g 1 = clock p 0 := by
    change clock p (lineMap (1:ℚ) n 1) = _
    rw [lineMap_apply_one]; exact clock_wrap p
  have uh₀ : U.h 0 = 0 := rfl
  have uh₁ : U.h 1 = 1 := rfl
  have vh₀ : V.h 0 = 1 := lineMap_apply_zero ..
  have vh₁ : V.h 1 = 0 := lineMap_apply_one ..
  have us : U.span = clock p '' Icc 0 1 := interval_span ..
  have vs : V.span = clock p '' Icc 1 n := interval_span ..
  have both : U.span ∪ V.span = locus p := by
    rw [us,vs,← image_union,Icc_union_Icc_eq_Icc zero_le_one n₁.le]
    exact clock_locus (by have := hp.1; omega)
  have contact : ∀ x ∈ U.span, x ∈ V.span → x = clock p 0 ∨ x = clock p 1 := by
    rw [us,vs]
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,e⟩
    have h := clock_coincide hp ⟨ht.1,ht.2.trans n₁.le⟩ ⟨zero_le_one.trans hu.1,hu.2⟩ e.symm
    rcases h with eq|⟨eq,_⟩|⟨eq,_⟩
    · exact Or.inr (congrArg (clock p) (le_antisymm ht.2 (eq ▸ hu.1)))
    · exact Or.inl (congrArg (clock p) eq)
    · change t = n at eq
      exact False.elim (n₁.not_ge (eq ▸ ht.2))
  have one : (1:ℚ) ∈ unitI := ⟨zero_le_one,le_rfl⟩
  have arcU := U.row_arc C clear 1 one
  have arcV := V.row_arc C clear 1 one
  simp only [ug₀,ug₁,uh₁] at arcU
  simp only [vg₀,vg₁,vh₁] at arcV
  have sweepU := U.push C clear V.span_sub
    (by simpa only [ug₀,ug₁] using contact)
    (by simpa only [ug₀,ug₁,uh₀] using arcV)
  have sweepV := V.push C clear U.span_sub
    (fun x hv hu => by rw [vg₀,vg₁]; exact (contact x hu hv).symm)
    (by simpa only [vg₀,vg₁,vh₀] using arcU)
  simp only [ug₀,ug₁,uh₀,uh₁] at sweepU
  simp only [vg₀,vg₁,vh₀,vh₁] at sweepV
  have bottom : row C V.span 0 ∪ row C U.span 0 = locus p := by
    rw [row_union,union_comm V.span,both,bottom_row]
  have top : row C U.span 1 ∪ row C V.span 1 = locus s := by rw [row_union,both]; exact C.upper
  rw [bottom] at sweepU
  rw [top] at sweepV
  exact sweepU.trans ((by ac_rfl : _ = _).trans sweepV.symm)

end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Submission.Lib.KirbyBands Submission.Lib.SpliceCollar
open Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

theorem Submission.Piccirillo.adjustAcrossPolygonCollar : ∀ (r k p s : Submission.Lib.KirbyBands.Loop) (C : Submission.Lib.SpliceCollar.Collar p s), Submission.Lib.KirbyBands.Diagram.Valid ⟨r,p,k⟩ → Disjoint (Submission.Lib.SpliceCollar.Collar.map C '' Submission.Lib.SpliceCollar.cylinder p) (Submission.Lib.KirbyBands.locus r ∪ Submission.Lib.KirbyBands.locus k) → Submission.Lib.KirbySplice.Adjust r k p s := by
  intro r k p s C valid clear
  have start : p ∈ reach (locus r ∪ locus k) (locus p) := ⟨p,.refl,valid.2.1,rfl⟩
  rw [rims_reachable C valid.2.1 clear] at start
  obtain ⟨q,path,_,hq⟩ := start
  apply Submission.Lib.ConwayLongitude.blue_adjust_of_section valid
  intro _
  rw [Submission.Lib.ConwayKirbyCompact.edge_carrier_union]
  exact path.tail ⟨Or.inl hq,C.simple⟩
