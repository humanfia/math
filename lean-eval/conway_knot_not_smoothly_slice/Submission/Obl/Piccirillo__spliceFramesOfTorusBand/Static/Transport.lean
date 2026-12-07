-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 42d917d,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/Static/Transport.lean.
-- Adapted from o143/x0318, commit 52d5e45, Transport.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static.Strips
import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Straight

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static

open Set Filter Function AffineMap
open Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open Submission.Obl.Piccirillo__adjustAcrossPolygonCollar
open Submission.Obl.Piccirillo__pantsOfLongitudeSplice (Forward velocity exists_forward sweepAffine sweepAffine_apply)
open scoped Topology

noncomputable section

theorem affinePieces {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
    (A : E →ᵃ[ℚ] F) (S : Set E) : PiecewiseOn A S := by
  classical
  exact ⟨{(∅,A)},fun _ _ => ⟨(∅,A),by simp,by simp [cell],fun _ _ => rfl⟩⟩

/-- An arbitrarily short extrusion can escape through the right side of a drawing. -/
theorem rightwardStrip (p : Loop) :
    ∃ v : Point, 0 < v 0 ∧ InjOn (sweep v) (cylinder p) := by
  classical
  let X : Point := ![1,0,0]
  let Y : Point := ![0,1,0]
  let Z : Point := ![0,0,1]
  let V := insert Y (insert Z ((edges p).map velocity).toFinset)
  obtain ⟨w,hw⟩ := exists_forward V X
  have pos : 0 < w 0 := by
    by_contra! h
    have avoid := hw Y (by simp [V]) Z (by simp [V]) 1 one_pos (-(w 0)) (by linarith)
    let U := Submodule.span ℚ ({Y,Z} : Set Point)
    have H := U.add_mem (U.smul_mem (w 1) (Submodule.subset_span (by simp) : Y ∈ U))
      (U.smul_mem (w 2) (Submodule.subset_span (by simp) : Z ∈ U))
    apply avoid; convert H using 1
    ext i; fin_cases i <;> simp [X,Y,Z]
  have mem (e) (he : e ∈ edges p) : velocity e ∈ V := by simp [V, List.mem_map_of_mem he]
  have clear : ∀ᶠ a : ℚ in 𝓝 0, ∀ x ∈ locus p, 0 < a → x+a • w ∉ locus p := by
    have pair : ∀ᶠ a : ℚ in 𝓝 0, ∀ e ∈ edges p, ∀ f ∈ edges p, 0 < a →
        ∀ x ∈ segment ℚ e.1 e.2, x+a • w ∉ segment ℚ f.1 f.2 :=
      (edges p).finite_toSet.eventually_all.mpr (fun e he =>
        (edges p).finite_toSet.eventually_all.mpr (fun f hf => hw.past_side (mem e he) (mem f hf)))
    filter_upwards [pair] with a ha x hx lt hy
    obtain ⟨e,he,ex⟩ := hx
    obtain ⟨f,hf,fy⟩ := hy
    exact ha _ he _ hf lt x ex fy
  obtain ⟨l,u,⟨hl,hu⟩,hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp clear
  let ε := u/2
  have ep : 0 < ε := half_pos hu
  refine ⟨ε • w,mul_pos ep pos,?_⟩
  have mono (x y : Point) (hx : x ∈ locus p) (hy : y ∈ locus p)
      {s t : ℚ} (hs : s ∈ unitI) (ht : t ∈ unitI) (eq : x+s • (ε • w) = y+t • (ε • w)) : s ≤ t := by
    by_contra! hn
    have h : 0 < (s-t)*ε := mul_pos (sub_pos.mpr hn) ep
    have le : (s-t)*ε ≤ ε := mul_le_of_le_one_left ep.le (by linarith [hs.2,ht.1])
    have he : x + ((s-t)*ε) • w = y := by linear_combination (norm := module) eq
    exact hc ⟨hl.trans h, le.trans_lt (half_lt_self hu)⟩ x hx h (he ▸ hy)
  rintro ⟨x,s⟩ ⟨hx,hs⟩ ⟨y,t⟩ ⟨hy,ht⟩ eq
  obtain rfl := le_antisymm (mono x y hx hy hs ht eq) (mono y x hy hx ht hs eq.symm)
  exact Prod.ext (add_right_cancel eq) rfl

private def sweepFrom (v : Point) (n : ℕ) : Point × ℚ →ᵃ[ℚ] Point :=
  sweepAffine v + AffineMap.const ℚ _ (n • v)

private theorem transported (p : Loop) (hp : Simple p) (f : Point → Point)
    (pieces : PiecewiseOn f univ) (inj : Injective f) (v : Point)
    (strip : InjOn (sweep v) (cylinder p)) (n : ℕ) :
    reach ∅ (f '' locus p) = reach ∅ ((fun x => f (x + n • v)) '' locus p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A := sweepFrom v n
    let T : Strip p :=
      { f := f ∘ A
        pieces := pieces.comp (affinePieces A _) (fun _ _ => trivial)
        inj := fun x hx y hy eq => strip hx hy (add_right_cancel (inj eq)) }
    have rim (t : ℚ) : T.rimImage (locus p) t =
        (fun x => f (x + t • v + n • v)) '' locus p := by
      ext z; constructor
      · rintro ⟨⟨x,u⟩,⟨hx,hu⟩,hz⟩
        obtain rfl : u = t := hu
        exact ⟨x,hx,hz⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨(x,t),⟨hx,rfl⟩,rfl⟩
    have H := T.rimReach hp
    rw [rim,rim] at H
    apply ih.trans
    simpa only [zero_smul,one_smul,add_zero,add_assoc,Nat.succ_eq_add_one,add_nsmul,one_nsmul,
      add_comm v (n • v)] using H

private theorem lowerBound (p : Loop) : ∃ lo : ℚ, ∀ x ∈ locus p, lo ≤ x 0 := by
  obtain ⟨lo,hlo⟩ := (((edges p).map (fun e => e.1 0)) ++
    ((edges p).map (fun e => e.2 0))).finite_toSet.bddBelow
  refine ⟨lo,?_⟩
  rintro _ ⟨e,he,ht⟩
  apply (convex_halfSpace_ge (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0).isLinear lo).segment_subset _ _ ht
  · exact hlo (List.mem_append_left _ (List.mem_map_of_mem (f := fun e : Edge => e.1 0) he))
  · exact hlo (List.mem_append_right _ (List.mem_map_of_mem (f := fun e : Edge => e.2 0) he))

/-- Two PL charts which coincide beyond a vertical plane give equivalent images
of the same loop. Only their actions on rational points enter the construction. -/
theorem chartReach {p : Loop} (hp : Simple p) (f g : Point → Point)
    (pf : PiecewiseOn f univ) (pg : PiecewiseOn g univ) (fi : Injective f) (gi : Injective g)
    {b : ℚ} (far : ∀ x, b < x 0 → f x = g x) : reach ∅ (f '' locus p) = reach ∅ (g '' locus p) := by
  obtain ⟨v,hv,strip⟩ := rightwardStrip p
  obtain ⟨lo,hlo⟩ := lowerBound p
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-lo)/(v 0))
  have hbn := (div_lt_iff₀ hv).mp hn
  apply (transported p hp f pf fi v strip n).trans
  rw [transported p hp g pg gi v strip n]
  congr 1
  apply image_congr
  intro x hx
  apply far
  change b < x 0 + (n • v 0)
  rw [nsmul_eq_mul]
  linarith [hlo x hx]

end
end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static
