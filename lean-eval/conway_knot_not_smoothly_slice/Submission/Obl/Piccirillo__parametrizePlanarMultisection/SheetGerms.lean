import Submission.Obl.Piccirillo__parametrizePlanarMultisection.LocalSheets

namespace Submission.Obl.Piccirillo__parametrizePlanarMultisection

open Submission.Lib.BandWordCover Set Function Filter Metric
open scoped ContDiff Topology

/-- Ordinary and signed-square coordinates extend smoothly to the ambient
spaces on both sides of a local sheet. -/
structure SheetGerm (S : Set (ℂ × ℂ)) (x : ℂ × ℂ) (m : ℕ) where
  param : ℂ → ℂ × ℂ
  coord : ℂ × ℂ → ℂ
  smooth : ContDiff ℝ ∞ param
  smoothCoord : ContDiff ℝ ∞ coord
  center : param 0 = x
  power : ∀ u, (param u).1 = x.1 + u^m
  left_inv : LeftInverse coord param
  into : ∀ᶠ u in 𝓝 0, param u ∈ S
  onto : ∀ᶠ y in 𝓝[S] x, param (coord y) = y

noncomputable def squareSign (neg : Bool) : ℂ ≃L[ℝ] ℂ :=
  if neg then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ

theorem squareSign_apply (neg : Bool) (z : ℂ) :
    squareSign neg z = if neg then star z else z := by cases neg <;> rfl

theorem squareSign_pow (neg : Bool) (z : ℂ) :
    squareSign neg (z^2) = (squareSign neg z)^2 := by cases neg <;> simp [squareSign]

/-- Every point over an exceptional value has an ordinary chart or a
square chart. The chart and its inverse coordinate are ambient smooth. -/
theorem square_sheet_germ {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} {n : ℕ} (hx : x ∈ S)
    (hs : SquareAt n S x.1) : Nonempty (SheetGerm S x 1) ∨ Nonempty (SheetGerm S x 2) := by
  obtain ⟨a,w⟩ := x
  obtain ⟨c,O,ε,neg,hε,_,sep,chart⟩ := hs
  have branches := follows_square (p := Prod.fst) (q := Prod.snd) (D := S) (x := (a,w))
    hε sep chart rfl continuousAt_fst continuousAt_snd (fun _ h => h)
  have seen : w ∈ fiber S a := hx
  rw [chart a (mem_ball_self hε)] at seen
  by_cases h : w = c
  · subst w
    let v := squareSign neg
    let param (u : ℂ) := (a+u^2,c+v u)
    let coord (y : ℂ × ℂ) := v.symm (y.2-c)
    have psm : ContDiff ℝ ∞ param := (contDiff_const.add (contDiff_id.pow 2)).prodMk
      (contDiff_const.add v.contDiff)
    refine Or.inr ⟨⟨param,coord,psm,v.symm.contDiff.comp (contDiff_snd.sub contDiff_const),
      by simp [param],fun _ => rfl,fun u => by simp [param,coord],?_,?_⟩⟩
    · have near : ∀ᶠ u in 𝓝 (0 : ℂ), (param u).1 ∈ ball a ε :=
        (continuous_fst.comp psm.continuous).continuousAt (by simpa [param] using ball_mem_nhds a hε)
      filter_upwards [near] with u hu
      change c+v u ∈ fiber S (a+u^2)
      rw [chart _ hu]
      right
      change (c+v u-c)^2 = if neg then star (a+u^2-a) else a+u^2-a
      cases neg <;> simp [v,squareSign]
    · filter_upwards [branches.2 rfl] with y hy
      have hpow : (v.symm (y.2-c))^2 = y.1-a := by
        apply v.injective
        rw [show v ((v.symm (y.2-c))^2) = (v (v.symm (y.2-c)))^2 from squareSign_pow ..,
          v.apply_symm_apply]
        exact hy.trans (squareSign_apply neg _).symm
      exact Prod.ext (by change a + (v.symm (y.2-c))^2 = y.1; rw [hpow]; abel) (by simp [param,coord])
  · have other : w ∈ O := seen.resolve_right (by cases neg <;> simpa [sub_eq_zero] using h)
    let param (u : ℂ) := (a+u,w)
    refine Or.inl ⟨⟨param,fun y => y.1-a,(contDiff_const.add contDiff_id).prodMk contDiff_const,
      contDiff_fst.sub contDiff_const,by simp [param],fun _ => by simp [param],fun u => by simp [param],?_,?_⟩⟩
    · have near : ∀ᶠ u in 𝓝 (0 : ℂ), a+u ∈ ball a ε :=
        ((continuous_const (y := a)).add continuous_id).continuousAt (by simpa using ball_mem_nhds a hε)
      filter_upwards [near] with u hu
      change w ∈ fiber S (a+u)
      rw [chart _ hu]
      exact Or.inl other
    · filter_upwards [branches.1 h] with y hy
      exact Prod.ext (by simp [param]) hy.symm

/-- The part of the surface lying over unexceptional base values. -/
def regularPart (S : Set (ℂ × ℂ)) (V : Finset ℂ) : Set (ℂ × ℂ) :=
  {x ∈ S | x.1 ∉ V}

theorem SheetGerm.regular_near {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} {m : ℕ}
    (g : SheetGerm S x m) (V : Finset ℂ) : ∀ᶠ u in 𝓝[≠] 0, g.param u ∈ regularPart S V := by
  classical
  have out : x.1 ∉ V.erase x.1 := Finset.notMem_erase _ _
  have avoid : ∀ᶠ u in 𝓝 (0 : ℂ), (g.param u).1 ∉ V.erase x.1 :=
    (continuous_fst.comp g.smooth.continuous).tendsto (0 : ℂ) (U := (V.erase x.1 : Set ℂ)ᶜ)
      (by simpa [g.center] using (V.erase x.1).finite_toSet.isClosed.isOpen_compl.mem_nhds out)
  filter_upwards [g.into.filter_mono nhdsWithin_le_nhds, avoid.filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 0 from self_mem_nhdsWithin)] with u hu hv un
  exact ⟨hu,fun hin => hv (Finset.mem_erase.mpr ⟨by simpa [g.power] using pow_ne_zero m un, hin⟩)⟩

theorem closure_regularPart {n : ℕ} {S : Set (ℂ × ℂ)} (closed : IsClosed S) {V : Finset ℂ}
    (charts : ∀ a ∈ V, SquareAt n S a) : closure (regularPart S V) = S := by
  apply Subset.antisymm (closure_minimal (show regularPart S V ⊆ S from fun _ h => h.1) closed)
  intro x hx
  by_cases hv : x.1 ∈ V
  · have via {m : ℕ} (g : SheetGerm S x m) : x ∈ closure (regularPart S V) := by
      have ht := mem_closure_of_tendsto ((g.smooth.continuous.tendsto 0).mono_left nhdsWithin_le_nhds) (g.regular_near V)
      rwa [g.center] at ht
    exact (square_sheet_germ hx (charts _ hv)).elim (fun h => via h.some) (fun h => via h.some)
  · exact subset_closure ⟨hx,hv⟩

end Submission.Obl.Piccirillo__parametrizePlanarMultisection
