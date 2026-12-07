import Submission.Lib.KnotTrace

namespace Submission.Lib.KirbyMeridians

open Set Function LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open scoped ContDiff

noncomputable section

/-- The floor acquires one further unit of open collar over V. -/
def extendedFloor (V : Set R3) : Set FourSpace := zeroHandle ∪ (V ×ˢ Iio 1)

private def raise (a z : ℝ) := z + a / (a-z)

private def lower (a v : ℝ) := (v+a - Real.sqrt ((v-a)^2 + 4*a))/2

private theorem raise_lt {a z : ℝ} (ha : 0 ≤ a) (hz : z < 0) : raise a z < 1 := by
  have h : a/(a-z) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  dsimp [raise]
  linarith

private theorem raise_lower {a v : ℝ} (ha : 0 < a) (hv : v < 1) :
    lower a v < 0 ∧ raise a (lower a v) = v := by
  let D := (v-a)^2 + 4*a
  have hD : 0 < D := by dsimp [D]; positivity
  have hs := Real.sq_sqrt hD.le
  have hneg : lower a v < 0 := by
    change (v+a - Real.sqrt D)/2 < 0
    nlinarith [Real.sqrt_nonneg D, mul_pos ha (sub_pos.mpr hv), sq_nonneg (Real.sqrt D + (v+a))]
  refine ⟨hneg, ?_⟩
  have hden : a-lower a v ≠ 0 := by linarith
  rw [raise, add_div', div_eq_iff hden]
  · dsimp [lower, D] at hs ⊢
    nlinarith
  · exact hden

private theorem raise_inj {a : ℝ} (ha : 0 ≤ a) : StrictMonoOn (raise a) (Iio 0) := by
  intro x hx y hy hxy
  change x < 0 at hx
  change y < 0 at hy
  exact add_lt_add_of_lt_of_le hxy (div_le_div_of_nonneg_left ha (by linarith) (by linarith))

private theorem lower_zero {v : ℝ} (hv : v < 0) : lower 0 v = v := by
  simp [lower,Real.sqrt_sq_eq_abs, abs_of_neg hv]

/-- A punctured two-handle contributes only an open collar above its solid torus V.
This diffeomorphism absorbs such a collar into the open zero-handle, fixing all
other vertical fibers. -/
theorem absorb_open_collar (V : Set R3) (hV : IsOpen V) :
    ∃ e : OpenPartialHomeomorph FourSpace FourSpace,
      e.source = zeroHandle ∧ e.target = extendedFloor V ∧
      ContDiffOn ℝ ∞ (e : FourSpace → FourSpace) zeroHandle ∧
      ContDiffOn ℝ ∞ (e.symm : FourSpace → FourSpace) (extendedFloor V) ∧
      ∀ x ∉ V, ∀ z < 0, e (x,z) = (x,z) := by
  obtain ⟨a, hsup, ha, haI⟩ := hV.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have h0 (x : R3) : 0 ≤ a x := (haI (mem_range_self x)).1
  have hpos (x : R3) : x ∈ V ↔ 0 < a x := by
    rw [← hsup]
    exact ⟨fun h => (h0 x).lt_of_ne (Ne.symm h), fun h => h.ne'⟩
  let F (p : FourSpace) := (p.1, raise (a p.1) p.2)
  let G (p : FourSpace) := (p.1, lower (a p.1) p.2)
  have mapsF : MapsTo F zeroHandle (extendedFloor V) := by
    rintro ⟨x,z⟩ hz
    change z < 0 at hz
    by_cases hv : x ∈ V
    · exact Or.inr ⟨hv,raise_lt (h0 _) hz⟩
    · have h := le_antisymm (le_of_not_gt (hv ∘ (hpos x).mpr)) (h0 x)
      exact Or.inl (show raise (a x) z < 0 by simpa [raise,h] using hz)
  have right {p : FourSpace} (hp : p ∈ extendedFloor V) : G p ∈ zeroHandle ∧ F (G p) = p := by
    rcases p with ⟨x,v⟩
    by_cases hv : x ∈ V
    · have h1 : v < 1 := hp.elim (fun h : v < 0 => by linarith) fun h => h.2
      obtain ⟨hneg,he⟩ := raise_lower ((hpos x).mp hv) h1
      exact ⟨hneg, Prod.ext rfl he⟩
    · have h := le_antisymm (le_of_not_gt (hv ∘ (hpos x).mpr)) (h0 x)
      have hv0 : v < 0 := hp.elim id fun h => (hv h.1).elim
      change lower (a x) v < 0 ∧ (x,raise (a x) (lower (a x) v)) = (x,v)
      simp [h,lower_zero hv0,raise,hv0]
  have left {p : FourSpace} (hp : p ∈ zeroHandle) : G (F p) = p := by
    have he := right (mapsF hp)
    exact Prod.ext rfl ((raise_inj (h0 p.1)).injOn he.1 hp (congrArg Prod.snd he.2))
  have smF : ContDiffOn ℝ ∞ F zeroHandle := by
    rintro ⟨x,z⟩ hz
    apply ContDiffAt.contDiffWithinAt
    have hz' : a x - z ≠ 0 := ne_of_gt (sub_pos.mpr ((show z < 0 from hz).trans_le (h0 x)))
    dsimp [F,raise]
    fun_prop (disch := assumption)
  have smG : ContDiffOn ℝ ∞ G (extendedFloor V) := by
    rintro ⟨x,v⟩ hp
    apply ContDiffAt.contDiffWithinAt
    have hD : (v-a x)^2+4*a x ≠ 0 := by
      rcases (h0 x).eq_or_lt with hx | hx
      · have hn : x ∉ V := fun h => (hpos x |>.mp h).ne hx
        have hv0 : v < 0 := hp.elim id fun h => (hn h.1).elim
        rw [← hx]; simp [hv0.ne]
      · positivity
    dsimp [G,lower]
    fun_prop (disch := assumption)
  let e : OpenPartialHomeomorph FourSpace FourSpace := {
    toFun := F, invFun := G, source := zeroHandle, target := extendedFloor V,
    map_source' := fun _ h => mapsF h, map_target' := fun _ h => (right h).1,
    left_inv' := fun _ h => left h, right_inv' := fun _ h => (right h).2,
    open_source := isOpen_lt continuous_snd continuous_const,
    open_target := (isOpen_lt continuous_snd continuous_const).union (hV.prod isOpen_Iio),
    continuousOn_toFun := smF.continuousOn, continuousOn_invFun := smG.continuousOn }
  exact ⟨e,rfl,rfl,smF,smG,fun x hx z _ => by
      have h := le_antisymm (le_of_not_gt (hx ∘ (hpos x).mpr)) (h0 x)
      change (x, raise (a x) z) = _
      simp [h,raise]⟩

end
end Submission.Lib.KirbyMeridians
