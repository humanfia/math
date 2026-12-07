import Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.Shell

/-! The bounded error in logarithmic plane coordinates disappears at the outer
boundary, even though its longitude parameter can turn infinitely often. -/

noncomputable section

namespace Submission.Obl.Piccirillo__concordanceOfTorusHomotopy

open Filter Set Topology

private theorem continuous_weighted {X : Type*} [TopologicalSpace X] (q : X → ℝ)
    (hq : Continuous q) (v : X → ℂ) {M : ℝ} (hM : ∀ p, ‖v p‖ ≤ M)
    (hv : ∀ p, q p ≠ 0 → ContinuousAt v p) : Continuous (fun p => q p • v p) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : q p = 0
  · have ht : Tendsto q (𝓝 p) (𝓝 0) := hp ▸ hq.continuousAt
    have hb : IsBoundedUnder (· ≤ ·) (𝓝 p) (fun x => ‖v x‖) :=
      ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩
    simpa [ContinuousAt,hp] using ht.zero_smul_isBoundedUnder_le hb
  · exact hq.continuousAt.smul (hv p hp)

/-- Rescale a cyclic lift after a change of coordinates of bounded displacement.
Here `F` acts on the plane compactifying the annular cover, `B` changes the coordinates
near the point 1, and the recentered, corrected action `W` fixes an inner disk. -/
theorem shell_of_cyclic_lift (b : CircleTorus ≃ₜ CircleTorus)
    (F : Circle → ℂ → ℂ) (hF : Continuous (fun p : Circle × ℂ => F p.1 p.2))
    (hscale : ∀ l (q : ℝ), 0 < q → ∀ z, F l (q • z) = q • F (l * spiral q) z)
    (hunit : ∀ p : CircleTorus, F p.1 (p.2 : ℂ) ≠ 0)
    (hboundary : ∀ p : CircleTorus,
      (p.1 * spiral ‖F p.1 p.2‖, direction (F p.1 p.2) (hunit p)) = b p)
    (B : Circle → ℂ → ℂ) (hB : Continuous (fun p : Circle × ℂ => B p.1 p.2))
    {M : ℝ} (hbound : ∀ l z, ‖B l z - z‖ ≤ M)
    (W : Circle → ℂ ≃ₜ ℂ) (hW : ∀ l z, W l z = F l (B l z + 1) - F l 1)
    {δ : ℝ} (hδ : 0 < δ) (hfix : ∀ l w, ‖w‖ ≤ δ → W l w = w) :
    ∃ e : Cylinder ≃ₜ Cylinder, (∀ p, e (0,p) = (0,b p)) ∧ ∀ p, e (1,p) = (1,p) := by
  let q (x : Cylinder) := (x.1 : ℝ)/δ
  let j (x : Cylinder) := x.2.1 * spiral (q x)
  let u (x : Cylinder) : ℂ := x.2.2
  let w (x : Cylinder) := (q x)⁻¹ • u x
  have hq : Continuous q := (continuous_subtype_val.comp continuous_fst).div_const _
  have hu : Continuous u := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hj (x : Cylinder) (hx : q x ≠ 0) : ContinuousAt j x :=
    (continuous_fst.comp continuous_snd).continuousAt.mul
      (Circle.exp.continuous.continuousAt.comp (hq.continuousAt.log hx))
  have hw (x : Cylinder) (hx : q x ≠ 0) : ContinuousAt w x :=
    (hq.continuousAt.inv₀ hx).smul hu.continuousAt
  let v (x : Cylinder) := B (j x) (w x) - w x + 1
  have hv : Continuous (fun x => q x • v x) := by
    apply continuous_weighted q hq v (M := M+1)
    · intro x
      exact (norm_add_le _ _).trans (add_le_add (hbound _ _) (norm_one (α := ℂ)).le)
    · intro x hx
      exact ((hB.continuousAt.comp ((hj x hx).prodMk (hw x hx))).sub (hw x hx)).add_const _
  obtain ⟨N, hN⟩ := (isCompact_univ (X := Circle)).exists_bound_of_continuousOn
    (f := fun l => F l 1) ((hF.comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hc : Continuous (fun x => q x • F (j x) 1) := by
    apply continuous_weighted q hq _ (M := N)
    · intro x
      exact hN _ (mem_univ _)
    · intro x hx
      exact hF.continuousAt.comp ((hj x hx).prodMk continuousAt_const)
  let S (x : Cylinder) := F x.2.1 (u x + q x • v x) - q x • F (j x) 1
  have hS : Continuous S :=
    (hF.comp ((continuous_fst.comp continuous_snd).prodMk (hu.add hv))).sub hc
  have hzero (p : CircleTorus) : S (0,p) = F p.1 p.2 := by simp [S,q,u]
  have hpos (r : unitInterval) (p : CircleTorus) (hr : 0 < (r : ℝ)) :
      S (r,p) = q (r,p) • W (j (r,p)) (w (r,p)) := by
    let x : Cylinder := (r,p)
    have hx : 0 < q x := div_pos hr hδ
    have hcancel : q x • w x = u x := smul_inv_smul₀ hx.ne' _
    have hadd : u x + q x • v x = q x • (B (j x) (w x) + 1) := by
      simp only [v, smul_add, smul_sub, hcancel]
      abel
    change F p.1 (u x + q x • v x) - q x • F (j x) 1 = q x • W (j x) (w x)
    rw [hadd,hscale _ _ hx,hW,smul_sub]
  have hn (x : Cylinder) : S x ≠ 0 := by
    obtain ⟨r,p⟩ := x
    rcases r.2.1.eq_or_lt with hz | hr
    · have he : r = 0 := Subtype.ext hz.symm
      subst r
      rw [hzero]
      exact hunit p
    · rw [hpos r p hr]
      have hqpos : 0 < q (r,p) := div_pos hr hδ
      have hwne : w (r,p) ≠ 0 := smul_ne_zero (inv_ne_zero hqpos.ne') p.2.coe_ne_zero
      apply smul_ne_zero hqpos.ne'
      have h0 := hfix (j (r,p)) 0 (by simpa using hδ.le)
      exact fun he => hwne ((W _).injective (he.trans h0.symm))
  apply shell_of_rescaling b hδ W hfix S hS hn _ hpos
  intro p
  simpa only [hzero] using hboundary p

end Submission.Obl.Piccirillo__concordanceOfTorusHomotopy
