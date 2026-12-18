import Mathlib
import Submission.Lib.CliffordElliptic

/-! A gradient bound from translation differences. The penalty only depends on
the distance along a fixed line, so the argument works in any norm. -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem test {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (hm : IsLocalMax f 0) {b : ℝ} (hd : HasDerivAt (deriv f) b 0) : b ≤ 0 := by
  by_contra! h
  have hi := isLocalMin_of_deriv_deriv_pos (hd.deriv.symm ▸ h : deriv (deriv f) 0 > 0)
    hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ x in 𝓝 0, f x ≤ f 0 from hm, show ∀ᶠ x in 𝓝 0, f 0 ≤ f x from hi]
      with x hx hy using le_antisymm hx hy
  rw [← hd.deriv,he.deriv.deriv_eq,deriv_const',deriv_const] at h
  exact lt_irrefl _ h

variable {g : E → ℝ}

theorem fd (hg : ContDiff ℝ 2 g) : Differentiable ℝ g := hg.differentiable (by decide)
theorem sd (hg : ContDiff ℝ 2 g) : Differentiable ℝ (fderiv ℝ g) :=
  (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero

theorem line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : E → V}
    (hu : Differentiable ℝ u) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • v)) (fderiv ℝ u (x + t • v) v) t :=
  (hu _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id' t).smul_const v).const_add x :
      HasDerivAt (fun s : ℝ => x + s • v) v t)

def pen (L H t : ℝ) := H*t*t - L*t

private theorem contact (hg : ContDiff ℝ 2 g) (x y v w : E) (L H t a : ℝ)
    (hm : IsLocalMax (fun s : ℝ =>
      g (y + s • w) - g (x + s • v) + pen L H (t+a*s)) 0) :
    dd g y w w - dd g x v v + H*a*a + H*a*a ≤ 0 := by
  have hd (t' : ℝ) := ((hasDerivAt_id' t').const_mul a).const_add t
  have he (s : ℝ) := ((line (fd hg) y w s).sub (line (fd hg) x v s)).add
    ((((hd s).const_mul H).mul (hd s)).sub ((hd s).const_mul L))
  have hh := ((line (sd hg) y w 0).clm_apply (hasDerivAt_const (0:ℝ) w)).sub
    ((line (sd hg) x v 0).clm_apply (hasDerivAt_const (0:ℝ) v))
  have h := hh.add ((((hd 0).const_mul (H*(a*1))).add
    (((hd 0).const_mul H).mul_const (a*1))).sub_const (L*(a*1)))
  have ht := test (he 0).continuousAt hm
    (h.congr_of_eventuallyEq (Eventually.of_forall fun s => (he s).deriv))
  simp [dd] at ht ⊢
  linarith

theorem gradient (hg : ContDiff ℝ 2 g) (hk : HasCompactSupport g)
    {R L H : ℝ} (hr : 0 < R) (hh : 0 < H) (hl : H*R ≤ L)
    (hb : ∀ x y, g y - g x + pen L H R ≤ 0)
    (he : ∀ x y, ‖y-x‖ ≤ R → (∀ w, dd g y w w ≤ dd g x w w) →
      ∀ v : E, ‖v‖ = 1 → dd g x v v - dd g y v v ≤ H)
    (x : E) : ‖fderiv ℝ g x‖ ≤ L := by
  have hL := (mul_pos hh hr).le.trans hl
  have bound (v : E) (hv : ‖v‖ = 1) : fderiv ℝ g x v ≤ L := by
    let P := fun p : E × ℝ => g (p.1 + p.2 • v) - g p.1 + pen L H p.2
    have cont : Continuous P := by have := hg.continuous; unfold P pen; fun_prop
    let K := tsupport g ∪ (fun p : E × ℝ => p.1 - p.2 • v) '' (tsupport g ×ˢ Icc 0 R)
    have hK : IsCompact K := hk.isCompact.union
      ((hk.isCompact.prod isCompact_Icc).image (by fun_prop))
    have mem (z : E) (s : ℝ) (hs : s ∈ Icc 0 R) (hp : 0 < P (z,s)) : z ∈ K := by
      by_cases h : g z = 0
      · refine Or.inr ⟨(z+s • v,s),⟨subset_tsupport g ?_,hs⟩,by simp⟩
        intro h'
        change g (z+s • v) = 0 at h'
        simp only [P,pen,h,h',sub_zero,zero_add,sub_pos] at hp
        exact hp.not_ge (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hs.2 hh.le).trans hl) hs.1)
      · exact Or.inl (subset_tsupport g h)
    have hmax (r : ℝ) (hrr : r ∈ Icc 0 R) : P (x,r) ≤ 0 := by
      by_contra! h
      obtain ⟨⟨z,t⟩,⟨_,ht⟩,hm⟩ := (hK.prod isCompact_Icc).exists_isMaxOn
        ⟨(x,r),mem x r hrr h,hrr⟩ cont.continuousOn
      have hp : 0 < P (z,t) := h.trans_le (hm ⟨mem x r hrr h,hrr⟩)
      change t ∈ Icc 0 R at ht
      have ht' : t ∈ Ioo 0 R := by
        refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
        · rintro rfl; simp [P,pen] at hp
        · rintro rfl; exact hp.not_ge (hb _ _)
      have aux (u : E) (a : ℝ) : dd g (z+t • v) (u + a • v) (u + a • v)
          - dd g z u u + H*a*a + H*a*a ≤ 0 := by
        apply contact hg _ _ _ _ L H t
        change ∀ᶠ s : ℝ in 𝓝 0, _ ≤ _
        have hnear : ∀ᶠ s : ℝ in 𝓝 0, t+a*s ∈ Icc 0 R :=
          (show ContinuousAt (fun s : ℝ => t+a*s) 0 by fun_prop).eventually
            (by simp only [mul_zero,add_zero]; exact Icc_mem_nhds ht'.1 ht'.2)
        filter_upwards [hnear] with s hs
        simp only [mul_zero,add_zero,zero_smul]
        rw [show z+t • v + s • (u+a • v) = z+s • u + (t+a*s) • v by
          rw [smul_add,smul_smul,mul_comm s,add_smul]; abel]
        change P (z+s • u,t+a*s) ≤ P (z,t)
        by_cases hp' : 0 < P (z+s • u,t+a*s)
        · exact hm ⟨mem _ _ hs hp',hs⟩
        · exact (not_lt.mp hp').trans hp.le
      have hn : ‖z+t • v-z‖ ≤ R := by
        simpa [norm_smul,hv,abs_of_nonneg ht.1] using ht.2
      have hn' (w : E) : dd g (z+t • v) w w ≤ dd g z w w := by
        simpa using aux w 0
      have hh' := he _ _ hn hn' v hv
      have ha := aux (-v) 2
      rw [show -v + (2:ℝ) • v = v by rw [two_smul]; abel] at ha
      simp only [map_neg,neg_apply,neg_neg] at ha
      linarith
    have hd := (line (fd hg) x v 0).tendsto_slope_zero_right
    simp only [zero_add,zero_smul,add_zero,smul_eq_mul] at hd
    have hd' : Tendsto (fun t => L - H*t) (𝓝[>] 0) (𝓝 L) := by
      simpa using ((tendsto_const_nhds (x := L)).sub (tendsto_const_nhds (x := H) |>.mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))))
    apply le_of_tendsto_of_tendsto hd hd'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ge_mem_nhds hr)] with r hh hh'
    have hp := hmax r ⟨(show 0 < r from hh).le,hh'⟩
    rw [inv_mul_le_iff₀ (show 0 < r from hh)]
    dsimp [P,pen] at hp
    linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hL
  intro v hv
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by simpa [neg_le] using bound (-v) (by simpa),bound v hv⟩

end Submission.Obl.Clifford__stripRegularity
