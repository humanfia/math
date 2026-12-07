import Submission.Lib.KirbyIsotopy.Fiber

namespace Submission.Lib.KirbyIsotopy

open Set Function LeanEval.KnotTheory
open scoped Topology

noncomputable section

private def splitHeight (a w : R3) (H : R3 →L[ℝ] ℝ) (hw : H w = 1) :
    R3 ≃ₜ (LinearMap.ker H.toLinearMap × ℝ) where
  toFun x := (⟨x - a - H (x-a) • w, by change H _ = 0; simp [hw]⟩, H (x-a))
  invFun p := a + p.1.val + p.2 • w
  left_inv x := by dsimp; abel
  right_inv p := by
    have hp : H p.1.val = 0 := p.1.2
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [map_add, hw, hp]
    abel
  continuous_toFun := (by fun_prop : Continuous fun x => x - a - H (x-a) • w).subtype_mk _ |>.prodMk
    (H.continuous.comp (continuous_id.sub continuous_const))
  continuous_invFun := by fun_prop

private def ridge (s : ℝ) := max 0 (min (2*s) (2*(1-s)))

private theorem ridge_left {s : ℝ} (h : s ∈ Icc 0 (1/2 : ℝ)) : ridge s = 2*s := by
  rw [ridge, min_eq_left (by linarith [h.2]), max_eq_right (by linarith [h.1])]

private theorem ridge_right {s : ℝ} (h : s ∈ Icc (1/2 : ℝ) 1) : ridge s = 2*(1-s) := by
  rw [ridge, min_eq_right (by linarith [h.1]), max_eq_right (by linarith [h.2])]

private theorem triangle_top (a b c : R3) :
    (fun s => a + s • (b-a) + ridge s • (c-a-(1/2 : ℝ) • (b-a))) '' Icc (0 : ℝ) 1 =
      segment ℝ a c ∪ segment ℝ c b := by
  rw [segment_symm (𝕜 := ℝ) c b, segment_eq_image' ℝ a c, segment_eq_image' ℝ b c]
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases le_total s (1/2 : ℝ) with h | h
    · exact Or.inl ⟨2*s, ⟨by linarith [hs.1], by linarith⟩, by
        dsimp only
        rw [ridge_left ⟨hs.1,h⟩]; module⟩
    · exact Or.inr ⟨2*(1-s), ⟨by linarith [hs.2], by linarith⟩, by
        dsimp only
        rw [ridge_right ⟨h,hs.2⟩]; module⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨s/2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      dsimp only
      rw [ridge_left (show s/2 ∈ Icc (0 : ℝ) (1/2) from ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      module
    · refine ⟨1-s/2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      dsimp only
      rw [ridge_right (show 1-s/2 ∈ Icc (1/2 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
      module

private theorem triangle_interior (a b c : R3) {s z : ℝ} (hs : s ∈ Icc 0 1)
    (hz : z ∈ Icc 0 (ridge s)) :
    a + s • (b-a) + z • (c-a-(1/2 : ℝ) • (b-a)) ∈ convexHull ℝ ({a,b,c} : Set R3) := by
  have h0 : 0 ≤ min (2*s) (2*(1-s)) := le_min (by linarith [hs.1]) (by linarith [hs.2])
  have h := hz.2
  rw [ridge, max_eq_right h0, le_min_iff] at h
  apply mem_convexHull_of_exists_fintype ![1-s-z/2, s-z/2, z] ![a,b,c]
  · intro i
    fin_cases i <;> simp <;> linarith [h.1,h.2,hz.1]
  · simp [Fin.sum_univ_three]
    ring
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
    module

/-- A triangle move carries one edge onto the two other edges and fixes a closed
obstacle meeting the triangle only at the two fixed vertices. The two continuous
linear functionals specify coordinates along the base and across the disk. -/
theorem triangle_isotopy (a b c : R3) (K H : R3 →L[ℝ] ℝ)
    (hk : K (b-a) = 1) (hb : H (b-a) = 0) (hc : H (c-a) = 1)
    {C : Set R3} (hC : IsClosed C) (hfree : C ∩ convexHull ℝ ({a,b,c} : Set R3) ⊆ {a,b}) :
    ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' segment ℝ a b = segment ℝ a c ∪ segment ℝ c b ∧
      ∀ t, EqOn (Φ.H t) id C := by
  let w := c-a-(1/2 : ℝ) • (b-a)
  have hw : H w = 1 := by rw [show H w = H (c-a) - (1/2 : ℝ) • H (b-a) by simp [w], hc,hb]; simp
  let Y := LinearMap.ker H.toLinearMap
  let v : Y := ⟨b-a, hb⟩
  let e := splitHeight a w H hw
  have ev (s z : ℝ) : e.symm (s • v,z) = a + s • (b-a) + z • w := rfl
  have ea : e.symm (0,0) = a := by simpa using ev 0 0
  have eb : e.symm (v,0) = b := by simpa using ev 1 0
  let B : Set Y := (fun s : ℝ => s • v) '' Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.image (by fun_prop)
  let h (y : Y) := ridge (K y.val)
  have hh : Continuous h := by dsimp [h,ridge]; fun_prop
  have hk' (s : ℝ) : h (s • v) = ridge s := by simp [h, v, hk]
  have hA : IsClosed (e.symm ⁻¹' C) := hC.preimage e.symm.continuous
  obtain ⟨Φ, hΦ, fixed⟩ := graph_isotopy e hB.isClosed
    (nonempty_Icc.mpr zero_le_one |>.image (fun s : ℝ => s • v)) hA hh
    (fun _ => le_max_left ..) (by
      rintro _ ⟨s,hs,rfl⟩ hpos z hz hzC
      rw [hk'] at hpos hz
      have hdisk := triangle_interior a b c hs hz
      have hv := hfree (a := e.symm (s • v, z)) ⟨hzC,hdisk⟩
      rcases hv with eq | eq
      · have he := congrArg (fun p : Y × ℝ => K p.1.val) (e.symm.injective (eq.trans ea.symm))
        have : s = 0 := by simpa [v,hk] using he
        simp [this,ridge] at hpos
      · have he := congrArg (fun p : Y × ℝ => K p.1.val) (e.symm.injective (eq.trans eb.symm))
        have : s = 1 := by simpa [v,hk] using he
        simp [this,ridge] at hpos)
  refine ⟨Φ, ?_, fun t x hx => fixed t x (by simpa using hx)⟩
  rw [segment_eq_image', image_image, ← triangle_top]
  apply image_congr
  intro s hs
  have he := hΦ (s • v) (mem_image_of_mem _ hs)
  rw [hk', ev, ev, zero_smul, add_zero] at he
  exact he

end
end Submission.Lib.KirbyIsotopy
