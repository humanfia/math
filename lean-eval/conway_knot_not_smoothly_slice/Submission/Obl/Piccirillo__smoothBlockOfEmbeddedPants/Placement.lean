import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Grid
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Cuffs
import Submission.Lib.KirbyPants

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Function Set LeanEval.KnotTheory Submission.Lib.KnotTrace Submission.Lib.KirbyPants
open scoped ContDiff

noncomputable section

private def xGrid : ℕ → ℝ
  | 0 => -5
  | 1 => -9/4
  | 2 => -7/4
  | 3 => 7/4
  | 4 => 9/4
  | _ => 5

private def yGrid : ℕ → ℝ
  | 0 => -5
  | 1 => -1/4
  | 2 => 1/4
  | _ => 5

private theorem base_bounds {p : Plane} (hp : p ∈ base) :
    |p.1| ≤ 9/2 ∧ |p.2| ≤ 9/2 ∧
    ∀ c : ℝ, c = -2 ∨ c = 2 → |p.1-c| ≤ 17/64 → |p.2| ≤ 17/64 → False := by
  have hnorm := (Piccirillo__embedTraceOfTransverseDisk.norm_le_radius p).trans hp.1
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hnorm
  refine ⟨hnorm.1,hnorm.2,?_⟩
  intro c hc h₁ h₂
  have lo : 1/2 ≤ radius (p-(c,0)) := hc.elim (fun e => e ▸ hp.2.1) (fun e => e ▸ hp.2.2)
  have bounded {x : ℝ} (h : |x| ≤ 17/64) : x^2 ≤ (17/64:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  have val := Piccirillo__existsCollaredSliceDisk.radius_sq (p-(c,0))
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero] at val
  nlinarith only [lo,val,bounded h₁,bounded h₂,sq_nonneg (radius (p-(c,0))-1/2)]

private theorem good_interior :
    realInside 0 5 0 3 \ (realRectangle 1 2 1 2 ∪ realRectangle 3 4 1 2) ⊆ interior realPants := by
  apply IsOpen.subset_interior_iff (IsOpen.sdiff (isOpen_Ioo.prod isOpen_Ioo)
    ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))) |>.mpr
  intro p hp
  exact ⟨⟨Ioo_subset_Icc_self hp.1.1,Ioo_subset_Icc_self hp.1.2⟩,fun he => hp.2
    (he.imp (fun h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)
      (fun h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩))⟩

/-- The inverse grid changes send the marked model squares to the three defining
rectangles and the full smooth block into a vertex-free compact part of the PL pants. -/
theorem place_base (S : Finset Plane) :
    ∃ X Y : ℝ ≃o ℝ, let e := X.toHomeomorph.prodCongr Y.toHomeomorph
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      e '' realRectangle (-9/4) (-7/4) (-1/4) (1/4) = realRectangle 1 2 1 2 ∧
      e '' realRectangle (7/4) (9/4) (-1/4) (1/4) = realRectangle 3 4 1 2 ∧
      e '' realRectangle (-5) 5 (-5) 5 = realRectangle 0 5 0 3 ∧
      MapsTo e base (interior realPants \ (S : Set Plane)) := by
  classical
  obtain ⟨X,sX,iX,gX,mX⟩ := grid_change 5 xGrid (S.image Prod.fst)
    (by intro i hi; interval_cases i <;> norm_num [xGrid])
  obtain ⟨Y,sY,iY,gY,mY⟩ := grid_change 3 yGrid (S.image Prod.snd)
    (by intro i hi; interval_cases i <;> norm_num [yGrid])
  let e := X.symm.toHomeomorph.prodCongr Y.symm.toHomeomorph
  have imageRect (i j k l : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) (hk : k ≤ 3) (hl : l ≤ 3) :
      e '' (Icc (xGrid i) (xGrid j) ×ˢ Icc (yGrid k) (yGrid l)) =
        Icc (i:ℝ) j ×ˢ Icc (k:ℝ) l := by
    change Prod.map X.symm Y.symm '' _ = _
    rw [prodMap_image_prod,X.symm.image_Icc,Y.symm.image_Icc,← gX i hi,← gX j hj,
      ← gY k hk,← gY l hl]
    simp
  have r₁ : e '' realRectangle (-9/4) (-7/4) (-1/4) (1/4) = realRectangle 1 2 1 2 := by
    simpa [realRectangle,xGrid,yGrid] using imageRect 1 2 1 2 (by decide) (by decide) (by decide) (by decide)
  have r₂ : e '' realRectangle (7/4) (9/4) (-1/4) (1/4) = realRectangle 3 4 1 2 := by
    simpa [realRectangle,xGrid,yGrid] using imageRect 3 4 1 2 (by decide) (by decide) (by decide) (by decide)
  have r₃ : e '' realRectangle (-5) 5 (-5) 5 = realRectangle 0 5 0 3 := by
    simpa [realRectangle,xGrid,yGrid] using imageRect 0 5 0 3 (by decide) (by decide) (by decide) (by decide)
  refine ⟨X.symm,Y.symm,(iX.comp contDiff_fst).prodMk (iY.comp contDiff_snd),
    (sX.comp contDiff_fst).prodMk (sY.comp contDiff_snd),r₁,r₂,r₃,?_⟩
  intro p hp
  obtain ⟨h₁,h₂,miss⟩ := base_bounds hp
  obtain ⟨lx,ux⟩ := abs_le.mp h₁
  obtain ⟨ly,uy⟩ := abs_le.mp h₂
  have outer₁ : X.symm p.1 ∈ Ioo (0:ℝ) 5 := by
    constructor
    · rw [← X.lt_iff_lt,X.apply_symm_apply,show X 0 = -5 by simpa [xGrid] using gX 0 (by decide)]
      linarith
    · rw [← X.lt_iff_lt,X.apply_symm_apply,show X 5 = 5 by simpa [xGrid] using gX 5 (by decide)]
      linarith
  have outer₂ : Y.symm p.2 ∈ Ioo (0:ℝ) 3 := by
    constructor
    · rw [← Y.lt_iff_lt,Y.apply_symm_apply,show Y 0 = -5 by simpa [yGrid] using gY 0 (by decide)]
      linarith
    · rw [← Y.lt_iff_lt,Y.apply_symm_apply,show Y 3 = 5 by simpa [yGrid] using gY 3 (by decide)]
      linarith
  constructor
  · apply good_interior
    refine ⟨by simpa [realInside,e] using And.intro outer₁ outer₂,?_⟩
    rw [← r₁,← r₂,mem_union,e.injective.mem_set_image,e.injective.mem_set_image]
    rintro (hl | hr)
    · norm_num [realRectangle,mem_prod,mem_Icc] at hl
      obtain ⟨⟨hxl,hxu⟩,hyl,hyu⟩ := hl
      apply miss (-2) (Or.inl rfl) <;> apply abs_le.mpr <;> constructor <;> linarith only [hxl,hxu,hyl,hyu]
    · norm_num [realRectangle,mem_prod,mem_Icc] at hr
      obtain ⟨⟨hxl,hxu⟩,hyl,hyu⟩ := hr
      apply miss 2 (Or.inr rfl) <;> apply abs_le.mpr <;> constructor <;> linarith only [hxl,hxu,hyl,hyu]
  · intro hm
    obtain ⟨i,hi,di⟩ := mX (X.symm p.1) (Finset.mem_image_of_mem Prod.fst (a := e p) hm)
      (Ioo_subset_Icc_self outer₁)
    obtain ⟨j,hj,dj⟩ := mY (Y.symm p.2) (Finset.mem_image_of_mem Prod.snd (a := e p) hm)
      (Ioo_subset_Icc_self outer₂)
    rw [X.apply_symm_apply,abs_le] at di
    rw [Y.apply_symm_apply,abs_le] at dj
    have near_y : |p.2| ≤ 17/64 := by
      rw [abs_le]
      interval_cases j <;> norm_num [yGrid] at dj <;> constructor <;> linarith
    have near_x : |p.1-(-2)| ≤ 17/64 ∨ |p.1-2| ≤ 17/64 := by
      simp only [abs_le]
      interval_cases i <;> norm_num [xGrid] at di <;> first
        | left; constructor <;> linarith
        | right; constructor <;> linarith
    exact near_x.elim (fun h => miss _ (Or.inl rfl) h near_y) (fun h => miss _ (Or.inr rfl) h near_y)

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
