-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/SpectralHomotopy.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralWindows

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralWindows

open Set Filter
open scoped Topology unitInterval

noncomputable section

private def increment (gap : ℝ → ℝ → Prop) (rank : ℝ → ℝ → ℤ) (a b : ℝ) : ℤ :=
  by classical exact if h : ∃ w, ∀ t ∈ Icc a b, gap t w then rank b h.choose - rank a h.choose else 0

private theorem increment_at {gap : ℝ → ℝ → Prop} {rank : ℝ → ℝ → ℤ} (h : Compatible gap rank)
    {a b w : ℝ} (hab : a ≤ b) (hw : ∀ t ∈ Icc a b, gap t w) :
    increment gap rank a b = rank b w - rank a w := by
  have he : ∃ w, ∀ t ∈ Icc a b, gap t w := ⟨_,hw⟩
  rw [increment,dite_eq_left he]
  exact h a b he.choose w hab fun t ht => ⟨he.choose_spec t ht,hw t ht⟩

private theorem index_mesh {gap : ℝ → ℝ → Prop} {rank : ℝ → ℝ → ℤ} (h : Compatible gap rank)
    (P : Cover 0 1 gap) {n : ℕ} (s : Fin (n+1) → ℝ) (h₀ : s 0 = 0) (h₁ : s (Fin.last n) = 1)
    (hs : Monotone s) (hw : ∀ i : Fin n, ∃ w, ∀ t ∈ Icc (s i.castSucc) (s i.succ), gap t w) :
    P.index rank = ∑ i : Fin n, increment gap rank (s i.castSucc) (s i.succ) := by
  choose w hgap using hw
  let Q : Cover 0 1 gap := ⟨n,s,w,h₀,h₁,hs,hgap⟩
  rw [index_unique h P Q]
  exact Finset.sum_congr rfl fun i _ => (increment_at h (hs i.castSucc_le_succ) (hgap i)).symm

private theorem boundary {n m : ℕ} (H : Fin n → Fin (m+1) → ℤ) (V : Fin (n+1) → Fin m → ℤ)
    (h : ∀ (i : Fin n) (j : Fin m), H i j.succ - H i j.castSucc = V i.succ j - V i.castSucc j) :
    (∑ i, H i (Fin.last m)) - (∑ i, H i 0) = (∑ j, V (Fin.last n) j) - ∑ j, V 0 j := by
  calc
    _ = ∑ i, ∑ j : Fin m, (H i j.succ - H i j.castSucc) := by simp_rw [telescope]; rw [Finset.sum_sub_distrib]
    _ = ∑ j, ∑ i : Fin n, (V i.succ j - V i.castSucc j) := by simp_rw [h]; rw [Finset.sum_comm]
    _ = ∑ j, (V (Fin.last n) j - V 0 j) :=
      Finset.sum_congr rfl fun j _ => telescope (fun i => V i j)
    _ = _ := Finset.sum_sub_distrib _ _

/-- On a parameter square, the difference in horizontal spectral flows equals the
difference in vertical spectral flows. The four boundary covers may be chosen independently. -/
theorem rectangle_index (gap : ℝ → ℝ → ℝ → Prop) (rank : ℝ → ℝ → ℝ → ℤ)
    (localGap : ∀ t : I × I, ∃ w : ℝ, ∀ᶠ y : I × I in 𝓝 t, gap y.1 y.2 w)
    (hc : ∀ y ∈ Icc (0:ℝ) 1, Compatible (fun x w => gap x y w) (fun x w => rank x y w))
    (vc : ∀ x ∈ Icc (0:ℝ) 1, Compatible (gap x) (rank x))
    (B : Cover 0 1 (fun x w => gap x 0 w)) (T : Cover 0 1 (fun x w => gap x 1 w))
    (L : Cover 0 1 (gap 0)) (R : Cover 0 1 (gap 1)) :
    T.index (fun x w => rank x 1 w) - B.index (fun x w => rank x 0 w) =
      R.index (rank 1) - L.index (rank 0) := by
  classical
  let U (w : ℝ) := interior {y : I × I | gap y.1 y.2 w}
  have hcov : univ ⊆ ⋃ w, U w := by
    intro t _
    obtain ⟨w,hw⟩ := localGap t
    exact mem_iUnion.mpr ⟨w,mem_interior_iff_mem_nhds.mpr hw⟩
  obtain ⟨t,h₀,hm,⟨N,hend⟩,hU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := U) (fun _ => isOpen_interior) hcov
  choose w hw using hU
  let s (i : Fin (N+1)) : ℝ := t i.val
  have hs : Monotone s := fun i j h => hm h
  have cell (i j : ℕ) {x y : ℝ} (hx : x ∈ Icc ((t i: I):ℝ) (t (i+1)))
      (hy : y ∈ Icc ((t j: I):ℝ) (t (j+1))) : gap x y (w i j) := by
    let X : I := ⟨x,(t i).property.1.trans hx.1,hx.2.trans (t (i+1)).property.2⟩
    let Y : I := ⟨y,(t j).property.1.trans hy.1,hy.2.trans (t (j+1)).property.2⟩
    exact interior_subset (hw i j (show (X,Y) ∈ _ from ⟨hx,hy⟩))
  let H (i : Fin N) (j : Fin (N+1)) :=
    increment (fun x w => gap x (s j) w) (fun x w => rank x (s j) w) (s i.castSucc) (s i.succ)
  let V (i : Fin (N+1)) (j : Fin N) := increment (gap (s i)) (rank (s i)) (s j.castSucc) (s j.succ)
  have rect (i j : Fin N) : H i j.succ - H i j.castSucc = V i.succ j - V i.castSucc j := by
    have hi := hs i.castSucc_le_succ
    have hj := hs j.castSucc_le_succ
    have hu {x y : ℝ} (hx : x ∈ Icc (s i.castSucc) (s i.succ))
        (hy : y ∈ Icc (s j.castSucc) (s j.succ)) := cell i.val j.val hx hy
    dsimp only [H,V]
    rw [increment_at (hc _ (t j.succ.val).property) hi (fun x hx => hu hx (right_mem_Icc.mpr hj)),
      increment_at (hc _ (t j.castSucc.val).property) hi (fun x hx => hu hx (left_mem_Icc.mpr hj)),
      increment_at (vc _ (t i.succ.val).property) hj (fun y hy => hu (right_mem_Icc.mpr hi) hy),
      increment_at (vc _ (t i.castSucc.val).property) hj (fun y hy => hu (left_mem_Icc.mpr hi) hy)]
    abel
  have hs₀ : s 0 = 0 := congrArg Subtype.val h₀
  have hs₁ : s (Fin.last N) = 1 := congrArg Subtype.val (hend N le_rfl)
  have hhorizontal (j : Fin (N+1)) (P : Cover 0 1 (fun x w => gap x (s j) w)) :
      P.index (fun x w => rank x (s j) w) = ∑ i, H i j := by
    apply index_mesh (hc _ (t j.val).property) P s hs₀ hs₁ hs
    exact fun i => ⟨w i.val j.val,fun x hx => cell i.val j.val hx (left_mem_Icc.mpr (hm (Nat.le_succ _)))⟩
  have hvertical (i : Fin (N+1)) (P : Cover 0 1 (gap (s i))) :
      P.index (rank (s i)) = ∑ j, V i j := by
    apply index_mesh (vc _ (t i.val).property) P s hs₀ hs₁ hs
    exact fun j => ⟨w i.val j.val,fun y hy => cell i.val j.val (left_mem_Icc.mpr (hm (Nat.le_succ _))) hy⟩
  have eqT : T.index (fun x w => rank x 1 w) = ∑ i, H i (Fin.last N) := by
    exact (hs₁ ▸ hhorizontal (Fin.last N)) T
  have eqB : B.index (fun x w => rank x 0 w) = ∑ i, H i 0 := by exact (hs₀ ▸ hhorizontal 0) B
  have eqR : R.index (rank 1) = ∑ j, V (Fin.last N) j := by exact (hs₁ ▸ hvertical (Fin.last N)) R
  have eqL : L.index (rank 0) = ∑ j, V 0 j := by exact (hs₀ ▸ hvertical 0) L
  rw [eqT,eqB,eqR,eqL]
  exact boundary H V rect

theorem index_zero_of_constant {gap : ℝ → ℝ → Prop} {rank : ℝ → ℝ → ℤ} (P : Cover 0 1 gap)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ w, rank t w = rank 0 w) : P.index rank = 0 := by
  have ht (i : Fin (P.n+1)) : P.node i ∈ Icc (0:ℝ) 1 :=
    ⟨P.first.symm.le.trans (P.mono (Fin.zero_le _)),(P.mono (Fin.le_last _)).trans P.last.le⟩
  apply Finset.sum_eq_zero
  intro j _
  rw [h _ (ht j.succ),h _ (ht j.castSucc),sub_self]

/-- A deformation preserving both endpoint window ranks preserves spectral flow. -/
theorem homotopy_index (gap : ℝ → ℝ → ℝ → Prop) (rank : ℝ → ℝ → ℝ → ℤ)
    (localGap : ∀ t : I × I, ∃ w : ℝ, ∀ᶠ y : I × I in 𝓝 t, gap y.1 y.2 w)
    (hc : ∀ y ∈ Icc (0:ℝ) 1, Compatible (fun x w => gap x y w) (fun x w => rank x y w))
    (vc : ∀ x ∈ Icc (0:ℝ) 1, Compatible (gap x) (rank x))
    (h₀ : ∀ t ∈ Icc (0:ℝ) 1, ∀ w, rank 0 t w = rank 0 0 w)
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, ∀ w, rank 1 t w = rank 1 0 w)
    (B : Cover 0 1 (fun x w => gap x 0 w)) (T : Cover 0 1 (fun x w => gap x 1 w)) :
    T.index (fun x w => rank x 1 w) = B.index (fun x w => rank x 0 w) := by
  have hv (x y : I) : ∃ w : ℝ, ∀ᶠ t : I in 𝓝 y, gap x t w := by
    obtain ⟨w,hw⟩ := localGap (x,y)
    have hf : Continuous (fun t : I => (x,t)) := continuous_const.prodMk continuous_id
    exact ⟨w,(hf.tendsto y).eventually hw⟩
  obtain ⟨L⟩ := exists_cover zero_le_one (gap 0) (hv (0:I))
  obtain ⟨R⟩ := exists_cover zero_le_one (gap 1) (hv (1:I))
  have he := rectangle_index gap rank localGap hc vc B T L R
  rw [index_zero_of_constant R h₁,index_zero_of_constant L h₀,sub_self,sub_eq_zero] at he
  exact he

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralWindows
